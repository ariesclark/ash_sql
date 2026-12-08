# SPDX-FileCopyrightText: 2024 ash_sql contributors <https://github.com/ash-project/ash_sql/graphs/contributors>
#
# SPDX-License-Identifier: MIT

defmodule AshSql.LoadStrategy.Subquery do
  @moduledoc false
  # The `:subquery` load strategy: relationships loaded in subqueries of the parent query. Each
  # related query, exactly as built for its own read (authorization filter, calculations, sort),
  # selects its rows as anonymous records, correlated to the parent row and collected with
  # `array(...)`. Postgrex decodes records with each field's own type, so a related row loads
  # the way a row of its own query would.

  require Ecto.Query

  @key :__ash_subquery_loads__

  @doc """
  Adds each `{name, relationship, related_query}` to `query`'s select, under
  `__metadata__.#{@key}`. Each related query must be a built data layer query for the
  relationship's destination.
  """
  def add(query, [], _resource), do: {:ok, query}

  # A query that may yet be wrapped in a subquery can't select records in a nested map, so its
  # loads are left for Ash to run on their own.
  def add(%{distinct: distinct, windows: windows} = query, _loads, _resource)
      when not is_nil(distinct) or windows != [] do
    {:ok, query}
  end

  def add(%{combinations: [_ | _]} = query, _loads, _resource), do: {:ok, query}

  def add(query, loads, _resource) do
    root_binding = query.__ash_bindings__.root_binding
    query = ensure_alias(query, root_binding)

    {selects, layouts} =
      Enum.reduce(loads, {%{}, %{}}, fn {name, relationship, related_query}, {selects, layouts} ->
        {inner, layout} = as_records(related_query)

        inner =
          Ecto.Query.from(row in inner,
            where:
              field(row, ^relationship.destination_attribute) ==
                field(parent_as(^root_binding), ^relationship.source_attribute)
          )

        {Map.put(selects, name, Ecto.Query.dynamic(fragment("array(?)", subquery(inner)))),
         Map.put(layouts, name, layout)}
      end)

    query =
      query
      |> Ecto.Query.select_merge(^%{__metadata__: %{@key => selects}})
      |> Map.update!(:__ash_bindings__, &Map.put(&1, :subquery_loads, layouts))

    {:ok, query}
  end

  @doc """
  Decodes the records `add/3` selected into what the data layer returns for each related query
  on its own, and leaves them under `__metadata__.#{@key}`.
  """
  def decode_results(results, %{__ash_bindings__: %{subquery_loads: layouts}}, repo)
      when map_size(layouts) > 0 do
    Enum.map(results, &decode_loads(&1, layouts, repo))
  end

  def decode_results(results, _query, _repo), do: results

  defp decode_loads(record, layouts, repo) do
    Map.update!(record, :__metadata__, fn metadata ->
      Map.update!(metadata, @key, fn loads ->
        Map.new(loads, fn {name, rows} ->
          {name, decode_rows(rows, Map.fetch!(layouts, name), repo)}
        end)
      end)
    end)
  end

  defp decode_rows(nil, _layout, _repo), do: []

  defp decode_rows(rows, {layout, query}, repo) do
    rows
    |> Enum.map(fn row ->
      {value, []} = decode(layout, Tuple.to_list(row), repo)
      value
    end)
    |> AshSql.Query.remap_mapped_fields(query)
  end

  defp decode({:source, schema, fields}, values, repo) do
    {mine, rest} = Enum.split(values, length(fields))
    {repo.load(schema, {fields, mine}), rest}
  end

  defp decode({:map, entries}, values, repo) do
    Enum.reduce(entries, {%{}, values}, fn {key, layout}, {map, values} ->
      {value, values} = decode(layout, values, repo)
      {Map.put(map, key, value), values}
    end)
  end

  defp decode({:merge, left, right}, values, repo) do
    {left, values} = decode(left, values, repo)
    {right, values} = decode(right, values, repo)
    {merge(left, right), values}
  end

  defp decode({:value, nil}, [value | rest], _repo), do: {value, rest}

  defp decode({:value, type}, [value | rest], repo) do
    {%{value: value}, []} = {repo.load(%{value: type}, {[:value], [value]}), []}
    {value, rest}
  end

  defp decode({:subquery, nested}, [value | rest], repo) do
    {decode_rows(value, nested, repo), rest}
  end

  defp merge(%{} = left, %{} = right) do
    Map.merge(left, right, fn
      _key, %{} = l, %{} = r when not is_struct(l) and not is_struct(r) -> merge(l, r)
      _key, _l, r -> r
    end)
  end

  # The related query's select, as one `row(...)` of every value it selects in order, and how to
  # put those values back into the shape it selected.
  defp as_records(%{select: %Ecto.Query.SelectExpr{} = select} = query) do
    nested = query.__ash_bindings__[:subquery_loads] || %{}
    {layout, leaves} = layout(select.expr, select.take, query, [], nested)

    parts =
      leaves
      |> Enum.reverse()
      |> Enum.map(&{:expr, &1})
      |> Enum.intersperse({:raw, ", "})

    select = %{
      select
      | expr: {:fragment, [], [{:raw, "row("} | parts] ++ [{:raw, ")"}]},
        take: %{}
    }

    {%{query | select: select}, {layout, query}}
  end

  defp layout({:&, _, [ix]} = source, take, query, leaves, _nested) do
    schema = source_schema(query, ix)

    fields =
      case take do
        %{^ix => {_, fields}} -> fields
        _ -> schema.__schema__(:query_fields)
      end

    leaves =
      Enum.reduce(fields, leaves, fn field, leaves ->
        [{{:., [], [source, field]}, [], []} | leaves]
      end)

    # `load/2` takes each value under its column's name.
    {{:source, schema, Enum.map(fields, &schema.__schema__(:field_source, &1))}, leaves}
  end

  defp layout({:merge, _, [left, right]}, take, query, leaves, nested) do
    {left, leaves} = layout(left, take, query, leaves, nested)
    {right, leaves} = layout(right, take, query, leaves, nested)
    {{:merge, left, right}, leaves}
  end

  defp layout({:%{}, _, entries}, take, query, leaves, nested) do
    {entries, leaves} =
      Enum.map_reduce(entries, leaves, fn
        {:__metadata__, {:%{}, _, [{@key, {:%{}, _, loads}}]}}, leaves ->
          {loads, leaves} =
            Enum.map_reduce(loads, leaves, fn {name, expr}, leaves ->
              {{name, {:subquery, Map.fetch!(nested, name)}}, [expr | leaves]}
            end)

          {{:__metadata__, {:map, [{@key, {:map, loads}}]}}, leaves}

        {key, value}, leaves ->
          {layout, leaves} = layout(value, take, query, leaves, nested)
          {{key, layout}, leaves}
      end)

    {{:map, entries}, leaves}
  end

  defp layout({:type, _, [_expr, type]} = expr, _take, _query, leaves, _nested) do
    {{:value, type}, [expr | leaves]}
  end

  defp layout(expr, _take, _query, leaves, _nested) do
    {{:value, nil}, [expr | leaves]}
  end

  defp source_schema(query, 0), do: elem(query.from.source, 1)
  defp source_schema(query, ix), do: elem(Enum.at(query.joins, ix - 1).source, 1)

  defp ensure_alias(query, binding) do
    if Map.has_key?(query.aliases, binding) do
      query
    else
      %{query | from: %{query.from | as: binding}, aliases: Map.put(query.aliases, binding, 0)}
    end
  end
end
