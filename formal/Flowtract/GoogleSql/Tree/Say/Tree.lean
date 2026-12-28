import Flowtract.GoogleSql.Tree.Say.Words

/-!
# Flowtract.GoogleSql.Tree.Say.Tree — what the kinds of expressions and scans say

One clause for every kind. The quotations are from the official page "Resolved AST"; the name in parentheses is the section.
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg Val)

namespace Say

/-- "Each Scan has a `column_list` that says which ResolvedColumns are returned"; "If `is_ordered` is true, this Scan produces an ordered output"; "Each Scan has a
`node_source` field that, if populated, represents where the scan was from or why it was added" (`ResolvedScan`). -/
def headOf (h : Head) : Msg :=
  node "ResolvedScanProto" (many "column_list" (h.all.map col) ++ flag "is_ordered" h.ordered ++ text "node_source" (h.notes.headD ""))

/-- A key of GROUP BY as a reference to its column. -/
def key (c : Col) : Msg := colRef c false
/-- Columns "that will be batched together when expanding to grouping sets" (`ResolvedRollup`). -/
def batch (cs : List Col) : Msg := node "ResolvedGroupingSetMultiColumnProto" (many "column_list" (cs.map key))

mutual
/-- 意味: `GROUPING SETS`・`ROLLUP`・`CUBE` の 1 項目。 -/
def grouping : GroupingSet → Msg
  | .set cs => any "AnyResolvedGroupingSetBaseProto" "resolved_grouping_set_node" (node "ResolvedGroupingSetProto" (many "group_by_column_list" (cs.map key)))
  -- "List of ResolvedGroupingSetMultiColumn that forms a rollup" (ResolvedRollup)
  | .rollup ps => any "AnyResolvedGroupingSetBaseProto" "resolved_rollup_node" (node "ResolvedRollupProto" (many "rollup_column_list" (ps.map batch)))
  -- "List of ResolvedGroupingSetMultiColumn that forms a cube in grouping sets" (ResolvedCube)
  | .cube ps => any "AnyResolvedGroupingSetBaseProto" "resolved_cube_node" (node "ResolvedCubeProto" (many "cube_column_list" (ps.map batch)))
  -- "Represents the list of grouping sets corresponding to a GROUPING SETS" (ResolvedGroupingSetList)
  | .list gs => any "AnyResolvedGroupingSetBaseProto" "resolved_grouping_set_list_node" (node "ResolvedGroupingSetListProto" (many "elem_list" (groupings gs)))
  -- "Represents the cartesian product of the grouping sets stored in `input_list`" (ResolvedGroupingSetProduct)
  | .product gs => any "AnyResolvedGroupingSetBaseProto" "resolved_grouping_set_product_node" (node "ResolvedGroupingSetProductProto" (many "input_list" (groupings gs)))
def groupings : List GroupingSet → List Msg
  | [] => []
  | g :: gs => grouping g :: groupings gs
end

/-- "This is one input item in a ResolvedSetOperation. The <output_column_list> matches 1:1 with the ResolvedSetOperation's <column_list> and specifies how columns
from <scan> map to output columns" (`ResolvedSetOperationItem`). -/
def item (s : Msg) (cs : List Col) : Msg := node "ResolvedSetOperationItemProto" (one "scan" s ++ many "output_column_list" (cs.map col))

/-- A reference to a table: its name, which the descriptor asks for twice. -/
def tableRef (n : String) : Msg := node "TableRefProto" (str "name" n ++ str "full_name" n)

/-- A table: "The <column_list>[i] should be matched to a Table column by <table>.GetColumn(<column_index_list>[i])"; "for_system_time_expr when non NULL resolves to
TIMESTAMP used in FOR SYSTEM_TIME AS OF clause"; "<alias> refers to an explicit alias" (`ResolvedTableScan`). -/
def table (h : Head) (n alias : String) (indexes : List Nat) (time : Option Msg) : Msg :=
  any "AnyResolvedScanProto" "resolved_table_scan_node" (node "ResolvedTableScanProto"
    (one "parent" (headOf h) ++ one "table" (tableRef n) ++ opt "for_system_time_expr" time ++ numbers "column_index_list" indexes ++ text "alias" alias))

/-- "Each input ResolvedSetOperationItem has an <output_column_list> which matches 1:1 with <column_list>"; "<column_match_mode> represents how columns from different
queries were matched …. Engines can ignore this field"; "<column_propagation_mode> represents how non-matching columns were treated …. Engines can ignore this field"
(`ResolvedSetOperationScan`). -/
def setOperation (R : List Rewrite) (h : Head) (kind : String) (items : List Msg) : Msg :=
  let (notes, m, p) : List String × String × String := match h.notes with
    | [m, p] => undo R .matchNotes ([], m, p)
    | ns => (ns, "BY_POSITION", "STRICT")
  any "AnyResolvedScanProto" "resolved_set_operation_scan_node" (node "ResolvedSetOperationScanProto"
    (one "parent" (headOf { h with notes := notes }) ++ name "op_type" kind ++ many "input_item_list" items ++ name "column_match_mode" m ++ name "column_propagation_mode" p))

/-- An output column of a table function: its name and its type. -/
def outColumn (c : String × Ty) : Msg := node "TVFRelationColumnProto" (str "name" c.1 ++ one "type" (ty c.2))

/-- "`expr` represents a scalar function argument"; "`scan` represents a table-typed argument"; "`model` represents a ML model function argument";
"`argument_column_list` maps columns from `scan` into specific columns of the argument's input schema" (`ResolvedFunctionArgument`). -/
def argument (e s : Option Msg) (model : Option (String × Int)) (cs : List Col) : Msg :=
  node "ResolvedFunctionArgumentProto" (opt "expr" e ++ opt "scan" s ++
    opt "model" (model.map fun m => node "ResolvedModelProto" (one "model" (node "ModelRefProto"
      (str "name" m.1 ++ int "serialization_id" m.2 ++ str "full_name" m.1)))) ++ many "argument_column_list" (cs.map col))

/-- "'c' is produced by aggregating pivot expression <pivot_expr_list[c.pivot_expr_index]> over input rows such that <for_expr> IS NOT DISTINCT FROM
<pivot_value_list[c.pivot_value_index]>" (`ResolvedPivotColumn`). In the tree the position of the call stands first, then that of the value. -/
def pivotColumn (c : Col × Int × Int) : Msg :=
  node "ResolvedPivotColumnProto" (one "column" (col c.1) ++ number "pivot_expr_index" c.2.1 ++ number "pivot_value_index" c.2.2)

section
variable (R : List Rewrite)

mutual
/-- **What an expression says.** Each kind in the words of the official page.

意味: 式を言うメッセージ（`AnyResolvedExprProto`）。`R` は、もとに戻す書き方。 -/
def expr : Expr → Msg
  | .lit t l e i => any "AnyResolvedExprProto" "resolved_literal_node" (literal t l e i)
  | .col c b => any "AnyResolvedExprProto" "resolved_column_ref_node" (colRef c b)
  | .call f t as =>
    if f.name = castFormatName then undo R .castFormat (match as with
      | [a, m] => cast t (expr a) f.safe (some (expr m)) none []
      | [a, m, z] => cast t (expr a) f.safe (some (expr m)) (some (expr z)) []
      | _ => default)
    else if f.name = typeLengthName then undo R .typeNumbers (match as with
      | [.cast _ a safe, .lit _ (.int n) _ _] => cast t (expr a) safe none none (typeLength n)
      | _ => default)
    else if f.name = typeDigitsName then undo R .typeNumbers (match as with
      | [.cast _ a safe, .lit _ (.int p) _ _] => cast t (expr a) safe none none (typeDigits p none)
      | [.cast _ a safe, .lit _ (.int p) _ _, .lit _ (.int s) _ _] => cast t (expr a) safe none none (typeDigits p (some s))
      | _ => default)
    else if f.name = jsonFieldName then undo R .jsonField (match as with
      -- "Get the field <field_name> from <expr>, which has a JSON type" (ResolvedGetJsonField)
      | [a, .lit _ (.string n) _ _] => any "AnyResolvedExprProto" "resolved_get_json_field_node"
          (node "ResolvedGetJsonFieldProto" (one "parent" (exprOf t) ++ one "expr" (expr a) ++ str "field_name" n))
      | _ => default)
    else
      let args := exprs as
      let args := if f.name ∈ drawnNames then undo R .newText args.dropLast
        else if f.name = jsonStringName then (match as with
          | .call g _ [x, _] :: _ => if g = addedFn signedName then undo R .signedZero (expr x :: args.tail) else args
          | _ => args)
        else args
      any "AnyResolvedExprProto" "resolved_function_call_base_node" (any "AnyResolvedFunctionCallBaseProto" "resolved_function_call_node"
        (node "ResolvedFunctionCallProto" (one "parent" (call f t args))))
  | .cast t a safe => cast t (expr a) safe none none []
  -- "<field_list> matches 1:1 with the fields in <type> position-wise" (ResolvedMakeStruct)
  | .makeStruct t as => any "AnyResolvedExprProto" "resolved_make_struct_node" (node "ResolvedMakeStructProto" (one "parent" (exprOf t) ++ many "field_list" (exprs as)))
  -- "Get the field in position <field_idx> (0-based) from <expr>, which has a STRUCT type" (ResolvedGetStructField)
  | .getField t a i => any "AnyResolvedExprProto" "resolved_get_struct_field_node"
      (node "ResolvedGetStructFieldProto" (one "parent" (exprOf t) ++ one "expr" (expr a) ++ int "field_idx" i))
  -- "The <parameter_list> gives the set of ResolvedColumns from outside the subquery that are used inside"; "IN …: The result is true when <in_expr> is equal to
  -- at least one row" of <subquery> (ResolvedSubqueryExpr)
  | .subquery t k ps i s => any "AnyResolvedExprProto" "resolved_subquery_expr_node" (node "ResolvedSubqueryExprProto"
      (one "parent" (exprOf t) ++ name "subquery_type" k ++ many "parameter_list" (ps.map fun p => colRef p.1 p.2) ++ opt "in_expr" (expr? i) ++ one "subquery" (scan s)))
  -- "Each assignment expression can reference columns created by earlier assignments in <assignment_list>"; "<expr> Computes the result of the ResolvedWithExpr"
  -- (ResolvedWithExpr)
  | .withExpr t vs a _ => undo R .withBody (any "AnyResolvedExprProto" "resolved_with_expr_node"
      (node "ResolvedWithExprProto" (one "parent" (exprOf t) ++ many "assignment_list" (computeds vs) ++ one "expr" (expr a))))
def exprs : List Expr → List Msg
  | [] => []
  | a :: as => expr a :: exprs as
def expr? : Option Expr → Option Msg
  | none => none
  | some a => some (expr a)
def computeds : List (Col × Expr) → List Msg
  | [] => []
  | (c, a) :: as => computedOf c (expr a) :: computeds as
def agg : Agg → Msg
  | .mk f t as d n h is l => aggregate R f t (exprs as) d n h is (expr? l)
def aggs : List (Col × Agg) → List Msg
  | [] => []
  | (c, a) :: as => computedCallOf c (agg a) :: aggs as
def calls : List Agg → List Msg
  | [] => []
  | a :: as => agg a :: calls as
def bound : Bound → Msg
  | .mk k o => boundOf k (expr? o)
def win : Win → Msg
  | .mk f t as d n none => analytic R f t (exprs as) d n none
  -- the unit, the first row of the window, the last row of the window
  | .mk f t as d n (some (u, a, b)) => analytic R f t (exprs as) d n (some (u, bound a, bound b))
def wins : List (Col × Win) → List Msg
  | [] => []
  | (c, w) :: ws => computedCallOf c (win w) :: wins ws
/-- "This represents a group of analytic function calls that shares PARTITION BY and ORDER BY" (`ResolvedAnalyticFunctionGroup`). -/
def group : WinGroup → Msg
  | .mk p o fs => node "ResolvedAnalyticFunctionGroupProto"
      (opt "partition_by" (p.map fun cs => node "ResolvedWindowPartitioningProto" (many "partition_by_list" (cs.map fun c => colRef c.1 c.2))) ++
        opt "order_by" (o.map fun is => node "ResolvedWindowOrderingProto" (many "order_by_item_list" (is.map order))) ++ many "analytic_function_list" (wins fs))
def groups : List WinGroup → List Msg
  | [] => []
  | g :: gs => group g :: groups gs
def arguments : List TvfArg → List Msg
  | [] => []
  | .scalar e :: as => argument (some (expr e)) none none [] :: arguments as
  | .relation s cs :: as => argument none (some (scan s)) none cs :: arguments as
  | .model n i :: as => argument none none (some (n, i)) [] :: arguments as
def entries : List (String × Scan) → List Msg
  | [] => []
  -- "This represents one aliased subquery introduced in a WITH clause" (ResolvedWithEntry)
  | (n, s) :: es => node "ResolvedWithEntryProto" (str "with_query_name" n ++ one "with_subquery" (scan s)) :: entries es
def items : List (Scan × List Col) → List Msg
  | [] => []
  | (s, cs) :: is => item (scan s) cs :: items is
def scan? : Option Scan → Option Msg
  | none => none
  | some s => some (scan s)
/-- **What a scan says.** Each kind in the words of the official page.

意味: 走査を言うメッセージ（`AnyResolvedScanProto`）。読み取りが添えた本体は、何も言わない。 -/
def scan : Scan → Msg
  | .singleRow h => any "AnyResolvedScanProto" "resolved_single_row_scan_node" (node "ResolvedSingleRowScanProto" (one "parent" (headOf h)))
  | .table h n a is => table h n a is none
  -- "Scan rows from input_scan, and emit all rows where filter_expr evaluates to true" (ResolvedFilterScan)
  | .filter h i p => any "AnyResolvedScanProto" "resolved_filter_scan_node"
      (node "ResolvedFilterScanProto" (one "parent" (headOf h) ++ one "input_scan" (scan i) ++ one "filter_expr" (expr p)))
  -- "Each entry in <expr_list> is a new column computed from an expression" (ResolvedProjectScan)
  | .project h cs i => any "AnyResolvedScanProto" "resolved_project_scan_node"
      (node "ResolvedProjectScanProto" (one "parent" (headOf h) ++ many "expr_list" (computeds cs) ++ one "input_scan" (scan i)))
  -- "When the join is a LEFT/RIGHT/FULL join, ResolvedColumns that came from the non-joined side get NULL values"; "this join was generated from syntax with USING"
  -- (ResolvedJoinScan). In the tree the left input stands first, then the right one.
  | .join h k l r on u => any "AnyResolvedScanProto" "resolved_join_scan_node" (node "ResolvedJoinScanProto"
      (one "parent" (headOf h) ++ name "join_type" k ++ one "left_scan" (scan l) ++ one "right_scan" (scan r) ++ opt "join_expr" (expr? on) ++ flag "has_using" u))
  -- "Group by keys in <group_by_list>. If <group_by_list> is empty, aggregate all input rows into one output row"; "Compute all aggregations in <aggregate_list>"
  -- (ResolvedAggregateScanBase)
  | .aggregate h i ks as => any "AnyResolvedScanProto" "resolved_aggregate_scan_base_node" (any "AnyResolvedAggregateScanBaseProto" "resolved_aggregate_scan_node"
      (node "ResolvedAggregateScanProto" (one "parent" (node "ResolvedAggregateScanBaseProto"
        (one "parent" (headOf h) ++ one "input_scan" (scan i) ++ many "group_by_list" (computeds ks) ++ many "aggregate_list" (aggs as))))))
  -- "for each item in <grouping_set_list>, output rows computing the same <aggregate_list> over the input rows using a particular grouping set"
  -- (ResolvedAggregateScanBase); "`group_by_column` must be a column from the `group_by_list`", "`output_column` is a new column of type int64" (ResolvedGroupingCall).
  -- In the tree the column of the key stands first, then the one of GROUPING.
  | .grouping h i ks as gs cs _ => undo R .groupingBody (any "AnyResolvedScanProto" "resolved_aggregate_scan_base_node"
      (any "AnyResolvedAggregateScanBaseProto" "resolved_aggregate_scan_node" (node "ResolvedAggregateScanProto" (one "parent" (node "ResolvedAggregateScanBaseProto"
        (one "parent" (headOf h) ++ one "input_scan" (scan i) ++ many "group_by_list" (computeds ks) ++ many "aggregate_list" (aggs as) ++
          many "grouping_set_list" (groupings gs) ++
          many "grouping_call_list" (cs.map fun c => node "ResolvedGroupingCallProto" (one "group_by_column" (key c.1) ++ one "output_column" (col c.2)))))))))
  | .keyed _ (.table h n a is) (.project _ [(_, e)] _) => undo R .earlierVersion (table h (current n) a is (some (expr e)))
  | .keyed _ s _ => undo R .scanBody (scan s)
  -- "Apply analytic functions to rows produced from input_scan" (ResolvedAnalyticScan)
  | .analytic h i gs => any "AnyResolvedScanProto" "resolved_analytic_scan_node"
      (node "ResolvedAnalyticScanProto" (one "parent" (headOf h) ++ one "input_scan" (scan i) ++ many "function_group_list" (groups gs)))
  | .setOp h k is => setOperation R h k (items is)
  -- "for each row in the stream produced by `input_scan`, this evaluates the expressions in `array_expr_list`"; "`element_column_list` are the new columns produced by this
  -- scan that store the array element values"; "`array_offset_column` defines the column … that stores the array offset (0-based)"; "`join_expr` …: this condition is evaluated
  -- as an ON clause for the array join"; "If `is_outer` is true, the scan produces one row with N NULL values" (ResolvedArrayScan)
  | .array h i as es off on out => any "AnyResolvedScanProto" "resolved_array_scan_node" (node "ResolvedArrayScanProto"
      (one "parent" (headOf h) ++ opt "input_scan" (scan? i) ++ many "array_expr_list" (exprs as) ++ many "element_column_list" (es.map col) ++
        opt "array_offset_column" (off.map fun c => node "ResolvedColumnHolderProto" (one "column" (col c))) ++ opt "join_expr" (expr? on) ++ flag "is_outer" out))
  -- "an entry can only reference entries earlier in <with_entry_list>"; "True if the WITH clause uses the recursive keyword" (ResolvedWithScan)
  | .withs h es q => any "AnyResolvedScanProto" "resolved_with_scan_node" (node "ResolvedWithScanProto"
      (one "parent" (headOf (if .recursiveWord ∈ R then { h with notes := [] } else h)) ++ many "with_entry_list" (entries es) ++ one "query" (scan q) ++
        flag "recursive" (undo R .recursiveWord (h.notes ≠ []))))
  -- "Scan the subquery defined in a WITH statement" (ResolvedWithRefScan)
  | .withRef h n => any "AnyResolvedScanProto" "resolved_with_ref_scan_node" (node "ResolvedWithRefScanProto" (one "parent" (headOf h) ++ str "with_query_name" n))
  -- "Step 1 (iteration 0): Evaluate the non-recursive term"; "Evaluate the recursive term, binding the recursive table to the new rows produced by previous step"
  -- (ResolvedRecursiveScan). In the tree the non-recursive term stands first. Only UNION ALL has a place in the tree.
  | .recursive h [(b, bs)] [(s, ss)] => any "AnyResolvedScanProto" "resolved_recursive_scan_node" (node "ResolvedRecursiveScanProto"
      (one "parent" (headOf h) ++ name "op_type" "UNION_ALL" ++ one "non_recursive_term" (item (scan b) bs) ++ one "recursive_term" (item (scan s) ss)))
  | .recursive .. => default
  -- "Scan the previous iteration of the recursive alias currently being defined" (ResolvedRecursiveRefScan)
  | .recursiveRef h => any "AnyResolvedScanProto" "resolved_recursive_ref_scan_node" (node "ResolvedRecursiveRefScanProto" (one "parent" (headOf h)))
  -- "The <column_list>[i] should be matched to the related TVFScan's output relation column by <signature>.result_schema().column(<column_index_list>[i])";
  -- "<alias> The AS alias for the scan, or empty if none" (ResolvedTVFScan)
  | .tvf h n a resolved out as is g => any "AnyResolvedScanProto" "resolved_tvfscan_node" (node "ResolvedTVFScanProto"
      (one "parent" (headOf h) ++ one "tvf" (node "TableValuedFunctionRefProto" (str "name" n)) ++
        one "signature" (node "TVFSignatureProto" (many "argument" (resolved.map (·.msg)) ++
          one "output_schema" (node "TVFRelationProto" (many "column" (out.map outColumn))))) ++
        many "argument_list" (arguments as) ++ numbers "column_index_list" is ++ text "alias" a ++ one "function_call_signature" (sig g)))
  -- "The columns from <input_scan> to group by"; "Pivot expressions which aggregate over the subset of <input_scan> where <for_expr> matches each value in
  -- <pivot_value_list>" (ResolvedPivotScan)
  | .pivot h i ks cs t vs ps => any "AnyResolvedScanProto" "resolved_pivot_scan_node" (node "ResolvedPivotScanProto"
      (one "parent" (headOf h) ++ one "input_scan" (scan i) ++ many "group_by_list" (computeds ks) ++ many "pivot_expr_list" (calls cs) ++ one "for_expr" (expr t) ++
        many "pivot_value_list" (exprs vs) ++ many "pivot_column_list" (ps.map pivotColumn)))
  -- "output_value_column = <value_column_list>[value_column_index]", "input_arg_column = arg [value_column_index]", "<label_column> = <label_list>[arg_index]"
  -- (ResolvedUnpivotScan)
  | .unpivot h i vs c ls as ps n => any "AnyResolvedScanProto" "resolved_unpivot_scan_node" (node "ResolvedUnpivotScanProto"
      (one "parent" (headOf h) ++ one "input_scan" (scan i) ++ many "value_column_list" (vs.map col) ++ one "label_column" (col c) ++
        many "label_list" (ls.map label) ++
        many "unpivot_arg_list" (as.map fun cs => node "ResolvedUnpivotArgProto" (many "column_list" (cs.map key))) ++
        many "projected_input_column_list" (computeds ps) ++ flag "include_nulls" n))
  | .sample h i m z u => any "AnyResolvedScanProto" "resolved_sample_scan_node" (node "ResolvedSampleScanProto"
      (one "parent" (headOf h) ++ one "input_scan" (scan i) ++ str "method" m ++ one "size" (expr z) ++ name "unit" u))
  | .orderBy h i is => any "AnyResolvedScanProto" "resolved_order_by_scan_node"
      (node "ResolvedOrderByScanProto" (one "parent" (headOf h) ++ one "input_scan" (scan i) ++ many "order_by_item_list" (is.map order)))
  -- "Emit all rows after OFFSET rows have been scanned and up to LIMIT total rows emitted. The offset is the number of rows to skip" (ResolvedLimitOffsetScan).
  -- In the tree the number of LIMIT stands first, then that of OFFSET.
  | .limit h i l o => any "AnyResolvedScanProto" "resolved_limit_offset_scan_node"
      (node "ResolvedLimitOffsetScanProto" (one "parent" (headOf h) ++ one "input_scan" (scan i) ++ opt "limit" (expr? l) ++ opt "offset" (expr? o)))
end

/-- 意味: 問い合わせ文を言う答え。出力の列は、名前と、走査の列。 -/
def stmt (s : Stmt) : Msg :=
  node "local_service.AnalyzeResponse" (one "resolved_statement" (any "AnyResolvedStatementProto" "resolved_query_stmt_node" (node "ResolvedQueryStmtProto"
    (many "output_column_list" (s.output.map fun o => node "ResolvedOutputColumnProto" (str "name" o.1 ++ one "column" (col o.2))) ++ one "query" (scan R s.scan)))))
end

end Say

end Flowtract.GoogleSql.Tree
