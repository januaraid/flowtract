import Flowtract.GoogleSql.Core.Early
import Flowtract.GoogleSql.Core.Paths
import Flowtract.GoogleSql.Ground

/-!
# Flowtract.GoogleSql.Core.Grounds.Evaluation — why expressions and queries are taken to be evaluated so

For every form of an expression and every operator: on what its result rests, and on what the failures rest that are counted as possible. Both lists go through all constructors, so a new form has to be given its
grounds here. What the model does **not** count is listed apart: taken not to happen (`impossibleErrors`), and without a ground on either side, which a report tells its reader (`uncountedErrors`).
`q04`, `i01` and the like are the numbers of `research/googlesql-full/bigquery-d17/answers.json`, `G1` to `G11` the groups of `research/googlesql-analyzer/bigquery-e3`. An observation is finite and no proof.

None of these statements is used by a decision; that the grounds are right, and that the rules follow from them, people judge.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 式の形ごとの、値と、起こりうるとしたエラーの根拠。 -/
def Expr.grounds : Expr → List Ground
  | .col _ | .outer _ | .lit _ _ => [.states "query-syntax#select_expression", .states "subqueries#correlated_subquery_concepts"]
  -- every argument of an ordinary function is evaluated, so that each may fail
  | .call _ _ => [.states "conditional_expressions#short_circuiting (regular functions: all inputs are evaluated before calling the function)"]
  | .safe _ _ => [.states "functions-reference#safe_prefix (an error of the function itself becomes NULL, one of an argument does not)"]
  | .conn _ _ => [.states "operators#logical_operators (the truth table; the order can vary, and evaluation can be skipped if unnecessary)",
      .seen "bigquery-e3, G1 to G11: with an operand that fails, both the error and the value were given",
      .conservative "when an evaluation is unnecessary is not said, so an error of any operand is permitted also where another decides"]
  | .ite _ _ _ => [.states "conditional_expressions#if", .states "conditional_expressions#short_circuiting (errors in unchosen expressions are ignored)", .seen "j06 to j09"]
  | .ifNull _ _ => [.states "conditional_expressions#ifnull", .states "conditional_expressions#coalesce", .states "conditional_expressions#short_circuiting"]

/-- 意味: どの形の式にも、根拠が 1 つは書いてある。 -/
theorem Expr.grounded (e : Expr) : e.grounds ≠ [] := by cases e <;> exact List.cons_ne_nil _ _

/-- 意味: 演算ごとの、結果の行の根拠。 -/
def Rel.grounds : Rel → List Ground
  | .scan _ => [.states "query-syntax#from_clause"]
  | .values _ _ => [.states "query-syntax#unnest_operator", .states "query-syntax#sql_syntax (FROM is optional; the examples without it show one row)"]
  | .filter _ _ => [.states "query-syntax#where_clause (only rows whose condition is TRUE)", .states "query-syntax#having_clause", .states "query-syntax#qualify_clause"]
  | .project _ _ => [.states "query-syntax#select_list"]
  | .join .inner _ _ _ _ _ => [.states "query-syntax#inner_join", .states "query-syntax#cross_join"]
  | .join .left _ _ _ _ _ => [.states "query-syntax#left_join", .states "query-syntax#right_join (the same with the sides exchanged)"]
  | .join .full _ _ _ _ _ => [.states "query-syntax#full_join"]
  | .agg _ _ _ => [.states "query-syntax#group_by_clause", .states "data-types#groupable_data_types"]
  | .window _ _ _ _ _ => [.states "window-function-calls#def_over_clause", .states "window-function-calls#def_window_frame"]
  | .unnest _ _ _ => [.states "query-syntax#unnest_operator", .states "query-syntax#unnest_and_nulls",
      .concluded "query-syntax#correlated_join (the right item is computed again for each row of the left one; not said: that the array is read once for a row, and not again for each element)" .array]
  | .union _ _ => [.states "query-syntax#union"]
  | .distinct _ => [.states "query-syntax#select_distinct", .states "data-types#groupable_data_types"]
  | .limit _ _ _ => [.states "query-syntax#limit_and_offset_clause", .states "query-syntax#order_by_clause", .states "data-types#orderable_nulls"]
  | .apply .exists _ _ _ => [.states "subqueries#exists_subquery_concepts"]
  | .apply .scalar _ _ _ => [.states "subqueries#scalar_subquery_concepts (NULL for no row, an error for more than one)", .states "subqueries#evaluation_rules_subqueries"]
  -- what an external function gives is what its contract says
  | .rowwise _ _ _ _ _ => [.conservative "whatever the declared contract permits for one input row, at every evaluation anew where the contract promises no equal results",
      .concluded "bigqueryml-syntax-predict#output (as many rows as the input table, with its columns; not said: that a call reads its arguments once for a row, and not again for each row of the answer, nor anything of the other functions called so)" .arguments]
  | .call _ _ _ _ | .table _ _ _ => [.conservative "whatever the declared contract permits, at every evaluation anew where the contract promises no equal results"]
  | .recur _ _ _ => [.states "query-syntax#recursive_cte", .states "query-syntax#recursive_keyword"]

/-- 意味: どの演算にも、根拠が 1 つは書いてある。 -/
theorem Rel.grounded (q : Rel) : q.grounds ≠ [] := by
  cases q with
  | join k => cases k <;> exact List.cons_ne_nil _ _
  | apply k => cases k <;> exact List.cons_ne_nil _ _
  | _ => exact List.cons_ne_nil _ _

/-- 意味: ノードの種類ごとの、実行の後に残るものと、読む文に見えるものの根拠。 -/
def Stage.grounds : Stage → List Ground
  | .result _ _ => [.states "data-definition-language#create_table_statement (the table holds the rows of the query)", .states "tables-intro#standard-tables"]
  | .view _ _ => [.states "views-intro#introduction-to-logical-views (the query that defines the view runs each time the view is queried)"]
  | .script _ _ => [.states "multi-statement-queries (statements in a sequence with shared state)"]
  | .kept _ => [.states "tables-intro#standard-tables", .states "data-definition-language#create_table_statement (IF NOT EXISTS and OR REPLACE: what a run does depends on whether the table is there)"]
  | .cached _ _ => [.states "materialized-views-intro#key_characteristics (fresh data: what the base tables changed is read from them)",
      .conservative "a view that may return older rows is refused as a node that others read, and as a target every permitted reading is covered (`Translate.staleCovered`)"]

/-- 意味: どの種類のノードにも、根拠が 1 つは書いてある。 -/
theorem Stage.grounded (s : Stage) : s.grounds ≠ [] := by cases s <;> exact List.cons_ne_nil _ _

/-- The definitions are `Rel.Early`, `Rel.Meets` and `Rel.Fault`; `Rel.fault_permitted` proves that the core permits all of them.

意味: 結果に要らない計算のうち、起こりうるとして数えるものと、その根拠。 -/
def possibleErrors : List (Grounded String) :=
  [{ rule := "an expression on a row that WHERE, ON, HAVING, QUALIFY or LIMIT drops, and on a pair of rows a join does not make",
     grounds := [.seen "l05 and l07 (QUALIFY, ORDER BY … LIMIT), q02b and r09 (a condition before the join)", .conservative "no page says that an expression is evaluated for the kept rows only"] },
   { rule := "an aggregation or a window over rows that a later join or condition drops",
     grounds := [.states "primary-foreign-keys (with table constraints the optimizer can change the order of joins)", .conservative "no page says in which order the steps run"] },
   { rule := "an expression on a row filled with NULL although it has a partner, where something can drop the partner first",
     grounds := [.conservative "no page says when a row without a partner is filled"] },
   { rule := "a subquery without a correlation, once also over an outer table without rows",
     grounds := [.seen "q04, r10, r15 (two rows), q04d, r19 (an error inside)"] },
   { rule := "a subquery or an external call in a branch that is not chosen",
     grounds := [.states "conditional_expressions#short_circuiting (scalar subqueries in unchosen branches might be evaluated)",
       .seen "i01, i11, j01, j03, j11, j12, j14, k01 to k03: the run failed", .conservative "the page says that errors in unchosen expressions are ignored; it was seen otherwise"] },
   { rule := "the sum of a part of a group that overflows although the whole sum does not",
     grounds := [.seen "h08 (the same query failed once and succeeded twice), h09"] }]

/-- 意味: 結果に要らない計算のうち、起こらないとみなすものと、その根拠。数えなければ、正常な実行の証明は、その失敗を含まない。 -/
def impossibleErrors : List (Grounded String) :=
  [{ rule := "an error of the branch that a conditional expression does not choose, but for a subquery or an external call in it",
     grounds := [.states "conditional_expressions#short_circuiting", .seen "j06 to j09"] },
   { rule := "an expression written with the other column of an equality, a subquery computed with it, and a join moved by it",
     grounds := [.seen "q01 to q03l, r02 to r08: no failure in the forms that were tried"] },
   { rule := "an expression over an input without rows", grounds := [.seen "q06, q06f, q06z"] },
   { rule := "more than one row of a correlated scalar subquery where no outer row asks for them", grounds := [.seen "r11, c01 to c03, c06, g01, g02 (also with 200,000 rows)"] },
   { rule := "a provisional value of EXISTS or IN before its condition is applied", grounds := [.seen "a finite number of queries, on small tables and with 200,000 rows (head of `Core.Early`)"] },
   { rule := "a condition around a recursion applied inside it", grounds := [.concluded "query-syntax#with_clause (the results of recursive CTEs are materialized; not said: that a condition around one is applied only afterwards)" .recursion] },
   { rule := "a join on the optional side of an outer join made after the outer join", grounds := [.concluded "query-syntax#sequences_of_joins (the order in which joins are bound; not said: that they are computed so. Another order gives another result here, by the meaning of outer joins)" .joins] }]

/-- 意味: 数えない失敗を、形式モデルに入れず、報告に挙げる理由。 -/
def noPlan : Ground :=
  .conservative "no document and no source that was read names a plan that computes this (head of `Core.Early`), and a plan without a ground is not modelled; no page excludes one, so the reader is told"

/-- **Errors that are not modelled, and of which the reader is told.** First, no document and no source that was read names a plan that would meet them, and a plan without a ground is not modelled. Second, as an aid only: none was seen in the statements
listed here, which try it. Third, no page excludes them either, so they are not among `impossibleErrors`: a translation in which one is conceivable carries the premise `Translate.droppedPremise` with its nodes (`Translate.step_dropped`).
The numbers are those of `research/googlesql-full/bigquery-d20`; where none is given, nothing was tried. One failure would have to be modelled.

意味: そのような計算をする実行のしかたを、読んだ文書とソースのどれも挙げていないので、形式モデルに入れていない失敗と、補助としての観測。起こらないと述べるページも無いので、報告は、これを外部で確認する前提として述べる。 -/
def uncountedErrors : List (Grounded String) :=
  [{ rule := "an aggregation or a window over the pairs of rows that the condition of the join below it drops",
     grounds := [noPlan, .seen "bigquery-d20, E1 to E4, X1, X4 and X7, five runs each: with ON and with WHERE, through keys that are declared, with a range condition, with three tables, also with 200,000 and 600,000 rows"] },
   { rule := "an aggregation over kept rows together with rows that a condition or a join drops, a join with the elements of an array among them", grounds := [noPlan, .seen "bigquery-d20, E5 and E6, five runs each, on two rows; R8a (a row whose array is empty), five runs with 2 rows and five with 200,000"] },
   { rule := "an aggregation over a row of an outer join filled with NULL although it has a partner", grounds := [noPlan, .seen "bigquery-d20, E7 and E8, five runs each, also with 200,000 rows"] },
   { rule := "an aggregation over the value a subquery gives without a row that it has", grounds := [noPlan, .seen "bigquery-d20, R8b, five runs with 2 rows and five with 200,000; T2 (below a filter on the key of the groups), five with 3 rows and five with 200,000"] },
   { rule := "a window function over rows of its partition that lie outside its frame", grounds := [noPlan, .seen "bigquery-d20, R7 (ROWS BETWEEN CURRENT ROW AND CURRENT ROW), five runs, on two rows"] },
   { rule := "an aggregate or window function over the rows that DISTINCT, HAVING MAX, HAVING MIN, IGNORE NULLS or LIMIT inside the call leaves out, together with others", grounds := [noPlan, .seen "bigquery-d20, T1 (SUM(DISTINCT v)), five runs each with 3 and with 200,000 rows; the others were not tried, and BigQuery refuses SUM with HAVING MAX (T3)"] },
   { rule := "an aggregation over a value that an aggregate or window function below computes from other rows than it is given", grounds := [noPlan] },
   { rule := "an external table function over rows that a condition or a join below it drops, and an aggregation over rows for which an external function called for each row gives no answer", grounds := [noPlan] }]

end Flowtract.GoogleSql.Core
