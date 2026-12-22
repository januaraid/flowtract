import Flowtract.GoogleSql.Core.Closure

/-!
# Flowtract.GoogleSql.Core.Written — a run of the pipeline as its queries are written

`Closure.run` computes a node from the plan in which every condition stands as early as an engine
may place it (`Rel.push`). There a run may succeed although an expression, evaluated where the
query has it, fails on a row that a later condition drops. `Closure.written` leaves every
condition where the query has it: its successes and failures are those of the documented
evaluation, except for one thing: a subquery or an external call stands below the expression it belongs to, so it
is computed for every row, also where an IF, a CASE or an OR around it does not need it. BigQuery was seen to do the
same. So a failure is called one of the written order only where no query has such a part (`Closure.apart`).
Views are in place in both, because a statement that reads a view is one statement.

A confirmed counterexample says of which kind its run is. That a run as written is one the
resolved trees of the SQL permit is stated with the trees (`Flowtract.GoogleSql.Tree`).
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 問い合わせを評価した結果 `d` を、列の型 `cols` に従って書き込んだ（または返した）もの。 -/
def Den.deliver (cols : List SqlType) (d : Den) : Run :=
  let bad := d.ok && d.rows.any fun r => (r.write cols).isNone
  ⟨d.rows.filterMap (·.write cols), d.ok && !bad, d.errs ++ if bad then [.nullElement] else []⟩

theorem Rel.answer_deliver {q : Rel} {cols : List SqlType} {w : World} {db : Database} {ch : Choice} {node : String} :
    q.answer cols w db ch node = (q.run w db ch node).deliver cols := rfl

/-- 意味: 書かれたとおりの位置に条件を置いて評価した、文の結果。 -/
def Rel.writtenAnswer (cols : List SqlType) (w : World) (db : Database) (ch : Choice) (node : String) (q : Rel) : Run :=
  (q.den w db ch ⟨node, []⟩ []).deliver cols

/-- 意味: 問い合わせの式の中に、式とは別に計算される部分（副問い合わせか、行ごとの外部の処理）があること。そのような部分は、それを囲む
IF などが必要としない行でも計算される。

例: `IF(x = 0, FALSE, DIV(10, x) IN (SELECT y FROM u))` を選ぶ問い合わせ。 -/
def Rel.apart : Rel → Bool
  | .apply .. | .call .. => true
  | .scan _ | .values .. => false
  | .filter _ q | .project _ q | .agg _ _ q | .window _ _ _ _ q | .unnest _ _ q | .distinct q | .limit _ _ q
  | .rowwise _ _ _ _ q | .table _ _ q => q.apart
  | .join _ _ _ _ l r | .union l r => l.apart || r.apart

/-- 意味: パイプラインのどれかのノードの問い合わせに、式とは別に計算される部分があること。 -/
def Closure.apart (nodes : Closure) : Bool := nodes.any fun n => match n.2 with | .table q _ | .view q _ => q.apart

namespace Closure

/-- 意味: ノードを順に、どの問い合わせも書かれたとおりに実行した後の状態。`runNodes` との違いは、条件の位置だけである。 -/
def writtenNodes (E : RunWorld) : Views → Closure → (Nat → Step) → Database → State
  | _, [], _, db => ⟨db, true, []⟩
  | vs, (n, .view q _) :: rest, st, db => writtenNodes E ((n, vs.plan q) :: vs) rest (fun i => st (i + 1)) db
  | vs, (n, .table q cols) :: rest, st, db =>
    let d := (vs.plan q).writtenAnswer cols (E.at n) db (st 0).choice n
    if d.ok then
      let r := writtenNodes E vs rest (fun i => st (i + 1)) (db.set n ((st 0).stored.run d.rows))
      ⟨r.db, r.ok, d.errs ++ r.errs⟩
    else ⟨db, false, d.errs⟩

/-- **A run of the pipeline as its queries are written**, seen at the target.

意味: 条件を書かれた位置のまま評価する、パイプラインの 1 回の実行。式の中の副問い合わせと外部の処理は、どの行についても計算する
（IF などが必要としない行でも）。`ok` が偽なら、この評価が失敗する。`errs` には、
早い評価でだけ起こりうるエラーも入る。 -/
def written (E : RunWorld) (nodes : Closure) (target : String) (st : Nat → Step) (db : Database) : Run :=
  if nodes.all (·.2.isView) then
    match (views [] nodes).lookup target with
    | some q =>
      let d := q.writtenAnswer (nodes.colsOf target) (E.at target) db (st 0).choice target
      ⟨(st 0).stored.run d.rows, d.ok, d.errs⟩
    | none => noRun
  else if hasTable nodes target then
    let s := writtenNodes E [] nodes st db
    match s.db target with
    | some t => ⟨t, s.ok, s.errs⟩
    | none => ⟨[], false, .unknownTable :: s.errs⟩
  else noRun

end Closure

end Flowtract.GoogleSql.Core
