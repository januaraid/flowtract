import Flowtract.GoogleSql.Core.Closure

/-!
# Flowtract.GoogleSql.Core.Written — a run of the pipeline as its queries are written

`Closure.run` computes a node from the plan in which every condition stands as early as an engine
may place it (`Rel.push`). There a run may succeed although an expression, evaluated where the
query has it, fails on a row that a later condition drops. `Closure.written` leaves every
condition where the query has it: its successes and failures are those of the documented
evaluation. Views are in place in both, because a statement that reads a view is one statement.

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

意味: 条件を書かれた位置のまま評価する、パイプラインの 1 回の実行。`ok` が偽なら、書かれたとおりの評価が失敗する。`errs` には、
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
