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
def Den.deliver (cols : Delivery) (d : Den) : Run :=
  let bad := d.ok && d.rows.any fun r => (r.give cols).isNone
  ⟨d.rows.filterMap (·.give cols), d.ok && !bad, d.errs ++ if bad then [.nullElement] else []⟩

theorem Rel.answer_deliver {q : Rel} {cols : Delivery} {w : World} {db : Database} {ch : Choice} {node : String} :
    q.answer cols w db ch node = (q.run w db ch node).deliver cols := rfl

/-- 意味: 書かれたとおりの位置に条件を置いて評価した、文の結果。 -/
def Rel.writtenAnswer (cols : Delivery) (w : World) (db : Database) (ch : Choice) (node : String) (q : Rel) : Run :=
  (q.den w db ch (.top node) []).deliver cols

/-- 意味: 問い合わせの式の中に、式とは別に計算される部分（副問い合わせか、行ごとの外部の処理）があること。そのような部分は、それを囲む
IF などが必要としない行でも計算される。

例: `IF(x = 0, FALSE, DIV(10, x) IN (SELECT y FROM u))` を選ぶ問い合わせ。 -/
def Rel.apart : Rel → Bool
  | .apply .. | .call .. => true
  | .scan _ | .values .. => false
  | .filter _ q | .project _ q | .agg _ _ q | .window _ _ _ _ q | .unnest _ _ q | .distinct q | .limit _ _ q
  | .rowwise _ _ _ _ q | .table _ _ q => q.apart
  | .join _ _ _ _ l r | .union l r => l.apart || r.apart
  | .recur _ b st => b.apart || st.apart

/-- 意味: パイプラインのどれかのノードの問い合わせに、式とは別に計算される部分があること。 -/
def Closure.apart (nodes : Closure) : Bool := nodes.any fun n => match n.2 with | .result q _ | .view q _ => q.apart

/-- 意味: 射影の式が、入力の列をすべて順に渡し、その後ろに式を 1 つ足すものであること。 -/
def passesAll : Nat → List Expr → Bool
  | _, [_] => true
  | i, .col j :: es => decide (i = j) && passesAll (i + 1) es
  | _, _ => false

/-- The input of a part computed beside an expression: for `IN` it is what stands below the operand, which is computed
beside the expression too (`Tree.Hoist.value`: all columns of the row, and the operand after them).

意味: 式とは別に計算される部分が読む行に、値があること。`x IN (SELECT …)` の `x` も式とは別に計算されるので、その前の行を見る。 -/
def Rel.beforePart (w : World) (db : Database) (q : Rel) (ch : Choice) (s : Site) (out : Cells) : Bool :=
  match q with
  | .project es q' =>
    if passesAll 0 es then (q'.den w db (ch.kid 0) (s.at 0) out).ok
    else (q.den w db ch s out).ok
  | _ => (q.den w db ch s out).ok

/-- 意味: 書かれたとおりの評価の中で、式とは別に計算される部分（副問い合わせと、行ごとの外部の処理）が、どれも値を持つこと。その部分より
前の計算が失敗するときは、その部分については何も求めない。再帰の繰り返しの中にそのような部分があるときは、再帰の全体が値を持つことを求める。 -/
def Rel.partsDone (w : World) (db : Database) : Rel → Choice → Site → Cells → Bool
  | .apply k n sub q, ch, s, out => q.partsDone w db (ch.kid 0) (s.at 0) out &&
      (!q.beforePart w db (ch.kid 0) (s.at 0) out || ((Rel.apply k n sub q).den w db ch s out).ok)
  | .call f cs args q, ch, s, out => q.partsDone w db (ch.kid 0) (s.at 0) out &&
      (!q.beforePart w db (ch.kid 0) (s.at 0) out || ((Rel.call f cs args q).den w db ch s out).ok)
  | .scan _, _, _, _ | .values .., _, _, _ => true
  | .filter p q, ch, s, out => q.partsDone w db (ch.kid 0) (s.under p.drops) out
  | .unnest _ outer q, ch, s, out => q.partsDone w db (ch.kid 0) ((s.at 0).under (!outer)) out
  | .project _ q, ch, s, out | .agg _ _ q, ch, s, out | .window _ _ _ _ q, ch, s, out
  | .distinct q, ch, s, out | .limit _ _ q, ch, s, out | .rowwise _ _ _ _ q, ch, s, out | .table _ _ q, ch, s, out =>
    q.partsDone w db (ch.kid 0) (s.at 0) out
  | .join k _ _ _ l r, ch, s, out => l.partsDone w db (ch.kid 0) (s.left k) out && r.partsDone w db (ch.kid 1) (s.right k) out
  | .union l r, ch, s, out => l.partsDone w db (ch.kid 0) (s.at 0) out && r.partsDone w db (ch.kid 1) (s.at 1) out
  | .recur d b st, ch, s, out => b.partsDone w db (ch.kid 0) (s.at 0) out &&
      (!st.apart || !(b.den w db (ch.kid 0) (s.at 0) out).ok || ((Rel.recur d b st).den w db ch s out).ok)

theorem Rel.inline_apart' : ∀ {q : Rel} {v : String → Option Rel}, (∀ n p, v n = some p → p.apart = false) → q.apart = false →
    (q.inline v).apart = false
  | .scan n, v, hv, _ => by
    simp only [Rel.inline]
    cases h : v n with
    | none => rfl
    | some p => exact hv n p h
  | .values .., _, _, _ => rfl
  | .filter _ q, _, hv, h | .project _ q, _, hv, h | .agg _ _ q, _, hv, h | .window _ _ _ _ q, _, hv, h | .unnest _ _ q, _, hv, h
  | .distinct q, _, hv, h | .limit _ _ q, _, hv, h | .rowwise _ _ _ _ q, _, hv, h | .table _ _ q, _, hv, h =>
    Rel.inline_apart' (q := q) hv h
  | .join _ _ _ _ l r, _, hv, h | .union l r, _, hv, h => by
    simp only [Rel.apart, Bool.or_eq_false_iff] at h
    simpa [Rel.inline, Rel.apart] using ⟨Rel.inline_apart' hv h.1, Rel.inline_apart' hv h.2⟩
  | .recur _ b st, v, hv, h => by
    simp only [Rel.apart, Bool.or_eq_false_iff] at h
    simp only [Rel.inline, Rel.apart, Bool.or_eq_false_iff]
    refine ⟨Rel.inline_apart' hv h.1, Rel.inline_apart' (fun n p e => ?_) h.2⟩
    split at e
    · cases e
    · exact hv n p e

theorem Rel.inline_apart {vs : Views} (hv : ∀ x ∈ vs, x.2.apart = false) {q : Rel} (h : q.apart = false) : (vs.plan q).apart = false :=
  Rel.inline_apart' (fun n p e => by
    obtain ⟨l1, l2, e, -⟩ := List.lookup_eq_some_iff.1 e; exact hv (n, p) (by simp [e])) h

namespace Closure

/-- 意味: ノードを順に、どの問い合わせも書かれたとおりに実行した後の状態。`runNodes` との違いは、条件の位置だけである。 -/
def writtenNodes (E : RunWorld) : Views → Closure → (Nat → Step) → Database → State
  | _, [], _, db => ⟨db, true, []⟩
  | vs, (n, .view q _) :: rest, st, db => writtenNodes E ((n, vs.plan q) :: vs) rest (fun i => st (i + 1)) db
  | vs, (n, .result q cols) :: rest, st, db =>
    let d := (cols.pick db (vs.plan q)).writtenAnswer cols (E.at n) db (st 0).choice n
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
      let d := q.writtenAnswer (nodes.deliveryOf target) (E.at target) db (st 0).choice target
      ⟨(st 0).stored.run d.rows, d.ok, d.errs⟩
    | none => noRun
  else if hasTable nodes target then
    let s := writtenNodes E [] nodes st db
    match s.db target with
    | some t => ⟨t, s.ok, s.errs⟩
    | none => ⟨[], false, noTable s.errs⟩
  else noRun

/-- 意味: どのノードの問い合わせでも、式とは別に計算される部分（`Rel.apart`）が、書かれたとおりの実行 `writtenNodes` の中で、すべて
値を持つこと。 -/
def partsDoneNodes (E : RunWorld) : Views → Closure → (Nat → Step) → Database → Bool
  | _, [], _, _ => true
  | vs, (n, .view q _) :: rest, st, db => partsDoneNodes E ((n, vs.plan q) :: vs) rest (fun i => st (i + 1)) db
  | vs, (n, .result q cols) :: rest, st, db =>
    (!(cols.pick db (vs.plan q)).apart || (cols.pick db (vs.plan q)).partsDone (E.at n) db (st 0).choice (.top n) []) &&
      let d := (cols.pick db (vs.plan q)).writtenAnswer cols (E.at n) db (st 0).choice n
      if d.ok then partsDoneNodes E vs rest (fun i => st (i + 1)) (db.set n ((st 0).stored.run d.rows)) else true

/-- **Does no part computed beside its expression fail in this run as written?** If the run fails nevertheless, it
fails where the query itself, in its order, computes a value.

意味: 書かれたとおりの実行の中で、副問い合わせや、行ごとの外部の処理のような、式とは別に計算される部分が、どれも値を持つこと。このとき、
実行が失敗したなら、その失敗は、IF などが必要としないのに計算した部分のものではない。 -/
def partsDone (E : RunWorld) (nodes : Closure) (target : String) (st : Nat → Step) (db : Database) : Bool :=
  if nodes.all (·.2.isView) then
    match (views [] nodes).lookup target with
    | some q => !q.apart || q.partsDone (E.at target) db (st 0).choice (.top target) []
    | none => true
  else partsDoneNodes E [] nodes st db

theorem partsDoneNodes_of : ∀ {nodes : Closure} {E : RunWorld} {vs : Views} {st : Nat → Step} {db : Database},
    (∀ x ∈ vs, x.2.apart = false) → Closure.apart nodes = false → partsDoneNodes E vs nodes st db = true
  | [], _, _, _, _, _, _ => rfl
  | (n, .view q _) :: rest, E, vs, st, db, hv, h => by
    simp only [Closure.apart, List.any_cons, Bool.or_eq_false_iff] at h
    unfold partsDoneNodes
    exact partsDoneNodes_of (fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ Rel.inline_apart hv h.1) (hv x)) h.2
  | (n, .result q cols) :: rest, E, vs, st, db, hv, h => by
    simp only [Closure.apart, List.any_cons, Bool.or_eq_false_iff] at h
    unfold partsDoneNodes
    have hp : (cols.pick db (vs.plan q)).apart = false :=
      Delivery.picked (P := fun p => p.apart = false) (Rel.inline_apart hv h.1) fun g _ => by obtain ⟨f, _ | b⟩ := g <;> rfl
    simp only [hp, Bool.not_false, Bool.true_or, Bool.true_and]
    split
    · exact partsDoneNodes_of hv h.2
    · rfl

end Closure

end Flowtract.GoogleSql.Core
