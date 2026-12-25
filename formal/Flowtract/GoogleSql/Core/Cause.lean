import Flowtract.GoogleSql.Core.Early
import Flowtract.GoogleSql.Core.Closure

/-!
# Flowtract.GoogleSql.Core.Cause — where an error of a run comes from

`Run.errs` says that errors are possible, not where. `Closure.causes` lists, for one run, the
places: the node, the operator of its plan, the expression and the row on which it was evaluated,
and the kind of the error. The list is computed from the same definitions as the run.

`causes_err`: every cause listed is an error of that run. Nothing says that a listed cause is the
only one, and an error that no expression raises (a sum, a subquery with more than one row, an
external call) is listed with its operator only.

Inside an expression the place goes down to the call that raises the error: `Expr.raised` lists
exactly the errors of the evaluation (`Expr.raised_errs`), each with the position of the call.
-/

namespace Flowtract.GoogleSql.Core

/-- The operands of an expression, in the order `Cause.sub` counts them. -/
def Expr.kids : Expr → List Expr
  | .col _ | .outer _ | .lit .. => []
  | .call _ as | .safe _ as | .conn _ as => as
  | .ite c a b => [c, a, b]
  | .ifNull a b => [a, b]

/-- 意味: 式の中の、位置 `path` の部分式。空の並びは式の全体。 -/
def Expr.at : Expr → List Nat → Option Expr
  | e, [] => some e
  | e, i :: path => match e.kids[i]? with
    | some k => k.at path
    | none => none

/-- An error and the place of the subexpression that raises it. -/
abbrev Raised := List Nat × Err

/-- The place seen from the expression whose operand number `i` this is. -/
def Raised.under (i : Nat) (x : Raised) : Raised := (i :: x.1, x.2)

/-- The errors of a function itself, when its operands have values. -/
def ownRaised (d : EDen) (as : List EDen) : List Raised :=
  (d.errs.drop (as.flatMap (·.errs)).length).map (([], ·))

mutual
/-- **Which part of an expression raises an error.**

意味: 行 `c` の上で式を評価するときに起こりうるエラーと、それを起こす部分式の位置。オペランドのエラーは、そのオペランドの中の
位置で、関数自身のエラーは、その呼び出しの位置で挙げる。 -/
def Expr.raised (env : Env) (out c : Cells) : Expr → List Raised
  | .col i => (cellAt c i).errs.map (([], ·))
  | .outer i => (cellAt out i).errs.map (([], ·))
  | .lit _ _ => []
  | .call f as => Expr.raisedList env out c 0 as ++ ownRaised (.call (f.app env) (Expr.evalList env out c as)) (Expr.evalList env out c as)
  | .safe f as => Expr.raisedList env out c 0 as ++ ownRaised (.safeCall (f.app env) (Expr.evalList env out c as)) (Expr.evalList env out c as)
  | .conn _ es => Expr.raisedConn env out c 0 es
  | .ite q a b =>
    let d := q.eval env out c
    (q.raised env out c).map (Raised.under 0) ++
      if !d.ok then [] else if !d.val.isBoolish then [([0], .typeMismatch)]
      else if d.val.isTrue then (a.raised env out c).map (Raised.under 1) else (b.raised env out c).map (Raised.under 2)
  | .ifNull a b =>
    let d := a.eval env out c
    (a.raised env out c).map (Raised.under 0) ++
      if d.ok ∧ d.val = none then (b.raised env out c).map (Raised.under 1) else []
def Expr.raisedList (env : Env) (out c : Cells) (i : Nat) : List Expr → List Raised
  | [] => []
  | e :: es => (e.raised env out c).map (Raised.under i) ++ Expr.raisedList env out c (i + 1) es
/-- As `raisedList`; an operand of AND and OR that is no BOOL is an error at the operand. -/
def Expr.raisedConn (env : Env) (out c : Cells) (i : Nat) : List Expr → List Raised
  | [] => []
  | e :: es => (e.raised env out c).map (Raised.under i) ++
      (if (e.eval env out c).val.isBoolish then [] else [([i], .typeMismatch)]) ++ Expr.raisedConn env out c (i + 1) es
end

theorem EDen.call_errs_prefix (f : List Value → Except Err Value) (as : List EDen) :
    ∃ l, (EDen.call f as).errs = as.flatMap (·.errs) ++ l := by
  unfold EDen.call EDen.ofRes
  split
  · split
    · exact ⟨[], by simp⟩
    · exact ⟨_, rfl⟩
  · exact ⟨[], by simp⟩

theorem ownRaised_errs {d : EDen} {as : List EDen} (h : ∃ l, d.errs = as.flatMap (·.errs) ++ l) :
    as.flatMap (·.errs) ++ (ownRaised d as).map (·.2) = d.errs := by
  obtain ⟨l, h⟩ := h
  simp [ownRaised, h, Function.comp_def]

theorem raised_under {l : List Raised} {i : Nat} : (l.map (Raised.under i)).map (·.2) = l.map (·.2) := by
  simp [Raised.under, Function.comp_def]

theorem raised_snd {i : Nat} : (fun x : Raised => x.2) ∘ Raised.under i = fun x => x.2 := rfl

mutual
/-- 題名: 式の評価で起こりうるエラーは、どれも、それを起こす部分式の位置つきで、過不足なく挙がる

**The errors listed with their places are exactly those of the evaluation**, in the same order. A
stated call of a function is therefore the one that raises the error, and none is left out.

変数:
* `env` — 実行の環境（実行日）。例: 2026-01-01 の実行
* `out` — 外側の行。例: サブクエリの外なので空
* `c` — 式を評価する行。例: 金額が INT64 の最大値の行 -/
theorem Expr.raised_errs (env : Env) (out c : Cells) : ∀ e : Expr, (e.raised env out c).map (·.2) = (e.eval env out c).errs
  | .col i => by unfold Expr.raised Expr.eval; simp [Function.comp_def]
  | .outer i => by unfold Expr.raised Expr.eval; simp [Function.comp_def]
  | .lit _ _ => rfl
  | .call f as => by
    unfold Expr.raised Expr.eval
    rw [List.map_append, Expr.raisedList_errs env out c 0 as, ownRaised_errs (EDen.call_errs_prefix _ _)]
  | .safe f as => by
    unfold Expr.raised Expr.eval
    rw [List.map_append, Expr.raisedList_errs env out c 0 as, ownRaised_errs (d := .safeCall _ _) (EDen.call_errs_prefix _ _)]
  | .conn abs es => by
    unfold Expr.raised Expr.eval
    rw [EDen.conn_errs, Expr.raisedConn_errs env out c 0 es]
  | .ite q a b => by
    rw [Expr.raised, Expr.eval]
    simp only [List.map_append, raised_under, q.raised_errs env out c, EDen.ite]
    have ha := a.raised_errs env out c
    have hb := b.raised_errs env out c
    generalize q.eval env out c = d at *
    cases d.ok <;> cases d.val.isBoolish <;> cases d.val.isTrue <;> simp [raised_snd, ha, hb]
  | .ifNull a b => by
    rw [Expr.raised, Expr.eval]
    simp only [List.map_append, raised_under, a.raised_errs env out c, EDen.ifNull]
    have hb := b.raised_errs env out c
    generalize a.eval env out c = d at *
    cases h1 : d.ok <;> by_cases h : d.val = none <;> simp [h, raised_snd, hb]
theorem Expr.raisedList_errs (env : Env) (out c : Cells) : ∀ (i : Nat) (es : List Expr),
    (Expr.raisedList env out c i es).map (·.2) = (Expr.evalList env out c es).flatMap (·.errs)
  | _, [] => rfl
  | i, e :: es => by
    unfold Expr.raisedList Expr.evalList
    simp only [List.map_append, raised_under, e.raised_errs env out c, Expr.raisedList_errs env out c (i + 1) es, List.flatMap_cons]
theorem Expr.raisedConn_errs (env : Env) (out c : Cells) : ∀ (i : Nat) (es : List Expr),
    (Expr.raisedConn env out c i es).map (·.2) =
      (Expr.evalList env out c es).flatMap fun d => d.errs ++ if d.val.isBoolish then [] else [.typeMismatch]
  | _, [] => rfl
  | i, e :: es => by
    unfold Expr.raisedConn Expr.evalList
    simp only [List.map_append, raised_under, e.raised_errs env out c, Expr.raisedConn_errs env out c (i + 1) es, List.flatMap_cons]
    cases (e.eval env out c).val.isBoolish <;> simp
end

/-- **A place where an error is possible.**

意味: 1 回の実行の中の、エラーが起こりうる場所。
* `path` — 実行計画の中の演算の位置。根から、何番目の入力に進むかの並び。
* `expr` — エラーになる式の、その演算の式の中での番号（先頭が 0）。式ではなく演算そのもの（合計、行が 2 つ以上ある
  サブクエリ、外部の処理など）のエラーなら「なし」。
* `sub` — その式の中で、エラーを起こす関数の呼び出しの位置。式の全体から、何番目のオペランドに進むかの並びで、空なら式の
  全体。
* `row` — その式を評価した行。演算そのもののエラーなら空。まだ計算されていない列は「なし」。
* `err` — エラーの種類。

例: `SELECT 100 / amount` の `amount` が 0 の行なら、演算は射影、式は 0 番目、種類は 0 による除算。 -/
structure Cause where
  path : List Nat
  expr : Option Nat
  sub : List Nat := []
  row : Cells := []
  err : Err
  deriving DecidableEq

/-- The expressions of an operator, in the order `Cause.expr` counts them. The arguments of all
aggregates follow the keys. -/
def Rel.exprs : Rel → List Expr
  | .filter p _ => [p]
  | .project es _ => es
  | .join _ _ _ on _ _ => [on]
  | .agg keys aggs _ => keys ++ aggs.flatMap (·.args)
  | .window part order _ args _ => part ++ order.map (·.1) ++ args
  | .unnest e _ _ => [e]
  | .limit order _ _ => order.map (·.1)
  | .call _ _ args _ => args
  | _ => []

/-- The inputs of an operator (without the subquery of `apply`). -/
def Rel.kids : Rel → List Rel
  | .scan _ | .values .. => []
  | .filter _ q | .project _ q | .agg _ _ q | .window _ _ _ _ q | .unnest _ _ q | .distinct q | .limit _ _ q
  | .apply _ _ _ q | .call _ _ _ q | .rowwise _ _ _ _ q | .table _ _ q => [q]
  | .join _ _ _ _ l r | .union l r => [l, r]
  | .recur _ b st => [b, st]

/-- 意味: 実行計画の中の、位置 `path` の演算。 -/
def Rel.at : Rel → List Nat → Option Rel
  | q, [] => some q
  | q, i :: path => match q.kids[i]? with
    | some k => k.at path
    | none => none

/-- The errors of the expressions of one operator, with their rows. -/
def exprCauses (path : List Nat) (env : Env) (out : Cells) (es : List Expr) (cs : List Cells) : List Cause :=
  cs.flatMap fun c => es.zipIdx.flatMap fun e => (e.1.raised env out c).map fun x => ⟨path, some e.2, x.1, c, x.2⟩

/-- The first of every error. It gives the head of the list before it looks at the rest (`eraseDups` does not), so
that a cause is found by computation where later errors depend on answers that are not listed. -/
def firsts : List Err → List Err
  | [] => []
  | e :: es => e :: (firsts es).filter (· != e)

theorem mem_firsts {x : Err} : ∀ {es : List Err}, x ∈ firsts es ↔ x ∈ es
  | [] => Iff.rfl
  | e :: es => by
    simp only [firsts, List.mem_cons, List.mem_filter, mem_firsts (es := es), bne_iff_ne]
    by_cases h : x = e <;> simp [h]

/-- What the inputs do not explain: the errors of the operator itself. -/
def ownCauses (path : List Nat) (errs : List Err) (known : List Cause) : List Cause :=
  (firsts (errs.filter fun e => !(known.map (·.err)).contains e)).map fun e => ⟨path, none, [], [], e⟩

/-- The causes of an operator, from those of its inputs, its expressions with the rows they are
evaluated on, and all its errors. -/
def allCauses (path : List Nat) (env : Env) (out : Cells) (below : List Cause) (es : List Expr) (cs : List Cells)
    (errs : List Err) : List Cause :=
  let known := below ++ exprCauses path env out es cs
  known ++ ownCauses path errs known

/-- 意味: 問い合わせの 1 回の評価での、エラーが起こりうる場所の一覧。`rev` は、根からの位置を逆順に並べたもの。 -/
def Rel.causes (w : World) (db : Database) : Rel → Choice → Site → Cells → List Nat → List Cause
  | .scan n, ch, s, out, rev => ownCauses rev.reverse ((Rel.scan n).den w db ch s out).errs []
  | .values ts rows, ch, s, out, rev => ownCauses rev.reverse ((Rel.values ts rows).den w db ch s out).errs []
  | .filter p q, ch, s, out, rev => allCauses rev.reverse w.env out (q.causes w db (ch.kid 0) s out (0 :: rev)) [p]
      (q.den w db (ch.kid 0) s out).reach ((Rel.filter p q).den w db ch s out).errs
  | .join k wl wr on l r, ch, s, out, rev => allCauses rev.reverse w.env out
      (l.causes w db (ch.kid 0) (s.at 0) out (0 :: rev) ++ r.causes w db (ch.kid 1) (s.at 1) out (1 :: rev)) [on]
      (Den.onCells wl wr (l.den w db (ch.kid 0) (s.at 0) out).reach (r.den w db (ch.kid 1) (s.at 1) out).reach)
      ((Rel.join k wl wr on l r).den w db ch s out).errs
  | .union l r, ch, s, out, rev => allCauses rev.reverse w.env out
      (l.causes w db (ch.kid 0) (s.at 0) out (0 :: rev) ++ r.causes w db (ch.kid 1) (s.at 1) out (1 :: rev)) [] []
      ((Rel.union l r).den w db ch s out).errs
  | .project es q, ch, s, out, rev => allCauses rev.reverse w.env out (q.causes w db (ch.kid 0) (s.at 0) out (0 :: rev)) es
      (q.den w db (ch.kid 0) (s.at 0) out).reach ((Rel.project es q).den w db ch s out).errs
  | .agg keys aggs q, ch, s, out, rev => allCauses rev.reverse w.env out (q.causes w db (ch.kid 0) (s.at 0) out (0 :: rev)) (keys ++ aggs.flatMap (·.args))
      (q.den w db (ch.kid 0) (s.at 0) out).reach ((Rel.agg keys aggs q).den w db ch s out).errs
  | .window part order f args q, ch, s, out, rev => allCauses rev.reverse w.env out (q.causes w db (ch.kid 0) (s.at 0) out (0 :: rev)) (part ++ order.map (·.1) ++ args)
      (q.den w db (ch.kid 0) (s.at 0) out).reach ((Rel.window part order f args q).den w db ch s out).errs
  | .unnest e o q, ch, s, out, rev => allCauses rev.reverse w.env out (q.causes w db (ch.kid 0) (s.at 0) out (0 :: rev)) [e]
      (q.den w db (ch.kid 0) (s.at 0) out).reach ((Rel.unnest e o q).den w db ch s out).errs
  | .distinct q, ch, s, out, rev => allCauses rev.reverse w.env out (q.causes w db (ch.kid 0) (s.at 0) out (0 :: rev)) []
      (q.den w db (ch.kid 0) (s.at 0) out).reach ((Rel.distinct q).den w db ch s out).errs
  | .limit order n q, ch, s, out, rev => allCauses rev.reverse w.env out (q.causes w db (ch.kid 0) (s.at 0) out (0 :: rev)) (order.map (·.1))
      (q.den w db (ch.kid 0) (s.at 0) out).reach ((Rel.limit order n q).den w db ch s out).errs
  | .apply k n sub q, ch, s, out, rev => allCauses rev.reverse w.env out (q.causes w db (ch.kid 0) (s.at 0) out (0 :: rev)) []
      (q.den w db (ch.kid 0) (s.at 0) out).reach ((Rel.apply k n sub q).den w db ch s out).errs
  | .call f consts args q, ch, s, out, rev => allCauses rev.reverse w.env out (q.causes w db (ch.kid 0) (s.at 0) out (0 :: rev)) args
      (q.den w db (ch.kid 0) (s.at 0) out).reach ((Rel.call f consts args q).den w db ch s out).errs
  | .rowwise f consts is n q, ch, s, out, rev => allCauses rev.reverse w.env out (q.causes w db (ch.kid 0) (s.at 0) out (0 :: rev)) []
      (q.den w db (ch.kid 0) (s.at 0) out).reach ((Rel.rowwise f consts is n q).den w db ch s out).errs
  | .table f consts q, ch, s, out, rev => allCauses rev.reverse w.env out (q.causes w db (ch.kid 0) (s.at 0) out (0 :: rev)) []
      (q.den w db (ch.kid 0) (s.at 0) out).reach ((Rel.table f consts q).den w db ch s out).errs
  -- what may fail in an iteration is listed at the recursion: the same expression may fail in several, each time on other rows
  | .recur d b st, ch, s, out, rev => allCauses rev.reverse w.env out (b.causes w db (ch.kid 0) (s.at 0) out (0 :: rev)) [] []
      ((Rel.recur d b st).den w db ch s out).errs

section
variable {w : World} {db : Database}

theorem allCauses_err {path : List Nat} {env : Env} {out : Cells} {below : List Cause} {es : List Expr} {cs : List Cells}
    {errs : List Err} (h1 : ∀ c ∈ below, c.err ∈ errs) (h2 : ∀ e ∈ errsOn (exprsOf env out es) cs, e ∈ errs) :
    ∀ c ∈ allCauses path env out below es cs errs, c.err ∈ errs := by
  intro c hc
  simp only [allCauses, List.mem_append] at hc
  rcases hc with (hc | hc) | hc
  · exact h1 c hc
  · simp only [exprCauses, List.mem_flatMap, List.mem_map] at hc
    obtain ⟨r, hr, e, he, x, hx, rfl⟩ := hc
    refine h2 x.2 ?_
    simp only [errsOn, exprsOf, List.mem_flatMap, List.mem_map]
    exact ⟨r, hr, _, ⟨e.1, List.fst_mem_of_mem_zipIdx he, rfl⟩, e.1.raised_errs env out r ▸ List.mem_map_of_mem hx⟩
  · simp only [ownCauses, List.mem_map, mem_firsts, List.mem_filter] at hc
    obtain ⟨e, ⟨he, -⟩, rfl⟩ := hc
    exact he

theorem ownCauses_err {path : List Nat} {errs : List Err} {known : List Cause} :
    ∀ c ∈ ownCauses path errs known, c.err ∈ errs := by
  intro c hc
  simp only [ownCauses, List.mem_map, mem_firsts, List.mem_filter] at hc
  obtain ⟨e, ⟨he, -⟩, rfl⟩ := hc
  exact he

/-- 題名: 挙げた場所のどのエラーも、その評価で起こりうるエラーである

**Every cause listed is an error of the evaluation.** -/
theorem Rel.causes_err (q : Rel) : ∀ (ch : Choice) (s : Site) (out : Cells) (rev : List Nat),
    ∀ c ∈ q.causes w db ch s out rev, c.err ∈ (q.den w db ch s out).errs := by
  induction q <;> intro ch s out rev
  case scan | values => exact ownCauses_err
  all_goals
    refine allCauses_err (fun c hc => ?_) fun e he => ?_
  case join.refine_1 ih1 ih2 | union.refine_1 ih1 ih2 =>
    rcases List.mem_append.1 hc with hc | hc
    · have := ih1 _ _ _ _ c hc; simp [Rel.den, Den.join, Den.union, this]
    · have := ih2 _ _ _ _ c hc; simp [Rel.den, Den.join, Den.union, this]
  case apply.refine_1 ih1 ih2 =>
    have := ih2 _ _ _ _ c hc
    simp [Rel.den, Den.apply, Den.append, this]
  case recur.refine_1 ih1 _ => rw [Rel.den]; exact Den.recur_errs_base (ih1 _ _ _ _ c hc)
  case join.refine_2 => simp only [Rel.den, Den.join, List.mem_append]; exact .inr (by simpa [exprsOf] using he)
  case union.refine_2 | distinct.refine_2 | apply.refine_2 | rowwise.refine_2 | table.refine_2 | recur.refine_2 => simp [errsOn, exprsOf] at he
  case agg.refine_2 =>
    simp only [Rel.den, Den.agg, Den.settle_errs, aggSpec_args, List.mem_append]
    exact .inl (.inl (.inr (by simpa [exprsOf] using he)))
  case window.refine_2 =>
    simp only [Rel.den, Den.window, Den.settle_errs, List.mem_append]
    exact .inl (.inl (.inr (by simpa [exprsOf] using he)))
  case call.refine_2 => simp only [Rel.den, Den.call, List.mem_append]; exact .inr he
  case filter.refine_2 | project.refine_2 | unnest.refine_2 | limit.refine_2 =>
    simp only [Rel.den, Den.filter, Den.project, Den.unnest, Den.limit, Den.settle_errs, List.mem_append]
    exact .inr he
  all_goals
    rename_i ih
    have := ih _ _ _ _ c hc
    simp [Rel.den, Den.filter, Den.project, Den.agg, Den.window, Den.unnest, Den.distinct, Den.limit, Den.call, Den.append,
      Den.rowwise, Den.table, this]

/-! ## A run of the pipeline -/

/-- 意味: 閉包の 1 つのノードと、その中の場所。 -/
structure NodeCause where
  node : String
  at_ : Cause
  deriving DecidableEq

/-- The errors of a statement, with the one of writing its result. -/
def Rel.answerCauses (cols : List SqlType) (w : World) (db : Database) (ch : Choice) (node : String) (q : Rel) : List NodeCause :=
  let known := (q.push []).causes w db ch ⟨node, []⟩ [] []
  (known ++ ownCauses [] (q.answer cols w db ch node).errs known).map (⟨node, ·⟩)

namespace Closure

/-- 意味: ノードを順に実行したときの、エラーが起こりうる場所の一覧。 -/
def nodeCauses (E : RunWorld) : Views → Closure → (Nat → Step) → Database → List NodeCause
  | _, [], _, _ => []
  | vs, (n, .view q _) :: rest, st, db => nodeCauses E ((n, vs.plan q) :: vs) rest (fun i => st (i + 1)) db
  | vs, (n, .table q cols) :: rest, st, db =>
    let d := (vs.plan q).answer cols (E.at n) db (st 0).choice n
    (vs.plan q).answerCauses cols (E.at n) db (st 0).choice n ++
      if d.ok then nodeCauses E vs rest (fun i => st (i + 1)) (db.set n ((st 0).stored.run d.rows)) else []

/-- **The places of the errors of a run.**

意味: 1 回の実行で、エラーが起こりうる場所の一覧。ビューの中の計算は、それを読むテーブルの場所として現れる。 -/
def causes (E : RunWorld) (nodes : Closure) (target : String) (st : Nat → Step) (db : Database) : List NodeCause :=
  if nodes.all (·.2.isView) then
    match (views [] nodes).lookup target with
    | some q => q.answerCauses (nodes.colsOf target) (E.at target) db (st 0).choice target
    | none => []
  else if hasTable nodes target then nodeCauses E [] nodes st db
  else []

end Closure

theorem Rel.answerCauses_err {cols : List SqlType} {ch : Choice} {node : String} {q : Rel} :
    ∀ c ∈ q.answerCauses cols w db ch node, c.at_.err ∈ (q.answer cols w db ch node).errs := by
  intro c hc
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
  rcases List.mem_append.1 hx with hx | hx
  · exact List.mem_append_left _ (Rel.causes_err _ _ _ _ _ x hx)
  · exact ownCauses_err x hx

theorem Closure.nodeCauses_err {E : RunWorld} : ∀ (nodes : Closure) (vs : Views) (st : Nat → Step) (db : Database),
    ∀ c ∈ nodeCauses E vs nodes st db, c.at_.err ∈ (runNodes E vs nodes st db).errs
  | [], _, _, _, c, hc => nomatch hc
  | (_, .view ..) :: rest, _, _, _, c, hc => nodeCauses_err rest _ _ _ c hc
  | (n, .table q cols) :: rest, vs, st, db, c, hc => by
    unfold nodeCauses at hc
    unfold runNodes
    simp only at hc ⊢
    split at hc
    · rename_i h
      simp only [h, ↓reduceIte]
      rcases List.mem_append.1 hc with hc | hc
      · exact List.mem_append_left _ (Rel.answerCauses_err c hc)
      · exact List.mem_append_right _ (nodeCauses_err rest _ _ _ c hc)
    · rename_i h
      simp only [h]
      exact Rel.answerCauses_err c (by simpa using hc)

/-- 題名: 挙げた場所のどのエラーも、その実行で起こりうるエラーである

**Every cause listed is an error of the run.** A stated cause therefore never explains a run that
cannot fail.

変数:
* `E` — 実行の世界。例: 外部の処理を呼ばないパイプラインの、任意の世界
* `nodes` — 依存の順に並べた閉包。例: `mart.valid_orders` だけの閉包
* `target` — 対象の名前。例: `mart.valid_orders`
* `st` — エンジンの選択。例: 並べ替えをしない選択
* `db` — 入力のデータベース。例: `raw.orders` に、金額が INT64 の最大値の行が 1 つ
* `c` — 挙げた場所。例: `mart.valid_orders` の射影の 0 番目の式と、その行 -/
theorem Closure.causes_err (E : RunWorld) (nodes : Closure) (target : String) (st : Nat → Step) (db : Database) :
    ∀ c ∈ causes E nodes target st db, c.at_.err ∈ (run E nodes target st db).errs := by
  intro c hc
  unfold causes at hc
  unfold run
  split at hc
  · rename_i h1
    simp only [h1, ↓reduceIte]
    split at hc
    · rename_i q hq
      simp only [hq]
      exact Rel.answerCauses_err c hc
    · cases hc
  · rename_i h1
    split at hc
    · rename_i h2
      have := nodeCauses_err nodes [] st db c hc
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      split
      · exact this
      · exact subset_noTable _ this
    · cases hc

/-! ## No error without a place -/

theorem own_or_known {path : List Nat} {errs : List Err} {known : List Cause} {e : Err} (he : e ∈ errs) :
    ∃ c ∈ known ++ ownCauses path errs known, c.err = e := by
  by_cases h : e ∈ known.map (·.err)
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
    exact ⟨c, List.mem_append_left _ hc, rfl⟩
  · refine ⟨⟨path, none, [], [], e⟩, List.mem_append_right _ ?_, rfl⟩
    simp only [ownCauses, List.mem_map, mem_firsts, List.mem_filter]
    exact ⟨e, ⟨he, by simpa using h⟩, rfl⟩

theorem Rel.answerCauses_all {cols : List SqlType} {ch : Choice} {node : String} {q : Rel} {e : Err}
    (he : e ∈ (q.answer cols w db ch node).errs) : ∃ c ∈ q.answerCauses cols w db ch node, c.at_.err = e :=
  let ⟨c, hc, h⟩ := own_or_known he
  ⟨⟨node, c⟩, List.mem_map_of_mem hc, h⟩

theorem Closure.nodeCauses_all {E : RunWorld} {e : Err} : ∀ (nodes : Closure) (vs : Views) (st : Nat → Step) (db : Database),
    e ∈ (runNodes E vs nodes st db).errs → ∃ c ∈ nodeCauses E vs nodes st db, c.at_.err = e
  | [], _, _, _, he => nomatch he
  | (_, .view ..) :: rest, _, _, _, he => nodeCauses_all rest _ _ _ he
  | (n, .table q cols) :: rest, vs, st, db, he => by
    unfold nodeCauses
    unfold runNodes at he
    simp only at he ⊢
    split at he
    · rename_i h
      simp only [h, ↓reduceIte]
      rcases List.mem_append.1 he with he | he
      · obtain ⟨c, hc, h⟩ := Rel.answerCauses_all he
        exact ⟨c, List.mem_append_left _ hc, h⟩
      · obtain ⟨c, hc, h⟩ := nodeCauses_all rest _ _ _ he
        exact ⟨c, List.mem_append_right _ hc, h⟩
    · obtain ⟨c, hc, h⟩ := Rel.answerCauses_all he
      exact ⟨c, List.mem_append_left _ hc, h⟩

/-- 意味: 名前が、閉包のテーブルのノードか、（閉包がビューだけのとき）ビューのノードであること。 -/
def Closure.HasTarget (nodes : Closure) (target : String) : Prop :=
  if nodes.all (·.2.isView) then ((views [] nodes).lookup target).isSome = true else hasTable nodes target = true

/-- 題名: 実行で起こりうるとしたどのエラーにも、それを起こす場所が、実行の中にある

**No error of a run is one of the bookkeeping only**: for every error of a run there is a place, listed by `causes`,
that raises it. With `causes_err`, the kinds of the errors of a run are exactly those of its places.

変数:
* `E` — 実行の世界。例: 外部の処理を呼ばないパイプラインの、任意の世界
* `nodes` — 依存の順に並べた閉包。例: `mart.valid_orders` だけの閉包
* `target` — 対象の名前。例: `mart.valid_orders`
* `st` — エンジンの選択。例: 並べ替えをしない選択
* `db` — 入力のデータベース。例: `raw.orders` に、金額が 0 の行が 1 つ
* `e` — 起こりうるとしたエラー。例: 0 による除算 -/
theorem Closure.causes_all (E : RunWorld) {nodes : Closure} {target : String} (ht : HasTarget nodes target) (st : Nat → Step)
    (db : Database) {e : Err} (he : e ∈ (run E nodes target st db).errs) :
    ∃ c ∈ causes E nodes target st db, c.at_.err = e := by
  unfold HasTarget at ht
  unfold causes
  unfold run at he
  split at ht
  · rename_i h1
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 ht
    simp only [h1, ↓reduceIte, hq] at he ⊢
    exact Rel.answerCauses_all he
  · rename_i h1
    simp only [h1, ht, Bool.false_eq_true, ↓reduceIte] at he ⊢
    refine nodeCauses_all nodes [] st db ?_
    split at he
    · exact he
    · rename_i hn
      unfold noTable at he
      split at he
      · rename_i h2
        exact absurd hn (runNodes_target nodes [] st db (runNodes_good _ _ _ _ (List.isEmpty_iff.1 h2)) (.inl ht))
      · exact he

end

end Flowtract.GoogleSql.Core
