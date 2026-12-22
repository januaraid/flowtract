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
-/

namespace Flowtract.GoogleSql.Core

/-- **A place where an error is possible.**

意味: 1 回の実行の中の、エラーが起こりうる場所。
* `path` — 実行計画の中の演算の位置。根から、何番目の入力に進むかの並び。
* `expr` — エラーになる式の、その演算の式の中での番号（先頭が 0）。式ではなく演算そのもの（合計、行が 2 つ以上ある
  サブクエリ、外部の処理など）のエラーなら「なし」。
* `row` — その式を評価した行。演算そのもののエラーなら空。まだ計算されていない列は「なし」。
* `err` — エラーの種類。

例: `SELECT 100 / amount` の `amount` が 0 の行なら、演算は射影、式は 0 番目、種類は 0 による除算。 -/
structure Cause where
  path : List Nat
  expr : Option Nat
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
  | .apply _ _ _ q | .call _ _ _ q | .rowwise _ _ _ q | .table _ _ q => [q]
  | .join _ _ _ _ l r | .union l r => [l, r]

/-- 意味: 実行計画の中の、位置 `path` の演算。 -/
def Rel.at : Rel → List Nat → Option Rel
  | q, [] => some q
  | q, i :: path => match q.kids[i]? with
    | some k => k.at path
    | none => none

/-- The errors of the expressions of one operator, with their rows. -/
def exprCauses (path : List Nat) (env : Env) (out : Cells) (es : List Expr) (cs : List Cells) : List Cause :=
  cs.flatMap fun c => es.zipIdx.flatMap fun e => (e.1.eval env out c).errs.map fun x => ⟨path, some e.2, c, x⟩

/-- What the inputs do not explain: the errors of the operator itself. -/
def ownCauses (path : List Nat) (errs : List Err) (known : List Cause) : List Cause :=
  (errs.filter fun e => !(known.map (·.err)).contains e).eraseDups.map fun e => ⟨path, none, [], e⟩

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
  | .rowwise f consts n q, ch, s, out, rev => allCauses rev.reverse w.env out (q.causes w db (ch.kid 0) (s.at 0) out (0 :: rev)) []
      (q.den w db (ch.kid 0) (s.at 0) out).reach ((Rel.rowwise f consts n q).den w db ch s out).errs
  | .table f consts q, ch, s, out, rev => allCauses rev.reverse w.env out (q.causes w db (ch.kid 0) (s.at 0) out (0 :: rev)) []
      (q.den w db (ch.kid 0) (s.at 0) out).reach ((Rel.table f consts q).den w db ch s out).errs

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
    refine h2 x ?_
    simp only [errsOn, exprsOf, List.mem_flatMap, List.mem_map]
    exact ⟨r, hr, _, ⟨e.1, List.fst_mem_of_mem_zipIdx he, rfl⟩, hx⟩
  · simp only [ownCauses, List.mem_map, List.mem_eraseDups, List.mem_filter] at hc
    obtain ⟨e, ⟨he, -⟩, rfl⟩ := hc
    exact he

theorem ownCauses_err {path : List Nat} {errs : List Err} {known : List Cause} :
    ∀ c ∈ ownCauses path errs known, c.err ∈ errs := by
  intro c hc
  simp only [ownCauses, List.mem_map, List.mem_eraseDups, List.mem_filter] at hc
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
  case join.refine_2 => simp only [Rel.den, Den.join, List.mem_append]; exact .inr (by simpa [exprsOf] using he)
  case union.refine_2 | distinct.refine_2 | apply.refine_2 | rowwise.refine_2 | table.refine_2 => simp [errsOn, exprsOf] at he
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
      · exact List.mem_cons_of_mem _ this
    · cases hc

end

end Flowtract.GoogleSql.Core
