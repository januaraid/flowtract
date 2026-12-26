import Flowtract.Verify.Refutation
import Flowtract.GoogleSql.Core.Operands

/-!
# Flowtract.Verify.CauseFacts — the failing call of a confirmed counterexample

The data of a counterexample name the place of an error and the row. From these the report computes which function
fails there and the values of its operands (`Counterexample.callOf`), and which table the row is from
(`Counterexample.sourceOf`). The theorems say that for a confirmed counterexample both are facts about its runs.
-/

namespace Flowtract.Verify

open Flowtract.GoogleSql.Core

/-- 意味: 失敗する呼び出し。関数、オペランドの式、その値。 -/
structure FailingCall where
  fn : Fn
  operands : List Expr
  values : List Value

/-- **The plan the place of a cause is a place of**: the query as written for data that claim the evaluation as written, the
plan with every condition at its place otherwise.

意味: 反例が述べる場所を読む実行計画。書かれた順の評価で起こると主張するなら、条件を書かれた位置に置いたもの、そうでなければ、条件を
評価される場所に移したもの。 -/
def Counterexample.planOf (m : Model) (cx : Counterexample) (node : String) : Option Rel :=
  match cx.reference with
  | .written => Closure.writtenPlan m.nodes node
  | .early => Closure.plan m.nodes node

/-- **The call that fails, with the values of its operands on the stated row.** `none` where the place is no call
of a function, or where a value depends on a day the data do not state.

意味: 反例が述べた原因の場所にある関数の呼び出しと、示された行の上でのオペランドの値。場所が関数の呼び出しでないとき、値が、データに書かれて
いない実行日によって変わりうるときは「なし」。

例: 式 `100 / amount` が、`amount` が `0` の行で失敗するなら、割り算と、値 `100`、`0`。 -/
def Counterexample.callOf (m : Model) (cx : Counterexample) (c : NodeCause) : Option FailingCall :=
  if (m.nodes.map (·.1)).Nodup ∧ c.at_.err ≠ .typeMismatch then
    ((Closure.placeIn (cx.planOf m c.node) c.at_).bind fun p => (p.2.at c.at_.sub).bind Expr.called).bind fun x =>
      if (Expr.usesAny Fn.readsClock x.2 = false ∨ (cx.clock c.node).isSome) ∧ Expr.usesAny Fn.isOpen x.2 = false then
        (Expr.valuesOn ((cx.world plainWorld).env c.node) [] c.at_.row x.2).map (⟨x.1, x.2, ·⟩)
      else none
  else none

/-- 意味: 原因の行が、宣言された入力テーブルの行であるときの、そのテーブルの名前。閉包のノードのテーブルと、結合や集計を経た行に
ついては「なし」。 -/
def Counterexample.sourceOf (m : Model) (cx : Counterexample) (c : NodeCause) : Option String :=
  if (m.nodes.map (·.1)).Nodup then
    ((Closure.placeIn (cx.planOf m c.node) c.at_).bind (·.1.source)).filter (decide <| · ∉ m.nodes.map (·.1))
  else none

/-- 意味: 閉包のノードを実行する条件のテーブル。同じものは 1 つにする。 -/
def gateFlags (nodes : Closure) : List String :=
  (nodes.filterMap fun n => match n.2 with
    | .result _ d => d.gate.map (·.flag)
    | .view .. => none).eraseDups

/-- **Which branches were taken**, in the run with the data that takes no choice of the engine and leaves the statements in their order. `none` where
that run does not show what the data say.

意味: 条件のテーブルごとに、条件の付いた文が実行されたか。反例のデータのとおりで、エンジンが何も選ばない実行を計算して求める。実行がそこまで進まなければ、
その条件について「なし」。この実行が、データの示すとおりの結果や失敗にならなければ、全体が「なし」。カーネルが確かめた事実ではない。 -/
def Counterexample.branches (m : Model) (cx : Counterexample) : Option (List (String × Option Bool)) :=
  let E := cx.world plainWorld
  let st : Nat → Step := fun _ => {}
  if cx.shown.Of (m.run E cx.db st) ∧ cx.CauseHolds m E st then
    let s := Closure.runNodes E [] m.nodes st cx.db
    some ((gateFlags m.nodes).map fun f => (f, (s.db f).map fun _ => Gate.open ⟨f, none⟩ s.db))
  else none

section
variable {m : Model} {all : List GoogleSql.Core.Contract} {as : List AssumptionDef} {cx : Counterexample} {base : RunWorld}
  {st : Nat → Step} {c : NodeCause}

/-- The moment of a node the data state is the same in every world of the counterexample. -/
theorem Counterexample.world_day {n : String} (hn : (cx.clock n).isSome) (b b' : RunWorld) : (cx.world b).day n = (cx.world b').day n := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hn
  simp only [Counterexample.world, hc, Option.getD_some]

/-- What a stated cause with an expression is, in either evaluation. -/
theorem Counterexample.Presents.place (hp : cx.Presents m all as base st) (hd : (m.nodes.map (·.1)).Nodup) (hc : cx.cause = some c)
    (hx : c.at_.expr ≠ none) (other : RunWorld) : ∃ (op : Rel) (e : Expr) (db' : Database),
      Closure.placeIn (cx.planOf m c.node) c.at_ = some (op, e) ∧
      (c.at_.sub, c.at_.err) ∈ e.raised ((cx.world other).env c.node) [] c.at_.row ∧
      (∀ n, op.source = some n → ∃ t, db' n = some t ∧ ∃ r ∈ t, c.at_.row = r.full) ∧
      ∀ n, n ∉ m.nodes.map (·.1) → db' n = cx.db n := by
  cases hr : cx.reference with
  | early =>
    simp only [Counterexample.planOf, hr]
    exact Closure.causes_place _ _ _ _ _ hd c (((hp.shows other).2 c hc).2 hr) hx
  | written =>
    simp only [Counterexample.planOf, hr]
    obtain ⟨st', hw⟩ := hp.written hr
    have h1 := hw other
    simp only [Counterexample.WrittenShows, ((hp.shows other).2 c hc).1] at h1
    obtain ⟨op, e, db', h2, h3, -, -, h4, h5⟩ := Closure.failures_place _ _ _ _ _ hd c (h1.2.2.1 c hc) hx
    exact ⟨op, e, db', h2, h3, h4, h5⟩

/-- 題名: 確認された反例が示す失敗する呼び出しは、書いていない実行日や答えが何であっても、示した値のオペランドで呼ばれ、示した種類のエラーになる

**The failing call of a confirmed counterexample is a fact of its runs**: whatever the data leave open, the operands have the shown
values on the shown row, and the function gives the stated error for them.

変数:
* `m` — 形式モデル。例: `100 / amount` を出力する `mart.rates` のモデル
* `all` — プロジェクトの契約の定数。例: 契約なし
* `as` — 前提の並び。例: 前提なし
* `cx` — 反例のデータ。例: 金額が `0` の注文 1 件と、0 による除算
* `base`、`st` — データに書いていない答えと実行日、エンジンの選択
* `c` — データが述べた原因。例: 射影の 0 番目の式と、その行
* `k` — 失敗する呼び出し。例: 割り算と、値 `100`、`0`
* `other` — データに書いていない答えと実行日の、どの決め方でもよい -/
theorem callOf_fact (hp : cx.Presents m all as base st) (hc : cx.cause = some c) {k : FailingCall}
    (hk : cx.callOf m c = some k) (other : RunWorld) :
    Expr.valuesOn ((cx.world other).env c.node) [] c.at_.row k.operands = some k.values ∧
      k.fn.app ((cx.world other).env c.node) k.values = .error c.at_.err := by
  simp only [Counterexample.callOf, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hk
  obtain ⟨⟨hd, ht⟩, ⟨f, es⟩, ⟨⟨op, e⟩, hpl, hcall⟩, hday, vs, hvs, rfl⟩ := hk
  have hx : c.at_.expr ≠ none := fun h => by simp [Closure.placeIn, h] at hpl
  obtain ⟨op', e', _, h1, h2, -⟩ := hp.place hd hc hx other
  rw [hpl] at h1; cases h1
  have hv : Expr.valuesOn ((cx.world other).env c.node) [] c.at_.row es = some vs := by
    rw [← hvs]
    refine Expr.valuesOn_uses (p := fun f => f.isOpen || (f.readsClock && !(cx.clock c.node).isSome)) (fun f hf => ?_) ?_
    · simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false'] at hf
      exact Fn.app_env (hf.2.imp id fun h => Counterexample.world_day h other plainWorld) (.inl hf.1)
    · rw [Expr.usesAny_or, hday.2, Bool.false_or]
      rcases hday.1 with h | h
      · exact Expr.usesAny_mono (fun f hf => (Bool.and_eq_true_iff.1 hf).1) h
      · exact Expr.usesAny_mono (fun f hf => by simp [h] at hf) hday.2
  exact ⟨hv, Expr.callAt_error _ _ _ e c.at_.sub c.at_.err f es vs h2 (Option.bind_eq_some_iff.2 hcall) hv ht⟩

/-- 題名: 確認された反例の原因の行について示すテーブルは、その行を、反例の入力の中に実際に持つ

**The table shown for the row of a confirmed cause has this row in the input of the counterexample.** -/
theorem sourceOf_fact (hp : cx.Presents m all as base st) (hc : cx.cause = some c) {n : String}
    (hn : cx.sourceOf m c = some n) : ∃ t, cx.db n = some t ∧ ∃ r ∈ t, c.at_.row = r.full := by
  simp only [Counterexample.sourceOf, Option.ite_none_right_eq_some, Option.filter_eq_some_iff, Option.bind_eq_some_iff,
    decide_eq_true_eq] at hn
  obtain ⟨hd, ⟨⟨op, e⟩, hpl, hs⟩, hout⟩ := hn
  have hx : c.at_.expr ≠ none := fun h => by simp [Closure.placeIn, h] at hpl
  obtain ⟨op', e', db', h1, -, h3, h4⟩ := hp.place hd hc hx base
  rw [hpl] at h1; cases h1
  obtain ⟨t, ht, r⟩ := h3 n hs
  exact ⟨t, (h4 n hout).symm.trans ht, r⟩

end

end Flowtract.Verify
