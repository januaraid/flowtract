import Flowtract.Verify.Refutation
import Flowtract.GoogleSql.Core.Operands
import Flowtract.GoogleSql.Core.Merge.Steps

/-!
# Flowtract.Verify.CauseFacts — the failing call of a confirmed counterexample

The data of a counterexample name the place of an error and the row. From these the report computes which function
fails there and the values of its operands (`Counterexample.callOf`), and which table the row is from
(`Counterexample.sourceOf`). The theorems say that for a confirmed counterexample both are facts about its runs.

A MERGE in which several source rows match one row of the table has no such place: the model computes this failure in a subquery that no
person wrote. `Counterexample.mergeClash` finds the rows that match, in the run with the data that takes no choice of the engine.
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

/-! ## The failure of a MERGE with several source rows -/

/-- 意味: MERGE の 2 番目の問い合わせ `q` と 3 番目の問い合わせ `a` から読み取った、形と、ソースの問い合わせ（`Merge.Shape.read`）。書く値が列の制限に合うことを確かめる
演算が、`q` の上に付いていれば、その下から読み取る。読み取れなければ「なし」。 -/
def mergeShape (a : Rel) : Rel → Option (Merge.Shape × Rel)
  | .project es q => let x := Merge.Shape.read (.project es q) a
    if x.1.n ≠ 0 then some x else mergeShape a q
  | .apply _ _ _ q | .filter _ q => mergeShape a q
  | _ => none

/-- 意味: 失敗した MERGE が、途中で見た内容。
* `rules` — MERGE の規則。
* `old` — MERGE の前のテーブルの行。
* `source` — ソースの行。
* `on` — ON の条件。`n` 個の列がテーブル、その後の 2 つは計算の途中の印、残りがソース。 -/
structure MergeSides where
  rules : Merge.Rules
  old : Table
  source : Table
  on : Expr
  n : Nat

/-- **What the MERGE that a cause names had before it**, in the run with the data that takes no choice of the engine. `none` where the cause is another
one, or where that run does not show what the data say. The pairs computed here are compared with the ones the run has; a row where they differ is left out.

意味: 述べた原因が、複数の行が対応する MERGE の失敗であるときの、その MERGE の内容。反例のデータのとおりで、エンジンが何も選ばない実行を計算して求める。原因が
ほかのものであるか、この実行がデータの示すとおりに失敗しなければ「なし」。`old` には、行の組が、実行の途中のテーブルにあるものと一致した行だけを入れる。 -/
def Counterexample.mergeSides (m : Model) (cx : Counterexample) (c : NodeCause) : Option MergeSides :=
  let E := cx.world plainWorld
  let st : Nat → Step := fun _ => {}
  let acts := c.node ++ "#acts"
  if cx.cause = some c ∧ c.at_.err = .manyRows ∧ c.at_.expr = none ∧ cx.shown.Of (m.run E cx.db st) ∧ cx.CauseHolds m E st then do
    let x ← mergeShape (← Closure.plan m.nodes c.node) (← Closure.plan m.nodes acts)
    let db := (Closure.runNodes E [] (m.nodes.takeWhile (·.1 ≠ c.node)) st cx.db).db
    let old ← db (c.node ++ "#old")
    let made ← db acts
    let vs ← x.1.vars.mapM fun v => match db v with
      | some [[w]] => some w
      | _ => none
    let M := x.1.rules (E.at acts).env vs
    let src := (x.2.den (E.at acts) db .plain (.top acts) []).rows
    let agrees (r : Row) : Bool :=
      let a := r.take x.1.n
      let lines := (src.filter (M.on a)).map fun b => r.drop x.1.n ++ some (.int (M.both a b).1) :: (M.both a b).2
      decide ((made.filter fun l => l.take 1 == r.drop x.1.n).Perm lines)
    some ⟨M, (old.filter agrees).map (·.take x.1.n), src, x.1.on, x.1.n⟩
  else none

/-- 意味: 述べた原因が、MERGE で、テーブルの 1 行にソースの複数の行が対応する失敗であること。場所が指す副問い合わせが、その MERGE の途中のテーブルを読む。 -/
def Counterexample.failsInMerge (m : Model) (cx : Counterexample) (c : NodeCause) : Bool :=
  c.at_.err == .manyRows && c.at_.expr.isNone && match (cx.planOf m c.node).bind (·.at c.at_.path) with
    | some (.apply _ _ sub _) => sub.tables.contains (c.node ++ "#acts")
    | _ => false

/-- 意味: MERGE の失敗を示す行。
* `row` — テーブルの行。
* `partners` — その行に対応する、ソースの行のすべて。
* `certain` — 失敗が確かであること。行を書く句が当てはまり、句の当てはまる組が 2 つ以上ある（`GoogleSql.Tree.Clash`）。そうでなければ、公式の文書からは、失敗するとも、しないとも決まらない。
* `equal` — ON の条件が `=` で比べる列のうち、この行と、対応するどの行でも同じ値を持つもの。テーブルの列の位置、ソースの列の位置、値。 -/
structure MergeClash where
  row : Row
  partners : Table
  certain : Bool
  equal : List (Nat × Nat × Value)

/-- 意味: 式の中の、テーブルの列とソースの列を `=` で比べる所の、2 つの列の位置。テーブルの列は `n` 個で、ソースの列は `n + 2` から始まる。 -/
def equations (n : Nat) : Expr → List (Nat × Nat)
  | .call .eq [.col i, .col j] => if i < n ∧ n + 2 ≤ j then [(i, j - (n + 2))] else if j < n ∧ n + 2 ≤ i then [(j, i - (n + 2))] else []
  | .conn _ es => all es
  | _ => []
where
  all : List Expr → List (Nat × Nat)
    | [] => []
    | e :: es => equations n e ++ all es

/-- 意味: テーブルの行 `a` が、MERGE を失敗させる行であるときの、その内容。 -/
def MergeSides.clash (s : MergeSides) (a : Row) : Option MergeClash :=
  let bs := s.source.filter (s.rules.on a)
  let is := bs.map fun b => (s.rules.both a b).1
  if 2 ≤ bs.length ∧ is.any (· != 0) then
    some ⟨a, bs, decide (2 ≤ (is.filter (· != 0)).length) && is.any fun i => i != 0 && s.rules.writes i, ((equations s.n s.on).eraseDups.filterMap fun e => match a[e.1]? with
      | some (some v) => if bs.all (·[e.2]? == some (some v)) then some (e.1, e.2, some v) else none
      | _ => none)⟩
  else none

/-- **The rows that make a MERGE fail.** One row of the table for which the failure is certain; where there is none, one for which it is possible.

意味: 反例の MERGE の失敗を示す行。失敗の確かな行が 1 つあれば、それを、無ければ、失敗しうる行を示す。 -/
def Counterexample.mergeClash (m : Model) (cx : Counterexample) (c : NodeCause) : Option MergeClash :=
  (cx.mergeSides m c).bind fun s =>
    let found := s.old.filterMap s.clash
    (found.find? (·.certain)).or found.head?

section
variable {m : Model} {all : List GoogleSql.Core.Contract} {as : List AssumptionDef} {cx : Counterexample} {base : RunWorld}
  {st : Nat → Step} {c : NodeCause}

/-- The moment of a node the data state is the same in every world of the counterexample. -/
theorem Counterexample.world_day {n : String} (hn : (cx.clock n).isSome) (b b' : RunWorld) : (cx.world b).day n = (cx.world b').day n := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hn
  simp only [Counterexample.world, hc, Option.getD_some]

/-- What a stated cause with an expression is, in either evaluation. In the evaluation at the written places the choices `st'` are those of the run that shows what the data say. -/
theorem Counterexample.Presents.place (hp : cx.Presents m all as base st) (hd : (m.nodes.map (·.1)).Nodup) (hc : cx.cause = some c)
    (hx : c.at_.expr ≠ none) (other : RunWorld) : ∃ (op : Rel) (e : Expr) (db' : Database),
      (cx.reference = .early → Closure.RunReaches (cx.world other) m.nodes st cx.db c.node db') ∧
      (cx.reference = .written → ∃ st', (∀ w, cx.WrittenShows m (cx.world w) st') ∧ Closure.Reached (cx.world other) m.nodes st' cx.db c.node db') ∧
      Closure.placeIn (cx.planOf m c.node) c.at_ = some (op, e) ∧
      (c.at_.sub, c.at_.err) ∈ e.raised ((cx.world other).env c.node) [] c.at_.row ∧
      (∀ n, op.source = some n → ∃ t, db' n = some t ∧ ∃ r ∈ t, c.at_.row = r.full) ∧
      ∀ n, n ∉ m.nodes.map (·.1) → db' n = cx.db n := by
  cases hr : cx.reference with
  | early =>
    simp only [Counterexample.planOf, hr]
    obtain ⟨op, e, db', h1, h2⟩ := Closure.causes_place _ _ _ _ _ hd c (((hp.shows other).2 c hc).2 hr) hx
    exact ⟨op, e, db', fun _ => h1, nofun, h2⟩
  | written =>
    simp only [Counterexample.planOf, hr]
    obtain ⟨st', hw⟩ := hp.written hr
    have h1 := hw other
    simp only [Counterexample.WrittenShows, ((hp.shows other).2 c hc).1] at h1
    obtain ⟨p, op, e, db', h0, hp1, h2, h3, -, -, h4, h5⟩ := Closure.failures_place _ _ _ _ _ hd c (h1.2.2.1 c hc) hx
    exact ⟨op, e, db', nofun, fun _ => ⟨st', hw, h0⟩, hp1 ▸ h2, h3, h4, h5⟩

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
  obtain ⟨op', e', _, -, -, h1, h2, -⟩ := hp.place hd hc hx other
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
  obtain ⟨op', e', db', -, -, h1, -, h3, h4⟩ := hp.place hd hc hx base
  rw [hpl] at h1; cases h1
  obtain ⟨t, ht, r⟩ := h3 n hs
  exact ⟨t, (h4 n hout).symm.trans ht, r⟩

/-- 題名: MERGE の失敗について示すソースの行は、示すテーブルの行に ON で対応する行のすべてで、2 行以上あり、MERGE の規則は、そのとき失敗しうると述べている

**The rows shown for a failing MERGE are those of a run with the data that ends as shown**: a row of the table, and every row of the source that the ON
condition matches with it. Where the failure is called certain, two of the pairs have a clause, and one clause writes a row.

変数:
* `m` — 形式モデル。例: 注文番号で MERGE する増分更新のテーブルのモデル
* `cx` — 反例のデータ。例: 同じ注文番号の注文が 2 件
* `c` — データが述べた原因
* `k` — 示す行。例: 注文番号 `7` の行と、ソースの 2 行 -/
theorem mergeClash_fact {k : MergeClash} (h : cx.mergeClash m c = some k) :
    ∃ s, cx.mergeSides m c = some s ∧ cx.shown.Of (m.run (cx.world plainWorld) cx.db fun _ => {}) ∧ k.row ∈ s.old ∧
      k.partners = s.source.filter (s.rules.on k.row) ∧ 2 ≤ k.partners.length ∧ ¬ s.rules.Single s.old s.source ∧
      (k.certain = true → 2 ≤ (k.partners.filter fun b => (s.rules.both k.row b).1 != 0).length ∧
        ∃ b ∈ k.partners, (s.rules.both k.row b).1 ≠ 0 ∧ s.rules.writes (s.rules.both k.row b).1 = true) := by
  obtain ⟨s, hs, hk⟩ := Option.bind_eq_some_iff.1 h
  have hrun : cx.shown.Of (m.run (cx.world plainWorld) cx.db fun _ => {}) := by
    simp only [Counterexample.mergeSides, Option.ite_none_right_eq_some] at hs
    exact hs.1.2.2.2.1
  have hm : k ∈ s.old.filterMap s.clash := by
    rcases Option.or_eq_some_iff.1 hk with h | ⟨-, h⟩
    · exact List.mem_of_find?_eq_some h
    · exact List.mem_of_head? h
  obtain ⟨a, ha, hc⟩ := List.mem_filterMap.1 hm
  simp only [MergeSides.clash, Option.ite_none_right_eq_some, Option.some.injEq] at hc
  obtain ⟨⟨h2, hn⟩, rfl⟩ := hc
  obtain ⟨i, hi, hi0⟩ := List.any_eq_true.1 hn
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hi
  refine ⟨s, hs, hrun, ha, rfl, h2, fun h1 => ?_, fun hcert => ?_⟩
  · rcases h1 a ha with h1 | h1
    · omega
    · have hb := List.mem_filter.1 hb
      simp [h1 b hb.1 hb.2] at hi0
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.filter_map, List.length_map, List.any_map, List.any_eq_true, Function.comp_def, bne_iff_ne] at hcert
    exact hcert

end

end Flowtract.Verify
