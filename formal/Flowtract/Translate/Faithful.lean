import Flowtract.Translate.StepSound

/-!
# Flowtract.Translate.Faithful — an established verification speaks about the SQL of this run

`step_preserved` puts the parts together for one run of the tool that ended with a translation:
what is established of the delivered closure, under the contracts of the project, holds of every run
that the resolved trees permit — on input tables with **all** their declared columns, also those whose
type has no value semantics. What those columns hold is arbitrary, and the conclusion does not
mention it: they are left out of the model without a loss (`FullTables.ok`).
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Core (Row Value Table Database RunWorld Each)

/-! ## Input tables with all their columns -/

/-- 意味: 値の意味を持たない型の列も含めた、表の 1 行。そのような列の値は、`U` の何であってもよい。 -/
abbrev FullRow (U : Type) := List (Value ⊕ U)

/-- 意味: モデルに入る列だけを残した行。 -/
def FullRow.kept {U : Type} (r : FullRow U) : Row := r.filterMap Sum.getLeft?

/-- 意味: 解析器の木の側から見た行。モデルに入らない列は、読んでも値が無い。 -/
def FullRow.stored {U : Type} (r : FullRow U) : GoogleSql.Tree.Stored := fun i => r[i]?.bind Sum.getLeft?

/-- 意味: 行が、宣言された列のとおりに並んでいること。 -/
def FullRow.Fits {U : Type} (cs : List Schema.Column) (r : FullRow U) : Prop :=
  Each (fun c x => (columnType? c).isSome = x.isLeft) cs r

/-- 意味: すべての列を持つ入力テーブル。 -/
abbrev FullTables (U : Type) := String → List (FullRow U)

/-- 意味: 形式モデルに渡される内容。 -/
def FullTables.kept {U : Type} (F : FullTables U) : Database := fun n => some ((F n).map FullRow.kept)

/-- 意味: 解析器の木の側から見た内容。 -/
def FullTables.stored {U : Type} (F : FullTables U) : GoogleSql.Tree.Tables := .stored fun n => some ((F n).map FullRow.stored)

/-- 意味: 宣言された入力テーブルの行が、どれも宣言された列のとおりに並んでいること。 -/
def FullTables.Fits {U : Type} (F : FullTables U) (ts : List Schema.Table) : Prop := ∀ t ∈ ts, ∀ r ∈ F t.table, r.Fits t.columns

theorem kept_place {U : Type} : ∀ {cs : List Schema.Column} {r : FullRow U} {k i p : Nat}, r.Fits cs → (placesFrom k cs)[i]? = some (some p) →
    ∃ v, r.stored i = some v ∧ k ≤ p ∧ r.kept[p - k]? = some v
  | [], _, _, _, _, _, h => by simp [placesFrom] at h
  | c :: cs, [], _, _, _, hf, _ => hf.elim
  | c :: cs, x :: r, k, i, p, hf, h => by
    obtain ⟨h1, h2⟩ := hf
    cases x with
    | inl v =>
      simp only [Sum.isLeft_inl] at h1
      simp only [placesFrom, h1, ↓reduceIte] at h
      cases i with
      | zero => cases h; exact ⟨v, rfl, Nat.le_refl _, by simp [FullRow.kept]⟩
      | succ i =>
        obtain ⟨w, h3, h4, h5⟩ := kept_place (r := r) h2 h
        refine ⟨w, h3, by omega, ?_⟩
        rw [show p - k = (p - (k + 1)) + 1 by omega]
        simpa [FullRow.kept] using h5
    | inr u =>
      simp only [Sum.isLeft_inr] at h1
      simp only [placesFrom, h1, Bool.false_eq_true, ↓reduceIte] at h
      cases i with
      | zero => cases h
      | succ i =>
        obtain ⟨w, h3, h4, h5⟩ := kept_place (r := r) h2 h
        exact ⟨w, h3, h4, h5⟩

theorem kept_length {U : Type} : ∀ {cs : List Schema.Column} {r : FullRow U}, r.Fits cs →
    r.kept.length = (cs.filterMap fun c => (columnType? c).map (c, ·)).length
  | [], [], _ => rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | c :: cs, x :: r, ⟨h1, h2⟩ => by
    have ih := kept_length h2
    cases x with
    | inl v =>
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (h1.trans rfl)
      simpa [FullRow.kept, ht] using ih
    | inr u =>
      have ht : columnType? c = none := by simpa using h1
      rw [List.filterMap_cons, ht]; exact ih

/-- **A column without value semantics is left out without a loss.** -/
theorem FullTables.ok {U : Type} {F : FullTables U} {ts : List Schema.Table} (h : F.Fits ts) (cs : List ContractDecl) :
    GoogleSql.Tree.TablesOk (treeDecls ts cs) F.stored F.kept := by
  intro n l hl ρo _ res hr
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hl
  obtain ⟨_, hr, rfl⟩ := hr
  cases hr
  have hm := h t (List.mem_of_find?_eq_some ht)
  rw [show t.table = n by simpa using List.find?_some ht] at hm
  refine ⟨_, _, rfl, rfl, Each.of_map _ _ fun r hr => ⟨?_, fun i p hp => ?_⟩⟩
  · simpa [layout, modelColumns] using kept_length (hm r hr)
  · obtain ⟨v, h1, -, h2⟩ := kept_place (hm r hr) hp
    exact ⟨v, h1, h2⟩

/-! ## The contracts of the project promise at least what the tree meaning uses -/

theorem ContractDecl.Describes.weaker {d : ContractDecl} {c : GoogleSql.Core.Contract} (h : d.Describes c) : d.contract.Weaker c := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1.symm, fun a ha => ?_, fun a o _ ho => ?_, fun k hk => ⟨h6.trans hk, h2.symm⟩⟩
  · simpa only [GoogleSql.Core.Contract.TypedArgs, ContractDecl.contract, h2, h4] using ha
  · cases o with
    | ok t => exact ⟨by simpa only [GoogleSql.Core.Contract.Shape, ContractDecl.contract, h2, h5] using ho.1, trivial⟩
    | error e => exact ⟨ho.1, trivial⟩

namespace OnCore

variable {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered}

/-- **What is established of the delivered closure holds of the SQL of this run**, as its resolved trees say it.

題名: 渡された形式モデルで成り立つことは、この実行の SQL の解析木が表すパイプラインの、どの実行でも成り立つ

契約がプロジェクトの定数にあるとおりで、外部の処理がその契約に従うとき、形式モデルのどの実行も失敗せず、対象の行が `post` を満たすなら、
解析木の意味で許されるどの実行も失敗せず、対象の行は `post` を満たす。入力テーブルは、値の意味を持たない型の列も含めた、宣言された列の
すべてを持つ。そのような列に何が入っていても、結論は変わらない。

述べていないこと: 解析木の意味で許される実行が存在すること。解析木の意味が GoogleSQL の意味であること。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `cs` — 渡された契約の全体
* `all` — プロジェクトの契約の定数
* `E` — 日付と、外部の処理の答え
* `F` — すべての列を持つ入力テーブル
* `U` — 値の意味を持たない列の値
* `post` — 対象の行について成り立つべきこと
* `res` — 解析木の意味で許される、対象の内容か、エラー -/
theorem step_preserved (h : step sha i = .done format toFile d) {cs : List ContractDecl} (hc : contractsOf sha i = .ok cs)
    {all : List GoogleSql.Core.Contract} (ha : d.ContractsOk all) {E : RunWorld} (hE : E.Conforms (d.decls all).contracts)
    {U : Type} {F : FullTables U} (hF : F.Fits d.inputs) (hf : (d.decls all).Fits F.kept) {post : Table → Prop}
    (H : ∀ E', E.Varies E' → GoogleSql.Core.Closure.Holds E' d.closure d.target F.kept post) {res}
    (hv : GoogleSql.Tree.Pipeline.Ev F.stored (fun n => GoogleSql.Tree.meaning (d.treeDecls cs) (E.at n) n) d.trees d.target res) :
    ∃ t, res = .ok t ∧ post t := by
  refine GoogleSql.Tree.Pipeline.preserved (step_converts h hc) (fun n => (hE n).weaken fun c' hc' => ?_) ?_ (FullTables.ok hF cs) H hv
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc'
    obtain ⟨c, h1, h2⟩ := ha x hx
    exact ⟨c, List.mem_filterMap.2 ⟨x, hx, h1⟩, h2.weaker⟩
  · intro n ts hn
    refine hf n ts ?_
    simpa [GoogleSql.Tree.Decls.core, Delivered.treeDecls, treeDecls, Delivered.decls, layout, Function.comp_def] using hn

end OnCore

end Flowtract.Translate
