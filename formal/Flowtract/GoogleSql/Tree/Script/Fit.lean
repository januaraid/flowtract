import Flowtract.GoogleSql.Tree.Mean
import Flowtract.GoogleSql.Tree.Script.Limits

/-!
# Flowtract.GoogleSql.Tree.Script.Fit — the real functions fit the translation of scripts

`Helpers` says what the translation needs of the functions it writes into its queries. Here it is shown for `meaning`, the
functions with which the queries of a pipeline are read.
-/

namespace Flowtract.GoogleSql.Tree

open Build

/-- 意味: スクリプトの翻訳が、自分で書き加える関数の名前。 -/
def helperNames : List String :=
  ["GoogleSQL:row_number", "GoogleSQL:$is_null", "GoogleSQL:$greater", "GoogleSQL:length", "GoogleSQL:if", "GoogleSQL:$case_with_value"]

/-- 題名: スクリプトの翻訳が使う関数は、外部の処理として宣言されていなければ、GoogleSQL の意味を持つ

変数:
* `D` — 宣言
* `w` — 世界
* `n` — ノードの名前 -/
theorem helpers_meaning {D : Decls} {w : Core.World} {n : String} (hD : ∀ e ∈ D.externs, e.name ∉ helperNames) : Helpers (meaning D w n) := by
  have ext : ∀ {m}, m ∈ helperNames → ∀ c k, D.extern? m c k = none := fun {m} hm c k => by
    rw [Decls.extern?, Decls.registered?, Option.map_eq_none_iff, List.find?_eq_none]
    intro e he h
    exact hD e he ((of_decide_eq_true h).1 ▸ hm)
  have callee : ∀ {m}, m ∈ helperNames → scalarCallee D (fn m) = none := fun {m} hm => by
    rw [scalarCallee]
    show (D.extern? m 0).bind _ = none
    rw [ext hm]; rfl
  have scalar : ∀ {m} {op : Op}, m ∈ helperNames → freshOf m = none → (∀ t k, calledOp m [] false t k = some op) → ∀ t vs res,
      (meaning D w n).scalar (fn m) [] t vs res ↔ res = op.value w.env vs := fun {m op} hm hf ho t vs res => by
    simp only [meaning, callee hm]
    rw [show (fn m).name = m from rfl, show (fn m).safe = false from rfl, hf]
    simp only [ho, Option.some.injEq, exists_eq_left']
  refine ⟨fun s res hs => ?_, ?_, fun t v res => ?_, fun t a b res => ?_, fun t b res => ?_, fun t v res => ?_, ?_, ?_⟩
  · have h0 : ∀ v, (Core.PosFn.rowNumber.run v s).Out res ↔
        if Core.InInt64 (s.row + 1 : Nat) then res = .ok (some (.int (s.row + 1 : Nat))) else res = .error (.size .rowNumber) := fun v => by
      rw [Core.PosFn.run, hs, ite_eq_left (show Core.PosFn.rowNumber.fits [] = true from rfl)]
      show (Core.sizeDen .rowNumber (s.row + 1)).Out res ↔ _
      unfold Core.sizeDen
      split <;> simp [Core.EDen.Out, Core.EDen.pure]
    rw [← h0 none]
    constructor
    · rintro ⟨-, p, v, hp, h⟩
      cases hp
      exact ((h0 v).trans (h0 none).symm).1 h
    · exact fun h => ⟨ext (by decide) _ _, .rowNumber, none, rfl, h⟩
  · rintro t rows res ⟨s, sh, f, -, ⟨c, hc, -⟩, -⟩
    rw [show (fn "GoogleSQL:row_number").name = "GoogleSQL:row_number" from rfl, ext (by decide)] at hc
    cases hc
  · exact (scalar (m := "GoogleSQL:$is_null") (op := .fn .isNull) (by decide) rfl (fun _ _ => rfl) t [v] res).trans (by cases v <;> exact Iff.rfl)
  · exact (scalar (m := "GoogleSQL:$greater") (op := .greater true) (by decide) rfl (fun _ _ => rfl) t _ res).trans Iff.rfl
  · exact (scalar (m := "GoogleSQL:$greater") (op := .greater true) (by decide) rfl (fun _ _ => rfl) t _ res).trans Iff.rfl
  · exact (scalar (m := "GoogleSQL:length") (op := .fn .length) (by decide) rfl (fun _ _ => rfl) t _ res).trans (by rw [show (Op.fn .length).value w.env [v] = lengthOf v by cases v with | none => rfl | some d => cases d <;> rfl])
  · rintro m ps rs res hm ⟨-, -, op, ho, he⟩
    obtain ⟨o, h1, h2⟩ := Option.bind_eq_some_iff.1 ho
    cases h2
    have hp : ps ∈ partsOf m := mem_partsOf.2 (by rw [show opOf m ps = some op from h1]; rfl)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · rw [show partsOf "GoogleSQL:$is_null" = [[]] by decide +kernel, List.mem_singleton] at hp; subst hp; cases h1; exact he
    · rw [show partsOf "GoogleSQL:$greater" = [[]] by decide +kernel, List.mem_singleton] at hp; subst hp; cases h1; exact he
    · rw [show partsOf "GoogleSQL:length" = [[]] by decide +kernel, List.mem_singleton] at hp; subst hp; cases h1; exact he
  · rintro m hm ⟨-, h⟩
    rw [callee (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; simp only [helperNames, List.mem_cons]; rcases hm with h | h | h | h | h <;> simp [h])] at h
    cases h

end Flowtract.GoogleSql.Tree
