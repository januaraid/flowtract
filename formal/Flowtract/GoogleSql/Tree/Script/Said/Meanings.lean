import Flowtract.GoogleSql.Tree.PlainCall
import Flowtract.GoogleSql.Tree.Script.Said.Texts

/-!
# Flowtract.GoogleSql.Tree.Script.Said.Meanings — the meaning of a node compares, and computes a value or an error

What `Said.Settled` and `Said.Texts` ask of a meaning holds for `GoogleSql.Tree.meaning`, whatever the world is: `=` compares (`comparing_meaning`), and the functions and casts that the model has an entry for, and that no
contract of the project declares, have an outcome for all arguments (`settles_meaning`).
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err)

/-- 題名: `=` は、外部の処理として宣言されていなければ、2 つの値を比べた結果を値に持つ

変数:
* `D` — 登録された宣言
* `w` — 世界
* `node` — ノード -/
theorem comparing_meaning {D : Decls} {w : Core.World} {node : String} (hD : ∀ e ∈ D.externs, e.name ≠ "GoogleSQL:$equal") : (meaning D w node).Comparing := by
  intro f t a b hf hs
  have h1 : scalarCallee D f = none := leaf_of (List.all_eq_true.2 fun e he => decide_eq_true (by rw [hf]; exact hD e he))
  have h2 : freshOf f.name = none := by rw [hf]; decide +kernel
  have h3 : typedOf f = none := by
    unfold typedOf
    rw [hf]
    cases f.sig.ret.type.bind (·.sql?) with
    | none => rfl
    | some u => cases (expand f.sig.args []).mapM (·.bind (·.sql?)) <;> rfl
  simp only [meaning, h1, h2]
  refine ⟨.fn .eq, ?_, rfl⟩
  unfold calledFor
  rw [h3, hf, hs]
  rfl

/-- 意味: 関数 `f` が、契約のものでなく、モデルに意味のあるものであること。 -/
def settlesCall (D : Decls) (f : Fn) (ps : List Int) (t : Ty) (n : Nat) : Bool := (scalarCallee D f).isNone && (freshOf f.name).isNone && (calledFor f ps t.sql? n).isSome

/-- 意味: 型 `a` から `t` への CAST に、モデルで意味があること。 -/
def settlesCast (a t : Ty) (s : Bool) : Bool := decide (a = t) || (castOf a t s).isSome

/-- 題名: モデルに意味のある関数と CAST には、どの引数でも、値かエラーがある

変数:
* `D` — 登録された宣言
* `w` — 世界
* `node` — ノード -/
theorem settles_meaning {D : Decls} {w : Core.World} {node : String} : (meaning D w node).Settles (settlesCall D) settlesCast := by
  refine ⟨fun f ps t vs h => ?_, fun a t s v h => ?_⟩
  · simp only [settlesCall, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨op, h3⟩ := Option.isSome_iff_exists.1 h3
    simp only [meaning, h1, h2]
    exact ⟨_, op, h3, rfl⟩
  · simp only [settlesCast, Bool.or_eq_true, decide_eq_true_eq] at h
    simp only [meaning]
    by_cases e : a = t
    · exact ⟨.ok v, by rw [ite_eq_left e]⟩
    · obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (h.resolve_left e)
      exact ⟨_, by rw [ite_eq_right e]; exact ⟨f, hf, rfl⟩⟩

end Flowtract.GoogleSql.Tree.Reference
