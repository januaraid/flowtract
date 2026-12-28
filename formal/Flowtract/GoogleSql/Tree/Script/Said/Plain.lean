import Flowtract.GoogleSql.Tree.Script.Said.Follow
import Flowtract.GoogleSql.Tree.Script.Said.Functions

/-!
# Flowtract.GoogleSql.Tree.Script.Said.Plain — the test of the functions a statement sees

`FunTest.plain` is the test for scripts whose functions call no other one: the statement that was read sees the written definitions themselves.
-/

namespace Flowtract.GoogleSql.Tree.Reference

/-- 意味: 読んだ文の定義が、見える関数の書かれた定義そのもので、どの本体も、ほかの関数を呼ばないことの検査。 -/
def FunTest.plain : FunTest where
  test ds F := sameAll (samePair sameAs (FunDef.sameB checkDepth)) ds F && F.all fun x => outsideB F x.2.body
  ok {τ Γ} h hV := by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    refine .flat hV (sameAll_eq (samePair_eq sameAs_eq fun _ _ => FunDef.sameB_eq) h1) fun f d hd => ?_
    obtain ⟨x, hx, h3⟩ := definition_mem hd
    have h4 : x.2 = d := by
      unfold definition at h3
      split at h3
      · simp only [List.find?] at h3
        split at h3 <;> simp_all
      · cases h3
    exact h4 ▸ outsideB_meets _ (List.all_eq_true.1 h2 _ hx)

end Flowtract.GoogleSql.Tree.Reference
