import Flowtract.GoogleSql.Tree.Script.Said.Follow
import Flowtract.GoogleSql.Tree.Script.Said.Functions

/-!
# Flowtract.GoogleSql.Tree.Script.Said.Plain — the test of the functions a statement sees

`FunTest.called` is the test for scripts whose functions call no other one. A statement that was read has a definition of its own for every call, which is the written one with other column numbers, and behind them the written definitions.
-/

namespace Flowtract.GoogleSql.Tree.Reference

/-- 意味: 列の番号を、どれも `k` だけ進めた定義。`moveLimit` より後の番号は、ほかの所へ動く。 -/
def moveBy (e : FunDef) (k : Nat) : FunDef := e.renumber (.turn 0 moveLimit (moveLimit + k) (Nat.zero_le _) (Nat.le_add_right ..))
where moveLimit : Nat := 1000000000

/-- 意味: 定義 `d` が、定義 `e` の列の番号を、最初の引数の番号の差だけ進めたものであることの検査。 -/
def alikeB (e d : FunDef) : Bool := (moveBy e (match e.params, d.params with | c :: _, c' :: _ => c'.id - c.id | _, _ => 0)).sameB checkDepth d

theorem alikeB_ok {e d : FunDef} (h : alikeB e d = true) : AlikeDef e d := FunDef.sameB_eq h ▸ .moved _

/-- 意味: 読んだ文の定義 `ds` が、呼び出しごとの定義と、その後ろに並ぶ、見える関数 `F` からなることの検査。呼び出しごとの定義は、どれも、`F` の中の、呼ばれる関数の定義の、列の番号を進めただけのものである。 -/
def callsB (ds F : List (String × FunDef)) : Bool :=
  sameAll (samePair sameAs (FunDef.sameB checkDepth)) (ds.drop (ds.length - F.length)) F &&
    (ds.take (ds.length - F.length)).all fun k => decide (calledOwn k.1 ≠ k.1) && (F.find? fun x => answersTo x.1 k.1).any fun y => alikeB y.2 k.2

theorem callsB_ok {ds F : List (String × FunDef)} (h : callsB ds F = true) : SameDefs F ds := by
  simp only [callsB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have e := sameAll_eq (samePair_eq sameAs_eq fun _ _ => FunDef.sameB_eq) h1
  have e' : ds = ds.take (ds.length - F.length) ++ F := by conv => lhs; rw [← List.take_append_drop (ds.length - F.length) ds, e]
  generalize ds.take (ds.length - F.length) = ks at e' h2
  subst e'
  intro f
  unfold definition
  by_cases hc : f.variable? = none ∧ f.name ∉ lazyNames ∧ calledPrefix.toList.isPrefixOf f.name.toList = true
  rotate_left
  · rw [ite_eq_right hc, ite_eq_right hc]; trivial
  rw [ite_eq_left hc, ite_eq_left hc, List.find?_append]
  cases hk : ks.find? fun x => answersTo x.1 f.name with
  | none =>
    rw [Option.none_or]
    cases F.find? fun x => answersTo x.1 f.name with
    | none => trivial
    | some y => exact .same
  | some k =>
    obtain ⟨h3, h4⟩ := h2 k (List.mem_of_find?_eq_some hk)
    have ha := List.find?_some hk
    simp only [answersTo, Bool.or_eq_true, beq_iff_eq] at ha
    have hf : k.1 = f.name := ha.resolve_right fun hx => h3 (by rw [hx, calledOwn_twice])
    rw [hf] at h4
    obtain ⟨y, h5, h6⟩ := (Option.any_eq_true _ _).1 h4
    rw [h5]
    exact alikeB_ok h6

/-- 意味: 読んだ文の定義が、見える関数の書かれた定義と、その呼び出しごとの写しからなり（`callsB`）、どの本体も、ほかの関数を呼ばないことの検査。 -/
def FunTest.called : FunTest where
  test ds F := callsB ds F && F.all fun x => outsideB F x.2.body
  ok {τ Γ} h hV := by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    refine .calls hV (fun f d hd => ?_) (callsB_ok h1)
    obtain ⟨x, hx, h3⟩ := definition_mem hd
    have h4 : x.2 = d := by
      unfold definition at h3
      split at h3
      · simp only [List.find?] at h3
        split at h3 <;> simp_all
      · cases h3
    exact h4 ▸ outsideB_meets _ (List.all_eq_true.1 h2 _ hx)

end Flowtract.GoogleSql.Tree.Reference
