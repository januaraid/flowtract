import GModel.Typing

/-!
# P7. A user-defined function nobody has formalized

`SELECT id, mask(mail) FROM users`. The function `mask` is uninterpreted: it is a parameter
of the run (`World.udf`). What the requirement needs of it are premises, stated in Lean like
any other: it never fails, and it never returns its argument.
-/

namespace Cases.MaskedMail

open GModel

def query : Rel := .project [.col 0, .call (.udf "mask") [.col 1]] (.table "users")

/-- The premises about `mask`: to be confirmed outside, reported like every assumption. -/
def MaskPremise (w : World) : Prop :=
  ∀ v, ∃ m, w.udf "mask" [v] = .ok m ∧ (v ≠ .null → m ≠ v)

/-- No row carries the mail address of its user. -/
def Post (users out : Table) : Prop :=
  out.length = users.length ∧ ∀ r ∈ out, ∃ u ∈ users, r[0]? = u[0]? ∧ (u[1]? ≠ some .null → r[1]? ≠ u[1]?)

-- begin proof
theorem verified (w : World) (hm : MaskPremise w) (db : Database) (users : Table) (hdb : db "users" = some users)
    (hw : ∀ u ∈ users, u.length = 2) : Verified w query db (Post users) := by
  refine Rel.verified (fun s t h => ?_) fun ch => ?_
  · rintro ⟨h1, h2⟩; exact ⟨h.length_eq ▸ h1, fun r hr => h2 r (h.mem_iff.2 hr)⟩
  have hrow : ∀ u ∈ users, ∃ a b m, u = [a, b] ∧ w.udf "mask" [b] = .ok m ∧ (b ≠ .null → m ≠ b) := by
    intro u hu
    have := hw u hu
    rcases u with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at this
    obtain ⟨m, h⟩ := hm b
    exact ⟨a, b, m, rfl, h⟩
  simp only [Rel.run, query, Rel.den, hdb, Den.project, List.nil_append, Den.reach_leaf, errsOnAll_nil]
  refine ⟨fun f hf u hu => ?_, by simp, fun r hr => ?_⟩
  · obtain ⟨a, b, m, rfl, h, -⟩ := hrow u hu
    simp at hf
    rcases hf with rfl | rfl <;> simp [Expr.den, Expr.denList, EDen.call, EDen.ofRes, EDen.pure, Fn.app, h]
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hr
    obtain ⟨a, b, m, rfl, h, hne⟩ := hrow u hu
    exact ⟨_, hu, by simp [valsOf, Expr.den, EDen.pure], by
      simpa [valsOf, Expr.den, Expr.denList, EDen.call, EDen.ofRes, EDen.pure, Fn.app, h] using hne⟩
-- end proof

/-- Without the premise the statement is refuted, by a function that returns its argument. -/
theorem without_premise : ∃ w db users, ¬ Verified w query db (Post users) :=
  ⟨⟨0, fun _ vs => .ok (vs.headD .null)⟩, fun _ => some [[.int 1, .str "a@example.com"]], [[.int 1, .str "a@example.com"]],
    Rel.refuted .id (by decide) (by unfold Post; decide)⟩

end Cases.MaskedMail
