import Bridge.Present
import GModel.Early

/-!
# The present query as a leaf under new operators

One way to widen the range keeps the present `Query` with its present meaning — the permitted
results, as a relation — and puts new operators above it. The meaning of a leaf is then a set
of tables. That is not enough for the conservative rule: the rows a WHERE dropped are gone.
`leaf_forgets` gives two inputs between which the present meaning of
`SELECT x FROM t WHERE NOT x = 0` shows no difference, while a division above it may fail for
one of them only. So a leaf has to hand over more than its permitted results: for example it
is read by the new core (`rel`), and `present_iff` relates the two readings.
-/

namespace Bridge.Leaf

open Flowtract.GoogleSql

def col0 : Expr := .col 0
/-- `SELECT x FROM t WHERE NOT x = 0` in the present model. -/
def query : Query :=
  { source := "t", select := [col0]
    filter := .call ⟨"$not", false⟩ ⟨[.bool], .bool⟩
      [.call ⟨"$equal", false⟩ ⟨[.int64, .int64], .bool⟩ [col0, .lit .int64 (Value.int 0)]] }
def filter' : GE := .call .not [.call .eq [.col 0, .lit (.int 0)]]
/-- The same query in the new core. -/
def leaf : GModel.Rel := rel "t" filter' [.col 0]
/-- `DIV(100, x)` above it. -/
def above : GModel.Rel := .project [.call .div [.lit (.int 100), .col 0]] leaf

def db (rows : Table) : Database := fun n => if n = "t" then some rows else none
def withZero : Database := db [[Value.int 0], [Value.int 5]]
def withoutZero : Database := db [[Value.int 5]]

/-- The present meaning says the same about both inputs: no failure, and only the row 5. -/
theorem same_meaning (c : Ctx) {d : Database} (h : d = withZero ∨ d = withoutZero) :
    PresentVerified ⟨Registry.core, c⟩ query d fun t => (ofTable t).Perm [[.int 5]] := by
  have hc : Emb [.int64] col0 (.col 0) .int64 := .col rfl
  have hl : Emb [.int64] (.lit .int64 (Value.int 0)) (.lit (.int 0)) .int64 :=
    .lit (fun _ h => by cases h; trivial)
  refine (present_iff c ⟨0, fun _ _ => .error .raised⟩ (s := [.int64]) (.not (.equalInt hc hl)) (.cons hc .nil)
    ?_ (fun _ _ hp h => hp.symm.trans h)).2 ?_
  · rcases h with rfl | rfl <;>
    · intro t ht r hr
      cases ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      have typed (i : Int) (hi : Value.HasType (Value.int i) .int64) : Row.HasSchema [Value.int i] [.int64] := by
        intro k ty hk
        cases k with
        | zero => cases hk; exact ⟨_, rfl, hi⟩
        | succ k => simp at hk
      first
        | (rcases hr with rfl | rfl <;> exact typed _ (by decide))
        | (subst hr; exact typed _ (by decide))
  · refine GModel.Rel.verified (fun _ _ hp h => hp.symm.trans h) fun ch => ?_
    rcases h with rfl | rfl <;> exact ⟨rfl, .refl _⟩

/-- Above the leaf the two inputs differ. -/
theorem leaf_forgets (w : GModel.World) :
    above.Sem w (ofDb withZero) .failure ∧ ¬ above.Sem w (ofDb withoutZero) .failure :=
  ⟨⟨.id, fun h => nomatch (show [GModel.Err.divByZero] = [] from h)⟩, fun ⟨_, h⟩ => h rfl⟩

end Bridge.Leaf
