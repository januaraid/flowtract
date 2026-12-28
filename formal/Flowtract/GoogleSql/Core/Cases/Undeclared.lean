import Flowtract.GoogleSql.Core.Lemmas

/-!
# Flowtract.GoogleSql.Core.Cases.Undeclared — what a contract does not say cannot be used

1. **Equal results for equal arguments.** `SELECT f(x), f(x) FROM t`: that both columns agree
   is refuted under a contract without the clause `same` and proved under the same contract
   with it.
2. **The order of the rows.** A clause that looks at the first argument row of an aggregate does
   not fix which row that is: the engine chooses it.
-/

namespace Flowtract.GoogleSql.Core.Cases.Undeclared

def f : Callee := { fn := "f" }

/-- Returns some INT64 or NULL and never fails; nothing else is said. -/
def plain : Contract := { callee := f, form := .scalar [.int64] .int64, fails := Clause.never }
/-- The same, and equal arguments give equal results within a statement. -/
def stable : Contract := { plain with same := some ⟨.statement, none⟩ }

def decls (c : Contract) : Decls := { tables := fun n => if n = "t" then some [.int64] else none, contracts := [c] }
abbrev query : Rel := .call f [] [.col 0] (.call f [] [.col 0] (.scan "t"))
def nodes : Closure := [("twice", .table query [.int64, .int64, .int64])]

/-- 題名: 同じ引数で呼んだ 2 つの列は、どの行でも等しい -/
def Agree (_ : RunWorld) (_ : Database) (out : Table) : Prop := ∀ r ∈ out, r[1]? = r[2]?

/-- One row, `x = 1`. -/
def oneRow : Database := fun n => if n = "t" then some [[Value.int 1]] else none

theorem oneRow_fits (c : Contract) : (decls c).Fits oneRow := fun n ts h => by
  simp only [decls] at h
  split at h <;> cases h
  rename_i e; subst e
  exact ⟨_, rfl, by decide⟩

/-- The inner call gives 1, the outer 0: they stand at different places. -/
def world : RunWorld := ⟨fun _ => .ofDay 0 (by decide), .plain, fun s _ _ => .ok [[Value.int (if s.place.length = 2 then 0 else 1)]], fun _ => .plain⟩

theorem conforms : world.Conforms [plain] := by
  intro n c hc
  cases List.mem_singleton.1 hc
  refine ⟨fun s a _ => ⟨⟨fun r hr => ?_, rfl⟩, trivial⟩, nofun, nofun⟩
  rw [List.mem_singleton.1 hr]
  refine ⟨Datum.optHasType_iff.2 fun d hd => ?_, trivial⟩
  cases hd
  show InInt64 _
  split <;> decide

/-- 題名: 同じ引数に同じ結果を返すと約束しない契約のもとでは、同じ引数で呼んだ 2 つの列が等しいとは言えない

**Without the clause the two calls may differ.** -/
theorem agree_refuted : ¬ Closure.Goal (decls plain) (fun _ => []) nodes "twice" (fun _ _ => True) Agree :=
  Closure.Goal.refuted world oneRow (fun _ => {}) conforms (oneRow_fits _) (fun _ _ _ i hi => nomatch hi) trivial (by decide)
    (.inr ⟨by decide, fun h => absurd (h [Value.int 1, Value.int 1, Value.int 0] (by decide)) (by decide)⟩)

/-- 題名: 同じ引数に同じ結果を返すと約束する契約のもとでは、同じ引数で呼んだ 2 つの列は等しい

**With it they agree**, for every table. -/
theorem agree : Closure.Goal (decls stable) (fun _ => []) nodes "twice" (fun _ _ => True) Agree := by
  refine Closure.Goal.single (ts := [.int64, .int64, .int64]) (plan := query) (by decide) rfl fun E db hE hf _ _ ch => ?_
  obtain ⟨t, ht, hty⟩ := hf.typed "t" _ rfl
  constructor
  · refine ⟨⟨trivial, exprsSafe_static (by decide), ?_⟩, exprsSafe_static (by decide), ?_⟩ <;>
      (intro c hc; cases hc; exact fun _ _ _ _ h => h)
  · intro he out hp r hr
    obtain ⟨he, v, hv, h1⟩ := Rel.call_rows (o := []) he
    obtain ⟨-, u, hu, h2⟩ := Rel.call_rows (o := []) he
    have hs := Rel.scan_rows (w := E.at "twice") (ch := (ch.kid 0).kid 0) (s := ((Site.at (.top "twice") 0).at 0))
      (out := Row.full []) ht
    have hr := hp.mem_iff.2 hr
    rw [h1] at hr
    obtain ⟨⟨y, i⟩, hy, rfl⟩ := List.mem_map.1 hr
    have hy' := List.fst_mem_of_mem_zipIdx hy
    rw [h2] at hy'
    obtain ⟨⟨x, j⟩, hx, rfl⟩ := List.mem_map.1 hy'
    have h3 := hv _ hy
    have h4 := hu _ hx
    have hx' := hs.mem_iff.1 (List.fst_mem_of_mem_zipIdx hx)
    match x, hty x hx' with
    | [a], hta =>
      have targs : stable.TypedArgs ⟨[], [[a]]⟩ := ⟨trivial, fun r hr => List.mem_singleton.1 hr ▸ hta, fun _ => rfl⟩
      have := (hE "twice" stable List.mem_cons_self).same _ rfl ((Site.at (.top "twice") 1).at i)
        (((Site.at (.top "twice") 0).at 1).at j) _ _ _ _ rfl targs targs (stable.alike_refl _ _) h3 h4
      have := List.perm_singleton.1 this
      simp only [List.cons.injEq, and_true] at this
      simp [this]

/-! ## The order of the rows -/

def g : Callee := { fn := "g" }
/-- "Fails only if the first row is NULL." -/
def first : Contract := { callee := g, form := .aggregate [.int64] .int64, fails := fun a => a.rows.head? = some [none] }
def summary : Closure := [("summary", .table (.agg [] [⟨.ext g [], [.col 0]⟩] (.scan "t")) [.int64])]
/-- The NULL is listed second. -/
def nullSecond : Database := fun n => if n = "t" then some [[Value.int 1], [none]] else none
def strict : RunWorld := ⟨fun _ => .ofDay 0 (by decide), .plain, fun _ _ a =>
  if a.rows.head? = some [none] then .error .external else .ok [[none]], fun _ => .plain⟩
def reversed : Choice := .node { order := fun _ => { run := List.reverse, perm := List.reverse_perm } } fun _ => .plain

/-- **The listing of a table does not say which row comes first**: also for a table that lists
the NULL second the call may fail. -/
theorem first_refuted (post : RunWorld → Database → Table → Prop) :
    ¬ Closure.Goal (decls first) (fun _ => []) summary "summary" (fun _ db => db = nullSecond) post := by
  refine Closure.Goal.refuted strict nullSecond (fun _ => { choice := reversed }) ?_ (fun n ts h => ?_)
    (fun _ _ _ i hi => nomatch hi) rfl (by decide) (.inl (by decide))
  · intro n c hc
    cases List.mem_singleton.1 hc
    refine ⟨fun s a _ => ?_, nofun, nofun⟩
    simp only [RunWorld.at, strict]
    split
    · exact ⟨rfl, ‹_›⟩
    · exact ⟨⟨fun r hr => List.mem_singleton.1 hr ▸ ⟨trivial, trivial⟩, rfl⟩, trivial⟩
  · simp only [decls] at h
    split at h <;> cases h
    rename_i e; subst e
    exact ⟨_, rfl, by decide⟩

end Flowtract.GoogleSql.Core.Cases.Undeclared
