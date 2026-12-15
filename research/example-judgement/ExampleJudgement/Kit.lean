import ExampleJudgement.Core
import Flowtract.Verify.Counterexample

/-!
# ExampleJudgement.Kit — what makes a requirement system judgeable by computation

Research prototype of E5-A. Not part of the formal specification of Flowtract.

* `Allowed` — the output tables a list of requirement statements permits for an input:
  every statement holds, and every row has exactly the columns the statement declares,
  with values of their types. The SQL does not occur in it.
* `Premises` — every declared input table exists with rows of exactly the width and the
  types of the value model, and the stated assumptions hold. It is
  `Flowtract.Verify.Admissible` without the SQL, together with the exact width of the rows
  (`premises_iff_admissible`); a row with more values than the value model is outside the
  premises, as it is for the data of a counterexample in the product.
* `Judgeable`, `Bounded` — what an author (or a combinator, proved once) supplies for a
  statement so that verdicts can be computed: a Boolean check proved equivalent to the
  statement, that the statement does not observe the order of rows, and optionally a bag
  that contains every permitted output.
* `Stmt.everyRow`, `Stmt.atMost`, `Stmt.atLeast` — three combinators with these proofs.
* `Claim` — a candidate result as data.
* `judge` — the verdict for a system kit, an input and a claim, with `judge_sound`.
-/

namespace ExampleJudgement

open Flowtract Flowtract.Sql Flowtract.Verify

/-! ## Shape of an output table -/

/-- Every row has exactly the columns of the schema, with values of their types. -/
def Shaped (cols : Schema) (t : Table) : Prop :=
  ∀ r ∈ t, r.length = cols.length ∧ rowHasSchemaB r cols = true

def shapedB (cols : Schema) (t : Table) : Bool :=
  t.all fun r => decide (r.length = cols.length) && rowHasSchemaB r cols

theorem shapedB_iff (cols : Schema) (t : Table) : shapedB cols t = true ↔ Shaped cols t := by
  simp [shapedB, Shaped, List.all_eq_true]

theorem Shaped.perm {cols : Schema} {t u : Table} (h : t.Perm u) (ht : Shaped cols t) :
    Shaped cols u := fun r hr => ht r (h.mem_iff.2 hr)

/-! ## What a specification permits, and its premises -/

/-- **The output tables a list of statements permits for an input.** -/
def Allowed (stmts : List ReqDef) (db : Database) (t : Table) : Prop :=
  ∀ rd ∈ stmts, Shaped rd.columns t ∧ rd.post db t

/-- **An input table of a concrete example conforms to its declaration**: the table exists,
and every row has exactly the columns of the value model, each with a value of its type.

The schema premise of the proof goals (`schemaAssumption`, `inputsConform`) asks for a
value of the declared type at every position of the value model and does not exclude a row
with further values. Such a row is the view of no table with the declared columns, so it is
not accepted as an input example; this is the width the product requires of the data of a
counterexample (`Flowtract.Verify.Counterexample.Exact`). -/
def ExactSchema (t : Schema.Table) (db : Database) : Prop :=
  ∃ rows, db t.table = some rows ∧
    ∀ r ∈ rows, r.length = t.modelSchema.length ∧ Row.HasSchema r t.modelSchema

/-- **The premises of a system on an input example**: every declared input table exists
with rows of exactly the declared width and types (`ExactSchema`), and the stated
assumptions hold. -/
def Premises (decl : List Schema.Table) (as : List AssumptionDef) (db : Database) : Prop :=
  (∀ t ∈ decl, ExactSchema t db) ∧ ∀ a ∈ as, a.holds db

theorem schemaAssumption_holds_iff (t : Schema.Table) (db : Database) :
    (schemaAssumption t).holds db ↔
      ∃ rows, db t.table = some rows ∧ ∀ r ∈ rows, Row.HasSchema r t.modelSchema := by
  simp [AssumptionDef.holds, schemaAssumption, restrictTo]

/-- The width of every row of every declared input table is that of the value model. -/
def ExactWidth (decl : List Schema.Table) (db : Database) : Prop :=
  ∀ t ∈ decl, ∀ rows, db t.table = some rows → ∀ r ∈ rows, r.length = t.modelSchema.length

/-- **The premises are the admissible inputs of the proof goals whose rows have exactly the
width of the value model**, for a model with these declared inputs; the nodes (the SQL) of
the model do not occur. -/
theorem premises_iff_admissible (m : Model) (as : List AssumptionDef) (db : Database) :
    Premises m.inputs as db ↔ Admissible m as db ∧ ExactWidth m.inputs db := by
  constructor
  · rintro ⟨hs, ha⟩
    refine ⟨⟨fun t ht => ?_, ha⟩, fun t ht rows hdb r hr => ?_⟩
    · obtain ⟨rows, hdb, h⟩ := hs t ht
      exact (schemaAssumption_holds_iff t db).2 ⟨rows, hdb, fun r hr => (h r hr).2⟩
    · obtain ⟨rows', hdb', h⟩ := hs t ht
      rw [hdb] at hdb'
      cases hdb'
      exact (h r hr).1
  · rintro ⟨⟨hs, ha⟩, hw⟩
    refine ⟨fun t ht => ?_, ha⟩
    obtain ⟨rows, hdb, h⟩ := (schemaAssumption_holds_iff t db).1 (hs t ht)
    exact ⟨rows, hdb, fun r hr => ⟨hw t ht rows hdb r hr, h r hr⟩⟩

/-- Every input within the premises is an input the proof goals speak of. -/
theorem Premises.admissible {m : Model} {as : List AssumptionDef} {db : Database}
    (h : Premises m.inputs as db) : Admissible m as db :=
  ((premises_iff_admissible m as db).1 h).1

/-! ## Deciding the schema premise -/

/-- The Boolean check of the product is exactly: the width of the schema, and a value of
its type at every position. -/
theorem rowHasSchemaB_iff : ∀ {r : Row} {s : Schema},
    rowHasSchemaB r s = true ↔ r.length = s.length ∧ Row.HasSchema r s
  | [], [] => by simp [rowHasSchemaB, Row.HasSchema]
  | _ :: _, [] => by simp [rowHasSchemaB]
  | [], _ :: _ => by simp [rowHasSchemaB]
  | v :: r, t :: s => by
    simp only [rowHasSchemaB, Bool.and_eq_true, decide_eq_true_eq, rowHasSchemaB_iff (r := r),
      List.length_cons, Nat.add_right_cancel_iff]
    constructor
    · rintro ⟨hv, hl, h⟩
      refine ⟨hl, fun i t' hi => ?_⟩
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        exact ⟨v, rfl, hv⟩
      | succ j =>
        simp only [List.getElem?_cons_succ] at hi ⊢
        exact h j t' hi
    · rintro ⟨hl, h⟩
      refine ⟨?_, hl, fun i t' hi => ?_⟩
      · obtain ⟨v', hv', ht⟩ := h 0 t rfl
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hv'
        exact hv' ▸ ht
      · have := h (i + 1) t' (by simpa using hi)
        simpa using this

def schemaB (t : Schema.Table) (db : Database) : Bool :=
  match db t.table with
  | some rows => rows.all fun r => rowHasSchemaB r t.modelSchema
  | none => false

theorem schemaB_iff (t : Schema.Table) (db : Database) :
    schemaB t db = true ↔ ExactSchema t db := by
  simp only [schemaB, ExactSchema]
  cases hdb : db t.table with
  | none => simp
  | some rows =>
    simp only [List.all_eq_true, Option.some.injEq, exists_eq_left', rowHasSchemaB_iff]

/-! ## What is supplied per statement and per assumption -/

/-- A Boolean check equivalent to the statement, and the statement does not observe the
order of the rows of the output. -/
structure Judgeable (post : Database → Table → Prop) where
  check : Database → Table → Bool
  check_iff : ∀ db t, check db t = true ↔ post db t
  perm : ∀ db t u, t.Perm u → post db t → post db u

/-- A bag that contains, row by row, every output the statement permits. -/
structure Bounded (post : Database → Table → Prop) where
  upper : Database → Table
  le : ∀ db t, post db t → ∀ r : Row, t.count r ≤ (upper db).count r

/-- A statement with what is needed to judge it. -/
structure JStmt where
  id : String
  rd : ReqDef
  j : Judgeable rd.post
  bound : Option (Bounded rd.post) := none

/-- An assumption with a Boolean check equivalent to it. -/
structure JAsm where
  id : String
  a : AssumptionDef
  check : Database → Bool
  check_iff : ∀ db, check db = true ↔ a.holds db

def allowedB (js : List JStmt) (db : Database) (t : Table) : Bool :=
  js.all fun j => shapedB j.rd.columns t && j.j.check db t

theorem allowedB_iff (js : List JStmt) (db : Database) (t : Table) :
    allowedB js db t = true ↔ Allowed (js.map (·.rd)) db t := by
  simp only [allowedB, Allowed, List.all_eq_true, Bool.and_eq_true, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, shapedB_iff]
  exact ⟨fun h j hj => ⟨(h j hj).1, (j.j.check_iff db t).1 (h j hj).2⟩,
    fun h j hj => ⟨(h j hj).1, (j.j.check_iff db t).2 (h j hj).2⟩⟩

theorem allowed_perm (js : List JStmt) (db : Database) (t u : Table) (h : t.Perm u)
    (ht : Allowed (js.map (·.rd)) db t) : Allowed (js.map (·.rd)) db u := by
  intro rd hrd
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hrd
  exact ⟨(ht _ hrd).1.perm h, j.j.perm db t u h (ht _ hrd).2⟩

/-- The identifiers of the statements a table violates (shape or statement). -/
def violated (js : List JStmt) (db : Database) (t : Table) : List String :=
  (js.filter fun j => !(shapedB j.rd.columns t && j.j.check db t)).map (·.id)

/-- A bag bound of the whole system: that of the first statement that has one. -/
def boundOf : (js : List JStmt) →
    Option { U : Database → Table //
      ∀ db t, Allowed (js.map (·.rd)) db t → ∀ r : Row, t.count r ≤ (U db).count r }
  | [] => none
  | j :: js =>
    match j.bound with
    | some b => some ⟨b.upper, fun db t h => b.le db t (h j.rd (by simp)).2⟩
    | none =>
      match boundOf js with
      | some ⟨U, hU⟩ => some ⟨U, fun db t h => hU db t fun rd hrd => h rd (by simp [hrd])⟩
      | none => none

def premB (decl : List Schema.Table) (jas : List JAsm) (db : Database) : Bool :=
  decl.all (fun t => schemaB t db) && jas.all (fun a => a.check db)

theorem premB_iff (decl : List Schema.Table) (jas : List JAsm) (db : Database) :
    premB decl jas db = true ↔ Premises decl (jas.map (·.a)) db := by
  simp only [premB, Premises, Bool.and_eq_true, List.all_eq_true, schemaB_iff, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact ⟨fun h => ⟨h.1, fun a ha => (a.check_iff db).1 (h.2 a ha)⟩,
    fun h => ⟨h.1, fun a ha => (a.check_iff db).2 (h.2 a ha)⟩⟩

/-! ## Three statement combinators, judgeable once and for all -/

namespace Stmt

/-- Every row of the output satisfies `φ`. -/
def everyRow (φ : Row → Prop) : Database → Table → Prop :=
  fun _ output => ∀ row ∈ output, φ row

/-- The input table `src` exists, and every row occurs in the output at most as often as
in `f` of it. -/
def atMost (src : String) (f : Table → Table) : Database → Table → Prop :=
  fun db output => ∃ input, db src = some input ∧
    ∀ row : Row, output.count row ≤ (f input).count row

/-- The input table `src` exists, and every row occurs in the output at least as often as
in `f` of it. -/
def atLeast (src : String) (f : Table → Table) : Database → Table → Prop :=
  fun db output => ∃ input, db src = some input ∧
    ∀ row : Row, (f input).count row ≤ output.count row

def everyRowJ (φ : Row → Prop) [DecidablePred φ] : Judgeable (everyRow φ) where
  check := fun _ output => output.all fun row => decide (φ row)
  check_iff := fun _ t => by simp [everyRow, List.all_eq_true]
  perm := fun _ _ _ h ht row hrow => ht row (h.mem_iff.2 hrow)

theorem count_le_iff_of_mem (t u : Table) :
    (∀ row : Row, t.count row ≤ u.count row) ↔ ∀ row ∈ t, t.count row ≤ u.count row :=
  ⟨fun h row _ => h row, fun h row => by
    by_cases hm : row ∈ t
    · exact h row hm
    · rw [List.count_eq_zero.2 hm]; exact Nat.zero_le _⟩

def atMostJ (src : String) (f : Table → Table) : Judgeable (atMost src f) where
  check := fun db output =>
    match db src with
    | some input => output.all fun row => decide (output.count row ≤ (f input).count row)
    | none => false
  check_iff := fun db t => by
    simp only [atMost]
    cases hdb : db src with
    | none => simp
    | some input =>
      simp only [Option.some.injEq, exists_eq_left', List.all_eq_true, decide_eq_true_eq]
      exact (count_le_iff_of_mem t (f input)).symm
  perm := fun db t u h ⟨input, hin, hle⟩ => ⟨input, hin, fun row => h.count_eq row ▸ hle row⟩

def atMostB (src : String) (f : Table → Table) : Bounded (atMost src f) where
  upper := fun db => match db src with | some input => f input | none => []
  le := fun db t ⟨input, hin, hle⟩ row => by simp only [hin]; exact hle row

def atLeastJ (src : String) (f : Table → Table) : Judgeable (atLeast src f) where
  check := fun db output =>
    match db src with
    | some input => (f input).all fun row => decide ((f input).count row ≤ output.count row)
    | none => false
  check_iff := fun db t => by
    simp only [atLeast]
    cases hdb : db src with
    | none => simp
    | some input =>
      simp only [Option.some.injEq, exists_eq_left', List.all_eq_true, decide_eq_true_eq]
      exact (count_le_iff_of_mem (f input) t).symm
  perm := fun db t u h ⟨input, hin, hle⟩ => ⟨input, hin, fun row => h.count_eq row ▸ hle row⟩

end Stmt

/-! ## Candidate results, as data -/

/-- A candidate result: a property of the output table, written as data. -/
inductive Claim where
  /-- The row is in the output. -/
  | contains (row : Row)
  /-- The row occurs in the output exactly `k` times. -/
  | count (row : Row) (k : Nat)
  /-- The output is exactly these rows (as a bag: the order is not observed). -/
  | exactly (rows : Table)
  /-- The output has no row. -/
  | empty
  deriving DecidableEq, Repr

def Claim.holds : Claim → Table → Prop
  | .contains row, t => row ∈ t
  | .count row k, t => t.count row = k
  | .exactly rows, t => t.Perm rows
  | .empty, t => t = []

instance (c : Claim) (t : Table) : Decidable (c.holds t) := by
  cases c <;> simp only [Claim.holds] <;> infer_instance

theorem Claim.holds_perm (c : Claim) (t u : Table) (h : t.Perm u) (ht : c.holds t) : c.holds u := by
  cases c with
  | contains row => exact h.mem_iff.1 ht
  | count row k => simp only [Claim.holds] at ht ⊢; rw [← h.count_eq]; exact ht
  | exactly rows => exact h.symm.trans ht
  | empty => simp only [Claim.holds] at ht ⊢; subst ht; exact h.nil_eq.symm

/-- The rows a claim mentions (used to build the pool of the witness search). -/
def Claim.rows : Claim → Table
  | .contains row => [row]
  | .count row k => List.replicate (k + 1) row
  | .exactly rows => rows
  | .empty => []

/-! ## The judgement of a system -/

/-- A requirement system prepared for judgement: the declared input tables, the
statements and the assumptions, each with what is needed to compute. -/
structure SystemKit where
  decl : List Schema.Table
  stmts : List JStmt
  asms : List JAsm := []

/-- How a verdict was obtained. -/
inductive Method where
  /-- Complete enumeration under a proved bag bound. -/
  | enumeration
  /-- Search for two witnesses in a finite pool; no bound is known. -/
  | witnessSearch
  deriving DecidableEq, Repr

/-- **The computed verdict.** With a bag bound: complete enumeration. Without: a search
for two witnesses among the sub-bags of the rows the claim mentions and of the tables the
author offered (`offered`). -/
def judge (k : SystemKit) (db : Database) (offered : List Table) (c : Claim) : Verdict × Method :=
  match boundOf k.stmts with
  | some ⟨U, _⟩ =>
    (judgeBounded (premB k.decl k.asms db) (allowedB k.stmts db) (fun t => decide (c.holds t)) (U db),
      .enumeration)
  | none =>
    (judgeSearch (premB k.decl k.asms db) (allowedB k.stmts db) (fun t => decide (c.holds t))
      (offered ++ subs c.rows), .witnessSearch)

/-- **The computed verdict holds**: for the premises of the system on this input, the
outputs its statements permit, and the claim. -/
theorem judge_sound (k : SystemKit) (db : Database) (offered : List Table) (c : Claim) :
    (judge k db offered c).1.Holds (Premises k.decl (k.asms.map (·.a)) db)
      (Allowed (k.stmts.map (·.rd)) db) c.holds := by
  unfold judge
  split
  · rename_i U hU _
    exact (judgeBounded_sound (premB_iff _ _ _) (allowedB_iff _ _) (fun t => by simp)
      (allowed_perm _ _) (c.holds_perm) (hU db)).1
  · exact judgeSearch_sound (premB_iff _ _ _) (allowedB_iff _ _) (fun t => by simp)

/-- **With a bag bound the computed verdict is never `undetermined`.** -/
theorem judge_complete (k : SystemKit) (db : Database) (offered : List Table) (c : Claim)
    (h : (boundOf k.stmts).isSome = true) : (judge k db offered c).1 ≠ .undetermined := by
  unfold judge
  split
  · rename_i U hU _
    exact (judgeBounded_sound (premB_iff _ _ _) (allowedB_iff _ _) (fun t => by simp)
      (allowed_perm _ _) (c.holds_perm) (hU db)).2
  · rename_i hnone
    simp [hnone] at h

end ExampleJudgement
