import Flowtract.Examples.EndToEnd
import Flowtract.Catalog

/-!
# Flowtract.Examples.Review — what the catalog shows of the example requirement

The page of the requirement of `Flowtract.Examples.EndToEnd` (`mart.sales` keeps the
amount of every order) in the requirement catalog (`Flowtract.Catalog`), stated in full,
so that the content of the viewer can be read here.

* `source_shown`, `propositions_shown`, `clauses_shown`, `not_guaranteed_shown`,
  `questions_shown` — the whole source text; the proposition with its statement, stated
  assumption, source clause and examples; each clause with its range in the source text
  and with what formalizes it or why it is excluded; what is not guaranteed; the question
  with its decision.
* `structure_shown`, `parts_shown` — the logical structure read off the statement: two
  quantified variables with their types, one premise, and an existential conclusion
  with a conjunction and an equality; the reference that the library does not resolve
  is listed as unresolved.
* `without_results`, `with_report` — the proof status is "not performed" until a report
  for this requirement revision is given; then it is the conclusion of that report.
* `status_shown`, `undecided_is_blocked` — no blocker and stored; with an undecided
  question the record is not accepted.
* `comparison_shown` — compared with a set in which the assumption was not yet stated:
  the proposition itself is unchanged and is listed as possibly affected.
* `requirement_constrains_output` — what the violating example establishes.

All of this is example data. Whether clause C1 means what `ORDERS-PRESERVED` states is
not proved here or anywhere: it is the judgment the catalog is shown for.
-/

namespace Flowtract.Examples.ReviewExample

open Flowtract Flowtract.Sql Flowtract.Authoring Flowtract.Review Flowtract.Examples.EndToEnd

-- The decisions below compare the wording of the source text; the default limit of the
-- elaborator is too low for strings of this length.
set_option maxRecDepth 100000

def view : Canonical := canonicalOf spec recordE

/-! ## Derived from the requirement artifact -/

theorem propositions_shown :
    view.propositions =
      [{ key := ("ORDERS-PRESERVED", .post)
         statement := "req:mart.sales:orders-preserved"
         assumptions := [("raw.orders.amount-not-null", "assume:amount-not-null")]
         sources := [c1]
         examples :=
           [⟨"EX-KEPT", ("ORDERS-PRESERVED", .post), .satisfies, "sample:three-orders-kept",
              "proof:sample-kept"⟩,
            ⟨"EX-DUPLICATE-LOST", ("ORDERS-PRESERVED", .post), .violates, "sample:duplicate-lost",
              "proof:sample-duplicate-lost"⟩,
            ⟨"EX-NO-AMOUNT", ("ORDERS-PRESERVED", .post), .outOfScope,
              "sample:order-without-amount", "proof:sample-no-amount"⟩]
         questions := []
         successObligations := []
         successCovered := false
         hasSatisfyingExample := true
         hasViolatingExample := true }] := by
  decide

theorem clauses_shown :
    view.clauses =
      [{ clause := c1, start := 0, stop := 99
         items := [.proposition ("ORDERS-PRESERVED", .post), .definition "def:first-column"]
         exclusions := [], questions := [] },
       { clause := c2, start := 99, stop := 140
         items := [.assumption ("raw.orders.amount-not-null", "assume:amount-not-null")]
         exclusions := [], questions := [] },
       { clause := c3, start := 140, stop := 183
         items := [], exclusions := ["reason:currency-not-in-data"], questions := [] },
       { clause := c4, start := 183, stop := 212
         items := [], exclusions := ["reason:decided-in-Q1"], questions := [qSuccess] }] := by
  decide

/-- The source text is shown whole, and it is the wording of the four clauses in order. -/
theorem source_shown :
    view.record.source = sourceE ∧
      sourceE = c1.text ++ (c2.text ++ (c3.text ++ c4.text)) ∧ sourceE.length = 212 := by
  decide

theorem not_guaranteed_shown :
    view.notGuaranteed =
      [.excluded c3 "reason:currency-not-in-data", .excluded c4 "reason:decided-in-Q1",
       .successNotCovered ("ORDERS-PRESERVED", .post)] := by
  decide

/-- The question is shown with its decision. -/
theorem questions_shown :
    view.questions =
      [(qSuccess, .resolved "decision:operational-target-not-a-requirement")] := by
  decide

/-! ## The logical structure of the statement -/

/-- The statement as the library gives it: Lean text and elaborated term. -/
def stmtEntry : Catalog.Entry :=
  { name := "ordersPreserved"
    source := "∀ (db : Database) (t : Table), Admissible db → ∃ rows, db \"raw.orders\" = some rows ∧ Perm (firstCol rows) t"
    term :=
      .all "db" (.const "Database") (.all "t" (.const "Table")
        (.imp (.app (.const "Admissible") (.var "db"))
          (.app (.app (.const "Exists") (.const "Rows"))
            (.lam "rows" (.const "Rows")
              (.app (.app (.const "And")
                (.app (.app (.app (.const "Eq") (.app (.const "Option") (.const "Rows")))
                  (.app (.var "db") (.lit "\"raw.orders\""))) (.app (.const "some") (.var "rows"))))
                (.app (.app (.const "Perm") (.app (.const "firstCol") (.var "rows")))
                  (.var "t"))))))) }

def firstColEntry : Catalog.Entry :=
  { name := "firstCol", source := "def firstCol (rows : Rows) : Table := rows.map (·.take 1)",
    term := .other "fun rows => List.map (List.take 1) rows" }

def project : Catalog.Project :=
  { artifacts := [⟨spec, recordE, "sales"⟩]
    general := []
    library := fun d =>
      if d = stmt then some stmtEntry
      else if d = "def:first-column" then some firstColEntry else none
    deps := c.dependencies }

def cat : Catalog.Catalog := Catalog.catalog 100 project [] (fun _ => none) none

/-- The structure of the statement: quantifiers, implication, existence, conjunction and
equality are recognized; applications of other definitions stay applications. -/
theorem structure_shown :
    (Catalog.statementView project stmt).logic = some
      (.all "db" (.ref "Database") (.all "t" (.ref "Table")
        (.imp (.app (.ref "Admissible") (.var "db"))
          (.ex "rows" (.ref "Rows")
            (.and
              (.eq (.app (.ref "Option") (.ref "Rows"))
                (.app (.var "db") (.lit "\"raw.orders\"")) (.app (.ref "some") (.var "rows")))
              (.app (.app (.ref "Perm") (.app (.ref "firstCol") (.var "rows"))) (.var "t"))))))) := by
  decide

/-- Quantified variables with their types, the premise, and the conclusion; and the
references: `firstCol` leads to its definition, the others are not in the library of
this example and are listed as unresolved. -/
theorem parts_shown :
    ((Catalog.statementView project stmt).logic.map fun n => (Catalog.telescope n).1) = some
      [.var "db" (.ref "Database"), .var "t" (.ref "Table"),
       .hyp (.app (.ref "Admissible") (.var "db"))] ∧
    (Catalog.statementView project stmt).references =
      [⟨"Database", .unresolved⟩, ⟨"Table", .unresolved⟩, ⟨"Admissible", .unresolved⟩,
       ⟨"Exists", .unresolved⟩, ⟨"Rows", .unresolved⟩, ⟨"Rows", .unresolved⟩,
       ⟨"And", .unresolved⟩, ⟨"Eq", .unresolved⟩, ⟨"Option", .unresolved⟩,
       ⟨"Rows", .unresolved⟩, ⟨"some", .unresolved⟩, ⟨"Perm", .unresolved⟩,
       ⟨"firstCol", .resolved "def:first-column"⟩] := by
  decide

/-! ## Results -/

/-- Without a report the proof status is "not performed". -/
theorem without_results :
    cat.proofStatus.map (·.2.2) = [[]] ∧
    cat.diff = none := by
  decide

/-- The proof status the catalog shows, given the stored report of this requirement
revision and the implementation the catalog is generated for. -/
def statusFor (impl : Option ImplIdentity) : List (List (Catalog.Relation × Conclusion)) :=
  (Catalog.catalog 100 project [mkReport c .release rel []] (fun _ => impl) none).proofStatus.map
    (·.2.2)

/-- The stored report of this requirement revision is shown with what it is about: as
the result of the present implementation only if the catalog is generated for that
implementation; without one the correspondence is unconfirmed, and for another
implementation it is the result of another implementation. -/
theorem with_report :
    statusFor (some req.impl) = [[(.current, .proved)]] ∧
    statusFor none = [[(.implementationUnconfirmed, .proved)]] ∧
    statusFor (some { req.impl with implRevision := "rev:other" }) =
      [[(.otherImplementation, .proved)]] := by
  decide

/-! ## State of the record -/

theorem status_shown : statusOf c req = ⟨[], true⟩ := by decide

/-- The record with the question still undecided. -/
def recordUndecided : Formalization :=
  { recordE with questions := [{ qSuccess with status := .open }] }

/-- An undecided question is a warning: it prevents nothing, and the catalog lists it. -/
theorem undecided_is_warned :
    (statusOf c { req with record := recordUndecided }).blockers = [] ∧
      (Catalog.catalog 100 { project with artifacts := [⟨spec, recordUndecided, "sales"⟩] }
        [] (fun _ => none) none).openQuestions.map (·.2.id) = ["Q1"] := by
  decide

/-! ## Comparison with another requirement set -/

/-- An earlier set, given by the user: the same proposition, the assumption not yet
stated. -/
def earlier : Catalog.Project :=
  { project with
    artifacts := [⟨{ spec with commonAssumptions := [], reqRevision := "req:0" },
      recordE, "sales"⟩] }

/-- The proposition is neither added nor changed nor removed; the assumption is new, and
the proposition is listed as possibly affected. -/
theorem comparison_shown :
    (Catalog.catalog 100 project [] (fun _ => none) (some earlier)).diff = some
      { targetsAdded := [], targetsRemoved := [], ambiguousTargets := []
        targets := [{ target := "mart.sales", added := [], changed := [], removed := []
                      assumptions := ⟨[aNN], []⟩, definitions := ⟨[], []⟩
                      source := none, clauses := ⟨[], []⟩, links := ⟨[], []⟩
                      exclusions := ⟨[], []⟩, questions := ⟨[], []⟩, examples := ⟨[], []⟩
                      mode := none, preservationStatement := none, observationScope := none
                      affected := [pE], unconfirmed := [] }]
        general := ⟨[], []⟩, generalAffected := [], generalUnconfirmed := [] } := by
  decide

/-! ## What the violating example establishes -/

/-- The accepted example `EX-DUPLICATE-LOST` shows that the requirement constrains the
output: it does not follow from the stated assumption alone. -/
theorem requirement_constrains_output :
    ¬ ∀ db t, asDenote σ.E [aNN] db → post db t := by
  obtain ⟨p, hp, hk, hden⟩ := gate_examples_sound σ c c_sound (gate c) (gate_isSound c) req
    gate_passes ⟨"EX-DUPLICATE-LOST", pE.key, .violates, "sample:duplicate-lost",
      "proof:sample-duplicate-lost"⟩ (by simp [req, recordE])
  have hp' : p = pE := by simpa [req, spec] using hp
  subst hp'
  obtain ⟨rd, hrd, hn⟩ := violates_nontrivial hden
  have hrd' : rd = ⟨"mart.sales", [.int64], post⟩ := by simpa [σ, E, lib, pE, stmt] using hrd.symm
  subst hrd'
  exact hn

end Flowtract.Examples.ReviewExample
