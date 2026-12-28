import Verifier.Kernel
import Verifier.Digest
import Verifier.Project
import Verifier.Quote

/-!
# Verifier.Facts — the input of a verification, from the compiled project

Builds what `Flowtract.Verify.Input` needs from the project: the named constants with
their content identities and shapes (`consts`), the identification of the requirement
system (`specDigest`), the semantics digest of the project environment, and the table of
facts about the theorems the evidence names (`facts`). The questions are those of
`Verifier.Kernel`; the identities are those of `Verifier.Digest`. Program code: a trust
boundary.

**The certificates of a run** (`certify`), before any theorem is looked at:

* `model`: the kernel accepted the theorem `Program.toTree M = T` (`Kernel.certificate`),
  where `M` is the model term (`toExpr`, not trusted) and `T` the tree literal
  (`quoteTree (Program.toTree m)`, trusted), added to the re-checked environment after the
  declarations they reach.
* `systems`, `evidence`, `schemas`: the kernel found `Spec.systemsTree ‹the constant of the project›`
  (`Spec.evidenceTree …`; for the declared schemas `Verify.schemasTree …`) definitionally equal to the tree literal of the value the
  program read from that constant (`Verifier.Project`, `Generator.Schemas`). So what is judged is what the
  constants of the project define, not merely what the reading code made of them.

* `declared`: the kernel accepted, by computing `Verify.declaredB`, that the contracts read from the
  project are those of its constant, that no callee has two of them and that the closure is well typed
  under them (`Kernel.declaredExprs`).

A certificate that is not `yes` ends the run as a failure of the tool
(`Flowtract.Verify.fault`); no theorem is asked about then.

**The fact of one theorem**, for the goal `g` of this run:

1. `present`: the project environment has a constant of that name.
2. The declarations outside the Lean distribution that the theorem, the certified goal and
   the bridging term reach are added to the re-checked environment through the kernel
   (only those not yet added by an earlier theorem of the run; they come from the same
   project environment). `replayed` is `yes` if the kernel accepted all of them, `no` if
   it rejected one, `failed` if it gave no answer.
3. `typeMatches`: asked in the re-checked environment only (`Kernel.proves`): the kernel
   type-checks the bridging term — the theorem passed through `certPost_intro` (or its
   sibling) with the certificate of the model — and its type is the certified goal over
   the tree literal. A theorem the kernel did not accept has no accepted type: the answer
   is `no`.
4. `axioms`: collected from the re-checked environment (from the project environment when
   the kernel did not accept the theorem; the theorem is then not accepted anyway).
   A satisfiability theorem may state more than the goal (`Verify.satShown`); it is then passed through
   `Verify.Program.satGoal_of_shown`, and what it states about the rows of the input tables is one more question
   (`Kernel.shownExprs`), recorded for the report only.
5. `digest`: the closure digest of the theorem's declaration. When it cannot be computed,
   `replayed` is `failed`: nothing is established with a theorem that has no identity.
-/

open Lean

namespace Verifier.Facts

open Flowtract

/-- The names a system and the evidence refer to as statements and assumptions. -/
def namedConstants (s : Spec.System) (es : List Spec.Evidence) : List Name :=
  (s.statements ++ s.assumptions ++ es.flatMap (·.used)).eraseDups

/-- The titles the author gave these constants (`題名:` of the documentation comment), for the report; one that is not of that form is left out. -/
def titles (l : Kernel.Loaded) (ns : List Name) : IO (List (String × String)) :=
  ns.filterMapM fun n => return ((← findDocString? l.env n).bind Describe.Doc.title?).map (n.toString, ·)

/-- The theorems the evidence names. -/
def theoremNames (es : List Spec.Evidence) : List Name :=
  (es.flatMap fun e =>
    if e.counterexample.isSome then [e.proof] else [e.proof, e.witness] ++ e.usedWitness.toList).eraseDups

/-- What is read from the project for one run. -/
structure Read where
  consts : List Spec.ConstInfo
  specDigest : Option Digest
  projectSemantics : Option Digest
  extraction : Catalog.Extraction
  /-- The tables of `extraction`, for the identities computed later in the run. -/
  tables : Digest.Tables
  same : tables = Digest.Tables.of extraction

/-- Reads the declarations the run identifies and computes the identities. `before`: what was already read from the same loaded
project for the identification of the specification. -/
def read (l : Kernel.Loaded) (systemsConst : Name) (s : Spec.System) (es : List Spec.Evidence) (before : Digest.Gathered := {}) :
    IO Read := do
  let named := (namedConstants s es).filter l.env.contains
  let theorems := (theoremNames es).filter l.env.contains
  let x := (← Digest.extended l.env l.own {} before (SemanticsDigest.roots ++ systemsConst :: named ++ theorems)).extraction
  let tables := Digest.Tables.of x
  let consts := named.filterMap fun n => do
    let digest ← tables.digest [n.toString]
    let shape ← Project.shapeOfConst l.env n
    let (tables, tablesOpen) := Project.lookedUp l.env n
    let (moments, momentsOpen) := Project.momentsNamed l.env n
    pure { name := n, digest, shape, moment := Project.namesMoment l.env n, tables, tablesOpen, moments, momentsOpen }
  let present (ns : List Name) := ns.filter l.env.contains
  let specDigest := tables.digest (SemanticsDigest.specRoots systemsConst (present s.statements) (present s.assumptions))
  return { consts, specDigest
           projectSemantics := tables.digest SemanticsDigest.rootNames
           extraction := x, tables, same := rfl }

/-- The constants a requirement system names, with their shapes and without their identification: what `Verify.systemFault?` is asked
about before anything is identified (`Verify.systemFault_shapes`: it depends on nothing else). -/
def shapes (l : Kernel.Loaded) (s : Spec.System) : List Spec.ConstInfo :=
  ((namedConstants s []).filter l.env.contains).filterMap fun n => do
    pure { name := n, digest := "", shape := ← Project.shapeOfConst l.env n }

/-- **The identification of what is read as the specification**, computed from the
declarations this process has loaded: `value` is the digest of the closure
(`SemanticsDigest.closureDigest`) of the roots of the semantics digest, of the constant of
the requirement systems, of the constant of the contracts (`contracts`, if the project names one), of the constant of the declared schemas (`schemas`, likewise) and of the statements and assumptions `named`; `covered` are the
names of the declarations that closure holds — every declaration the roots reach through
types, bodies of definitions and constructors, those of the project and those of every
package it requires (the formal package, any other package) with their content, those of
the Lean distribution by name, kind and type. -/
structure Identity where
  value : Digest
  covered : Std.HashSet String
  /-- What was read for it. -/
  read : Digest.Gathered

/-- Computes the identification (`Identity`). `none`: a root is not in the environment or a
declaration the roots reach could not be read. -/
def identity (l : Kernel.Loaded) (systemsConst : Name) (contracts schemas : Option Name) (named : List Name) : IO (Option Identity) := do
  let roots := SemanticsDigest.roots ++ systemsConst :: contracts.toList ++ schemas.toList ++ named
  let read ← Digest.extended l.env l.own {} {} roots
  let x := read.extraction
  return (Digest.closureDigest x roots).map fun value =>
    { value, read, covered := Std.HashSet.ofList (x.decls.map (·.entry.name)) }

/-- **Is every constant of the goal terms inside the identification?** The goal terms of a
run are built from the constant of the contracts, the model term, the tree literal, the goal definitions and their
certified forms, the tree functions, the type of an assumption, and the statements and
assumptions named (`Kernel.certGoalExpr`, `Kernel.bridgeExpr`). The first constant outside
the Lean distribution, among those of the contracts, of the model term, of the tree literal and those
listed, that `i` does not cover;
`none`: all are covered. (The statements and assumptions of the requirement system are
roots of the identification. What the covered declarations reach is covered again: the
closure is closed under references.) -/
def uncovered (l : Kernel.Loaded) (i : Identity) (t : Kernel.Terms) : Option Name :=
  (t.contracts.getUsedConstantsAsSet.toList ++ t.model.getUsedConstantsAsSet.toList ++ t.tree.getUsedConstantsAsSet.toList ++
    [``Verify.postGoal, ``Verify.successGoal, ``Verify.runGoal, ``Verify.satGoal, ``Verify.satShown,
      ``Verify.certPost, ``Verify.certSuccess, ``Verify.certRun, ``Verify.certSat, ``Verify.certShown, ``Verify.certDeclared, ``Verify.schemasTree,
      ``Verify.Program.toTree, ``Spec.systemsTree, ``Spec.evidenceTree, ``AssumptionDef,
      ``Verify.Program.postGoal, ``Verify.Program.successGoal, ``Verify.Program.runGoal, ``Verify.Program.satGoal, ``Verify.Program.satShown,
      ``Verify.Program.postRefutes, ``Verify.Program.runRefutes,
      ``Verify.postRefutes, ``Verify.runRefutes, ``Verify.certPostRefutes, ``Verify.certRunRefutes,
      ``Verify.Counterexample.toTree]).find? fun n =>
      l.own n && !i.covered.contains n.toString

/-! ## What a theorem states, for the words of a diagnosis only (`Verify.Aids`) -/

/-- The goal a type states: definitions of the project are unfolded until a goal of the formal
package appears (`postGoal`, `successGoal`, `runGoal`, `satGoal`, `satShown`), and what a satisfiability theorem states
about the rows of the input tables; the model is not looked at.
`none`: the type is written in another way. Nothing is decided with the answer. -/
partial def statedGoal (l : Kernel.Loaded) (e : Expr) (fuel : Nat := 16) : Option (Verify.GoalTerm × Verify.WitnessRows) :=
  let e := e.consumeMData
  let args := e.getAppArgs
  let name (x : Expr) : Option Name := x.consumeMData.constName?
  let rec names (x : Expr) (fuel : Nat) : Option (List Name) :=
    let x := x.consumeMData
    match x.getAppFn.constName?, x.getAppArgs with
    | some ``List.nil, _ => some []
    | some ``List.cons, #[_, a, rest] => do pure ((← name a) :: (← names rest fuel))
    | some c, #[] => match fuel, l.env.find? c with
      | fuel + 1, some (.defnInfo v) => names v.value fuel
      | _, _ => none
    | _, _ => none
  match e.getAppFn.constName?, args with
  | some ``Verify.postGoal, #[_, _, s, as] | some ``Verify.Program.postGoal, #[_, _, s, as] => do pure (.post (← name s) (← names as 8), .unstated)
  | some ``Verify.successGoal, #[_, _, s, as] | some ``Verify.Program.successGoal, #[_, _, s, as] => do pure (.success (← name s) (← names as 8), .unstated)
  | some ``Verify.runGoal, #[_, _, as] | some ``Verify.Program.runGoal, #[_, _, as] => do pure (.run (← names as 8), .unstated)
  | some ``Verify.satGoal, #[_, _, as] | some ``Verify.Program.satGoal, #[_, _, as] => do pure (.sat (← names as 8), .unstated)
  | some ``Verify.satShown, #[_, _, as, k] | some ``Verify.Program.satShown, #[_, _, as, k] => do
    let k ← match name k with
      | some ``Verify.WitnessRows.unstated => some .unstated
      | some ``Verify.WitnessRows.empty => some .empty
      | some ``Verify.WitnessRows.onlyEmpty => some .onlyEmpty
      | some ``Verify.WitnessRows.filled => some .filled
      | _ => none
    pure (.sat (← names as 8), k)
  | some c, _ => match fuel, l.env.find? c with
    | fuel + 1, some (.defnInfo v) => if l.own c then statedGoal l (v.value.beta args) fuel else none
    | _, _ => none
  | none, _ => none

/-- What the theorems the evidence names state, where it was recognised. -/
def states (l : Kernel.Loaded) (es : List Spec.Evidence) : List (Name × Verify.GoalTerm) :=
  (theoremNames es).filterMap fun n => do
    let c ← l.env.find? n
    pure (n, (← statedGoal l c.type).1)

/-- What the satisfiability theorem `n` states about the rows of the input tables, as recognised in its
type; the kernel is asked before it is reported. `none`: nothing beyond the goal. -/
def statedRows (l : Kernel.Loaded) (n : Name) : Option Verify.WitnessRows := do
  let c ← l.env.find? n
  match (← statedGoal l c.type).2 with
  | .unstated => none
  | k => some k

/-- The state of the re-check: the environment re-checked so far. -/
structure Checked where
  env : Environment
  /-- What the walks for axioms already read of `env`. -/
  known : Verify.Known := {}

/-- Adds to the re-checked environment the declarations outside the Lean distribution that
the constants `names` reach and that are not in it yet, and then the declarations `extra`.
`yes`: the kernel accepted all of them. -/
def extend (l : Kernel.Loaded) (names : List Name) (extra : List ConstantInfo) :
    StateT Checked IO Verify.Check := do
  let cur := (← get).env
  let todo := Kernel.closure l cur.contains names {}
  let todo := extra.foldl (fun acc c => acc.insert c.name c) todo
  match ← Kernel.replay cur todo with
  | .ok env =>
    modify fun c => { c with env }
    return .yes
  | .error message =>
    if ← Kernel.noAnswer message then
      return .failed ("the kernel gave no answer: " ++ (message.splitOn "\n").getLast!)
    else return .no

/-- The terms of the model of a run, under the project's constant of contracts. -/
def termsOf (P : Verify.Program) (contracts : Option Name) : Kernel.Terms :=
  let plain := P.plain?.map toExpr
  { contracts := Kernel.contractsExpr contracts, plain, tree := quoteTree P.toTree
    model := match plain with
      | some m => .app (.const ``Verify.Model.program []) m
      | none => toExpr P }

/-- **The certificate of the model term**: the theorem `Program.toTree M = T` is added to the
re-checked environment through the kernel (`Kernel.certificate`). `no`: the kernel rejected
it, or a declaration it reaches — the model term is not a term whose tree is the tree of
the model of this run. -/
def certifyModel (l : Kernel.Loaded) (t : Kernel.Terms) : StateT Checked IO Verify.Check := do
  if l.env.contains Kernel.certificateName || (← get).env.contains Kernel.certificateName then
    return .failed ("the project declares the name " ++ Kernel.certificateName.toString ++ ", which this program uses")
  let cert := Kernel.certificate t.model t.tree
  extend l (cert.type.getUsedConstantsAsSet.toList ++ t.tree.getUsedConstantsAsSet.toList) [cert]

/-- **The certificate of a reading**: in the re-checked environment, `treeFn constant` — the
tree of what the constant of the project defines — is definitionally equal to `literal`,
the tree literal of what the program read from the constant. -/
def certifyReading (l : Kernel.Loaded) (treeFn constant : Name) (literal : Expr) :
    StateT Checked IO Verify.Check := do
  match ← extend l (treeFn :: constant :: literal.getUsedConstantsAsSet.toList) [] with
  | .yes =>
    return Kernel.sameValue (← get).env (.app (.const treeFn []) (.const constant [])) literal
  | other => return other

/-- **The certificate that the declared contracts fit the run** (`Verify.certDeclared`): computed by the
kernel. -/
def certifyDeclared (l : Kernel.Loaded) (t : Kernel.Terms) : StateT Checked IO Verify.Check := do
  let (goal, bridge) := Kernel.declaredExprs t Kernel.certificateName
  match ← extend l ((goal.getUsedConstantsAsSet.toList ++ bridge.getUsedConstantsAsSet.toList).filter
      (· != Kernel.certificateName)) [] with
  | .yes => return Kernel.proves (← get).env bridge goal
  | other => return other

/-- **The certificates of a run** (see the head of this file). `schemas`: the constant of the
declared schemas and what was read from it. `evidence`: the constant of
the evidence and what was read from it; `none` when the run reads no evidence (`instruct`),
and nothing is then asked about it. -/
def certify (l : Kernel.Loaded) (t : Kernel.Terms) (schemas : Name × List Schema.Table) (systemsConst : Name) (systems : List Spec.System)
    (evidence : Option (Name × List Spec.Evidence)) : StateT Checked IO Verify.Certificates := do
  let model ← certifyModel l t
  let declared ← if model == .yes then certifyDeclared l t else pure .no
  let schemas ← certifyReading l ``Verify.schemasTree schemas.1 (quoteTree (Verify.schemasTree schemas.2))
  let systems ← certifyReading l ``Spec.systemsTree systemsConst (quoteTree (Spec.systemsTree systems))
  let evidence ← match evidence with
    | some (c, es) => certifyReading l ``Spec.evidenceTree c (quoteTree (Spec.evidenceTree es))
    | none => pure .yes
  return { model, systems, evidence, declared, schemas }

/-- The fact of one theorem for one goal (see the head of this file). -/
def theoremFact (l : Kernel.Loaded) (x : Digest.Tables) (t : Kernel.Terms) (name : Name)
    (g : Verify.GoalTerm) (data : Option Expr := none)
    (rows : Option Verify.WitnessRows := none) : StateT Checked IO Verify.TheoremFact := do
  let absent : Verify.TheoremFact :=
    { name, present := false, digest := "", goal := g, typeMatches := .no, replayed := .no, axioms := none }
  if !l.env.contains name then return absent
  let cur := (← get).env
  let data := data.getD t.tree
  let goal := Kernel.certGoalExpr t g data
  let bridge := Kernel.bridgeExpr t Kernel.certificateName name g data rows
  let todo := Kernel.closure l cur.contains (name ::
    ((goal.getUsedConstantsAsSet.toList ++ bridge.getUsedConstantsAsSet.toList).filter
      (· != Kernel.certificateName))) {}
  let digest := x.digest [name.toString]
  match ← Kernel.replay cur todo with
  | .ok env =>
    let known ← modifyGet fun c => (c.known, { c with known := {} })
    let (axioms, known) := match Kernel.axiomsOf env name known with
      | some (axioms, known) => (some axioms, known)
      | none => (none, {})
    set ({ env, known } : Checked)
    return { name, present := true, digest := digest.getD "", goal := g
             typeMatches := if env.contains name then Kernel.proves env bridge goal else .no
             replayed := if !env.contains name then .no
               else if digest.isNone then
                 .failed ("the content identity of the theorem " ++ name.toString ++ " could not be computed")
               else if axioms.isNone then
                 .failed ("the axioms that " ++ name.toString ++ " rests on could not be listed: it reaches a constant that the re-checked environment does not have, or the walk through its constants did not end within its bound")
               else .yes
             axioms }
  | .error message =>
    let unanswered ← Kernel.noAnswer message
    return { name, present := true, digest := digest.getD "", goal := g
             typeMatches := .no
             replayed := if unanswered then
                 .failed ("the kernel gave no answer for " ++ name.toString ++ ": " ++
                   (message.splitOn "\n").getLast!)
               else .no
             axioms := (Kernel.axiomsOf l.env name).map (·.1) }

/-- The fact of a satisfiability theorem, and what it shows about the rows of the input tables as far as
the kernel accepts it (`Verify.certShown`). -/
def witnessFact (l : Kernel.Loaded) (x : Digest.Tables) (t : Kernel.Terms) (name : Name)
    (g : Verify.GoalTerm) : StateT Checked IO (Verify.TheoremFact × Verify.WitnessRows) := do
  let rows := statedRows l name
  let fact ← theoremFact l x t name g none rows
  match g, rows, fact.typeMatches with
  | .sat as, some k, .yes =>
    let (goal, bridge) := Kernel.shownExprs t Kernel.certificateName name as k
    match ← extend l ((goal.getUsedConstantsAsSet.toList ++ bridge.getUsedConstantsAsSet.toList).filter
        (· != Kernel.certificateName)) [] with
    | .yes => return (fact, if Kernel.proves (← get).env bridge goal == .yes then k else .unstated)
    | _ => return (fact, .unstated)
  | _, _, _ => return (fact, .unstated)

/-- **The certificates and the table of facts**: the certificates of the run (`certify`),
then one entry per item of `es`, the evidence about this target (`Verify.evidenceFor`), in the same order; `none` where the evidence names no
proposition of the system (`Verify.expected`). When the model term, the contracts or the schemas are not certified no
theorem is asked about: every entry is `none`, and the run ends as a failure of the tool. -/
def facts (l : Kernel.Loaded) (base : Environment) (x : Digest.Tables) (t : Kernel.Terms)
    (schemas : Name × List Schema.Table) (systemsConst : Name) (systems : List Spec.System) (s : Spec.System)
    (evidence : Option (Name × List Spec.Evidence)) (es : List Spec.Evidence) :
    IO (Verify.Certificates × List (Option Verify.EvidenceFact)) := do
  let act : StateT Checked IO (Verify.Certificates × List (Option Verify.EvidenceFact)) := do
    let certificates ← certify l t schemas systemsConst systems evidence
    if certificates.model != .yes || certificates.declared != .yes || certificates.schemas != .yes then return (certificates, es.map fun _ => none)
    let facts ← es.mapM fun e =>
      match Verify.expected s e with
      | none => pure none
      | some want => do
        if let some c := e.counterexample then
          /- A counterexample: the data are read from the constant as a literal, and the one
          theorem is asked about with the tree literal of what was read. Data that cannot
          be read: the question is put with the tree of the model in the place of the tree
          of the data, which is the tree of no data, so the answer is no. -/
          let read := Project.counterexample l.env c
          let cx := read.toOption
          let proof ← theoremFact l x t e.proof want.proof (cx.map fun d => quoteTree d.toTree)
          let none' : Verify.TheoremFact :=
            { name := e.witness, present := false, digest := "", goal := want.witness
              typeMatches := .no, replayed := .no, axioms := none }
          return some { proof, witness := none', usedWitness := none, counterexample := cx, unread := match read with | .ok _ => "" | .error m => m }
        let proof ← theoremFact l x t e.proof want.proof
        let (witness, witnessRows) ← witnessFact l x t e.witness want.witness
        let usedWitness ← match e.usedWitness, want.usedWitness with
          | some n, some g => do pure (some (← witnessFact l x t n g).1)
          | _, _ => pure none
        pure (some { proof, witness, usedWitness, witnessRows })
    return (certificates, facts)
  (·.1) <$> act.run { env := base }

end Verifier.Facts
