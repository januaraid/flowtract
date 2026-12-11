import Flowtract.Cli
import Flowtract.Assumption

/-!
# Flowtract.Effects — what an operation may do to the outside world
(REQ-19, REQ-20, REQ-30, D03)

An operation of the command line acts on the outside world only through **effects**.
The permission (`allowed`) is stated **per operation**:

| operation | reads | writes | runs | BigQuery |
|---|---|---|---|---|
| `describe` | nothing | nothing | nothing | no |
| `instruct` | project, requirements, the product to repair | nothing | nothing | no |
| `check` | project, requirements, the product | nothing | elaborator and proof checker, sandboxed | no |
| `verify`, `release` | project, requirements | the report, if an output directory is named | elaborator and proof checker, sandboxed | no |
| `docs` | project, requirements, baseline, stored results | the catalog | elaborator (structure extraction), sandboxed | no |
| `run-checks` | project, requirements | the check records | nothing | the generated check queries only |

Proved about the permission:

* **Non-destructive by default.** Without an explicitly named output directory nothing is
  written (`no_write_without_out`). An existing file is replaced only with the explicit
  option `overwrite` (`no_overwrite_unless_explicit`). Nothing is written into a
  directory the operation reads (`inputs_not_written`): the requirement repository, the
  project, the baseline and stored results are never changed, so a generated or checked
  requirement never replaces the current one implicitly — taking it over is an act of
  the people who own the repository. Operations that only answer write nothing at all
  (`answer_operations_write_nothing`).
* **BigQuery.** No operation changes anything on BigQuery (`no_bigquery_write`). A query
  runs only on the explicit operation `run-checks`, and it is bound to four things: an
  assumption the specification states, **the** read-only check query generated for that
  assumption, the snapshot and the execution context the invocation names
  (`bigquery_bound`). No other query text, snapshot or context is permitted.
* **No external transmission** (`no_network`): Flowtract calls no AI and sends SQL,
  schemas, data and credentials nowhere.
* **Untrusted input does not widen the permission.** The permission is a function of the
  invocation and of what Flowtract itself derives from the selected specification (the
  stated assumptions and their generated check queries). No compiled artifact, SQL text,
  Lean source, proof artifact or other product appears in it. A file name derived from
  untrusted input is used only if it is a plain name (`write_confined`,
  `safeName_no_separator`).
* **No arbitrary command.** The programs that can be run are a fixed, closed list
  (`Program`), each only by the operations that need it (`spawn_bound`).

**Lean artifacts are untrusted programs.** Lean source — written by a person or generated
by an AI — can run arbitrary code while it is elaborated (macros, elaborators,
initializers, compile-time evaluation), and a proof object is a file from an untrusted
origin. The axiom audit and the kernel check say whether a proof is *valid*; they say
nothing about what processing the file may *do* to the machine. Therefore every program
run on such an artifact runs in a sandbox (`spawn_sandboxed`). This includes the
generation of the catalog: extracting the structure of a statement elaborates the Lean
source of the requirement repository, which is untrusted in exactly the same way.

**External trust boundary.** The specification states the permission. Enforcing it —
that a path is really inside a directory and that two directory names really denote
different places (symbolic links, device names, case folding, nesting), that the sandbox
really denies network and file access, that the BigQuery credentials in use cannot
write, that the query sent is the generated one and reads the named snapshot — depends
on the operating system, the sandbox mechanism, BigQuery and the permissions configured
for the account. These are not proved here.
-/

namespace Flowtract.Effects

open Flowtract Flowtract.Cli Flowtract.Sql

/-- The external programs an operation can run. A closed list. -/
inductive Program where
  /-- Elaborates Lean source: into proof objects, or into the terms whose structure the
  catalog shows. Executes code contained in the source. -/
  | leanElaborator
  /-- Replays proof objects in a kernel and audits their axioms. -/
  | proofChecker
  deriving DecidableEq, Repr

inductive Isolation where
  | none
  /-- No network, no access to files outside the working copy of the artifact. -/
  | sandbox
  deriving DecidableEq, Repr

inductive Effect where
  /-- Read a file `name` in directory `dir`. -/
  | readFile (dir name : String)
  /-- Create a file `name` that does not exist yet in directory `dir`. -/
  | createFile (dir name : String)
  /-- Replace an existing file `name` in directory `dir`. -/
  | replaceFile (dir name : String)
  /-- Communicate with anything other than BigQuery. -/
  | network (destination : String)
  /-- Run a query that only reads, as the check of one assumption, on the data of a
  snapshot, in an execution context. -/
  | bigQueryCheck (assumption : String × Digest) (query : Query) (snapshot : String)
      (context : String)
  /-- Change data, tables, views, routines or settings on BigQuery. -/
  | bigQueryWrite (statement : String)
  | spawn (program : Program) (isolation : Isolation)
  deriving DecidableEq

inductive EffectClass where
  | localRead
  | localWrite
  | externalCommunication
  | bigQuery
  | execution
  deriving DecidableEq, Repr

def Effect.cls : Effect → EffectClass
  | .readFile .. => .localRead
  | .createFile .. => .localWrite
  | .replaceFile .. => .localWrite
  | .network _ => .externalCommunication
  | .bigQueryCheck .. => .bigQuery
  | .bigQueryWrite _ => .bigQuery
  | .spawn .. => .execution

/-- A plain file name: letters, digits, `-`, `_`, `.`; not empty, not `.` or `..`. -/
def safeName (n : String) : Bool :=
  n != "" && n != "." && n != ".." &&
    n.toList.all fun c => c.isAlphanum || c == '-' || c == '_' || c == '.'

/-- A plain name contains no path separator and no drive or stream separator. -/
theorem safeName_no_separator (n : String) (h : safeName n = true) :
    '/' ∉ n.toList ∧ '\\' ∉ n.toList ∧ ':' ∉ n.toList := by
  simp only [safeName, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_⟩ <;>
    exact absurd (h.2 _ hm) (by decide)

/-! ## What each operation may do -/

/-- The options whose directories (or files) an operation may read. -/
def reads : Operation → List Opt
  | .describe => []
  | .instruct => [.project, .requirements, .artifact]
  | .check => [.project, .requirements, .artifact]
  | .verify => [.project, .requirements]
  | .release => [.project, .requirements]
  | .docs => [.project, .requirements, .baseline, .results]
  | .docsSite => [.catalogs]
  | .runChecks => [.project, .requirements]

/-- The operations that write files (into the output directory). -/
def writes : Operation → Bool
  | .verify | .release | .docs | .docsSite | .runChecks => true
  | .describe | .instruct | .check => false

/-- The programs an operation may run. -/
def programs : Operation → List Program
  | .check | .verify | .release => [.leanElaborator, .proofChecker]
  | .docs => [.leanElaborator]
  | .describe | .instruct | .docsSite | .runChecks => []

/-- The directories an invocation reads. -/
def readRoots (inv : Invocation) : List String :=
  (reads inv.operation).filterMap inv.get

/-- What an invocation grants. Besides the invocation it contains only what Flowtract
itself derives from the selected specification. -/
structure Grant where
  invocation : Invocation
  /-- The assumptions the selected specification states. -/
  statedAssumptions : AssumptionSet
  /-- The check query Flowtract generates for an assumption (`Assumption.checkQuery`): a
  query that only reads. `none`: no check query can be generated. -/
  checkQuery : (String × Digest) → Option Query

/-- The grant of an invocation about a request; `decode` reads which generated
assumption form a stated assumption denotes. -/
def grantOf (inv : Invocation) (r : Request)
    (decode : (String × Digest) → Option Assumption.Assumption) : Grant :=
  ⟨inv, r.spec.allAssumptions, fun a => (decode a).map (·.checkQuery)⟩

/-- A file may be written here: the operation writes, this is the output directory the
invocation names, it is none of the directories the operation reads, and the name is
plain. -/
def writable (g : Grant) (dir name : String) : Bool :=
  writes g.invocation.operation && g.invocation.get .out == some dir &&
    !(readRoots g.invocation).contains dir && safeName name

/-- **The permission.** -/
def allowed (g : Grant) : Effect → Bool
  | .readFile dir _ => (readRoots g.invocation).contains dir
  | .createFile dir name => writable g dir name
  | .replaceFile dir name => writable g dir name && g.invocation.get .overwrite == some "yes"
  | .network _ => false
  | .bigQueryCheck a q snap ctx =>
    g.invocation.operation == .runChecks && g.statedAssumptions.contains a &&
      g.checkQuery a == some q && g.invocation.get .snapshot == some snap &&
      g.invocation.get .context == some ctx
  | .bigQueryWrite _ => false
  | .spawn p iso => (programs g.invocation.operation).contains p && iso == .sandbox

/-- Everything an operation did is permitted. The obligation of the implementation. -/
def Permitted (g : Grant) (trace : List Effect) : Prop := ∀ e ∈ trace, allowed g e = true

/-- **No external transmission**, under any invocation. -/
theorem no_network (g : Grant) (d : String) : allowed g (.network d) = false := rfl

/-- **Nothing on BigQuery is changed**, under any invocation. -/
theorem no_bigquery_write (g : Grant) (s : String) : allowed g (.bigQueryWrite s) = false :=
  rfl

/-- What every permitted write satisfies, whether it creates or replaces a file. -/
theorem writable_iff (g : Grant) (dir name : String) :
    writable g dir name = true ↔
      writes g.invocation.operation = true ∧ g.invocation.get .out = some dir ∧
      dir ∉ readRoots g.invocation ∧ safeName name = true := by
  simp [writable, and_assoc]

/-- A local write is one of the two write effects on a writable place. -/
theorem write_writable (g : Grant) (e : Effect) (he : e.cls = .localWrite)
    (h : allowed g e = true) : ∃ dir name, writable g dir name = true ∧
      (e = .createFile dir name ∨ e = .replaceFile dir name) := by
  cases e with
  | createFile d n => exact ⟨d, n, h, Or.inl rfl⟩
  | replaceFile d n =>
    simp only [allowed, Bool.and_eq_true] at h
    exact ⟨d, n, h.1, Or.inr rfl⟩
  | readFile _ _ | network _ | bigQueryCheck _ _ _ _ | bigQueryWrite _ | spawn _ _ => cases he

/-- **Writes are confined**: only into the output directory the invocation names, under a
plain file name. -/
theorem write_confined (g : Grant) (e : Effect) (he : e.cls = .localWrite)
    (h : allowed g e = true) : ∃ dir name, g.invocation.get .out = some dir ∧
      safeName name = true ∧ (e = .createFile dir name ∨ e = .replaceFile dir name) := by
  obtain ⟨dir, name, hw, hk⟩ := write_writable g e he h
  have := (writable_iff g dir name).1 hw
  exact ⟨dir, name, this.2.1, this.2.2.2, hk⟩

/-- **Nothing is written unless an output directory is named.** -/
theorem no_write_without_out (g : Grant) (hn : g.invocation.get .out = none) (e : Effect)
    (he : e.cls = .localWrite) : allowed g e = false := by
  cases h : allowed g e
  · rfl
  · obtain ⟨dir, name, hout, _⟩ := write_confined g e he h
    rw [hn] at hout
    cases hout

/-- **No existing file is replaced without the explicit option.** -/
theorem no_overwrite_unless_explicit (g : Grant) (dir name : String)
    (h : allowed g (.replaceFile dir name) = true) :
    g.invocation.get .overwrite = some "yes" := by
  simp only [allowed, Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

/-- **The inputs are never written**: no file is created or replaced in a directory the
operation reads — the requirement repository, the project, the baseline, stored results
or the product under check. -/
theorem inputs_not_written (g : Grant) (e : Effect) (he : e.cls = .localWrite)
    (h : allowed g e = true) (dir name : String)
    (hk : e = .createFile dir name ∨ e = .replaceFile dir name) :
    allowed g (.readFile dir name) = false := by
  obtain ⟨d, n, hw, hk'⟩ := write_writable g e he h
  have hd : d = dir := by
    rcases hk with rfl | rfl <;> rcases hk' with h' | h' <;> cases h' <;> rfl
  subst hd
  have := ((writable_iff g d n).1 hw).2.2.1
  simp [allowed, this]

/-- **Operations that only answer write nothing**: describing, instructing and checking
leave the file system as it is, whatever options are given. -/
theorem answer_operations_write_nothing (g : Grant)
    (hop : g.invocation.operation = .describe ∨ g.invocation.operation = .instruct ∨
      g.invocation.operation = .check) (e : Effect) (he : e.cls = .localWrite) :
    allowed g e = false := by
  cases h : allowed g e
  · rfl
  · obtain ⟨dir, name, hw, _⟩ := write_writable g e he h
    have := ((writable_iff g dir name).1 hw).1
    rcases hop with ho | ho | ho <;> simp [writes, ho] at this

/-- **A query on BigQuery is bound**: it runs only on the explicit operation, for an
assumption of the granted set, it is the check query generated for that assumption, and
it runs on the snapshot and in the execution context the invocation names. -/
theorem bigquery_bound (g : Grant) (a : String × Digest) (q : Query) (snap ctx : String)
    (h : allowed g (.bigQueryCheck a q snap ctx) = true) :
    g.invocation.operation = .runChecks ∧ a ∈ g.statedAssumptions ∧
    g.checkQuery a = some q ∧ g.invocation.get .snapshot = some snap ∧
    g.invocation.get .context = some ctx := by
  simpa [allowed, and_assoc] using h

/-- For the grant of a request: the assumption is one the specification states, and the
query is the generated check query of the assumption form it denotes. -/
theorem bigquery_stated (inv : Invocation) (r : Request)
    (decode : (String × Digest) → Option Assumption.Assumption) (a : String × Digest)
    (q : Query) (snap ctx : String)
    (h : allowed (grantOf inv r decode) (.bigQueryCheck a q snap ctx) = true) :
    inv.operation = .runChecks ∧ a ∈ r.spec.allAssumptions ∧
    ∃ A, decode a = some A ∧ q = A.checkQuery := by
  obtain ⟨hop, ha, hq, _, _⟩ := bigquery_bound _ a q snap ctx h
  refine ⟨hop, ha, ?_⟩
  simp only [grantOf, Option.map_eq_some_iff] at hq
  obtain ⟨A, hA, rfl⟩ := hq
  exact ⟨A, hA, rfl⟩

/-- Every operation other than `run-checks` never touches BigQuery. -/
theorem no_bigquery_unless_run_checks (g : Grant) (hop : g.invocation.operation ≠ .runChecks)
    (e : Effect) (he : e.cls = .bigQuery) : allowed g e = false := by
  cases e with
  | bigQueryCheck a q s c => simp [allowed, hop]
  | bigQueryWrite s => rfl
  | readFile _ _ | createFile _ _ | replaceFile _ _ | network _ | spawn _ _ => cases he

/-- **A program runs only in a sandbox** — the proof checker and the elaborator, also
when the elaborator only extracts the structure of statements for the catalog. -/
theorem spawn_sandboxed (g : Grant) (p : Program) (iso : Isolation)
    (h : allowed g (.spawn p iso) = true) : iso = .sandbox := by
  simp only [allowed, Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

/-- A program is run only by an operation that needs it. -/
theorem spawn_bound (g : Grant) (p : Program) (iso : Isolation)
    (h : allowed g (.spawn p iso) = true) : p ∈ programs g.invocation.operation := by
  simp only [allowed, Bool.and_eq_true, List.contains_iff_mem] at h
  exact h.1

/-- Reads stay in the directories the invocation names for what the operation reads. -/
theorem read_confined (g : Grant) (dir name : String)
    (h : allowed g (.readFile dir name) = true) :
    ∃ o ∈ reads g.invocation.operation, g.invocation.get o = some dir := by
  simp only [allowed, readRoots, List.contains_iff_mem, List.mem_filterMap] at h
  exact h

/-- A permitted trace contains no external transmission and no change on BigQuery. -/
theorem permitted_safe (g : Grant) (trace : List Effect) (h : Permitted g trace) :
    ∀ e ∈ trace, e.cls ≠ .externalCommunication ∧ (∀ s, e ≠ .bigQueryWrite s) := by
  intro e he
  have := h e he
  cases e with
  | network d => cases this
  | bigQueryWrite s => cases this
  | readFile _ _ | createFile _ _ | replaceFile _ _ | bigQueryCheck _ _ _ _ | spawn _ _ =>
    exact ⟨by simp [Effect.cls], fun s hs => by cases hs⟩

end Flowtract.Effects
