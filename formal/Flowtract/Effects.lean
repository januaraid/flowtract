import Flowtract.Cli

/-!
# Flowtract.Effects — what an operation may do to the outside world
(REQ-19, REQ-20, REQ-30, D03)

An operation of the command line acts on the outside world only through **effects**.
There are five classes, and they are kept apart:

| class | effect | permitted |
|---|---|---|
| local read | `readFile` | in the directories the invocation names |
| local write | `writeFile` | in the output directory the invocation names, under a plain file name |
| external communication | `network` | **never** |
| BigQuery | `bigQueryCheck` — run the generated check query of one assumption | only by the operation `run-checks`, only for assumptions of a specification a human approved |
| BigQuery | `bigQueryWrite` — anything that changes data, tables or settings | **never** |
| execution | `spawn` — run a checker program on an artifact | only inside a sandbox |

`allowed` is the permission; the implementation obligation is that every effect an
operation performs is allowed (`Permitted`). Proved about the permission:

* **Non-destructive by default.** Without an explicitly named output directory nothing is
  written (`no_write_without_out`). No operation changes anything on BigQuery
  (`no_bigquery_write`). Only the explicit operation `run-checks` runs a query
  (`bigquery_explicit`), and only the generated check queries of approved assumptions.
* **No external transmission.** No operation communicates with anything but BigQuery
  (`no_network`): Flowtract calls no AI and sends SQL, schemas, data and credentials
  nowhere.
* **Untrusted input does not widen the permission.** The permission is a function of the
  invocation — what the person or script typed — and of the assumptions of the approved
  specification. No compiled artifact, SQL text, Lean source, proof artifact, explanation
  or other product appears in it (`allowed` takes none of them). A file name derived from
  untrusted input is used only if it is a plain name (`write_confined`,
  `safeName_no_separator`).
* **No arbitrary command.** The programs that can be run are a fixed, closed list
  (`Program`); there is no effect "run this command line".

**Lean artifacts are untrusted programs.** Lean source — written by a person or generated
by an AI — can run arbitrary code while it is elaborated (macros, elaborators,
initializers, compile-time evaluation), and a proof object is a file from an untrusted
origin. The axiom audit and the kernel check say whether a proof is *valid*; they say
nothing about what processing the file may *do* to the machine. These are different
problems. Therefore every program run on such an artifact runs in a sandbox
(`spawn_sandboxed`).

**External trust boundary.** The specification states the permission. Enforcing it —
that a path is really inside a directory (symbolic links, device names, case folding),
that the sandbox really denies network and file access, that the BigQuery credentials in
use cannot write — depends on the operating system, the sandbox mechanism and the
permissions configured for the account. These are not proved here.
-/

namespace Flowtract.Effects

open Flowtract Flowtract.Cli

/-- The external programs an operation can run. A closed list. -/
inductive Program where
  /-- Elaborates Lean source into proof objects. Executes code contained in the source. -/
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
  /-- Create or replace a file `name` in directory `dir`. -/
  | writeFile (dir name : String)
  /-- Communicate with anything other than BigQuery. -/
  | network (destination : String)
  /-- Run the generated check query (a query that only reads) of one assumption. -/
  | bigQueryCheck (assumption : String × Digest)
  /-- Change data, tables, views, routines or settings on BigQuery. -/
  | bigQueryWrite (statement : String)
  | spawn (program : Program) (isolation : Isolation)
  deriving DecidableEq, Repr

inductive EffectClass where
  | localRead
  | localWrite
  | externalCommunication
  | bigQuery
  | execution
  deriving DecidableEq, Repr

def Effect.cls : Effect → EffectClass
  | .readFile .. => .localRead
  | .writeFile .. => .localWrite
  | .network _ => .externalCommunication
  | .bigQueryCheck _ => .bigQuery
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

/-- What an invocation grants. -/
structure Grant where
  invocation : Invocation
  /-- The assumptions of the specification, if a human approved it; none otherwise. -/
  approvedAssumptions : AssumptionSet

/-- The grant of an invocation about a request: the assumptions count only if the
specification is approved. -/
def grantOf (c : Checkers) (inv : Invocation) (r : Request) : Grant :=
  ⟨inv, if approvalOk c r then r.spec.allAssumptions else []⟩

/-- The directories an invocation names. -/
def readRoots (inv : Invocation) : List String :=
  [Opt.project, .requirements, .artifact, .out].filterMap inv.get

def runsCheckers (o : Operation) : Bool :=
  o == .check || o == .verify || o == .release

/-- **The permission.** -/
def allowed (g : Grant) : Effect → Bool
  | .readFile dir _ => (readRoots g.invocation).contains dir
  | .writeFile dir name => g.invocation.get .out == some dir && safeName name
  | .network _ => false
  | .bigQueryCheck a =>
    g.invocation.operation == .runChecks && g.approvedAssumptions.contains a
  | .bigQueryWrite _ => false
  | .spawn _ iso => runsCheckers g.invocation.operation && iso == .sandbox

/-- Everything an operation did is permitted. The obligation of the implementation. -/
def Permitted (g : Grant) (trace : List Effect) : Prop := ∀ e ∈ trace, allowed g e = true

/-- **No external transmission**, under any invocation. -/
theorem no_network (g : Grant) (d : String) : allowed g (.network d) = false := rfl

/-- **Nothing on BigQuery is changed**, under any invocation. -/
theorem no_bigquery_write (g : Grant) (s : String) : allowed g (.bigQueryWrite s) = false :=
  rfl

/-- **Writes are confined**: only into the output directory the invocation names, under a
plain file name. -/
theorem write_confined (g : Grant) (dir name : String)
    (h : allowed g (.writeFile dir name) = true) :
    g.invocation.get .out = some dir ∧ safeName name = true := by
  simpa [allowed] using h

/-- **Nothing is written unless an output directory is named.** -/
theorem no_write_without_out (g : Grant) (hn : g.invocation.get .out = none)
    (dir name : String) : allowed g (.writeFile dir name) = false := by
  simp [allowed, hn]

/-- **A query runs on BigQuery only on the explicit operation**, and only the generated
check of an assumption of the granted set. -/
theorem bigquery_explicit (g : Grant) (a : String × Digest)
    (h : allowed g (.bigQueryCheck a) = true) :
    g.invocation.operation = .runChecks ∧ a ∈ g.approvedAssumptions := by
  simpa [allowed] using h

/-- A check runs only for an assumption of a specification a human approved in its
present content. -/
theorem bigquery_requires_approval (c : Checkers) (inv : Invocation) (r : Request)
    (a : String × Digest) (h : allowed (grantOf c inv r) (.bigQueryCheck a) = true) :
    inv.operation = .runChecks ∧ ApprovalValid c r ∧ a ∈ r.spec.allAssumptions := by
  obtain ⟨hop, hm⟩ := bigquery_explicit _ a h
  refine ⟨hop, ?_⟩
  simp only [grantOf] at hm
  cases hap : approvalOk c r with
  | false => simp [hap] at hm
  | true => exact ⟨(approvalOk_iff c r).1 hap, by simpa [hap] using hm⟩

/-- Verifying, releasing, checking, describing, instructing and making the review view
never touch BigQuery. -/
theorem no_bigquery_unless_run_checks (g : Grant) (hop : g.invocation.operation ≠ .runChecks)
    (e : Effect) (he : e.cls = .bigQuery) : allowed g e = false := by
  cases e with
  | bigQueryCheck a => simp [allowed, hop]
  | bigQueryWrite s => rfl
  | readFile _ _ | writeFile _ _ | network _ | spawn _ _ => cases he

/-- **A checker program runs only in a sandbox.** -/
theorem spawn_sandboxed (g : Grant) (p : Program) (iso : Isolation)
    (h : allowed g (.spawn p iso) = true) : iso = .sandbox := by
  have := h
  simp only [allowed, Bool.and_eq_true, beq_iff_eq] at this
  exact this.2

/-- Reads stay in the directories the invocation names. -/
theorem read_confined (g : Grant) (dir name : String)
    (h : allowed g (.readFile dir name) = true) :
    ∃ o ∈ [Opt.project, .requirements, .artifact, .out], g.invocation.get o = some dir := by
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
  | readFile _ _ | writeFile _ _ | bigQueryCheck _ | spawn _ _ =>
    exact ⟨by simp [Effect.cls], fun s hs => by cases hs⟩

end Flowtract.Effects
