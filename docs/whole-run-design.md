# The theorem about the whole path: design

Written on 2026-12-29 by the implementer (P1-8 of phase 20), not reviewed and not approved. Nothing of it is built except what the text names as proved. It goes on from docs/written-run-plan.md. Sizes are estimates.

**Decisions of the implementer on the open points.**

1. The premises of the theorem are exactly the sentences the report prints; each gets a typed kind, and its text is a function of the kind (W2).
2. The sentence "every node ... succeeds" is split: the order and the completeness of the run, and the absence of failures that come from outside the model (rights, quota, infrastructure), stay premises. The absence of errors of the SQL is a conclusion and is no premise in any form.
3. The sentences on the default collation, on rows that are left out and on the number of evaluations stay printed premises and do not become trust. The reference meaning permits the behaviour (through its `World`), and the premise excludes it. So nothing is added to the trust boundary.
4. The hypothesis on sizes has to say what the printed sentence says: numbers of the written run, not of every plan. If the theorem cannot be proved from that, the construct is changed or refused; the sentence is not widened quietly.
5. Constructs without a theorem at the end of the phase are refused (P1-10), those that today are accepted with a warning beside exit code 0 included.

Builds on docs/written-run-plan.md (target sketch, table of assumptions). What this adds or corrects: the reference side starts at the artifacts' JSON and not at Flowtract's
texts; every permitted order and parallel running; no `Case`, `RunWorld`, `Setting` on the reference side; every premise is the meaning of a printed sentence.
Nothing here is proved except what is marked. "Tool" = Dataform or dbt.

## 1. The statement

The Lean text at the end of this file compiles against 8f57d3cb; 6 definitions and the theorem are open there (`sorry`), the lemma `jobs_some` is proved:
the jobs of a node always have a run or a stop, so the relation of a run hides no stuck job.

```
theorem verified_written (i : Verify.Input) (L : Verify.Project) (x : Setup U)
  (hstep  : step sha x.si = .done format toFile i.translation)
  (hshape : L.toReqLib.shape = (libOf i.consts).toReqLib.shape) (hf : FactsHold i L)      -- answers of the Lean kernel (trust)
  (h      : Cli.exitCode (Verify.outcome i) = 0)
  (hsent  : Sent x.si.read x.si.target x.nodes)                                           -- what the tool sends, from the JSON
  (hnames : Names x)                                                                      -- which content the author's names mean
  (hp     : forall r, outcome i = .verified r -> forall q in printedPremises i r, Means x q)
  (ha     : the author's stated assumptions hold of x.tables, x.moment) :
  (some order has a run to the end) /\
  forall order, order.Perm x.nodes -> forall res, Runs .. order res ->
    exists w t, res = some (w, t) /\                       -- no error, no place without a meaning, no endless run
    forall out, x.site.finds w t target out -> exists rows, out = .ok rows /\ every .post proposition holds of rows, Columns ..
```

Own definitions of the reference side:
- `Node {name, after, sends, keeps, refreshable}`, `Sends = jobs (Kind -> List String) | view`, `Kind = create | refresh | update`; the kind follows from "is the table there" and "was a refresh asked".
- `Sent : ReadInput -> target -> List Node -> Prop`: per tool, over `Adapter.Json` only. A relation, because the tool chooses staging names. TO WRITE.
- `Spoken si node text code`, `SpokenQuery`: the analyzer's answers read as `Code`/`Stmt`. TO WRITE. The place of the trust in the analyzer.
- `Site {world : node -> World, reader, outer : moment -> Tables}`, `Warehouse = name -> rows | view`; views are evaluated when read, over what is written then.
- `Jobs`: each job begins with an empty memory (variables, temporary tables, transaction); tables with a dataset stay.
- `Runs`: a node starts after its declared dependencies ended. Order and parallel running are covered by one rule: a table of a node that is NOT before the reader may hold anything (`Blurred`), and its moments need only be behind its dependencies.
- `Means : PrintedPremise -> Prop`, `Names`, `Columns`. TO WRITE.

Allowed names from the product in it: `StepInput`, `ReadInput`, `Adapter.Json`, `Verify.outcome`, `printedPremises`, `Input`, `L`, `FactsHold`, and the reference semantics (`Code.Run`, `Stmt.Ev`, `Meaning`).
NOT allowed: `RawNode.jobs`, `Runs`/`Piece`/`mainJobs`/`UpdateStatement`, `Desk`, `Scope`, `start`, `before`, `Says`, `Shape`, `Core.*`, `nameIn`, `Delivered` (except in `hstep`), `Program`, `Setting`.

Points the owner of the design decides (my recommendation first):
1. `hp` quantifies over the PRINTED list. So a hypothesis without a printed sentence cannot exist, and a sentence without need is visible as `Means q = True`. Needs typed premises (3.D).
2. `Blurred` covers more than BigQuery does (any content, not a half-written one). It is true for the product only because an undeclared read of a node of the project is refused or judged as earlier content. If the order session keeps some undeclared reads (content of the earlier run), `Blurred` needs its three cases (before / after / either) instead of "anything".
3. A failed node ends the run with `none`. A re-run after a failure is a new run whose start is what the failed one left: covered by the premises on the state before, not by this theorem.

## 2. The chain that exists

"Delivered" = its hypothesis is `step .. = .done ..` (or the outcome), so it is about the real path.

| # | from -> to | theorem (file) | hypotheses, who discharges them | about what is delivered |
|---|---|---|---|---|
| 1 | JSON -> recognised, unmistakable reading | `Dataform.read_usable`, `Dbt.read_usable`, `recognise_usable`, `delivered_usable` (Adapter/Usable) | none | yes |
| 2 | JSON entry -> texts of a RawNode | `EntryOf`, `settled_entries`, `settled_texts`, `settled_names`, `entry_texts` (Adapter/Settled) | none | yes; about the project's own texts, not the tool's statements around them |
| 3 | RawNode -> the jobs | `RawNode.jobs` (Adapter/Sent) | is a definition of Flowtract | NO theorem; stated as trust in Adapter/Script |
| 4 | order of nodes, declared reads | `step_needed`, `step_graph`, `step_reads_declared`, `step_target_own`, `step_names_apart`, `step_apart` | step | yes |
| 5 | bytes of an answer -> tree | `Proto.decode_faithful`, `Tree.read_determines` | answer belongs to the request (trust) | yes |
| 6 | job text -> read script | `step_forms`, `step_statements`, `step_pieces`, `OfJobs`, `OriginWith` (step_origin) | step | yes, existential `t before texts cmds start outs all names` |
| 7 | written `Code` -> branches of the read script | `Code.run_said`, `straight_sim` (Reference*), `step_said_run`, `step_live_run` (Translate/ReferenceLive) | `Says` (straight forms only), one job, `normal`, `Moments`, no copies, no split, `W.Views`, `W.there`, meanings of one product world | yes for the straight forms; the other forms are only `Matched` under assumed conditions |
| 8 | branches -> lines of statements | `step_branches_run`, `step_lines_run`; `verified_branches` (Verify) discharges `normal` from exit 0 | `Setting`, `History` parts, `LossPlaces`/`Lapsing` for expiry | yes, one node at a time |
| 9 | lines, others writing, expiry -> planned trees of the closure | `step_meanwhile` (Translate/Meanwhile) | `History`, `AsRead` | yes, whole closure; silent about getting stuck |
| 10 | trees of the script -> nodes | `Tree.script_nodes`, `step_sound`, `step_run`, `step_realized`, `step_failed` | contracts, `Conforms`, `Fits` | yes |
| 11 | changing inputs -> one database | `step_separate`, `Separate.ev`, `history_database` | `History`, `schemaHolds` | yes |
| 12 | model -> goals -> outcome | `goals_run`, `verified_run` (EndToEnd), `verified_history` (Lifted), `verified_run_exists`, `verified_output_columns` | `hstep hshape hf h`; `Conforms`, `Fits`, `ClockFits` of the planned model; assumptions | yes |
| 13 | premises listed | `step_premises_kept`, `*_listed` (Verify/InputPremises) | step | texts only; no meaning |

Joined end to end today: 8 -> 12 (one node), 9 -> 12 (closure, after the branches are chosen). Not joined: 3 with anything; 7 with 9; nodes with each other on the written side.

## 3. Gaps

A. Hypotheses nobody discharges
1. Links 7: `Says` for the forms "条件を仮定して済" of docs/script-forms.md (loops, FOR, block end, handler that fails, SET (x,y), CASE x, EXECUTE IMMEDIATE, CALL, procedures, functions, transactions, SET @@time_zone, last RETURN, ALTER of columns, passed-over statements, statements in parts).
2. `normal` in 7 is discharged only in 8 (`verified_branches`); the same argument (a failing run contradicts `verified_run`) does it in 7. It needs `Setting` for every world `E'` the lemma quantifies over: sizes and conformity must hold for all of them, not for `E` only.
3. One product world: the reference has one `World` per node with free answers; 12 needs one `RunWorld`. Parts exist (`timely_all`, `Chosen.ordered`, `MomentsFit`), no theorem that builds `E`.
4. `Setting.sizes`, `.clock`, `.named`, `Program.moment` speak about the PLANNED model (`forall E' st`). A user can only confirm sizes of the real run. Missing: "sizes along every written run => `Fits` of the model for the plans that matter". As it stands (`forall st`) this is false in general: a planned intermediate count need not be one of the written run. Either `verified_history` is restated for the one `st` that realises the run (possible: `step_sound` picks it), or the sentence says what it means. This is the hardest open point outside the scripts.
5. `Regular`, `Fits (H k)`: from `schemaHolds` (done in `verified_history`), not carried to 7/8.
6. `W.isZone`, `World.refuses`, `World.Confirmed`, `Alterable`, answers with the declared number of columns: printed as sentences, assumed as hypotheses, no tie between the two.
7. "No table has the name given to a variable": true by `step_checked.named`, not joined.

B. Outcomes and rules missing on the reference side
1. `unknown` and `Forever`: 7 says nothing about them (9 neither about getting stuck). The theorem excludes them.
2. `Code.Run` has no loss of rows between statements (stage 4 of written-run-plan 6).
3. Several jobs; copies (`works_on_copy`); a statement read at several moments (`statement_in_parts`); others writing a table during the script (`written_alone`). These four are WARNINGS: `verify` ends with 0 beside them although no theorem covers them.
4. Query-only nodes and views (`OneQuery` branch): no `Code`. The tool sends CREATE TABLE AS / CREATE VIEW for them, so this is link 3 again plus one step rule each.
5. Views read later in the run: `Origin.view_permitted` uses the delivered tree; materialized views only per statement.

C. Objects that are not tied, or tied only existentially
1. The jobs (link 3). Flowtract writes them and proves about its own text. `Sent` is new. For the project's own texts `settled_texts` helps; the statements around them (staging table, MERGE, OPTIONS, drops, EXECUTE IMMEDIATE wrapper of an incremental Dataform table, INFORMATION_SCHEMA comparison) are left out of `RawNode.jobs` on purpose and need lemmas "leaves the same tables".
   What `Sent` says is itself trust in the tool, but it is then a readable definition apart from the planner, and an error in the planner is found by the proof.
2. `sql snap tables moved fades t before texts names is` in 6 to 8: existential. They have to be functions of `(si, node)`, or the composition over nodes gets a different witness each time.
3. `F` and the author's names: `verified_history` gives SOME `F`; `Names` has to define it for the reader of the report.
4. `SqlColumns` speaks about the planned statement, `Columns` about the written one.
5. Operations, procedures and library functions put before the closure, dbt hooks: `Sent` has to list operations as nodes; hooks stay a premise.

D. Premises against hypotheses (today all premises are strings; `PrintedPremise.reading`/`.statementSuccess` carry only text)
| printed | hypothesis today | state |
|---|---|---|
| unmodified output, tool version, own macros, compile state, no dependence on full refresh | `hsent` | no hypothesis can say it before `Sent` exists |
| standard statements | none (link 3) | same |
| no interference | `History`, `Moments.alone` | meaning exists, not tied |
| all nodes succeed, in the order of the dependencies | none | order: `Runs`. THE SENTENCE TAKES THE CONCLUSION AS A PREMISE: "Every node of the dependency closure that a run executes succeeds" (`completeRunAsks`). In `hp` it would make the first half of the theorem empty. To split: order and completeness of the run (premise); no failure from outside the model, such as rights, quota, infrastructure (premise); no error of the SQL (conclusion) |
| no job sent again (retry) | none | becomes "each job once" in `Runs` |
| expiration, partitions as declared | `LossPlaces`, `Lapsing`, `Conveys` | not tied; reference has no rule (B2) |
| Dataform empty table allowed | none | only of use inside `Sent` |
| input / existing schema | `schemaHolds`, `Fits` | tied in `verified_history` |
| input holds still inside a statement | `History.one` | not tied; also holds by construction (one moment per statement) |
| rows visible to the account | none | `Means` = the content read is the content stored |
| contracts | `Conforms` | tied for the model; for the written script `World.Keeps`, from which `outside_matched` shows `Matched.outside`. That a delivered translation passes `servesB` is not proved |
| sizes ("every number .. in this run") , clock | `Setting.sizes` (every plan), `.clock` | A4: the hypothesis asks more than the sentence says |
| SQL valid | none | "the engine accepts": `refuses` never true |
| no default collation; "dropped" (no error from left-out rows); "evaluations" (a row computed once) | none | each says that the engine does nothing beyond the meaning `Stmt.Ev`. No hypothesis can say it while `Stmt.Ev` lacks the behaviour. Either the reference meaning permits it and the premise excludes it, or it is declared a trust statement of the meaning (my recommendation; then `Means q = True` with that ground) |
| operation (five sentences) | none | "sent as one job": `Sent`; partitions, no view under the name: "the engine accepts"; inputs do not show written rows: `outer`; expiration of a table: `Runs` |
| target (view, materialized, stale), versions, zone of the reading | `isZone`; rest none | about the moment and content the reader finds: `Site.finds`, `outer` |
| statement passed over succeeds | `World.Confirmed` | not tied |
Hypotheses with no printed sentence: `World.Ages` between nodes, the analyzer answers for the text (trust text only), copies/several jobs/split (warnings, B3), sizes for ALL plans (A4: more than the sentence says), `World.read m t` = the parse of the computed text.

E. Trust, already stated, that stays: analyzer's answers mean the text; meaning of the resolved tree; kernel facts; answer belongs to request; transport; compiled Lean; one moment per statement.

## 4. Order of the work

Sizes: S up to one session-day, M two or three, L more. (Estimates from the sizes of earlier parts; not measured.)

Can start now, independent of the running sessions:
| | work | size | new files |
|---|---|---|---|
| W1 | reference of the whole run (`Node`, `Site`, `Jobs`, `Runs`), totality, monotone in `Blurred` | S | GoogleSql/Tree/Script/ReferenceWhole |
| W2 | typed premises: `PrintedPremise.reading` gets a closed kind instead of a text, text = function of the kind; `Means` total | M | Verify/Meaning; touches Render, Step (readingPremises) |
| W3 | `Sent` for Dataform and dbt from the JSON, then `sent_jobs`: every `Sent` text leaves the same tables as the text of `RawNode.jobs` | L (Dataform M, dbt M) | Adapter/SentDataform, SentDbt |
| W4 | sizes, clock, moment on the written run (A4); restate `verified_history` for the realising choice | M, risk high: do first | Verify/Lifted |
| W5 | several jobs in a row (`Jobs` -> the read script; removes `several_jobs`) | M | Translate/ReferenceJobs |
| W6 | query-only nodes and views as `Code` | S | with W1 |
| W7 | composition over nodes and orders, from an abstract per-node statement `NodeKept` (= what 7 will give); uses step_needed, step_graph, step_apart | M | Verify/Whole |
| W8 | witnesses of 6 as functions (C2) | M | touches Origin, OfJobs users |
| W9 | one `RunWorld` from the worlds of the nodes (A3), then `normal` in 7 from exit 0 (A2) | M | Verify/WholeWorld |

Has to wait:
| | work | for whom | size |
|---|---|---|---|
| X1 | remaining constructors of `Says` for delivered scripts, and "no `unknown`, no `Forever`" per form | script, lossy, main-check | L |
| X2 | loss of rows in `Code.Run` (stage 4, 5) | script | M |
| X3 | copies and statements in parts | lossy, script | M |
| X4 | the three cases of `Blurred`: content of an earlier run | order | S after it |
| X5 | keys written by operations, ALTER, settings | key, ops, partition | S each |
| X6 | full refresh with the table there, own table made by an earlier statement (P2-24) | syntax | S |
| X7 | `Spoken`: from the answers to `Code` | syntax (fields of the parse tree kept apart) | M |
| X8 | `verified_written` itself | all W, X1 to X3, X7 | M |

Recommended: W4 and W2 first (they can change the statement), W1+W6+W7 beside them, W3 as two workers. X8 can be proved early with one named hypothesis `NodeKept` for the forms not finished; it is NOT the theorem of the directive until that hypothesis is gone or the forms are refused.

## 5. Accepted today, and no theorem in sight

Checked by one small invented sample each with `translate` (Dataform, preOps of the target; state b9646535). Exit 0 = accepted.

Candidates for refusal under P1-10 unless a session takes them (requirement kept, reason and way out written down):
| | construct | observed | missing | way out |
|---|---|---|---|---|
| 1 | CALL of an outside procedure and EXECUTE IMMEDIATE, both by contract | without a contract 4; with one not tried here (accepted by `Shape.outside`, `effectPieces`) | `outside_matched` gives the simulation from "the contract is kept" (`World.Keeps`), the test is `servesB` | done, up to: a delivered translation passes `servesB`; a constructor in `Told` |
| 2 | contract that changes only the rows of a table (`ItemKind.refill`) | not tried | same | same, `item_refilled` |
| 3 | a function of the script whose body calls another function | 0 | `VarTypes.Sees` for nested calls | induction over the order of definition |
| 4 | a function with a result that is not fixed, or by contract, in SET/DECLARE or in a body | 0 (GENERATE_UUID in a body; contract function in SET) | `World.Agrees` cannot be used | `timely_all`; belongs to W9 |
| 5 | JavaScript function of the script, by contract | without a contract 4; with one not tried | meaning as a function of the contract | as 4 |
| 6 | a value of another type put into a variable (NUMERIC from INT64) | 0 | condition "constants of another type"; pairs outside `Takes` | table of the pairs the documents define, refuse the others |
| 7 | DECLARE inside a loop | 0 | the table of a left variable stays (`Scope.holdsAll`) | sim for the second round |

Accepted with a warning beside exit 0 and outside every theorem; refuse if the work is not done in this phase: several jobs (W5), copies, statements in parts (X3), `written_alone`.

Already refused, no candidate (sample ended with 4): function that reads a table, length limit inside ARRAY or STRUCT variables, FLOAT64 variables, text that cannot be determined. docs/script-forms.md and `formsTable` still list the first two as "条件を仮定して済" or as conditions of accepted forms: the document is behind the reader there (`formsTable`: row DECLARE; general conditions 2).

Not candidates (theorem exists under conditions that can be shown): loops, FOR, block end, handler that must fail (accepted, 0), SET (x,y), CASE x, computed EXECUTE IMMEDIATE, own procedures, transactions, constant time zone, last RETURN, statements in parts by key checks, ALTER of columns.

Limits: samples show acceptance of one spelling only. That the list is complete is not shown; `formsTable` is complete over the constructors of `Shape` and `Prog`, but its states other than "済 for delivered" are written by hand. A mechanical list comes with X1: refuse every constructor `partRole` does not have.

## 6. The signatures

```lean
import Flowtract.Verify.BranchesEstablished
import Flowtract.Verify.Render
import Flowtract.Translate.ReferenceLive

/-! Scratch of P1-8: signatures only. Never committed. Every `sorry` that is the body of a `def` is a definition still to be written on the reference side;
the only `sorry` that stands for a proof is that of `verified_written`. -/

namespace Flowtract.Whole

open Flowtract.Adapter (ReadInput)
open Flowtract.Translate (StepInput FullTables step)
open Flowtract.GoogleSql.Core (Value Err Table)
open Flowtract.GoogleSql.Tree (Stmt Meaning Tables State store)
open Flowtract.GoogleSql.Core (Each)
open Flowtract.GoogleSql.Tree.Reference (Code World Outcome)

/-! ## 1. What the official tool sends -/

inductive Kind where
  | create | refresh | update

/-- A node as the tool sees it. `sends`: the jobs, each one text, in order. A view has the text of its query. -/
inductive Sends where
  | jobs (texts : Kind → List String)
  | view (query : String)

structure Node where
  name : String
  /-- The declared dependencies that are nodes: the tool starts the node after they succeeded. -/
  after : List String
  sends : Sends
  /-- The table is kept between runs; a full refresh is allowed. -/
  keeps : Bool
  refreshable : Bool

/-- Which run the tool makes, from what is there and what was asked. -/
def Node.kind (n : Node) (there asked : Bool) : Kind :=
  if !n.keeps || !there then .create else if asked && n.refreshable then .refresh else .update

/-- The nodes an official tool runs for the target, by the JSON of its artifacts. A relation, because the tool chooses names (staging tables).
To be written per framework from the sources of the tool, over `Adapter.Json` only: no `RawNode`, `Runs`, `RawNode.jobs`, `UpdateStatement`. -/
def Sent (a : ReadInput) (target : String) (ns : List Node) : Prop := sorry

/-! ## 2. What a text says: the answers of the analyzer (trust) -/

/-- `code` is the script the parse of `text` and the resolved statements at its places say, according to the answers. To be written over the decoded answers (`Proto.Msg`),
with `Tree.Stmt` read from a resolved statement; no `Script.read`, `Shape`, `Cut`, `Flow`, `Reading`. -/
def Spoken (si : StepInput) (node text : String) (code : Code) : Prop := sorry
def SpokenQuery (si : StepInput) (node text : String) (q : Stmt) : Prop := sorry

/-! ## 3. A run -/

inductive Held where
  | rows (l : Table)
  | view (q : Stmt)

abbrev Warehouse := String → Option Held

/-- What surrounds one run of the pipeline. `outer M.moment`: the tables no node makes, as they stand at that moment. -/
structure Site where
  /-- Per node (two nodes that run at the same time draw their own random values); `reader` is who reads the target behind the run. The numbers of the moments are common. -/
  world : String → World
  reader : World
  outer : Nat → Tables

/-- What a name gives when it is read: a view is evaluated now, over what is written now. `d` bounds how deep views read views. -/
def Site.seen (s : Site) (w : Warehouse) (st : State) (M : Meaning) : Nat → Tables
  | 0, _, _ => False
  | d + 1, n, r => match w n with
    | none => s.outer M.moment n r
    | some (.rows l) => r = .ok (l.map store)
    | some (.view q) => ∃ res, Stmt.Ev M (st.tables (s.seen w st M d)) q res ∧ r = res.map (·.map store)

def Site.around (s : Site) (k : String) (w : Warehouse) : World :=
  { s.world k with
    there := fun n => match w n with | some _ => some true | none => (s.world k).there n
    before := fun st M n r => ∃ d, s.seen w st M d n r }

/-- A name with a dataset stays behind the job; a temporary one does not. -/
def permanent (n : String) : Bool := n.contains '.'

def Warehouse.after (w : Warehouse) (st : State) : Warehouse := fun n =>
  if permanent n then match st.lookup n with
    | some (some l) => some (.rows l)
    | some none => none
    | none => w n
  else w n

/-- The jobs of a node one after another; `none`: one of them does not end normally (an error, a place without a meaning, or no end). -/
inductive Jobs (s : Site) (k : String) : Warehouse → Nat → List Code → Option (Warehouse × Nat) → Prop
  | nil {w t} : Jobs s k w t [] (some (w, t))
  | next {w t c cs j m u r} : c.Run (s.around k w) j { now := t } (.on m) ∨ c.Run (s.around k w) j { now := t } (.returned m) → m.now ≤ u → Jobs s k (w.after m.tables) u cs r → Jobs s k w t (c :: cs) r
  | stops {w t c cs j o} : c.Run (s.around k w) j { now := t } o → (∀ m, o ≠ .on m ∧ o ≠ .returned m) → o ≠ .going → Jobs s k w t (c :: cs) none
  | endless {w t c cs} : c.Forever (s.around k w) { now := t } → Jobs s k w t (c :: cs) none

/-- Nothing gets stuck without a rule: the jobs of a node always have a run or a stop. -/
theorem jobs_some (s : Site) (k : String) : ∀ cs w t, ∃ r, Jobs s k w t cs r
  | [], _, _ => ⟨_, .nil⟩
  | c :: cs, w, t => by
    by_cases h : c.Forever (s.around k w) { now := t }
    · exact ⟨_, .endless h⟩
    · obtain ⟨n, h⟩ := Classical.not_forall.1 h
      obtain ⟨o, ho⟩ := GoogleSql.Tree.Reference.run_some (s.around k w) n c { now := t }
      by_cases hm : ∃ m, o = .on m ∨ o = .returned m
      · obtain ⟨m, hm⟩ := hm
        obtain ⟨r, hr⟩ := jobs_some s k cs (w.after m.tables) m.now
        exact ⟨r, .next (hm.elim (fun e => .inl (e ▸ ho)) (fun e => .inr (e ▸ ho))) (Nat.le_refl _) hr⟩
      · exact ⟨_, .stops ho (fun m => ⟨fun e => hm ⟨m, .inl e⟩, fun e => hm ⟨m, .inr e⟩⟩) (fun e => h (e ▸ ho))⟩

/-- `m` is behind `n` through declared dependencies. -/
def Before (ns : List Node) : String → String → Prop := Relation.TransGen fun m n => ∃ x ∈ ns, x.name = n ∧ m ∈ x.after

/-- What a node may find while the tool runs others at the same time: a table of a node that is not before it may hold anything. -/
def Blurred (ns : List Node) (n : Node) (w w' : Warehouse) : Prop :=
  ∀ x, w' x = w x ∨ ∃ m ∈ ns, m.name = x ∧ x ≠ n.name ∧ ¬ Before ns x n.name

open Classical in
/-- What the node changed, put onto what stood there. -/
noncomputable def Warehouse.with (w : Warehouse) (found left : Warehouse) : Warehouse := fun x => if left x = found x then w x else left x

/-- Every declared dependency ended at the moment `t` or before. -/
def Ready (n : Node) (ds : List (String × Nat)) (t : Nat) : Prop := ∀ m ∈ n.after, ∃ e ≤ t, (m, e) ∈ ds

/-- The nodes in one order the tool may take. `none`: a node does not end normally. -/
inductive Runs (si : StepInput) (s : Site) (asked : String → Bool) (ns : List Node) : List (String × Nat) → Warehouse → Nat → List Node → Option (Warehouse × Nat) → Prop
  | done {ds w t} : Runs si s asked ns ds w t [] (some (w, t))
  | view {ds w t n rest r text q} : Ready n ds t → n.sends = .view text → SpokenQuery si n.name text q →
      Runs si s asked ns ((n.name, t) :: ds) (fun x => if x = n.name then some (.view q) else w x) t rest r → Runs si s asked ns ds w t (n :: rest) r
  | node {ds w t n rest r texts cs f f' t0 t1 u} : Ready n ds t0 → n.sends = .jobs texts → Blurred ns n w f →
      Each (Spoken si n.name) (texts (n.kind (f n.name).isSome (asked n.name))) cs → t0 ≤ t → Jobs s n.name f t0 cs (some (f', t1)) → max t t1 ≤ u →
      Runs si s asked ns ((n.name, t1) :: ds) (w.with f f') u rest r → Runs si s asked ns ds w t (n :: rest) r
  | stops {ds w t n rest texts cs f t0} : Ready n ds t0 → n.sends = .jobs texts → Blurred ns n w f →
      Each (Spoken si n.name) (texts (n.kind (f n.name).isSome (asked n.name))) cs → t0 ≤ t → Jobs s n.name f t0 cs none → Runs si s asked ns ds w t (n :: rest) none

/-- What a reader of the target finds behind the run. -/
def Site.finds (s : Site) (w : Warehouse) (t : Nat) (target : String) (res : Except Err (List GoogleSql.Tree.Stored)) : Prop :=
  ∃ u M d, t ≤ u ∧ M = s.reader.meaning u u none ∧ s.seen w [] M d target res

/-! ## 4. The premises, one meaning for each sentence that is printed -/

/-- Everything a sentence of the report can be about. -/
structure Setup (U : Type) where
  si : StepInput
  nodes : List Node
  site : Site
  start : Warehouse
  asked : String → Bool
  /-- The tables under the names that statements of the author use, and the moments these can name. -/
  tables : FullTables U
  moment : RunMoment

/-- The meaning of one printed premise. A sentence with no meaning here is one the theorem does not need; the theorem has no premise that is not printed. -/
def Means {U : Type} (x : Setup U) : Verify.PrintedPremise → Prop := sorry

/-- `tables` and `moment` name what the run `w`, `t` found: the content of each reading under its name, one of them under the plain name. -/
def Names {U : Type} (x : Setup U) : Prop := sorry

/-- The output columns of the statement that makes the target, by the answers. -/
def Columns (si : StepInput) (ns : List Node) (target : String) (cs : List OutputColumn) : Prop := sorry

/-! ## 5. The theorem -/

theorem verified_written {sha : ByteArray → String} {format : Cli.Format} {toFile : Bool} {U : Type} (i : Verify.Input) (L : Verify.Project) (x : Setup U)
    (hstep : step sha x.si = .done format toFile i.translation)
    (hshape : L.toReqLib.shape = (Verify.libOf i.consts).toReqLib.shape) (hf : Verify.FactsHold i L)
    (h : Cli.exitCode (Verify.outcome i) = 0)
    (hsent : Sent x.si.read x.si.target x.nodes)
    (hnames : Names x)
    (hp : ∀ r, Verify.outcome i = .verified r → ∀ q ∈ Verify.printedPremises i r, Means x q)
    (ha : ∀ a ∈ i.stated, ∀ d : AssumptionDef, L.assume a = some d.toPremise → @d.holds x.moment x.tables.kept) :
    (∃ order w t, order.Perm x.nodes ∧ Runs x.si x.site x.asked x.nodes [] x.start 0 order (some (w, t))) ∧
    ∀ order, order.Perm x.nodes → ∀ res, Runs x.si x.site x.asked x.nodes [] x.start 0 order res →
      ∃ w t, res = some (w, t) ∧ ∀ out, x.site.finds w t x.si.target out → ∃ rows : Table, out = .ok (rows.map store) ∧
        ∀ p ∈ i.spec.propositions, p.kind = .post → ∃ rd, L.req p.statement = some rd ∧ Columns x.si x.nodes x.si.target rd.columns ∧
          @rd.post x.moment x.tables.kept rows := sorry

end Flowtract.Whole
```
