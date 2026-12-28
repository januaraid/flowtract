# Hand-over of branch d20-key (pushed as wip/d20-key): declared keys

Written for somebody who knows only the public repository. Every sample is invented.

## 1. Goal
BigQuery does not enforce PRIMARY KEY and FOREIGN KEY, but its optimizer relies on them, so rows that break a declared key give other results than the formal model has. Therefore:
1. every declaration of a key in the object of verification is recognised;
2. wherever a statement can read a table with a declared key, the key has been asked (a node whose name ends in `#keyed`, part of normal execution), or the run counts as failing;
3. a key of data that the pipeline makes is never replaced by an outside premise; premises are for external inputs and for the state before the run only;
4. a refusal is a stopgap, not a completion: the requirement stays, and the unfinished content, the reason and the way out are recorded.

**The rule (decided):** a key whose parent is not made by this pipeline is asked before its first read, unless a listed premise covers it that the project's own declarations do not contradict. In practice: every FOREIGN KEY of a
table that is there before the first statement is asked first, because its parent can change in any way between two runs (expiration, a DELETE, another writer). A PRIMARY KEY is asked first only where another entry of the
project writes the table too; otherwise the premise "nobody but these statements adds or changes rows" (`GoogleSql.earlierText`) covers it, and a loss of rows cannot break a primary key.

## 2. Commits, oldest first
- `d1900ab4` the state that was reviewed (section 5).
- `27789e15` merge of an earlier main; `d8897aa8` KeysFirst.lean; `9e945063` `asked_kept`/`KeptAtEnd`. At 9e945063 all targets built (exit 0) and the audit ended with 0: 75,885 declarations, 24,418 theorems, 1,753 required references, 0 violations.
- `676c871a` merge of main 3cc1d7df. **Not confirmed by a build of exactly this state.** The build before it reported one failed module, Traceability, because main has a `Flowtract.Translate.step_first` too
  (Translate/Ends.lean); whatever imports Traceability was therefore not built. (The commit message says a little more than that.) Mine was then renamed to `step_keys_first`. No audit was run on it.
- `fe316915` **WIP, does not build as far as known: no Lean file of it was ever compiled.** Expect ordinary errors.

## 3. What fe316915 contains (all uncompiled)
- **M1.** `Scope.checkOf`, `Scope.firstChecks others read` (GoogleSql/Tree/Script/Read.lean); `RawNode.refilled` replaced by `rewritten` and `readKeys` (Adapter.lean, Adapter/Logs.lean `RawNode.withKeys`, Adapter/Read.lean `linkedNodes`);
  `RawNode.Watched`, `linked_watched`, `watched_entries` (Adapter/Settled.lean); `Start.first` without `Start.changed` (Translate/Step.lean); `Between`, `Restores`, `first_kept`, `AskedFirst`, `chosen_first`, `step_keys_first` (Translate/KeysFirst.lean);
  `check_asked`, `declared_key_asked` (KeysAsked.lean); `first_keys` (KeysStand.lean), whose only assumption left is on primary keys of tables that no other entry writes. `queryOnly` also demands `readKeys.isEmpty` (Translate/Phases.lean).
- **M6.** `lateKey?` accepts a key found by computing if the node asks it at the end of every run, no statement reads the table (`Command.leavesUnread`, `Done.leavesUnread`) and it is no LIKE/COPY/CLONE source. `strayKey?`, second branch, refuses only if
  some node reaches both tables without the key in `readKeys`; its message no longer offers "Declare no foreign key". New `hiddenKey?` (a known first key whose parent the node does not see), `Done.meets`, `readThrough`; chain `keyFault?`.
- **M2, M3, M4.** `GoogleSql/Tree/Script/KeysDeclared.lean`: meaning of declarations from the analyzer's answer alone (`RawKey.Is`, `RawAction.MayEnd`, `RawAction.Names`, `RawStmt.MayEnd`, `.Names`, `.Adds`, `.Takes`), then
  `commands_kept`, `commands_added`, `commands_taken`, `commands_named`, `item_keysLeft`. `Translate/KeysAlong.lean`: `Standing` (which key is there; uses none of `keysOf`, `keyCheck`, `keysLeft`), `Trail`, `Jobs.trail`, `Follows`,
  `StartsWith`, `HoldsAlong`, `holds_along` and the theorem **`step_keys_hold`**: for every script of a delivered translation, from the first checks to the last statement, at every place, every key that stands there is kept by the rows of
  that moment, or the run does not come so far. It has no free `gone`: `KeysStand` is used with `[]`.
- `Scope.owed`/`Surroundings.owed` now has a type of its own (columns, table, places, types, columns of that table) in place of `KeyFact`, so that an owed fact is always a `.refers`.
- **M5 and the minor findings.** Titles of `step_keys` and `step_told`; docstring of `last_keys`; the KeyCells limit and the limit on rows that expire after the first check are back in Traceability.lean; docs/translate-guide.md states the rule,
  says "not for operations", and marks the refusals as temporary.
- docs/completion-plan.md 5.17 lists three unfinished parts, and REQ-08 has a condition without a proposition for each. Words: Words/Parts/Key.lean, Words/Conversion.lean, Words/Parts/TreeMeaning.lean.
- The observation of section 6: research/googlesql-full/bigquery-d20 (README.md and `lost` in answers.json).

## 4. What is left, in order
1. Build in this order and fix: `Flowtract.GoogleSql.Tree.Script.KeysAsked`, `.KeysStand`, `.KeysDeclared`, `Flowtract.Adapter.Settled`, `Flowtract.Translate.KeysHold`, `.KeysFirst`, `.KeysAlong`, `.KeysTold`, `.Refusal`, `Flowtract.Words.Parts.Key`,
   then `Flowtract.Traceability Flowtract.Traceability.Open Flowtract.Words Flowtract flowtract-model flowtract-read flowtract-translate flowtract-verify flowtract-readings Generator Reader Translator Verifier`, then `lake env lean scripts/Audit.lean`.
   Likely trouble: the case names after `split` in `item_keysLeft` (`case h_8`); `RawStmt.Adds.alter` in `commands_added`; `cases c <;> cases e` in `Follows.item`; the `rfl` arguments of `holds_along` for operations (`fadingNode` changes only
   `expires`); Assess modules that use `queryOnly` (Diagnosis, Kept, Once).
2. **Try once, and undo it:** take the foreign keys out of `Scope.firstChecks`. `step_keys_hold` and `step_keys_first` must no longer be provable. Do the same with one branch of `keysOf`. State the result in the commit or the report; add no permanent test.
3. **Loss of rows during the run, and copies (the open part of M2/M3).** `step_keys_hold` speaks of `w.first` and the statements as read, before `Script.commands` writes losses (`withLoss`, `lossNow`) and copies (`onCopies`) into them, and it assumes
   `Steady` for the child and the parent. So a loss *before* the run is covered, a loss *between the first check and a later read* is not. To join with `wip/d20-lossy` (1476d9b3; it was under re-review, so take it only when it is on main):
   - `GoogleSql/Tree/Script/Free.lean`: `Script.Free D W E S A st C xs res` is a run in which rows go wherever they can. `Script.Free.carry` lifts any invariant of the state that every statement keeps (`hs`) and that a gap keeps (`hl`, for
     `Wear.Gap`). `Script.Free.keeps` is the same for a property of the rows of one table that fewer rows still have.
   - A primary key is a property of one table that fewer rows keep: use `Script.Free.keeps`. A foreign key is about two tables, and losing rows of the parent breaks it: `keeps` does not apply. Use `carry` with the invariant "every standing key
     whose parent cannot lose rows holds".
   - Needed for that: `GoogleSql.Tree.item_keys` (KeysStand.lean) restated for `Step.Free`; the set of tables that can lose rows taken from the delivered `Wear` (`A.now`), never a free parameter; that theorem of the lossy branch which connects the
     delivered statements with a `Script.Free` run.
   - For a foreign key whose parent can lose rows during the run, decide by proof what is so: each read may still find the lost row (losses are chosen per reading, `Stmt.losses_ev`), so the result an optimizer gives from the key is among the
     permitted ones. State that, or place a check. One exception known to be open: a foreign key of a table beside the node to the node's own expiring table (no check stands after `lossNow`).
   - What stays open goes into the limits of the REQ-08 condition and into 5.17. Do not call it proved.
4. Other limits of `step_keys_hold`, to be closed or kept as stated limits: a foreign key of an enforced dbt contract is not counted as standing right after the table is made (`owed`); the primary key written in CREATE TABLE IF NOT EXISTS; the key of an
   `ADD CONSTRAINT IF NOT EXISTS` when an earlier statement names the same key, on any table; tables in `Scope.given` (written by processing that a contract describes); `Steady` is missing from the limits text in Traceability.lean, add it.
5. Full feedback for computed keys (found only by evaluating a text): put the found key into `RawNode.known` and read again, with a proof that this ends and that every key found is asked like a declared one. Judged larger than a day: about sixty
   theorems on delivered translations, `Assess.attempt_eq` and the bound on analyzer requests are concerned. Recorded in 5.17; leave it recorded unless there is time.
6. Unproved and recorded: that recognition of declarations in the texts of entries outside the closure misses nothing. Exactly `keysIn`, `copiesIn`, `KeyNames.tables`, `KeyNames.parentsOf`, `Writer.keysUnread`.
7. Known overdemand, stated in the guide: a script that begins with DROP CONSTRAINT is still asked for that key first.
8. Runs with new executables: the samples of section 7; `verify` of testdata/shop/keys, Dataform and dbt (the configurations are the `*.toml` files in testdata/shop/keys/flowtract, the artifacts are in testdata/shop/artifacts/real/keys): customers
   and last_orders are expected to end with 0, customers_ungrouped and last_orders_ungrouped with 1; the listed cases of testdata/shop/artifacts/TRANSLATE-CASES.md. More checks at the start can change the goals of incremental fixtures:
   committed Goals.lean and Proofs.lean may have to follow, and a proof may need a premise on the earlier rows.
9. Not regenerated, note the need: generated Goals.lean of fixtures, saved results, Help/Table.json, the viewer module. The wording of `earlierText` changed. The semantics digest changes.

## 5. Findings of the independent review of d1900ab4 (complete; my answer in brackets)
No critical finding.
**Released development build v0.1.0-dev.6:** `verify` ends with 0, VERIFICATION ESTABLISHED, on sample p2, whose requirement is broken in a run that the pipeline itself causes. Run 1 with raw.s = {1} leaves m.p = {1} and log.c = {1}. 30 days later the
declared expiration has emptied m.p, and raw.s = {}. Both assumptions hold. BigQuery relies on the foreign and the primary key and need not read m.p: renewed = {1}, and m.p gets the row 1. The model has renewed = {}. A listed outside premise is false in
that run (for log.c: "if it has a foreign key, its values occur in the table it refers to; whenever the table is read"), so it is not a silent one; but nothing connects the declared expiration of m.p with the key of log.c, another premise reassures, and
a user who confirms the premises one by one finds each plausible. Limits: log.c must be a table beside the node, not a node of its own; the join must be read before the first check; the script must take the orphans away before the next check.

Major:
- **M1.** The same pattern is still delivered when the parent is an outside table that the project itself declares as expiring (s2 by translate, p3 as a work package). m.k is incremental with FK (id) to the declared input raw.e, which has
  `expires := .partitions "day" .day 2592000000`; the update begins with a join of the two, and no `#keyed` node stands before it. The state is excluded only by the premise that no row the earlier rows refer to was removed, which the declared
  expiration contradicts. Cause: `Start.first` added only the node's own name when it expires, `startOf` only refilled and moved tables. Without an expiration (s2n) the same premise covers any change of the outside parent. Not carried to `verify`.
  [Every foreign key is asked first now; uncompiled.]
- **M2.** No theorem says that the repair is there. `first_keys` spoke of an arbitrary list `changed` and assumed (`hb`) every key whose parent is not in it. With the repair removed every listed statement would stay true. `KeysStand` further needs
  `Steady` of child and parent: it covers a loss before the run, none while the run goes on; for a child that itself loses rows then, its primary key is excluded too. [`step_keys_first`, `step_keys_hold`; uncompiled; the loss during the run is open.]
- **M3.** `gone` and the first hypothesis are tied to nothing delivered: `gone` is a free parameter of `item_keys`, `step_keys`, `first_keys`, `last_keys`, `keys_lost`; `hb` is met only by the premise `earlierText`, which the theorem did not name.
  There is no theorem from the first statement to the last, nor one with `withLoss`/`onCopies`. [As M2; the join with withLoss/onCopies is open.]
- **M4.** What is compared is defined by the deciding functions: KeysStand, KeysBetween, `left_known` and `step_told` quantify over `keysOf`, `keyCheck`, `keysLeft`, `strayKeys`, `keyKept`, the functions that place checks and refuse. A declaration that
  `keysOf` drops (a foreign key whose parent columns are unknown) is in none of the statements. No input was found that reaches it. [`Standing`; uncompiled.]
- **M5.** Titles say more than the propositions. `step_keys`: "every key is kept by the rows", with the exceptions Steady, gone and pending only in the docs. `step_told`: "premises are only about tables that the SQL does not write" is false as a sentence
  (`earlierText` is about tables the pipeline writes), and the proposition does not mention `keyPremises`; it restates `keyFault? = none`. [Titles changed; check them against the propositions once these build.]
- **M6.** Two refusals are wider than needed; dev.6 delivered both samples. `lateKey?`, sample `computed`: an incremental table whose primary key comes from EXECUTE IMMEDIATE with a script variable, nothing reads the table before the declaration.
  `strayKey?`, second branch, sample `outside_in`: a foreign key that another entry declares from an outside input to a table of the pipeline; the message asked the user to give the key up, although it can be asked where the child is read. The other two
  refusals are right. Not run by the reviewer: whether the way out for `late_fk_in` works (declare the dependency), a sample that reaches `referredKey?` itself, the first branch of `strayKey?`. None of the refusals was recorded as temporary. [Section 3.]

Minor:
- **m1.** The text of `last_keys` said that the excluded keys are listed as outside premises; they are refused, or cannot exist. [Changed.]
- **m2.** The limit that `key_checked`/`reference_checked` assume `KeyCells` was removed from Traceability.lean, while both stay listed with that hypothesis. [Back.]
- **m3.** docs/translate-guide.md: "Flowtract adds an outside parent to the dependencies" is not true for an operation. [Changed.]
- **m4.** The new limits do not say that the first check for an expiring parent has no theorem. [Replaced by the present limits.]

Cleared by the reviewer's runs at d1900ab4: p2 (a check stands before the read of `renewed`); a constant foreign key to an outside table that is no dependency (check added); another node that empties the parent beside its query (refused); a later node that
reads child JOIN expiring parent (checks present, loss modelled per reading); a node that writes an expiring declared parent beside its query (refused); a computed foreign key text with the parent as dependency (both checks placed).
Not tried: dbt; contracts that write keyed tables; LIKE/COPY/CLONE; onCopies with keys; p3 up to `verify`. Proof bodies of KeysAsked and KeysStand were read in part only.

## 6. Observation on BigQuery (2026-12-28, single runs, invented tables)
Parent p(id, day) partitioned by day with PRIMARY KEY (id); child c(pid) with FOREIGN KEY to p(id), one row whose value was in p. The row of p was gone by partition expiration; in a second case by DELETE. In both, COUNT(*) of p is 0 and
`SELECT c.pid FROM c JOIN p q ON c.pid = q.id` returns 1, also when written into a temporary table. With q.day in the output there is no row. Both keys still exist after the expiration. A finite observation, not a proof.

## 7. Samples (Dataform compile results, written by hand; no output of a CLI)
A Lean project needs the inputs below as `schemas` in flowtract.toml. Expected of the branch once it builds: p2 (target demo-shop.m.p), s2 and p3 (target demo-shop.m.k) deliver a `#keyed` node before the first statement that reads the join; `computed` and
`outside_in` (target demo-shop.m.o) are accepted with a check. p2 with dev.6 is the established verification of section 5. Lean inputs of s2, `computed` and `outside_in`: raw.o(id INT64, cid INT64), raw.c(id INT64), and raw.e as in p3.

### p2
```json
{"tables":[{"type":"incremental","target":{"schema":"m","name":"p","database":"demo-shop"},"query":"SELECT s.id, CURRENT_DATE() AS day FROM `demo-shop.raw.s` s","disabled":false,"fileName":"definitions/m.p.sqlx","dependencyTargets":[{"schema":"log","name":"c","database":"demo-shop"},{"schema":"raw","name":"s","database":"demo-shop"}],"hermeticity":"NON_HERMETIC","canonicalTarget":{"schema":"m","name":"p","database":"demo-shop"},"enumType":"INCREMENTAL","protected":true,"incrementalQuery":"SELECT x.pid AS id, CURRENT_DATE() AS day FROM renewed x UNION ALL SELECT s.id, CURRENT_DATE() AS day FROM `demo-shop.raw.s` s","onSchemaChange":"IGNORE","incrementalStrategy":"INCREMENTAL_STRATEGY_UNSPECIFIED","bigquery":{"partitionBy":"day","partitionExpirationDays":30},"preOps":["DELETE FROM `demo-shop.log.c` WHERE TRUE"],"postOps":["ALTER TABLE `demo-shop.m.p` ADD PRIMARY KEY (id) NOT ENFORCED","ALTER TABLE `demo-shop.log.c` ADD CONSTRAINT IF NOT EXISTS fk FOREIGN KEY (pid) REFERENCES `demo-shop.m.p` (id) NOT ENFORCED","INSERT INTO `demo-shop.log.c` (pid) SELECT id FROM `demo-shop.m.p`"],"incrementalPreOps":["CREATE TEMP TABLE renewed AS SELECT c.pid FROM `demo-shop.log.c` c JOIN `demo-shop.m.p` q ON c.pid = q.id","DELETE FROM `demo-shop.log.c` WHERE TRUE"],"incrementalPostOps":["INSERT INTO `demo-shop.log.c` (pid) SELECT id FROM `demo-shop.m.p`"]}],"operations":[],"assertions":[],"projectConfig":{"warehouse":"bigquery","defaultSchema":"staging","assertionSchema":"assertions","defaultDatabase":"demo-shop","defaultLocation":"US"},"graphErrors":{},"declarations":[{"target":{"schema":"log","name":"c","database":"demo-shop"},"fileName":"definitions/log.c.sqlx","canonicalTarget":{"schema":"log","name":"c","database":"demo-shop"}},{"target":{"schema":"raw","name":"s","database":"demo-shop"},"fileName":"definitions/raw.s.sqlx","canonicalTarget":{"schema":"raw","name":"s","database":"demo-shop"}}],"dataformCoreVersion":"3.2.1","targets":[{"schema":"m","name":"p","database":"demo-shop"},{"schema":"log","name":"c","database":"demo-shop"},{"schema":"raw","name":"s","database":"demo-shop"}],"jitData":{}}
```
Inputs and requirements of p2:
```lean
import Flowtract.Schema
namespace Key
open Flowtract.Schema
def inputs : List Table :=
  [ { table := "demo-shop.log.c", columns := [ { name := "pid", type := .int64 } ] },
    { table := "demo-shop.raw.s", columns := [ { name := "id", type := .int64, mode := .required } ] } ]
end Key
```
```lean
import Flowtract.Verify
import Flowtract.Spec
import Key.Inputs
namespace Key
open Flowtract Flowtract.GoogleSql.Core
/-- 意味: 実行の前の `m.p` は、在れば、空である。古い行は、期限で消えた。 -/
def gone : AssumptionDef :=
  { tables := ["demo-shop.m.p"]
    pred := fun db => ∀ t, db "demo-shop.m.p" = some t → t = [] }
/-- 意味: この実行に、新しい親は届いていない。 -/
def noNew : AssumptionDef :=
  { tables := ["demo-shop.raw.s"]
    pred := fun db => ∀ t, db "demo-shop.raw.s" = some t → t = [] }
/-- 題名: 期限で消えた親は、作り直されない -/
def notMadeAgain : ReqDef :=
  { target := "demo-shop.m.p"
    columns := [⟨"id", .int64⟩, ⟨"day", .date⟩]
    post := fun _ t => t = [] }
def systems : List Flowtract.Spec.System :=
  [ { target := "demo-shop.m.p"
      title := "Parents"
      commonAssumptions := [``Key.gone, ``Key.noNew]
      requirements := [ { id := "K-01", title := "A parent that expired is not made again.", conditions := [ { text := "A parent that expired is not made again.", propositions := [ { id := "K-01.not", statement := ``Key.notMadeAgain } ] } ] } ] } ]
end Key
```

### s2
```json
{"tables":[{"type":"incremental","target":{"schema":"m","name":"k","database":"demo-shop"},"query":"SELECT id FROM `demo-shop.raw.e`","disabled":false,"fileName":"definitions/m.k.sqlx","dependencyTargets":[{"schema":"raw","name":"e","database":"demo-shop"}],"hermeticity":"NON_HERMETIC","canonicalTarget":{"schema":"m","name":"k","database":"demo-shop"},"enumType":"INCREMENTAL","protected":false,"incrementalQuery":"SELECT k.id FROM `demo-shop.m.k` k JOIN `demo-shop.raw.e` e ON k.id = e.id","onSchemaChange":"IGNORE","incrementalStrategy":"INCREMENTAL_STRATEGY_UNSPECIFIED","postOps":["ALTER TABLE `demo-shop.m.k` ADD CONSTRAINT IF NOT EXISTS fk FOREIGN KEY (id) REFERENCES `demo-shop.raw.e` (id) NOT ENFORCED"],"incrementalPostOps":["ALTER TABLE `demo-shop.m.k` ADD CONSTRAINT IF NOT EXISTS fk FOREIGN KEY (id) REFERENCES `demo-shop.raw.e` (id) NOT ENFORCED"]}],"operations":[],"assertions":[],"projectConfig":{"warehouse":"bigquery","defaultSchema":"staging","assertionSchema":"assertions","defaultDatabase":"demo-shop","defaultLocation":"US"},"graphErrors":{},"declarations":[{"target":{"schema":"raw","name":"o","database":"demo-shop"},"fileName":"definitions/raw.o.sqlx","canonicalTarget":{"schema":"raw","name":"o","database":"demo-shop"}},{"target":{"schema":"raw","name":"c","database":"demo-shop"},"fileName":"definitions/raw.c.sqlx","canonicalTarget":{"schema":"raw","name":"c","database":"demo-shop"}},{"target":{"schema":"raw","name":"e","database":"demo-shop"},"fileName":"definitions/raw.e.sqlx","canonicalTarget":{"schema":"raw","name":"e","database":"demo-shop"}}],"dataformCoreVersion":"3.2.1","targets":[{"schema":"m","name":"k","database":"demo-shop"},{"schema":"raw","name":"o","database":"demo-shop"},{"schema":"raw","name":"c","database":"demo-shop"},{"schema":"raw","name":"e","database":"demo-shop"}],"jitData":{}}
```

### p3
```json
{"tables":[{"type":"incremental","target":{"schema":"m","name":"k","database":"demo-shop"},"query":"SELECT e.id FROM `demo-shop.raw.e` e","disabled":false,"fileName":"definitions/m.k.sqlx","dependencyTargets":[{"schema":"raw","name":"e","database":"demo-shop"}],"hermeticity":"NON_HERMETIC","canonicalTarget":{"schema":"m","name":"k","database":"demo-shop"},"enumType":"INCREMENTAL","protected":true,"incrementalQuery":"SELECT x.id FROM renewed x","onSchemaChange":"IGNORE","incrementalStrategy":"INCREMENTAL_STRATEGY_UNSPECIFIED","postOps":["ALTER TABLE `demo-shop.m.k` ADD CONSTRAINT IF NOT EXISTS fk FOREIGN KEY (id) REFERENCES `demo-shop.raw.e` (id) NOT ENFORCED"],"incrementalPreOps":["CREATE TEMP TABLE renewed AS SELECT k.id FROM `demo-shop.m.k` k JOIN `demo-shop.raw.e` e ON k.id = e.id","DELETE FROM `demo-shop.m.k` WHERE TRUE"]}],"operations":[],"assertions":[],"projectConfig":{"warehouse":"bigquery","defaultSchema":"staging","assertionSchema":"assertions","defaultDatabase":"demo-shop","defaultLocation":"US"},"graphErrors":{},"declarations":[{"target":{"schema":"raw","name":"e","database":"demo-shop"},"fileName":"definitions/raw.e.sqlx","canonicalTarget":{"schema":"raw","name":"e","database":"demo-shop"}}],"dataformCoreVersion":"3.2.1","targets":[{"schema":"m","name":"k","database":"demo-shop"},{"schema":"raw","name":"e","database":"demo-shop"}],"jitData":{}}
```
```lean
import Flowtract.Schema
namespace Key
open Flowtract.Schema
def inputs : List Table :=
  [ { table := "demo-shop.raw.e", columns := [ { name := "id", type := .int64 }, { name := "day", type := .date } ], expires := .partitions "day" .day 2592000000 } ]
end Key
```
```lean
import Flowtract.Verify.Reads
import Flowtract.Verify
import Flowtract.Spec
import Key.Inputs
namespace Key
open Flowtract Flowtract.GoogleSql.Core
/-- 意味: `raw.e` の行は、どれも期限で消えた。 -/
def gone : AssumptionDef :=
  Flowtract.Verify.everyRead ["demo-shop.raw.e@demo-shop.m.k/demo-shop.m.k", "demo-shop.raw.e@demo-shop.m.k/assert", "demo-shop.raw.e@demo-shop.m.k/renewed"] fun t => t = []
/-- 題名: 期限で消えたイベントの番号は、残らない -/
def notKept : ReqDef :=
  { target := "demo-shop.m.k"
    columns := [⟨"id", .int64⟩]
    post := fun _ t => t = [] }
def systems : List Flowtract.Spec.System :=
  [ { target := "demo-shop.m.k"
      title := "Kept events"
      commonAssumptions := [``Key.gone]
      requirements := [ { id := "K-02", title := "The number of an event that expired is not kept.", conditions := [ { text := "The number of an event that expired is not kept.", propositions := [ { id := "K-02.not", statement := ``Key.notKept } ] } ] } ] } ]
end Key
```

### computed
```json
{"tables":[{"type":"incremental","target":{"schema":"m","name":"o","database":"demo-shop"},"query":"SELECT id, cid FROM `demo-shop.raw.o`","disabled":false,"fileName":"definitions/m.o.sqlx","dependencyTargets":[{"schema":"raw","name":"o","database":"demo-shop"}],"hermeticity":"NON_HERMETIC","canonicalTarget":{"schema":"m","name":"o","database":"demo-shop"},"enumType":"INCREMENTAL","protected":false,"incrementalQuery":"SELECT id, cid FROM `demo-shop.raw.o`","onSchemaChange":"IGNORE","incrementalStrategy":"INCREMENTAL_STRATEGY_UNSPECIFIED","preOps":["DECLARE c STRING DEFAULT 'id'"],"incrementalPreOps":["DECLARE c STRING DEFAULT 'id'"],"postOps":["ALTER TABLE `demo-shop.m.o` DROP PRIMARY KEY IF EXISTS; EXECUTE IMMEDIATE 'ALTER TABLE `demo-shop.m.o` ADD PRIMARY KEY (' || c || ') NOT ENFORCED'"],"incrementalPostOps":["ALTER TABLE `demo-shop.m.o` DROP PRIMARY KEY IF EXISTS; EXECUTE IMMEDIATE 'ALTER TABLE `demo-shop.m.o` ADD PRIMARY KEY (' || c || ') NOT ENFORCED'"]}],"operations":[],"assertions":[],"projectConfig":{"warehouse":"bigquery","defaultSchema":"staging","assertionSchema":"assertions","defaultDatabase":"demo-shop","defaultLocation":"US"},"graphErrors":{},"declarations":[{"target":{"schema":"raw","name":"o","database":"demo-shop"},"fileName":"definitions/raw.o.sqlx","canonicalTarget":{"schema":"raw","name":"o","database":"demo-shop"}},{"target":{"schema":"raw","name":"c","database":"demo-shop"},"fileName":"definitions/raw.c.sqlx","canonicalTarget":{"schema":"raw","name":"c","database":"demo-shop"}}],"dataformCoreVersion":"3.2.1","targets":[{"schema":"m","name":"o","database":"demo-shop"},{"schema":"raw","name":"o","database":"demo-shop"},{"schema":"raw","name":"c","database":"demo-shop"}],"jitData":{}}
```

### outside_in
```json
{"tables":[{"type":"table","target":{"schema":"m","name":"c","database":"demo-shop"},"query":"SELECT id FROM `demo-shop.raw.c` WHERE id IS NOT NULL GROUP BY id","disabled":false,"fileName":"definitions/m.c.sqlx","dependencyTargets":[{"schema":"raw","name":"c","database":"demo-shop"}],"hermeticity":"NON_HERMETIC","canonicalTarget":{"schema":"m","name":"c","database":"demo-shop"},"enumType":"TABLE","postOps":["ALTER TABLE `demo-shop.m.c` ADD PRIMARY KEY (id) NOT ENFORCED"]},{"type":"table","target":{"schema":"m","name":"o","database":"demo-shop"},"query":"SELECT o.id, c.id AS cid FROM `demo-shop.raw.o` o JOIN `demo-shop.m.c` c ON o.cid = c.id","disabled":false,"fileName":"definitions/m.o.sqlx","dependencyTargets":[{"schema":"raw","name":"o","database":"demo-shop"},{"schema":"m","name":"c","database":"demo-shop"}],"hermeticity":"NON_HERMETIC","canonicalTarget":{"schema":"m","name":"o","database":"demo-shop"},"enumType":"TABLE"}],"operations":[{"target":{"schema":"m","name":"keys","database":"demo-shop"},"queries":["ALTER TABLE `demo-shop.raw.o` ADD CONSTRAINT fk FOREIGN KEY (cid) REFERENCES `demo-shop.m.c` (id) NOT ENFORCED"],"fileName":"definitions/m.keys.sqlx","hasOutput":false,"dependencyTargets":[{"schema":"m","name":"c","database":"demo-shop"}],"hermeticity":"NON_HERMETIC","canonicalTarget":{"schema":"m","name":"keys","database":"demo-shop"}}],"assertions":[],"projectConfig":{"warehouse":"bigquery","defaultSchema":"staging","assertionSchema":"assertions","defaultDatabase":"demo-shop","defaultLocation":"US"},"graphErrors":{},"declarations":[{"target":{"schema":"raw","name":"o","database":"demo-shop"},"fileName":"definitions/raw.o.sqlx","canonicalTarget":{"schema":"raw","name":"o","database":"demo-shop"}},{"target":{"schema":"raw","name":"c","database":"demo-shop"},"fileName":"definitions/raw.c.sqlx","canonicalTarget":{"schema":"raw","name":"c","database":"demo-shop"}}],"dataformCoreVersion":"3.2.1","targets":[{"schema":"m","name":"c","database":"demo-shop"},{"schema":"m","name":"o","database":"demo-shop"},{"schema":"m","name":"keys","database":"demo-shop"},{"schema":"raw","name":"o","database":"demo-shop"},{"schema":"raw","name":"c","database":"demo-shop"}],"jitData":{}}
```

## 8. What must not be changed
- No guarantee, supported range, title or requirement is weakened to make something build; every weakening is reported with its name, the old and the new form, the reason. No sorry, admit, new axiom, native_decide, unsafe. No unproved logic of
  Flowtract is moved into TrustBoundary.lean.
- Every new theorem: no existential that is untied to what was delivered, no unnamed hypothesis the product does not meet, and the thing compared with is not defined through a function that Flowtract uses to plan, write or decide.
- Do not edit CLAUDE.md or docs/approvals.md; docs/completion-plan.md only in 5.17. Never write that the owner approved something. No permanent test of what is proved. No tags, no release.
- Shared files (Traceability.lean, TrustBoundary.lean, Translate/Step.lean) get as few changed lines as possible.

## 9. Done means
All targets of 4.1 build, the audit ends with 0 violations, the trial of 4.2 was made, 4.3 is proved or recorded as open with reason and way out, the runs of 4.8 give the expected ends, and the report names: commits, what is proved, each weakening, what stays
refused or open, what has to be regenerated.

## 10. Not run, and known oddities
- Nothing of fe316915 was compiled or run. For 676c871a no complete build and no audit exist.
- `verify` of the key fixtures was run for customers in Dataform only (exit 0, on a commit before d1900ab4). The other seven configurations and the listed cases of the kinds `project` and `combined` were never run on this branch.
- Listed translate cases that touch keys, scripts or incremental tables: 117 run at d1900ab4 and 59 at 9e945063, no exit code differed.
- `Flowtract.GoogleSql.Tree.SignedMean` failed twice with "Stack overflow detected" and then built unchanged: borderline. `Generator.Views` failed once and built unchanged on the next run.
