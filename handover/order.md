# d20-order: tables read without a declared dependency, contents left by earlier runs

You know only the public repository. Read CLAUDE.md, docs/development-principles.md, docs/translate-guide.md (section 5) and docs/verify-guide.md (3.2) first. Branch: this one. Last commit
5e3626ff: every target builds (`cd formal && lake build Flowtract.Traceability.Open Flowtract flowtract-model flowtract-read flowtract-translate flowtract-verify`, exit 0, 2386 jobs).

## Goal
A node may read a table of the project that it does not declare as a dependency. What it then finds depends on the declared order only:
1. every writer is surely before the read: what this run makes (done);
2. every writer is surely after it: what earlier runs left, or no table in the first run (P2-10a done; P2-26b written, not run on the product);
3. neither: either of the two, or a state between two statements of the maker (P2-10b, open);
4. nothing in the project makes it and it is a declared source: an external input (done).
Contents of earlier runs may be described by premises of the author, always reported as an outside confirmation. Never add a premise about data that THIS run makes. The first run is an object of
verification; never assume that the table exists.

## Rules
- Soundness first. Never weaken a proposition, a condition, a guarantee or a refusal silently: list each change (name, old, new, reason). No sorry, admit, new axiom, native_decide, `unsafe`, `partial`.
- What Flowtract does is proved and connected to the path of the product (`Translate.step`, `Verify.outcome`), never moved into the trust boundary. No untied existential, no unnamed hypothesis that the
  product does not meet, nothing compared with a function that Flowtract itself plans, writes or decides with. A refusal is a stopgap: keep the requirement and write down what is missing, why, and the way out.
- Fix the kind, not the case. No permanent regression test of what is proved. No compatibility with earlier development versions.
- Do not edit CLAUDE.md, docs/completion-plan.md, docs/approvals.md. Do not regenerate fixtures, Help/Table.json, saved results or the viewer module: note that they need it. No tags, no push to main.
  In shared files (Traceability, TrustBoundary, Verify/ReportJa, Translate/Step, Translate/Document, docs) change few lines; words belong into formal/Flowtract/Words/Parts/Order.lean.
- Commit only states that build; read the exit code of the build itself. End commit messages with the Co-Authored-By line given to you.
- Lean 4.36, no Mathlib: `ite_eq_left/right` instead of `if_pos/if_neg`; unused simp arguments and variables are errors. Names in `reading_names` contain no space and none of
  は が を に と で ない ならば または かつ すべて 存在 次の 以下, also not as part of a word. A reading template names each parameter at most once.
- A text of the product that has a Japanese form in Verify/ReportJa.lean or ReadingJa.lean is looked up by the exact English text: change both.

## What is decided, and why
- Order comes from declared dependencies only (`Adapter.orderEdges`, `Earlier`, `Order.sight`), never from the place in a list.
- Earlier contents of `p.d.t`: the author declares a table `p.d.t (before)` beside the external inputs. The reading makes a node for it (`Adapter/Past.lean`, `pastNodes`, `pastNode`), an incremental node whose
  own state is what the table held when the run began. Where it is missing, its creation query fails (`missingQuery`), so the first run fails in the model.
- If the maker keeps its rows, `t (before)` and `t` hold the same rows before the run: `Delivered.tied`, `Program.among`, `Program.InCase.same`. In a proof: `ha.2.1.2 : NamedBy ... db`.
- P2-26b, the safeguard of the first run: CREATE TABLE IF NOT EXISTS of a table that a later node makes. Then the creation query of `t (before)` gives no row (`emptyQuery`, `RawNode.begun`). The adapter proposes this
  from the text (`beginsIn`); the conversion compares it with what the scripts do (`Scope.beginOf`, `Done.begun`, `begunBy`, `begunFault?`) and refuses on a difference. Theorems: `Tree.begun_script`,
  `Translate.step_begun`. The partitioning and clustering is compared with the maker's (`splitFault?`, `Done.form`), because BigQuery refuses to replace a table with another one.
- CREATE TABLE IF NOT EXISTS of a table that an earlier node has made is idle (`Scope.idle`), whatever columns or partitioning it writes.

## Done (commits on this branch)
- up to 4bda999c: order classes, undeclared reads of this run, idle CREATE, earlier contents, `step_parallel`.
- c28570b7 merge; 73baa394 and e7b630dc P2-26b (these two do NOT build in full); e3788ac7 builds again; 70f87f1d a CREATE TABLE without LIKE carries an empty LIKE in the analyzer's answer (`RawTable.fills`).
- 51af0328, f0566667 corrections of the review (below). 5e3626ff merge of main at c3907e52, with the fixes the merge needed.

### Changed or restricted statements, to be listed in the report
- `goals_without_refresh`, `refresh_covered`, `runs_creation`: added hypothesis `hfree` (not for a table tied to `t (before)`).
- `past_sound`: a statement that only makes the missing table may be sent by the reader or a node of its dependency closure. `past_untouched`: the contents are the ones of the beginning or, for a missing table, none.
  `Parallel.untouched` became the stronger `filled`. `ReadAs.same`, `Free.same`: added hypotheses about `begun`.
- `item_borrows`: added hypothesis `s.idle c = false` (a statement that has nothing to do takes over no partitioning).
- `Delivered.History`: new field `tied`; `Separate.history` has the matching hypothesis `hk`, discharged by `Verify.tied_kept`. `history_database` and `verified_history` now say `F.kept x.1 = F.kept (chosen x.1)`,
  before `F x.1 = F (chosen x.1)`: for the tied names equality is known only for what the model sees. If the old form is wanted for inputs read several times (`T.among`), state both.
- `crossFault_named`: added hypothesis that the target is in the names; `earlierFault?` names the node `t (before)` instead of `t`.
- `Delivered.Plays` / `Played`: a further argument, the list of all jobs; a table that no other node touches may be read and written (`Private`).

## What is left, in order
1. **Run the product on the samples** (text below). Nothing of P2-26b has run successfully on the product yet: an earlier build ended `begun` and `beguninc` with 4 by the empty LIKE; that is fixed since 70f87f1d and not run again.
   Expected: translate `begun`, `beguninc`, `beguntwo`, `idleas` 0; `begunpart`, `beguncols`, `begunnn`, `begunas`, `begunif`, `begunlate`, `begunhalf`, `begunview`, `idlelost`, `idleself`, `idlenone` refused, each with a reason that names
   the way out; `pastmid` (target mart.prev) 0 with a premise that names `mart.mid` as an element between and `mart.runs` as one that may write unseen. A different answer is a finding, not a new expectation.
2. **Proofs**: `verify` of `begun` and of `beguninc` must end with 0, first run included; in `beguninc` the maker keeps its rows, and the proof uses `among`. `past` (without the safeguard) must keep its confirmed counterexample to normal
   execution, exit 1, with the postcondition proved. Run `instruct` first: the goals of the committed text below were made for `past`.
   Hints: with the safeguard the `absent` case succeeds; its creation plan is a projection of NULLs over a filter that is FALSE (no row). Normal execution is `(goals_iff.2 ...).1`. The satisfiability goal: `satShown_empty`.
   Where the maker keeps rows, a case in which only one of `t` and `t (before)` is there contradicts `among`.
3. **Review**, what is still open: m3 (the refusal of a read with other letter case or without the project should name the order class), m4 (the text of `past_sound` should say that it is not about the statements a view sends before and after its
   query; such a view is refused). M1, M2, M4, m1, m2, m5 are written and build, but were not run on the product. M3: `step_parallel` now covers nodes with temporary and intermediate tables; the condition says that it is about the order of nodes, not about
   what a statement computes. That no theorem joins `step_parallel` with `Verify.verified_run` should become a condition without a proposition in Traceability (REQ-27), or better a theorem.
   A branch that is not merged yet has the module Adapter/Makers.lean (who makes a function or a model a node uses), built on the same `Writer.unclear`. When it is in main, see whether `unclearBeside` and its `strangers` can be one definition.
4. **P2-10b**: a reference for which no declared order says whether it reads the earlier contents or this run's (`Sight.either`). Take the referred table and its upstream into the range and require the goals for every content it may show: earlier, after this run,
   and every state between the statements of its maker that a reader can see (`Sight.either (partway := true)`). First measure the number of cases and the time on samples (2, 4, 8 such references; a maker with 1 and with 4 statements), and write five lines of design
   before fixing it. If the cases grow too fast, report the measured numbers; never drop a case silently. A candidate worth measuring first: one more input table per such reference whose content is tied by a disjunction to `t (before)`, to `t` after the run or to a state
   between, so that the number of goals does not multiply; the tie has to be a fact proved of `step_parallel`'s runs, not a premise.
5. **P2-11**, a design note only: a property after repeated runs, where a failed run may leave a state in between. Which theorem, which premise. Start from `Verify.Program.after_every_run`, which speaks of successful runs only.
6. Before the report: merge main, the full build above, `bash formal/scripts/verify.sh commit`, and the samples. Hand back after step 3, then go on.

## Refused for now (requirement kept, with the way out)
- Safeguard with AS SELECT, COPY, CLONE or LIKE: the contents of the first run have to become the query of the node `t (before)`.
- Safeguard with OPTIONS, NOT NULL, a length, DEFAULT or a key: compare with the limits of the maker. Inside IF or a transaction: needs a case of its own. After a read: the order inside the script.
- Other partitioning or clustering than the maker's: the maker fails, or keeps it; needs the form in the maker's update. Other columns than declared. An operation of the closure that writes t. A dbt on-run-start hook that makes the table.
- One reader behind the safeguard and another not: could be shown as a counterexample of the first run.
- The maker is a view (observed: with a view of that name the statement has no effect and the view stays; what an earlier definition of the view gives is described by nothing). The rows of the table expire.
- No declared order: P2-10b.

## Observations on BigQuery (2026-12-28, single runs; also in research/googlesql-full/bigquery-d20/README.md). Table a (x INT64) exists with one row 7.
- `CREATE TABLE IF NOT EXISTS a AS SELECT DIV(1,0) AS x`, and with `ERROR('e') AS x`: no error, a unchanged.
- `CREATE TABLE IF NOT EXISTS a AS SELECT x FROM not_there`: fails with "Not found" although a exists. So `Scope.idle` is false where a table that the query reads is known to be missing or may be. Tables that are neither a declared
  dependency nor an input are not given to the analyzer, which refuses the statement (sample `idlenone`, not run).
- `CREATE TABLE IF NOT EXISTS a (x STRING, y DATE) PARTITION BY y`: no effect, x stays INT64. The same where a is a view: no error, the view stays. Control: DIV(1,0) alone fails.
- Dataform 3.2.1, by reading its source: with selected actions or tags only selected actions stay, and a dependency that is not in the graph counts as fulfilled. Not checked with a real run.

## Not run
Any successful run of P2-26b; all the refusals above through `translate`; `verify` of `begun` and `beguninc`; `verify.sh commit` after 5e3626ff (it passed on c28570b7); `verify.sh phase`; the fixtures and check_*.py of the repository; Rust tests.
Needs regeneration later: fixtures (Goals and saved results), Help/Table.json, viewer module.

## Done means
Steps 1 to 3 with the results of the runs, full build and `verify.sh commit` green, a report of at most 15 lines with the changed statements above; then P2-10b with its measurements, then the note of P2-11.

## The review of 4bda999c in full (line numbers of that commit; p_*, i_*, t_* are names of its samples)
### Major

M1. **Elements of the project that may write t unseen are neither refused nor named.** `earlierFault?` (Adapter/Past.lean:116) looks only at
  `w.writes t || w.fills t`, that is, at names found in the text. `Writer.unclear` (Adapter/Logs.lean:686: CALL, EXECUTE, RENAME TO, hidden entries) is not used.
  Runs: p_w_call (an operation without order sends `CALL ops.load_t()`) and p_w_dyn (`EXECUTE IMMEDIATE 'INSERT INTO ' || 'demo-shop.mart.t' || …`): both exit 0.
  Searched the whole answer: nothing says that ops.w may write t. The general sentence ("nothing else writes it between …") stands there; ops.w occurs in
  `notAnalysed`, and for the CALL in the premise about keys and expiry only. For tables written beside a node the product names such entries (`RawNode.unseen`).
  Two texts are wrong for this: TrustBoundary.lean:155 ("That nothing OUTSIDE THE PROJECT writes it in between … confirmed outside") and the title of the condition,
  Traceability.lean:3634 ("only when everything that writes the table certainly runs later"); its limits (3642) do not list the case.
  Way: name the unclear entries that are not certainly later in `earlierNote`, as for `unseen`; correct both texts. Or refuse them.

M2. **The order that carries `t (before)` may go through a node outside the closure, and the report does not say so.** p_chain: target final reads t undeclared; b declares final; t declares b.
  Exit 0; closure = {t (before), final}. `mart.b` occurs nowhere in the answer (searched). Dataform with selected actions or tags drops the edges to unselected actions:
  source of 3.2.1, cli/api/commands/prune.ts (only selected actions stay) and run.ts:483-486 (a dependency not in the graph counts as fulfilled). So a run by a tag that final and t
  carry and b does not starts both at once, and final can read this run's t. The note (Translate/Step.lean:2440) then says something false: "The declared order makes the node that
  writes t wait". The run premise covers only "waits only through an assertion" and "a run of a part of the closure"; b is neither. "Nothing ELSE writes it" does not cover t's own node.
  Way: in `earlierNote` name the elements on the way, or say that every run that executes the reader and the writer executes also all elements between them. (dbt from memory, not looked up: it keeps
  the order over unselected nodes.) Not checked against a real Dataform run, only by reading its source.

M3. **`step_parallel` does not speak about nodes with intermediate or temporary tables, though title and head comment say "the delivered nodes" and "nothing is lost".**
  Translate/Parallel.lean:23-31: a statement may read and write only the node's table, `others`, and what the node sees. Parallel.lean:33 `run_reads`: its result depends only on the tables it lists.
  A MERGE that reads `…__dbt_tmp`, or any statement after CREATE TEMP TABLE or using a script variable, can meet both only if its result does not depend on that table. So for dbt incremental models
  and scripts no honest `js` exists. Folding the script into one statement breaks "reads at its start". The limits (Traceability.lean:3631) say in half a sentence that intermediate tables are not covered,
  not that such NODES are thereby outside. Also `js` and `V` are tied to the delivered translation only by names, dependencies, reads and writes, not by what a statement computes; no theorem joins
  step_parallel with verified_run (the author's notes say so, the specification does not).
  Way: let `Plays` allow private tables, with names that no other node lists (the disjointness is what the proof needs), or state in title and limits which nodes are meant.

M4. **The third assumption is missing where trust is stated.** "The result of a statement depends only on the tables it reads" stands in the doc comment of step_parallel, but not in TrustBoundary.lean:152-154
  ("Both are trusted": two are named) nor in `trust` of the condition (Traceability.lean:3632). None of the three is in the answer of `translate` or in the text report of `verify`
  (whole texts searched).

### Minor

m1. Idle CREATE … AS SELECT: the query is dropped without a word. i_as_err (`… AS SELECT DIV(1,0)`): exit 0, no failure in the model. The premise (Tree/Script/Read.lean:2494) says only that the
  statement does nothing. Right if BigQuery neither evaluates nor folds the query (questions Q1, Q2). Until observed, the note should say that the query is taken not to be evaluated.
m2. Refusal of a view as the reader: p_viewpre says "no declared order makes demo-shop.mart.t … wait for demo-shop.mart.t, which reads the view". A node cannot wait for itself; the reader learns no way out.
  (The refusal is safe. There t only declares the view and does not read it.)
m3. A read with another letter case (`demo-shop.MART.a`) or without project (`mart.a`) is refused (3) by a text that names no order class and says only "same letter case" / "full name". Safe.
m4. `past_sound` speaks through `RunsFor` about the nodes that evaluate a view, not about the view's own pre and post statements. The product refuses those (p_viewpre), so nothing is wrong; the theorem's text does not say it.
m5. With a past the first run always fails, so an established verification is impossible until P2-26b. The guides say so; the refusal (Translate/Phases.lean:367) says only "no table at all in a first run", not that normal execution, and so a verification, cannot be established.
m6. `goals_without_refresh`, `refresh_covered`, `runs_creation` have the new hypothesis `hfree`: usable less widely (not for tables tied to a past). It is named and has a reason. To be listed as an added hypothesis.


## Samples (invented)
Two Python files write compiled results of Dataform by hand, in its format. `write` makes `<case>.json`. Run with `--framework dataform --dialect googlesql --engine bigquery --project <dir> --compiled <case>.json --target demo-shop.mart.final`; `--format json` for `translate`.

`mk.py`:
```python
"""mk(name, tables=[], decls=[], ops=[]) writes an invented Dataform compile result."""
import json,sys,os
P='demo-shop'
def tgt(n): s,t=n.split('.'); return {"schema":s,"name":t,"database":P}
def q(s):
    import re
    return re.sub(r'\{(\w+\.\w+)\}', lambda m:'`'+P+'.'+m[1]+'`', s)
def table(name,sql,deps,**k):
    t={"type":"table","target":tgt(name),"query":q(sql),"disabled":False,"fileName":"definitions/"+name+".sqlx","dependencyTargets":[tgt(d) for d in deps],"hermeticity":"NON_HERMETIC" if deps else "HERMETIC","canonicalTarget":tgt(name),"enumType":"TABLE"}
    for a in('incrementalQuery',):
        if a in k:k[a]=q(k[a])
    for a in('preOps','postOps','incrementalPreOps','incrementalPostOps'):
        if a in k:k[a]=[q(x) for x in k[a]]
    t.update(k); return t
def inc(name,sql,isql,deps,**k):
    return table(name,sql,deps,type="incremental",protected=False,enumType="INCREMENTAL",incrementalQuery=isql,onSchemaChange="IGNORE",incrementalStrategy="INCREMENTAL_STRATEGY_UNSPECIFIED",**k)
def op(name,sqls,deps,out=True): 
    return {"target":tgt(name),"queries":[q(s) for s in sqls],"fileName":"definitions/"+name+".sqlx","hasOutput":out,"dependencyTargets":[tgt(d) for d in deps],"hermeticity":"NON_HERMETIC","canonicalTarget":tgt(name)}
def decl(n): return {"target":tgt(n),"fileName":"definitions/"+n+".sqlx","canonicalTarget":tgt(n)}
def write(path,tables,decls,ops=[]):
    d={"tables":tables,"operations":ops,"assertions":[],"projectConfig":{"warehouse":"bigquery","defaultSchema":"staging","assertionSchema":"assertions","defaultDatabase":P,"defaultLocation":"US"},"graphErrors":{},"declarations":[decl(x) for x in decls],"dataformCoreVersion":"3.2.1","targets":[x["target"] for x in tables+ops]+[tgt(x) for x in decls],"jitData":{}}
    json.dump(d,open(path,'w',encoding='utf-8'),indent=1)
def rows(n,cols):
    s,t=n.split('.')
    return [{"table_catalog":P,"table_schema":s,"table_name":t,"column_name":c,"ordinal_position":i+1,"is_nullable":"YES","data_type":ty,"collation_name":None} for i,(c,ty) in enumerate(cols)]
```
`cases.py`:
```python
import json,copy
from mk import *
D=['raw.orders']
oc=[('order_id','INT64'),('amount','INT64')]
src='SELECT order_id, amount FROM {raw.orders}'
def go(n,t,o=[],meta=None):
    write(n+'.json',t,D,o); r=rows('raw.orders',oc)
    for k,c in (meta or {}).items(): r+=rows(k,c)
    json.dump(r,open(n+'.meta.json','w'))
A=table('mart.a',src,D)
B=table('mart.b','SELECT order_id, amount FROM {mart.a}',['mart.a'])
# read of an earlier node through the order, source named directly
go('trans',[A,B,table('mart.c','SELECT x.order_id, x.amount FROM {mart.a} x JOIN {raw.orders} y ON x.order_id = y.order_id',['mart.b'])])
# view maker looked through
V=table('mart.v','SELECT order_id, amount FROM {mart.a}',['mart.a'],type='view',enumType='VIEW')
go('view',[A,V,table('mart.w',src,['mart.v']),table('mart.c','SELECT order_id, amount FROM {mart.v}',['mart.w'])])
# cycle avoidance
P=table('mart.prev','SELECT order_id, amount FROM {mart.final}',[])
F=table('mart.final',src+' UNION ALL SELECT order_id, amount FROM {mart.prev}',D+['mart.prev'])
go('past0',[P,F]); go('past',[P,F],meta={'mart.final (before)':oc}); go('pastcols',[P,F],meta={'mart.final (before)':oc[:1]})
FI=inc('mart.final',src+' WHERE order_id NOT IN (SELECT order_id FROM {mart.prev})',src+' WHERE order_id NOT IN (SELECT order_id FROM {mart.prev})',D+['mart.prev'])
go('pastinc',[P,FI],meta={'mart.final (before)':oc})
# unordered
go('unord',[A,B,table('mart.x',src,D),table('mart.c','SELECT b.order_id, x.amount FROM {mart.b} b JOIN {mart.x} x ON x.order_id=b.order_id',['mart.b'])])
# idle create
mk='CREATE TABLE IF NOT EXISTS {mart.a} (order_id INT64, amount INT64)'
go('idle',[A,table('mart.c','SELECT order_id, amount FROM {mart.a}',['mart.a'],preOps=[mk])])
go('idlepart',[A,table('mart.c','SELECT order_id, amount FROM {mart.a}',['mart.a'],preOps=[mk+' PARTITION BY RANGE_BUCKET(order_id, GENERATE_ARRAY(0,100,10))'])])
go('idleview',[A,V,table('mart.c','SELECT order_id, amount FROM {mart.v}',['mart.v'],preOps=[mk.replace('mart.a','mart.v')])])
go('idleunord',[A,table('mart.c',src,D,preOps=[mk])])
# the safeguard of a first run
mkf='CREATE TABLE IF NOT EXISTS {mart.final} (order_id INT64, amount INT64)'
def prev(pre,q='SELECT order_id, amount FROM {mart.final}',**k): return table('mart.prev',q,[],preOps=pre,**k)
m={'mart.final (before)':oc}
go('begun',[prev([mkf]),F],meta=m)
go('beguninc',[prev([mkf]),FI],meta=m)
go('begunpart',[prev([mkf+' PARTITION BY RANGE_BUCKET(order_id, GENERATE_ARRAY(0,100,10))']),F],meta=m)
go('beguncols',[prev(['CREATE TABLE IF NOT EXISTS {mart.final} (order_id INT64, total INT64)']),F],meta=m)
go('begunnn',[prev(['CREATE TABLE IF NOT EXISTS {mart.final} (order_id INT64 NOT NULL, amount INT64)']),F],meta=m)
go('begunas',[prev(['CREATE TABLE IF NOT EXISTS {mart.final} AS SELECT 1 AS order_id, 2 AS amount']),F],meta=m)
go('begunif',[prev(['IF CURRENT_DATE() > DATE "2020-01-01" THEN '+mkf+'; END IF']),F],meta=m)
go('begunlate',[prev(['CREATE TEMP TABLE z AS SELECT order_id FROM {mart.final}',mkf]),F],meta=m)
P2=table('mart.p2','SELECT order_id, amount FROM {mart.final}',[])
FJ=table('mart.final',src+' UNION ALL SELECT order_id, amount FROM {mart.prev} UNION ALL SELECT order_id, amount FROM {mart.p2}',D+['mart.prev','mart.p2'])
go('begunhalf',[prev([mkf]),P2,FJ],meta=m)
P3=table('mart.p2','SELECT order_id, amount FROM {mart.final}',['mart.prev'])
go('beguntwo',[prev([mkf]),P3,FJ],meta=m)
FV=table('mart.final',src+' UNION ALL SELECT order_id, amount FROM {mart.prev}',D+['mart.prev'],type='view',enumType='VIEW')
go('begunview',[prev([mkf]),FV],meta=m)
# an idle CREATE with a query
def c3(pre): return table('mart.final','SELECT order_id, amount FROM {mart.a}',['mart.a'],preOps=pre)
go('idleas',[A,c3(['CREATE TABLE IF NOT EXISTS {mart.a} AS SELECT DIV(1,0) AS x'])])
go('idlelost',[A,c3(['CREATE TEMP TABLE z AS SELECT 1 AS x','DROP TABLE z','CREATE TABLE IF NOT EXISTS {mart.a} AS SELECT x FROM z'])])
go('idleself',[A,c3(['CREATE TABLE IF NOT EXISTS {mart.a} AS SELECT order_id FROM {mart.final}'])])
go('idlenone',[A,c3(['CREATE TABLE IF NOT EXISTS {mart.a} AS SELECT order_id FROM {mart.nowhere}'])])
# the order goes through mart.mid, which the closure of mart.prev lacks; an operation runs a procedure
PF=table('mart.prev','SELECT order_id, amount FROM {mart.final}',[])
MID=table('mart.mid',src,D+['mart.prev'])
FM=table('mart.final',src,D+['mart.mid'])
go('pastmid',[PF,MID,FM],[op('mart.runs',['CALL {mart.proc}()'],[],False)],meta=m)
S=src+' UNION ALL SELECT order_id, amount FROM {mart.prev}'
go('beguninc',[prev([mkf]),inc('mart.final',S,S,D+['mart.prev'])],meta=m)
```
The Lean project: `lakefile.toml` (lean_lib `Day`; require `flowtract-formal` by the path to formal/), `lean-toolchain` as in formal/, `Day.lean` importing the modules, and `flowtract.toml`:
```toml
[catalog]
title = "Day"
roots = ["Day"]
lib = ".lake/build/lib/lean"
src = "."
schemas = "Day.inputs"

[verify]
systems = "Day.systems"
evidence = "Day.evidence"
specification = ["Day.Requirements"]
proofs = ["Day.Proofs"]
goals = "Day.Goals"
```
`Day/Inputs.lean`:
```lean
import Flowtract.Schema
namespace Day
open Flowtract.Schema
def inputs : List Table :=
  [ { table := "demo-shop.raw.orders", columns := [{ name := "order_id", type := .int64 }, { name := "amount", type := .int64 }] },
    { table := "demo-shop.mart.final (before)", columns := [{ name := "order_id", type := .int64 }, { name := "amount", type := .int64 }] } ]
end Day
```
`Day/Requirements.lean`:
```lean
import Flowtract.Verify
import Flowtract.Spec
import Day.Inputs
namespace Day
open Flowtract Flowtract.GoogleSql.Core
def HasId (t : Table) : Prop := ∀ r ∈ t, ∃ n : Int, r[0]? = some (Value.int n)
/-- 意味: 注文には番号がある。 -/
def ordersHaveId : AssumptionDef :=
  { tables := ["demo-shop.raw.orders"], pred := fun db => ∀ t, db "demo-shop.raw.orders" = some t → HasId t }
/-- 意味: 前までの実行が残した行には番号がある。 -/
def beforeHaveId : AssumptionDef :=
  { tables := ["demo-shop.mart.final (before)"], pred := fun db => ∀ t, db "demo-shop.mart.final (before)" = some t → HasId t }
/-- 題名: 最終テーブルのどの行にも番号がある -/
def allHaveId : ReqDef :=
  { target := "demo-shop.mart.final", columns := [⟨"order_id", .int64⟩, ⟨"amount", .int64⟩], post := fun _ t => HasId t }
def systems : List Flowtract.Spec.System :=
  [ { target := "demo-shop.mart.final"
      title := "Final"
      commonAssumptions := [``Day.ordersHaveId, ``Day.beforeHaveId]
      requirements := [
        { id := "D-01"
          title := "Every row has a number."
          conditions := [
            { text := "Every row has a number."
              propositions := [ { id := "D-01.id", statement := ``Day.allHaveId } ] } ] } ] } ]
end Day
```
`Day/Proofs.lean` for the case `past` (accepted: postcondition proved, first run a confirmed counterexample; `Day/Goals.lean` is made by `instruct`):
```lean
import Day.Goals
import Flowtract.Verify.Branches
import Flowtract.Verify.Counterexample
import Flowtract.GoogleSql.Core.Several
import Flowtract.GoogleSql.Core.Merge.Forms
namespace Day
open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify Day.Goals

abbrev asm : List AssumptionDef := [ordersHaveId, beforeHaveId]
abbrev past := "demo-shop.mart.final (before)"

/-- The first run: the table is not there yet, and the node that reads it fails. -/
def firstRun : Counterexample :=
  { inputs := [("demo-shop.raw.orders", [[Value.int 1, Value.int 5]])]
    shown := .failure .argument
    note := "The table is not there before the first run." }

theorem firstRun_refutes : Program.runRefutes program [] asm firstRun :=
  ⟨by decide, runRefutes_of plainWorld (fun _ => {}) rfl (by decide +kernel) (conforms_nil rfl)
    (fun a ha => by
      rcases List.mem_cons.1 ha with rfl | ha
      · exact stateSatisfies_holds.2 fun t h => by cases h; exact fun r hr => by obtain rfl := List.mem_singleton.1 hr; exact ⟨1, rfl⟩
      · obtain rfl := List.mem_singleton.1 ha
        exact stateSatisfies_holds.2 fun t h => by cases h) (by same_run)⟩

theorem present (r : Bool) : Closure.Goal ((program.at fun _ => ⟨true, r⟩).decls []) (program.at fun _ => ⟨true, r⟩).required (program.at fun _ => ⟨true, r⟩).nodes
    (program.at fun _ => ⟨true, r⟩).target (assumeOf (program.at fun _ => ⟨true, r⟩) asm) (postOf allHaveId) := by
  cases r <;>
  · refine Closure.Goal.tables fun E db _ _ _ ha => ?_
    obtain ⟨orders, ho, -⟩ := inputsConform_iff.1 ha.1.1 _ List.mem_cons_self
    obtain ⟨old, hT, -⟩ := inputsConform_iff.1 ha.1.1 _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))
    have ko : HasId orders := stateSatisfies_holds.1 (ha.1.2 ordersHaveId List.mem_cons_self) orders ho
    have kt : HasId old := stateSatisfies_holds.1 (ha.1.2 beforeHaveId (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))) old hT
    refine Closure.Steps.table (.union (.scan past) (.project [.col 0, .col 1] (.filter (.conn false [.lit .bool (some (.bool false))]) (.scan past)))) fun ch =>
      ⟨Rel.quiet_risks _ (by decide) _ _ _, fun he t ht => ?_⟩
    have k1 : HasId t := by
      obtain ⟨-, h2, h3⟩ := Rel.union_rows (o := []) he
      obtain ⟨h4, h5⟩ := Rel.project_rows (o := []) h2
      obtain ⟨-, h6⟩ := Rel.filter_rows (o := []) h4
      intro r hr
      rw [← ht.mem_iff, h3, List.mem_append, h5, h6] at hr
      rcases hr with hr | hr
      · exact kt r ((Rel.scan_rows hT).mem_iff.1 hr)
      · obtain ⟨a, ha, -⟩ := List.mem_map.1 hr
        exact absurd (List.mem_filter.1 ha).2 Bool.false_ne_true
    refine Closure.Steps.table (.scan (past ++ "@after")) fun ch => ⟨trivial, fun _ u hu => ?_⟩
    have k2 : HasId u := fun r hr => k1 r ((Rel.scan_rows (by rfl)).mem_iff.1 (hu.mem_iff.2 hr))
    refine Closure.Steps.table (.union (.scan "demo-shop.raw.orders") (.scan "demo-shop.mart.prev")) fun ch =>
      ⟨Rel.quiet_risks _ (by decide) _ _ _, fun he v hv => ⟨v, rfl, fun r hr => ?_⟩⟩
    rw [← hv.mem_iff, (Rel.union_rows (o := []) he).2.2, List.mem_append] at hr
    rcases hr with hr | hr
    · exact ko r ((Rel.scan_rows (t := orders) (by simpa [Database.set] using ho)).mem_iff.1 hr)
    · exact k2 r ((Rel.scan_rows (by rfl)).mem_iff.1 hr)

abbrev missing : Rel := .project [.lit .int64 none, .lit .int64 none] (.filter (.call (.builtin (.typed (.mk (.raiseAs .bool) [.string]))) [.lit .string (some (.str "the table is not there before the first run"))])
  (.project [.lit .int64 (some (.int 1))] (.values [] [[]])))
theorem absent (r : Bool) : ∀ E db st, ((program.at fun _ => ⟨false, r⟩).run E db st).ok = false := by
  intro E db st
  have h : (Closure.runNodes E [] (program.at fun _ => ⟨false, r⟩).nodes st db).ok = false := by cases r <;> rfl
  have e : ((program.at fun _ => ⟨false, r⟩).run E db st) =
      let s := Closure.runNodes E [] (program.at fun _ => ⟨false, r⟩).nodes st db
      match s.db (program.at fun _ => ⟨false, r⟩).target with | some t => ⟨t, s.ok, s.errs⟩ | none => ⟨[], false, Closure.noTable s.errs⟩ := by cases r <;> rfl
  rw [e]; dsimp only; split
  · exact h
  · rfl

theorem id_post : Goals.«D-01.id».post := by
  intro p E db st hr hok
  rw [show program.at p = program.at fun _ => p past from rfl] at hr hok ⊢
  generalize p past = b at hr hok ⊢
  rcases b with ⟨_ | _, r⟩
  · rw [absent] at hok; cases hok
  · exact (goals_iff.2 (present r)).2 E db st hr hok

theorem premises_sat : program.satShown [] asm .empty := by
  refine ⟨fun _ => ⟨true, false⟩, fun _ _ => rfl, satShown_empty (by decide) nofun (by decide) fun a ha db empty => ?_⟩
  rcases List.mem_cons.1 ha with rfl | ha
  · intro t h; rw [empty _ t h]; exact nofun
  · obtain rfl := List.mem_singleton.1 ha
    intro t h; rw [empty _ t h]; exact nofun

def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "D-01.id", proof := ``Day.id_post, used := [``ordersHaveId, ``beforeHaveId], witness := ``Day.premises_sat },
    { proposition := "flowtract:normal-execution", kind := .success, counterexample := some ``Day.firstRun, proof := ``Day.firstRun_refutes } ]
end Day
```
