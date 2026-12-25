# Handover: which rows an expiration can take away, and three examples (branch `d19-meta`)

The commit to start from and what was built is in the last section. Read first in the repository: CLAUDE.md, docs/lean-spec-conventions.md, `formal/Flowtract/GoogleSql/Tree/Aging.lean`,
`Tree/Script/Fading.lean`, `Tree/Script/Lossy.lean`, the section "Tables that lose rows by age" of `formal/Flowtract/Translate/Step.lean`.

## The aim
BigQuery deletes a partition at a time nobody knows, once its end (in UTC) lies as long back as the expiration says. Today the product lets **any** row of such a table be missing: sound, but an author can prove nothing like
"no order is missing". Wanted: a row may be missing only if its partition can have expired at the latest moment the statement can read; all other rows stay. Where partitioning or expiration is not known: today's rule.

What the official pages say: only partitions by ingestion time or by a time unit of a column (DATE: day, month, year; DATETIME, TIMESTAMP: hour, day, month, year) expire; integer ranges do not. The boundary is that of UTC.
Deletion begins after the expiration and can take days. A changed expiration applies to all partitions at once; rows inserted into an expired partition can go at once. The partition `__NULL__` holds rows whose column is NULL,
`__UNPARTITIONED__` those before 1960-01-01 or after 2159-12-31. Whether these two expire is not said: the model lets their rows go.

## Done and proved (no `sorry`)
- `Core/Lib/Time/Order.lean`: truncation to hour, day, month, year is monotone (`truncMicros_mono`).
- `Tree/Aging.lean`: `Aging` (column, position, type, unit, length in microseconds), `Aging.stays now v` (the partition of `v` cannot have expired for a statement that starts at `now`; 24 hours of slack for reading, `Aging.slack`),
  `Aging.stays_mono` (**an earlier moment loses no more rows**), `Aging.cond` (the expression of the resolved tree) and `cond_ev` (its value is the wanted one on rows that stay, anything on the others).
- `Tree/Script/Fading.lean`: `Fading` (table, positions with values, `Aging` or none), `Fading.scan`, `Fading.scan_ok` (exactly: the rows are those of the table without some that may go), `losses : List Fading → Swap`,
  **`Stmt.losses_ev`, `Dml.losses_ev`: the theorem about a whole statement with losses in all its scans**, each scan losing other rows.
- `Tree/Script/Rename.lean`: `Scan.rename` takes a `Swap` (any scan with the same columns instead of a table scan; a function of names is coerced); `Scan.rename_twice`.

## Missing
### 1. The conversion uses the exact range (nothing of this is written into the repository)
a. Data. In `Schema.lean`, instead of `expires : Bool`:
```lean
inductive PartitionUnit where | hour | day | month | year
inductive Expiry where
  | never
  | anyRow
  | partitions (column : String) (unit : PartitionUnit) (ms : Nat)
-- Schema.Table.expires : Expiry := .never      RawNode.expires, Definition.expires likewise
```
   Not published yet, so it may change freely. `anyRow`: partitioning unknown, column absent, type none of the three, wildcard tables whose tables expire, ingestion time of a node, a text that is not understood. `ms` is rounded **down**.
   Places: Adapter.lean, Adapter/{Dataform (`expiresRows`, `partitionColumn`), Dbt (`partitionOf`, `modelNode`, `expiryProblems`), Policy, Read}, Schema/{Import (`rowsExpire`), Json}, Generator/Schemas, Verify/{Certificate (`tableTree`),
   CaseParts}, Viewer/Difference, Translate/Delivered, Words/EngineMore (`tableMk`), Words/Parts/{Cases,ScriptRead,Settings,Meta}; `grep -rn expires formal --include=*.lean` finds the rest.
   Dataform `partitionBy`: a column, `DATE(c)`, `TIMESTAMP_TRUNC(c, U)`, `DATETIME_TRUNC(c, U)`, `DATE_TRUNC(c, U)`; anything else is `anyRow`. dbt: `partition_by.field`, `granularity`, `data_type`.
b. `Tree/Script/Lossy.lean` on top of `Fading` (`Fading.lean` does not import it):
```lean
/-- none if nothing is lost; without a usable column every row may go -/
def Fading.of (n : String) (cols : List (String × Ty)) (e : Schema.Expiry) : Option Fading
def Scan.lossy (es : List Fading) (s : Scan) : Scan := s.rename (losses es)
def Stmt.lossy (es : List Fading) (s : Stmt) : Stmt := if es = [] then s else s.rename (losses es)     -- so `Stmt.lossy_nil` stays
def Dml.lossy (es : List Fading) (d : Dml) : Dml := if es = [] then d else d.rename (losses es)
def Stmt.loseRows (f : Fading) (s : Stmt) : Stmt       -- the result of a node: a filter with `g.cond` on the output column, else the sample of today
def Target.loseRows (f : Fading) (t : Target) : Command   -- DELETE with `g.cond c false`; without a rule `coin`, as today
def withLoss (es : List Fading) (e : Schema.Expiry) (n : String) (now : Option Target) : List Command → List Command
```
   The mutual recursion `Expr.lossy … Scan.lossyEntries` disappears (its words in Words/Parts/Meta.lean too). `withLoss` rewrites the scans of the target itself with the columns it has at that statement.
   To prove: `Target.lose_some` in place of `Target.lose_any`, by `cond_ev`: for rows `ts` and kept rows `ks` with every lost row in `f.May now`, the DELETE permits exactly `ks`:
   `Dml.Ev (meaning D w node) x t (.delete (g.cond c false)) (.ok rows)` for `rows` the kept ones, if `Aging.Free D`, `g.fits`, and the column has values of its type.
   The same for `Stmt.loseRows`. `losing_same` (nothing expires: the statement is unchanged) must stay.
c. Users of the old names: Translate/Step.lean (`expiring`, `loses`, `losing`, `nodeTable`, `Script.loses`, `Script.commands`, `lossOf`, the four `…Script`), Translate/StepSound.lean, Assess/Once.lean, Assess/Diagnosis.lean.
d. `Aging.Free D` (no contract declared under the names `Aging.names`) has to follow for the declarations of the conversion: not looked at yet; start from `externs_not_builtin` (it says that no contract stands under the name of a function the model defines). If it does not follow, refuse such a contract where something is lost.
e. Traceability.lean: the condition that lists `Scan.loseRows_ok`, `Scan.lossy_table`, `losing_same` gets `Fading.scan_ok`, `Stmt.losses_ev`, `Dml.losses_ev`, `Aging.stays_mono`; the limit "no theorem about a whole statement" goes there and
   in the head of Lossy.lean. Trust text (TrustBoundary.lean), premises (Adapter/Policy.lean): every statement has read its rows within 24 hours after its start; the table has the stated expiration, not shortened since; the readers get
   the result within that time. Words for every new definition, `docs/translate-guide.md`.
### 2. For authors: "every order of the last N days is present"
Core lemma wanted, about the translated plan of `Fading.scan`: a row of the stored table whose partition stays at the clock of the node is among the rows of the scan. In the shape
`r ∈ rows → a.stays (clock of the node) (value of r at a.at) = true → r ∈ result`, for the target itself and for a table upstream. With several nodes the moments differ: use `stays_mono` and the premise that the moments follow the order of the run.
Nothing blocks this any more: `d19` (46649046) has the moments in the order of the dependencies and `RunMoment.now` / `RunMoment.today` in statements and assumptions (docs/verify-guide.md, search for `RunMoment`): the moment at which the
**final** table is written. That is not the moment of an upstream node; upstream moments are not later, so `stays_mono` carries the threshold over (an upstream statement that started earlier lost no more).
The example to prove: for `mart.a` over `mart.e` (30 days, day partitions), every row of `raw.orders` with a non-NULL `day` whose partition stays at `RunMoment.now` has its `order_id` in the result.
It needs part 1, the merge of `d19` and new goals.

### Before anything else: merge `d19` (46649046 or newer) once
It is **not** merged here; d19-incr is in only up to 63bc2481. Textual conflicts: docs/{implementation-notes,translate-guide}.md, Flowtract.lean, Tree/{Read,Syntax}.lean, Tree/Script/{Moved,Rename}.lean, Translate/Step.lean, TrustBoundary.lean, Verify/ReportJa.lean.
- Rename.lean, Moved.lean: here `rename` takes a `Swap` and `*_back` became the more general `*_twice`; there the recursive scans added cases. Keep the `Swap` version and add the cases of the recursive scan to `rename`, `only`, `rename_twice`, `Ev.rename`; the theorem
  about a recursion says what `Ctx.Renamed M p σ` has to give. `Script/Lossy.lean` (its own recursion until part 1b) needs the case, too.
- Translate/Sends.lean merges without a textual conflict but check it: `Sends.script` speaks here of `w.commands (desk w.path) cs`, the statements with the losses written in.
- dbt snapshots and microbatch declare settings of partitions: their `expires` goes through the same place as part 1a.

### 3. Examples for `verify`
Folder `meta-cloud/` (delivered as w19/meta/cloud): put it at `out/meta-cloud/` of the repository (`out/` is git-ignored). `lake build` there: exit 0 on 2026-12-25 at d3eb05af, **no `sorry`; the proofs of the two targets are complete**.
- `Own/Meta` (`flowtract-meta.toml`, `compile-meta.json`): `SELECT table_name, creation_time FROM raw.INFORMATION_SCHEMA.TABLES WHERE table_type = 'BASE TABLE'`; every row is made of a row of the view.
- `Own/Past` (`flowtract-past.toml`, `compile-past.json`): `SELECT order_id, amount FROM raw.orders FOR SYSTEM_TIME AS OF TIMESTAMP_SUB(CURRENT_TIMESTAMP(), INTERVAL 1 DAY)`; the result is exactly the orders of `raw.orders@past`.
- The third (`compile-aged.json`: `mart.e` keeps its days for 30 days, `mart.a` reads `mart.e`) has no Lean part yet: it is part 2 above and comes last.
**The two `Goals.lean` are written by hand** from answers of `translate` of an earlier commit. `verify` was not run on either target.
The compiled files are cut from the fixture's real artifact with replaced SQL; they are not output of the Dataform command line.

**With the analyzer** (Rust, about 26 MB of module; the module is on the public branch `wip/d19-analyzer`, directory `analyzer/out/`, never to be merged; its hashes are those of `analyzer/bundle.sha256` of this branch):
```bash
git fetch origin wip/d19-analyzer && mkdir -p out/bundle
for f in wasm desc; do git show FETCH_HEAD:analyzer/out/flowtract_analyzer.$f > out/bundle/flowtract_analyzer.$f; done
(cd out/bundle && sha256sum -c ../../analyzer/bundle.sha256)
FLOWTRACT_ANALYZER_BUNDLE=$PWD/out/bundle cargo build --release
(cd formal && lake build Flowtract flowtract-model flowtract-read flowtract-translate flowtract-verify)
R=$PWD; B=$R/formal/.lake/build/bin
AX="--framework dataform --dialect googlesql --engine bigquery --target flowtract-fixture.mart.a"
T="--verifier $B/flowtract-verify --generator $B/flowtract-model --analyzer-bundle $R/out/bundle"
cd out/meta-cloud
for k in Meta:meta Past:past; do d=${k%:*}; l=${k#*:}
  cp flowtract-$l.toml flowtract.toml          # the tool reads flowtract.toml only
  rm -f Own/$d/Goals.lean                      # a goals module of another content is never replaced, also not with --overwrite yes
  $R/target/release/flowtract-dev instruct $T --task prove $AX --project . --compiled compile-$l.json --out Own/$d; echo "instruct $?"
  $R/target/release/flowtract-dev verify   $T $AX --project . --compiled compile-$l.json; echo "verify $?"      # expected 0
done
```
The names of the options are those `scripts/check_verify.py` uses; the lines were not run in this form. `translate` takes `--translator $B/flowtract-translate` instead of `--verifier`. If `instruct` writes other goals than the hand-written ones, the plans
(`abbrev plan`) in the proofs follow the new model: the condition of a filter stands there as `.conn false [condition]` (`Rel.push`). For the third: `Own.inputs…` with `raw.orders` as in `inputsPast`, the same commands with `compile-aged.json`.
**Without the analyzer**: `lake build` in the folder shows that the proofs hold for the hand-written goals; everything else of parts 1 and 2 needs Lean only. Say then that `verify` was not run; the PC runs the lines above.
### 4. `⟨name, cols⟩` for a schema
`Schema.Table` has a third field with a default, so the anonymous constructor with two parts no longer elaborates in projects of users. Not tried: keep the structure and add nothing (`⟨n, cs, .never⟩` is needed then).
Line for the migration notes: "Declare a table with named fields, `{ table := …, columns := … }`; the short form `⟨name, columns⟩` needs a third part now."

## Traps
- `autoImplicit` is off; unused simp arguments and a `dsimp` without effect are errors; no Mathlib (`exacts` does not exist). Two theorems of one name in modules that nothing imports together show only in the word modules (`Words/Parts/*`): make helpers `private`.
- A scan converted from SQL has only columns with values; `Fading.scan` answers a scan of another position with rows without columns, so the theorems need no hypothesis about positions.
- `cond` uses `CURRENT_TIMESTAMP`, so a plan with a loss reads the clock, and the premise about the moment of the run is added by itself.
- `t@past` keeps the expiration of `t`: using the present moment is sound because of `stays_mono`.
- A loss by RAND in `coin` must stay for tables without a rule; omega with many divisions runs out of memory (see Order.lean for the split).
- Branch d19-recursive-next changes Rename.lean too (recursive scans): `Scan.rename`, `rename_twice` and `Scan.Ev.rename` get a case each.
- Not in the pages, to be tried on BigQuery with invented data (finite, no ground for narrowing): do rows of `__NULL__` and `__UNPARTITIONED__` expire; does a statement read the state at its start; what happens exactly at the boundary.
- To regenerate at the integration, on the PC: viewer module, docs/reference.md, Help/Table.json, altered fixtures, saved results; the semantics digest changes.

