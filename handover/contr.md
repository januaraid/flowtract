# Branch d20-contr: external contracts, VECTOR_SEARCH without a contract, ML.DISTANCE

Paths are below `formal/Flowtract` unless they begin with `formal/`, `docs/`, `analyzer/`, `testdata/`, `scripts/` or `research/`. Rules: `CLAUDE.md`, `principles/`, `docs/lean-spec-conventions.md`.
Head: `8d6e5a26` (merge of main `c3907e52`, then one WIP commit). **The head was never built as a whole.**

## Goal
1. A table function can have several contracts (other output columns, settings, types); a call uses the one contract that fits it, and only if exactly one does.
2. `VECTOR_SEARCH` converts without a contract of the project. Two properties of its result are then taken from the BigQuery reference page and nothing else; the project's own contract, if any, switches this off.
3. `ML.DISTANCE` has a meaning by facts (`Core/Builtin/Distance.lean`).
4. A JavaScript temporary function is identified by its code and by the files it loads.
What remains is to finish the corrections of an independent review (all findings below), build, check, and hand back for a second look by the reviewer.

## Decided, and why
- A script variable as `top_k` stays refused (exit 4). BigQuery itself refuses it (observation V7). The generalisation of the arguments of `Rel.table` to expressions was dropped: nobody needs it. Do not start it again.
- Settings of other table functions (`ML.GENERATE_TEXT`, `ML.PREDICT`: fields of the STRUCT): their reference pages (read 2026-12-28) do not say whether a variable is allowed. So it stays refused; the reason and the way out (write the value, or fill it in at compile time) are in `docs/translate-guide.md`. This is open, not settled, and cannot be observed without a model.
- Taken from the page for `VECTOR_SEARCH`: every row pairs a row of the query table with a row of the base table; a query row gets at most `top_k` rows (10 by default). Not taken: nearest rows, a least number of rows, the distance, equal results of equal calls, success. So normal execution cannot be proved, and `verify` cannot establish such a table before the project states a contract. That is intended.
- Report, goals, work package and `assess` never call these properties "contracts of the project" and never ask the user to have declared them; they say "properties taken from the BigQuery documentation", with the page. This wording is a condition of the feature.
- Every rule about an outside product carries a ground (`GoogleSql/Ground.lean`: `Grounded`, `Ground.states/.named/.source/.seen/.conservative`).
- One shape of call = one made contract; it fits only a call with exactly the same column names (letter case too), column types and constant types (`Extern.exact`, `Tree.shapeFits`). Contracts of the project keep comparing names without regard to letter case, and since the WIP commit also the types (`Tree.columnsFit`).
- The bridge of the analyzer chooses the output columns of a call by the NAMES of the input columns only (`analyzer/bridge/bridge.cc`). Two project contracts with equal names, other input types and different output columns therefore stay refused at the declaration (`clash`, `.twice`, 3). Lifting it needs a new module: open, recorded in the guide. Do not change the bridge for it now.

## BigQuery observations (2026-12-28, single runs, invented data; recorded in `research/googlesql-full/bigquery-d20/README.md` and `answers.json`, member `vectors`)
- `ML.DISTANCE` gave a value for INT64 [max, 1] and [min, 2], NUMERIC 9e28 and -9e28, BIGNUMERIC 5e38 and -5e38, each with EUCLIDEAN, MANHATTAN and COSINE (COSINE gave 2.0).
- Errors: different lengths, a NULL element, a NULL distance type, COSINE of an empty or a zero vector. EUCLIDEAN of two empty vectors is 0; a NULL vector gives NULL; 'cosine' in lower case is accepted; arrays of STRUCT(key, value) work. No NULL was seen for vectors that are not NULL; the page does not say so.
- `VECTOR_SEARCH`: columns query, base, distance in this order; two identical query rows each get their own `top_k` rows (4 rows for `top_k` 2); `top_k => 0` gives 0 rows; `top_k => NULL` gave 10 rows (2 query rows, 5 base rows), so NULL is no bound; a NULL or an empty vector in base or query is an error; a filtered subquery as the base worked.
- `DECLARE n INT64; … SET n = 2; SELECT COUNT(*) FROM VECTOR_SEARCH(TABLE b, 'v', TABLE q, 'w', top_k => n)`: "Invalid top_k argument of VECTOR_SEARCH, should be a literal value or query parameter".
These are finitely many runs, no proof.

## The review in full (of commit 7913ada1: 0 critical, 3 major, 12 minor) and what the WIP commit does
All of it is written, nothing of it is confirmed by a complete build, and the reviewer has not looked again.

**M1.** Two made contracts can both fit one call; the statement is refused and the user cannot follow the advice. `namesFit`/`Extern.takes` (`GoogleSql/Tree/Convert.lean`) compared only the names of the columns handed over, not their types, while `Translate/Made.lean` makes one contract per shape, and a shape has types and the letter case as written. Run by the reviewer: two `VECTOR_SEARCH` in one query over base tables (review_id INT64, v) and (review_id STRING, v): `translate` ended with 4, "two or more contracts fit it … state in the contracts the values that tell them apart (fixed)", although the project stated no contract and `fixed` cannot tell types apart. The shapes come from the whole closure (`assess`: from the whole project), so an unrelated node can cause it. The same defect was read, not run, for `review_id` and `Review_ID`. Contracts of a project with equal names and other input types were `twice` (3). It fails closed, but contradicts the guide and the condition in `Traceability.lean`.
 Written: `relationColumns`, `columnsFit`, `shapeFits`, `Extern.exact`, the new conjuncts of `Extern.takes`, a sentence on differing types in `difference` (`Tree/Convert.lean`); `Registration.extern`, `tvf_registered` (its conclusion now also gives `columnsFit`), `clash` (`Translate/Declare.lean`); `Searched.listed` and the filter in `withSearches` (`Translate/Made.lean`); **the theorem asked for: `made_one` in the new file `Translate/MadeApart.lean`** (two made contracts that both take one call are equal). The file has no `sorry`, but was never compiled: expect to repair proof steps (`givenBy_shape`, the `simpa` for `shapeFits`, the last `simp_all`). It is listed in `Traceability.lean` with words in `Words/Parts/Contr.lean`.
**M2.** `assess` said of a made contract that the project declared it, and did not say that no verification can be established with it (`Assess/Render.lean` "keeps to the declared contracts", `Assess/Rests.lean` `Mark.text .contract` "as the contract in the Lean project says"; `docs/assess-guide.md` was silent). The rule in force: what needs a contract is not counted as supported.
 Written: `Rests.documented`, `Mark.documented` ("rests on properties taken from the BigQuery documentation", its text says that `verify` needs a contract), `Rests.contract_marked` and `Rests.mem_documented`, `Assess.contract_marked` (`Assess/Run.lean`) restated for both marks, `withinUnderContract` and `mem_withinUnderContract` counting both marks (`Assess/Standing.lean`), JSON member `propertiesFromDocumentation` beside `externalContracts`, `docs/assess-guide.md`. Not compiled. To check: `cases` over `Mark` elsewhere (Summary, Words, the viewer), and whether format or count checks of `scripts/check_assess.py` still fit.
**M3.** `ML.DISTANCE`: normal execution became provable on something the page does not say. For INT64, NUMERIC and BIGNUMERIC `bounded` was always true, so no size could fail. The page names two failures, states no condition of success and not the type of the arithmetic; the ground was only `.named`, and the other cases came from the published COSINE_DISTANCE, another function, which was not recorded.
 Written: `bounded` is true for FLOAT64 up to 1e140, every INT64, NUMERIC up to 9e28 and BIGNUMERIC up to 5e38 (the sizes tried), false otherwise; header and `Core/Grounds.lean` name page, observations and what stays conservative. Built.
**m1.** `nonNull := true` of `ML.DISTANCE`: the page says "NULL if a vector is NULL" and nothing of NULL elements, empty vectors, zero vectors with COSINE. An established verification is not affected (these may fail), but a postcondition can be shown proved on it. → ground is now the page plus the observations, and says so (built).
**m2.** `outputsFit` compares names, while texts say names and types; types are checked by `checked`. → texts corrected.
**m3.** `undecided`/`decidingFields` cover ML.GENERATE_TEXT, ML.GENERATE_EMBEDDING and `top_k` with `rows`. Not covered: a contract whose `allows` states `atMostPerRow k` without `fixed` on `top_k` is used for a call with another `top_k` (only `constantsAsk` warns); other functions whose settings decide columns or rows (ML.PREDICT, ML.FORECAST, AI.GENERATE_TABLE). → `decidingRule` says that the list is not complete. Still to do: say the case of `atMostPerRow` without `fixed` in `docs/external-contracts.md`.
**m4.** `searched_bound` restated its definition; "every row is a pair" had no theorem; no theorem ties the bound to a run of a statement that calls the function with this `top_k`, nor the option names of a made contract to those of the call. → `searched_bound` removed, `searched_rows` (`Core/VectorSearch.lean`, built) speaks about the two tables handed over and gives both properties; the missing tie is stated in the limits of the condition.
**m5.** `tvf_only` and Traceability said "among the contracts of the project"; made ones are among them. `tvf_added` holds the registered numbers fixed; the guide's "adding a contract changes nothing" was too wide for VECTOR_SEARCH. → corrected.
**m6.** `madeAsk` (`Translate/Render.lean`) left out: without `distance_type` the kind of the index counts when one is used; without `query_column_to_search` BigQuery chooses a column; the page limits a base given as a query. That the order query, base, distance is not stated by the page is covered only by `resultColumnsAsk`. → added to the "not taken" part, English and Japanese. To check: `Verify/ReportJa.lean` still translates every line.
**m7.** The shapes are read outside `Translate.step` (`searchesIn`), so not under `SemanticsDigest.roots`; a wrong shape is refused or harmless. → stated in `TrustBoundary.lean` and `Made.lean`.
**m8.** A made contract was printed in the JSON report with `constant` and `position` 0 of the project. → left out for made ones (`Verify/Render.lean`, `PrintedPremise.toJson`). To check: the reader of saved results and `docs/verify-guide.md` accept a contract premise without them.
**m9.** `formal/Verifier/Main.lean`: a contract for VECTOR_SEARCH added between translation and judgement is not noticed. Harmless, the weaker properties were used. → nothing changed; mention it in the report.
**m10.** The title of the condition on JavaScript functions did not name the files. → corrected in `Traceability.lean`.
**m11.** The self-test of the analyzer has no case of the new bridge function (several signatures under one name, the number in the answer); the module was built once; the ABI number stays 2, covered by the SHA-256. → only stated here so far: add one sentence to `analyzer/README.md` that the self-test has no such case.
**m12.** `query_value =>` is refused and no document said so. → `docs/translate-guide.md`.

Not looked at by the reviewer: no build, no `verify`, no audit; proofs read for their statements only; the output section of the VECTOR_SEARCH page only as a summary; the viewer not in a browser.

## What is left, in order
1. In `formal/`: `lake build Flowtract.Translate.MadeApart Flowtract.Assess.Printed Flowtract.Verify.Render`, repair; then `lake build Flowtract.Traceability.Open Flowtract Translator Verifier flowtract-model flowtract-read flowtract-translate flowtract-verify`.
 Known built with the head's content: `Core.VectorSearch`, `Core.Grounds`, `Tree.Convert`, `Tree.Template`. Never compiled: `Translate/Declare.lean`, `Made.lean`, `MadeApart.lean`, `Translate/Render.lean`, the four `Assess` files, `Verify/Render.lean`, `Traceability.lean`, the words.
2. The small things marked "still to do" and "to check" above.
3. `bash formal/scripts/verify.sh commit`.
4. A command line built with the analyzer module of this branch (below), then the contracts fixture and the samples below.
5. Commit; hand back with changed statements, what ran, what did not. The independent reviewer looks at the corrections again.

## The analyzer module of this branch
The bridge changed, so main's module does not fit. `analyzer/bundle.sha256` and `GoogleSql/Analyzer/Pinned.lean` pin
`f9484dbdd1c574a5d6fdd4057e04827e12bdbb39967ca56e39afa23d656d1936  flowtract_analyzer.wasm` and
`80ced3f9ea0c45175f785d9e356fa305e4c65d8264d5229e3c6b5c312b53b724  flowtract_analyzer.desc`.
Ways: the artifact `analyzer-module` of GitHub Actions run 52224972297 (self-test passed there on the three systems, old answers unchanged), if it has not expired; or `DO_NOT_TRACK=1 analyzer/build.sh <output directory> 4` on Linux x86_64 (recipe and needs: `analyzer/README.md`; 12 to 15 minutes, 12 to 15 GB of memory). Compare both hashes with `analyzer/bundle.sha256` before use; another hash is a finding, never a new expected value.
Then `FLOWTRACT_ANALYZER_BUNDLE=<directory> cargo build --release`; the Lean executables have to lie beside the command line or be named as `docs/build-from-source.md` says.

## The contracts fixture
`testdata/shop/contracts/README.md` has commands and expected answers: `verify` ends with 0 for `mart.churn_scores`, 0 for `mart.review_embeddings`, 1 for `mart.review_replies` (two confirmed counterexamples, intended). Work in a copy of `flowtract/`, with the path to `formal/` in `lakefile.toml` and `lake-manifest.json` adapted.
The committed `Goals.lean` files carry an identification of the semantics that this branch changes: in the copy run `flowtract instruct --task prove … --out <new directory>` and put its `Goals.lean` in place before `verify`. If more than the identification differs, or a proof no longer fits, that is a finding. Do not regenerate them in the repository; report that it is needed.

## Invented samples (nothing of them is in the repository)
Declared schemas, a project with `contracts := []` (Lean project laid out like the fixture's):
```lean
def inputs : List Flowtract.Schema.Table :=
  [ { table := "demo-shop.raw.vecs", columns := [{ name := "review_id", type := .int64, mode := .required }, { name := "v", type := .float64, mode := .repeated }] },
    { table := "demo-shop.raw.names", columns := [{ name := "review_id", type := .string, mode := .required }, { name := "v", type := .float64, mode := .repeated }] },
    { table := "demo-shop.raw.upper", columns := [{ name := "Review_ID", type := .int64, mode := .required }, { name := "v", type := .float64, mode := .repeated }] },
    { table := "demo-shop.raw.pvecs", columns := [{ name := "point_id", type := .int64, mode := .required }, { name := "w", type := .float64, mode := .repeated }] } ]
```
Compiled artifact in the form of a Dataform 3.2.1 compile result (a made file, never to be called output of the CLI): `{"tables": [T…], "operations": [], "assertions": [], "projectConfig": {"warehouse": "bigquery", "defaultSchema": "staging", "assertionSchema": "assertions", "defaultDatabase": "demo-shop", "defaultLocation": "US"}, "graphErrors": {}, "declarations": [D…], "dataformCoreVersion": "3.2.1", "targets": [all targets], "jitData": {}}`,
with T = `{"type": "table", "enumType": "TABLE", "target": X, "canonicalTarget": X, "query": "…", "disabled": false, "fileName": "definitions/<name>.sqlx", "dependencyTargets": [X of the tables it reads], "hermeticity": "NON_HERMETIC"}`, D = `{"target": X, "canonicalTarget": X, "fileName": "definitions/<name>.sqlx"}`, X = `{"schema": "m", "name": "near", "database": "demo-shop"}`.

| Table | Query | Expected of `translate` |
|---|---|---|
| m.near | ``SELECT query.point_id AS q, base.review_id AS b, distance FROM VECTOR_SEARCH(TABLE `demo-shop.raw.vecs`, 'v', (SELECT point_id, w FROM `demo-shop.raw.pvecs`), 'w', top_k => 3, distance_type => 'COSINE')`` | 0 |
| m.two_types | the `query.point_id` of a `VECTOR_SEARCH` over `raw.vecs` UNION ALL that of one over `raw.names`, both with `top_k => 1` | 0 (was 4: M1) |
| m.two_cases | the same with `raw.vecs` and `raw.upper` | 0 (M1) |
| m.from_variable | the statement of V7 above as pre-operation and query, `top_k => n` | 4, and the message says that BigQuery takes a literal or a query parameter |
| m.single | `VECTOR_SEARCH(TABLE …, 'v', query_value => [1.0, 2.0])` | 4 |

`assess` on them: the new mark and its text, nothing about a contract the project declared. With a requirement on `m.near` and its proof, `verify` ends with 1, because normal execution is not provable.

## Must not change
The two properties and the list of what is not taken; that a made contract always permits failure; the refusal where not exactly one contract fits; the pinned hashes; `docs/completion-plan.md`, `docs/approvals.md`, `CLAUDE.md`. Not to be regenerated here, only reported as needed: the fixtures' `Goals.lean`, `Help/Table.json`, saved results, the viewer module.
No `sorry`, new axiom, `native_decide`, `unsafe` or `partial`. No permanent test for what is proved. No proposition weakened without naming it.

## Changed statements to report (old to new)
- `Extern.takes`: also compares column types; for made contracts also exact names and constant types. Stronger condition.
- `Decls.tvf_registered`: conclusion has one more conjunct (`columnsFit`).
- `searched_bound` removed, replaced by `searched_rows` (stronger, about the tables handed over).
- `made_one`: new.
- `DistanceKind.bounded`: true for fewer values. More calls may fail.
- `Assess.contract_marked`, `mem_withinUnderContract`: speak about two marks instead of one; every call still gets a mark.
- `item_coded`, `step_coded` (`Translate/Lifted.lean`): the key of a JavaScript function is that of its body and its files.
- `clash`: contracts with other input types and equal output columns are accepted.
- The data `flowtract-model` hands over about contracts write a stated integer as `{"int": n, "negative": b}`.

## Done means
Everything builds; `verify.sh commit` ends with 0; the fixture answers 0, 0, 1 and the samples as above; every finding is answered; one commit, and a report of at most 15 lines.

## Not run so far on this content
The build as a whole, `verify.sh commit`, the check scripts, `cargo test`, the contracts fixture with the new module, any run on macOS or Linux of the Lean changes. The corpus of 2,971 analyzer requests is left out on purpose: the module's answers were compared with the committed ones by the self-test on three systems.
Before the merges, on 7913ada1, everything built, and invented samples were verified with the new module on Windows.
