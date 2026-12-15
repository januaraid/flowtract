# Example judgement — research prototype (E5-A)

**Not product code and not part of the formal specification.** A feasibility study: for a
concrete input example, what does the *formal specification* (the postcondition statements
of a requirement system) permit, require or exclude — independently of the SQL?

The study report (Japanese) is `docs/example-judgement-study.md`.

## Content

| File | Content |
|---|---|
| `ExampleJudgement/Core.lean` | The verdict classes and the logical ground of each (`Verdict.Holds`); at most one holds (`Verdict.holds_unique`), one always holds (`Verdict.holds_exists`); the complete judgement under a bag bound (`judgeBounded`, `judgeBounded_sound`) and the witness search without one (`judgeSearch`, `judgeSearch_sound`) |
| `ExampleJudgement/Kit.lean` | `Allowed` (the outputs a list of statements permits), `Premises` (every declared input table exists with rows of exactly the width and types of the value model, and the stated assumptions hold; `premises_iff_admissible` relates it to the admissible inputs of the proof goals); what a statement needs to be judged by computation (`Judgeable`, `Bounded`); three combinators with these proofs (`Stmt.everyRow`, `Stmt.atMost`, `Stmt.atLeast`); candidate results as data (`Claim`); `judge`, `judge_sound`, `judge_complete` |
| `ExampleJudgement/Shop.lean` | The real statements of the shop fixture as instances of the combinators; seven systems (the fixture's own and six made for the study); twelve examples |
| `ExampleJudgement/Carried.lean` | `exampleGoal` (the proposition to prove for a verdict); three verdicts carried by hand-written proofs, attached by the positions of system, example and candidate result so that the type of the proof names the judged terms (`Carried`); an input row with more values than the value model is outside the premises and inside those of the proof goals (`longRow_outOfPremises`, `longRow_admissible`); five computed verdicts confirmed by evaluation in the kernel (`by decide`) |
| `Main.lean` | The executable `example-judgement`: prints the verdict tables as JSON |
| `verdicts.json` | What the executable printed (committed so that the report can be compared with it) |
| `tools/tables.py` | Lays the JSON out as the Markdown tables of the report; judges nothing |

## Run

The Lean toolchain of `formal/` on PATH. The project requires `formal/` and the Dataform
fixture project by path and builds them where they are.

    lake build
    .lake/build/bin/example-judgement > verdicts.json
    python tools/tables.py verdicts.json

Two runs print the same bytes: the document has no time, no path and no value of the
machine.

## Shape of `verdicts.json` (`flowtract-example-judgement-prototype/1`)

A prototype format, not a product format.

* `schema`, `prototype` (always `true`), `notice`, `valueEncoding`.
* Values: a row is an array in column order. **INT64 is a decimal string**, BOOL a JSON
  boolean, NULL is `null`. A table is an array of rows; as a result it is a bag (the order
  is not observed).
* `target`, `outputColumns` (names of the columns of the final table),
  `inputTables[]`: `table`, `modelColumns` (names of the columns of a row of the value
  model, in order), `columnsNotInValueModel`.
* `verdicts`: the identifiers `required`, `forbidden`, `optional`, `unsatisfiable` (the
  premises hold and no output at all is permitted), `outOfPremises`, `undetermined`.
* `systems[]`: `id`, `title`, `about`, `statements[]` (`id`, `requirement`,
  `requirementTitle`, `conditionText` — the texts the fixture wrote —, `hasBagBound`),
  `assumptions[]`, `method` (`enumeration`: complete; `witnessSearch`: only `optional` or
  `undetermined` can be computed).
* `examples[]`: `id`, `title`, `note`, `inputs[]` (`table`, `rows`), `claims[]` (`id`,
  `title`, `kind` = `contains` with `row` | `count` with `row` and `times` | `exactly`
  with `rows` | `empty`), `offeredWitnesses`, `implementation` (`computed`; `outcome` =
  `success` with `rows` | `failure` | `divergence`). **`implementation` is the formal model
  of the SQL of the fixture evaluated on the input; it is not what the specification asks
  for.**
* `judgements[]`, one per system and example: `system`, `example`, `premisesHold`,
  `failedPremises[]` (`schema:<table>` or `assumption:<id>`), `permittedOutputs` (every
  output the system permits, one per bag; `null` when the system has no bag bound or the
  premises do not hold; `[]` when nothing is permitted),
  `implementationSatisfiesSpecification`, `implementationViolates[]` (statement ids),
  `claims[]`: `claim`, `verdict`, `ground` (`enumeration` | `witnessSearch` | `proof` |
  `computedAndProof`), `theorem` (name of the theorem for a proved verdict, else `null`),
  `witnessWith` / `witnessWithout` (for `optional`: a permitted output with and one
  without the candidate result), `implementationHasIt` (`null` when no implementation
  result was computed), `implementationDeviates` (the implementation result lacks a
  required result or has a forbidden one), and for `exactly` claims
  `candidateSatisfiesSpecification` and `candidateViolates[]`.
