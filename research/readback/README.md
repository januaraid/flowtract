# Read-back prototype (study E5-A)

A research prototype, not product code. It reads Lean propositions back into Japanese
specification-style text by a deterministic transformation and writes one JSON record per
proposition. It changes no product command and no output of the catalog; it only imports
the formal package (`Generator.Math`, `Generator.Pretty`) as a library.

The study report is `docs/readback-study.md` (Japanese). Nothing here is approved.

## What it reads

- corpus `flowtract`: the statements of every theorem listed under a condition of
  `Flowtract.Traceability.requirements`;
- corpus `flowtract-supporting`: the other theorems listed there;
- corpus `project`: a requirement project (the fixture `testdata/shop/dataform/flowtract`):
  the `post` of every `ReqDef`, the `pred` of every `AssumptionDef`, and every generated
  goal (a definition of type `Prop`) of the modules named on the command line.

## Running

The formal package and the fixture project must be built first (`lake build` in `formal/`
and in `testdata/shop/dataform/flowtract`). Then:

    bash research/readback/run.sh

It builds the prototype (`lake build readback` in this directory) and writes
`out/readback/readings.json`, `stats.json` and `summary.txt` (the directory `out/` of the
repository is git-ignored). Two runs give the same bytes.

## How a reading is made

1. `Generator.Math.conv` turns the term into the display model `N` of the catalog; the
   model is rebuilt into a term and compared with the original (`rebuild n == e`), as the
   catalog does for a formula.
2. `Readback.read` (Model.lean) groups the model into the reading model `Rd`: a telescope
   of quantified things and premises with a conclusion, an existence with its conditions,
   conjunction, disjunction, negation, equivalence, or one atomic statement. `unread` turns
   it back into `N`, and the term rebuilt from that is compared with the original a second
   time. A proposition for which either comparison fails gets no reading.
3. `Readback.block` / `term` (Render.lean) print the reading model with the fixed phrases
   of Vocab.lean. A definition of a specification never gets a hand-written phrase: it is
   shown by its name, and an application of a defined predicate can be unfolded (delta,
   beta, fields of structures written in place; the unfolded proposition is checked by
   `isDefEq` against the application and is read by the same rules). Not unfolded: constants
   of the Lean distribution, constants with a fixed phrase, recursive definitions, results
   that contain a `match`, a recursor or a `let`, results above a size bound, and anything
   deeper than `unfoldDepth` (4).
4. A part no rule reads stays in Lean's notation (segment `lean` with a reason code).

What is checked mechanically and what is not is section 4 of the study report. In short:
the structure of the reading is tied to the term by the two comparisons; the wording of
the phrase table is fixed text reviewed by people; the texts of the author (documentation
comments, titles of the requirement index) are copied and never checked against the
proposition.

## Shape of `readings.json`

    { "schema": "flowtract-readback-prototype/1",
      "note": "...",
      "settings": { "unfoldDepth": 4, "aliasMinSize": 4, "lean": "<version>" },
      "phrases":  [ { "id": "<rule>", "phrase": "<fixed phrase, slots {0} {1} …>" } ],
      "symbols":  [ … the symbol reference of Generator.Math … ],
      "records":  [ Record ],
      "glossary": [ GlossaryEntry ] }

`Record` (one proposition):

| member | content |
|---|---|
| `id` | full name of the constant |
| `corpus` | `flowtract`, `flowtract-supporting` or `project` |
| `kind` | `theorem`, `statement` (ReqDef.post), `assumption` (AssumptionDef.pred), `goal` |
| `context` | for the Flowtract corpora: the conditions that list the theorem (`requirement`, `title`, `condition`, `about`; `provenance: "author"`) |
| `author` | the documentation comment of the constant split by the convention `意味:` / `例:` / `変数:` (`provenance: "author"`), or null |
| `lean` | the statement as Lean prints it |
| `checks` | the two read-back comparisons (a record with a reading has both `true`) |
| `frame` | fixed sentence that says what the arguments of a `statement`, `assumption` or `goal` are, or null |
| `formula` | the display model in the JSON of the catalog formula (`Generator.Math.emit`) |
| `parameters` | leading λ-binders (`name`, `path`) |
| `reading` | form (b): a `Node` tree |
| `table` | form (c): `things` (quantified things: `name`, `type`, `quantifier` = `parameter` / `all` / `all-in`, `range`, `path`, `author` role from `変数:`, `typeAuthor`), `premises` (Node list), `conclusions` (Node list), `conclusionIsConjunction`, `equations` (when every conclusion is an equation and there are two or more: rows of `path`, `item`, `expected` segments; otherwise empty) |
| `aliases` | display aliases: `id`, `label` (`【式k】`), `reading` (segment), `lean` |
| `text` | form (b) as plain text, defined predicates folded (a line that can be unfolded ends with `▸`) |
| `textUnfolded` | the same with every unfolding shown |
| `tableText` | form (c) as plain text |
| `linearText` | form (a): the word-for-word reading on one line |
| `constants` | every constant the reading names (full names) |
| `constantsWithoutAuthorMeaning` | those of them without a `意味:` text |
| `stats` | `size` (nodes of the display model), `class`, `nodes` (reading nodes per class), `reasons` (reason codes of parts left in Lean's notation), `unfolded`, `depth`, `mutants`, `mutantsReadDifferently` |

A record without a reading has `reading: null` and `none: "<reason>"` (no such record
exists for the present corpora).

`Node`:

    { "kind": "forall" | "tele" | "forall-step" | "premises" | "conclusion" | "exists" | "and"
              | "or" | "not" | "iff" | "atom" | "term",
      "rule": "<phrase id>",
      "path": "<path of the sub-term>",
      "head": [ Seg ],            // the line of this node; empty for a block of steps
      "items": [ Node ],          // nested lines
      "expand": null | { "definition", "lean", "formula", "reading": Node } }   // unfolded definition

`tele` is a block of steps (`forall-step`, `premises`, `conclusion`) and has an empty
`head`; `forall` is the one-line form used when there is no premise; `term` occurs in the
glossary only.

A node with an empty `head` that is a member of a list is shown under the frame phrase
`nested`.

`Seg` (a piece of a line), by `t`:

| `t` | members | meaning |
|---|---|---|
| `fixed` | `s` | text of a fixed phrase |
| `var` | `s` | a bound variable (a later variable of the same name is `name#2`, …; a variable of an unfolded definition whose name is in scope gets a prime) |
| `const` | `s`, `n` | a constant by its short name, with its full name |
| `lit` | `s` | a literal |
| `type` | `s`, `parts` | a type in Lean's notation; a part that names a constant is `[full, shown]` |
| `lean` | `s`, `why` | a part left in Lean's notation, with the reason code |
| `sub` | `path`, `rule`, `cls`, `segs` | the reading of the sub-term at `path` by `rule`; `cls` is `fixed`, `named`, `var`, `lit`, `lean` or `benign` |
| `alias` | `id`, `inner` | a display alias `【式id】`; `inner` is the reading it stands for |

Paths are child positions in the display model, the same tree as `formula`: `/0`, `/1`
are children of an operator or the shown arguments of an application, `/f` its function,
`/0` under a binder its body; `/let` and `/in` the two parts of a `let`; a segment `!`
starts the term of an unfolded definition, whose own `formula` is in `expand`. Equal paths
in `reading`, `table` and `formula` name the same sub-term, which is what mutual
highlighting needs.

Classes of a proposition (`stats.class`): `A` read by fixed phrases only; `B1` also names
definitions of a specification, each with a `意味:` text of its author; `B2` at least one
named definition has none; `C` some part is left in Lean's notation; `D` no reading.

`GlossaryEntry` (every constant a reading names, with those their definitions name):
`name`, `kind` (`definition`, `field`, `constructor`, `type`, …), `type`, `author`, and for
a definition that can be read its `formula`, `reading`, `text`, `proposition`; otherwise
`reading: null` and `none` (`field`, `constructor`, `type`, `recursive`, `too-large`, …).

## Reason codes of parts left in Lean's notation

`match` (a `match` or recursor application), `type`, `proof`, `let` (a `let` whose parts
do not read back), `projection-primitive`, `literal`, `open-term`, `recursor`,
`internal-constant`, `exists-without-binder`, `operator-shape`, `applied-function-literal`,
`no-rule`, `rule-without-phrase`.

## Files

- `Readback/Model.lean` — the reading model, `read` / `unread`, the unfolding of defined
  predicates;
- `Readback/Vocab.lean` — the fixed phrases;
- `Readback/Render.lean` — segments, nodes, text and JSON;
- `Readback/Main.lean` — the corpora, aliases, the table form, the exchanged-variant
  check, statistics, the output.
