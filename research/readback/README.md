# Read-back prototype (study E5-A)

A research prototype, not product code. It reads Lean propositions back into Japanese
specification-style text by a deterministic transformation and writes one JSON record per
proposition. It changes no product command and no output of the catalog; it only imports
the formal package (`Generator.Math`, `Generator.Pretty`) as a library.

The study report is `docs/readback-study.md` (Japanese). Nothing here is approved. Three
independent reviews each found propositions with different meanings that read alike, and
none of them had been found by the checks of the prototype itself; what was changed for
them, and what that means for a product feature, is in chapters 8 and 10 of the report.

## What it reads

- corpus `flowtract`: the statements of every theorem listed under a condition of
  `Flowtract.Traceability.requirements`;
- corpus `flowtract-supporting`: the other theorems listed there;
- corpus `project`: a requirement project (the fixture `testdata/shop/dataform/flowtract`):
  the `post` of every `ReqDef`, the `pred` of every `AssumptionDef`, and every generated
  goal (a definition of type `Prop`) of the modules named on the command line;
- corpus `cases`: the constructed propositions of `ReadbackCases.lean` and of the modules
  under `ReadbackCases/` (every definition of type `Prop` of each module). They are test input of the prototype, not a
  specification; most of them are false, and none is proved. They are kept out of the
  statistics of the report.

## Running

The formal package and the fixture project must be built first (`lake build` in `formal/`
and in `testdata/shop/dataform/flowtract`). Then:

    bash research/readback/run.sh

It builds the prototype and the test cases (`lake build readback ReadbackCases` in this
directory) and writes `out/readback/readings.json`, `stats.json` and `summary.txt` (the
directory `out/` of the repository is git-ignored). Three runs gave the same bytes.

`cases/must-differ.txt` lists pairs of constructed propositions that differ in one point a
reader must be able to see (Nat against Int subtraction, a position against a key, the
scope of a negation, …). With `--must-differ <file>` the program compares, for every pair,
the structured text with every unfolding, the table form and the one-line form; it prints
`must-differ: <n> pairs, <k> failures, <u> pairs without any reading` and ends with exit
code 1 if a pair has the same text in any of these forms, or if exactly one of the two has
no reading (a pair of two propositions without a reading cannot be mistaken and is counted
apart). This checks the listed pairs only, and only that the texts
differ, not that either text is right.

The program also ends with exit code 1 when two records of the whole export with different
propositions have the same text in any form (`text`, `textUnfolded`, `tableText`,
`linearText`). Two classes are excepted and listed in `summary.txt`: records whose
propositions are the same term, and records whose propositions are the same up to the
unfolding of reducible definitions (`x > 0` and `0 < x`, an abbreviation and its body) —
the reading does not tell these apart, by the same notion of "the same term" as the rule
below.

For looking at one record while developing: the environment variable `READBACK_TRACE`
prints, per record, the term with holes, the failures of its type check and the texts
tried for parts in Lean's notation on the standard error; `READBACK_LIMIT=<n>` reads the
first n entries only.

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

Rule for the phrase table (stated in the head of Vocab.lean): a phrase may say only what
holds for every term it is chosen for. Where the head constant is a method of a type class,
or an argument that is not shown decides the meaning (`GetElem?.getElem?`, `List.count`
and `==` with their `BEq` instance, `Nat.cast`), the phrase has a guard on the instance,
and a term no guard accepts gets no phrase and is left in Lean's notation (reason
`instance-without-phrase`). Subtraction, division and remainder carry a note per type,
worded after the symbol reference of `Generator.Math`.

What a reading may leave unsaid (Said.lean; one rule, section 3.6 of the report): only what
can be recovered mechanically from what it does say. Per record the reading is turned back
into a term with a hole at every place it does not say — every argument that is not
written (a type, a value, an instance; of a constant, of a bound variable used as a
function, of an operation read by a fixed phrase), the universe levels of constants, the
type of a written number, the type of a `let`. Type checking with unification, instance resolution at the type
each instance hole has then, and Lean's default that a number nothing fixes is a natural
number fill the holes. A hole filled with the original term (up to the unfolding of
reducible definitions and to proofs) stays unsaid; otherwise one place is added to what
the reading says and the check runs again, until nothing changes. The instances used are
those of the Lean distribution and of the modules (with their imports) that declare a
constant the reading shows — not those of the module the proposition stands in, and not
those of other modules of the run. A record whose check does not run to its end gets no
reading (`reading-not-checked`). What is said is printed after the name, or after the
bracketed expression: `［型引数 α := T］`, `［書かれていない引数 n := v］` (read by the
ordinary rules, path `/~k` for argument k), `［既定でないインスタンス inst := ‹…›］` (Lean's
notation, reason `hidden-instance`, class C), `［宇宙レベル u := 1］`; a number as
`2（自然数）` / `2（整数）`; the type of a `let` after its variable, `x（T）`. The argument
that the text determines the term with holes is not proved, and the procedure is trusted
elaborator code.

The rule is enforced on the printed text, not only followed by the printing code: the
check records every place it took as said, per occurrence, and the type of every binder
it took as printed; every piece of a line that says such a place carries its key
(`Seg.said`, not part of the JSON). For each of the three forms, and for every unfolded
definition, the keys carried must be exactly the recorded ones; an alias counts with what
it stands for, and its definition in the legend must carry the same keys. If not, the
record gets no reading (`reading-not-checked`, with the form in `part`). A fixed phrase
that does not show a term as a term (`x は「有り」であり、その中身は v である`, `x は true
である`, the rows of the table of equations) is used only where nothing has to be said
about that term. The printing code and the check decide by one function (`asLean`) which
applications stay in Lean's notation.

Names: a constant is shown by the shortest ending of its name that no other constant of
the reading shares and that is neither a name a variable of the reading is shown by (any
binder, at any depth, unfolded definitions included) nor a word of a fixed phrase (`true`,
`false`, `NULL`, …); a field is a constant in this sense (`x の Report.target` where two
fields `target` occur). A variable named like a word of a fixed phrase is shown as
`true#変数`. After printing it is checked that no name is shown for two things; otherwise
the record gets no reading (`names-not-unique`).

A part left in Lean's notation, and every type, is printed so that it reads back: the
text is parsed and elaborated in the context of the part and compared with the term. If
Lean's usual printing does not read back, the part is printed with full names, binder
types and numeric types, then with every argument, universe and proof explicit; if none
reads back the record gets no reading (`notation-does-not-read-back`, with the part in
`part`). Printing and reading back use the notations (parser tables, unexpanders,
delaborators) and the instances of the Lean distribution and of the modules that declare a
constant the reading shows, so that a notation declared in an unrelated module changes no
reading. Not restricted in this way: other attributes a module can set on constants of
another module (`@[coe]`, `@[reducible]`, `default_instance`, unification hints). A constant of such a part whose full name is not in the text is listed in a
second names line.

Every name (of a variable, a constant, a field), type, literal and part in Lean's notation
is emitted through one function (`safeName`; `safeQuoted` for a literal, which Lean has
already quoted): a character that breaks a line, cannot be seen, changes the direction of
the text or is a space other than the ordinary one (U+2028, U+2029, zero-width characters,
U+202E, the no-break space, …), the backslash itself in a name, and a sign of the frame of a reading (`＝ 、 ： 【 】 〔 〕 ‹ › ［ ］ （ ） 「 」 ▸ ↳ 。`
and the full-width space) is written `\u{…}`. A text of an author shown inside a line gets
the same for line breaks and the brackets of the frame. The JSON members `author` and
`context` hold the texts of the author as written; a viewer has to treat them as text.

A binder whose type
is a proposition (`∀ (h : p), …`) is read as a premise whose proof has a name, in all
three forms. Nothing checks mechanically that a new phrase follows this rule.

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
| `corpus` | `flowtract`, `flowtract-supporting`, `project` or `cases` |
| `kind` | `theorem`, `statement` (ReqDef.post), `assumption` (AssumptionDef.pred), `goal`, `case` |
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
| `linearText` | form (a): the line of the parameters (if any), the word-for-word reading on one line, the definitions of the aliases it uses |
| `names` | the constants the reading shows by a shorter name than their full one: `short`, `full`. Every text form ends with one line that lists them (the phrase `names`), so that the text itself tells apart constants with the same short name; `stats` and the line counts do not include that line. A private name is given with its module (`_private.<Module>.0.<Name>`) |
| `leanNames` | the constants of parts in Lean's notation and of types whose full name is not in the printed text (full names). When there are any, every text form ends with a second line that lists them (the phrase `lean-names`) |
| `said` | the number of places the reading says although nobody wrote them (arguments, universe levels, types of numbers, types of `let`) |
| `notationSteps` | `[a, b]`: the number of parts in Lean's notation that did not read back in Lean's usual printing and read back in one of the intermediate printings — `match` shown as an application, full names with binder types and numeric types, both — (a), or only with everything explicit (b) |
| `constants` | every constant the reading names (full names) |
| `constantsWithoutAuthorMeaning` | those of them without a `意味:` text |
| `distributionConstantsWithoutPhrase` | the constants of the Lean distribution that the reading shows by name because no phrase covers them; they count as names without an explanation |
| `stats` | `size` (nodes of the display model), `class`, `nodes` (reading nodes per class), `reasons` (reason codes of parts left in Lean's notation), `unfolded`, `depth`, `mutants`, `mutantsReadDifferently` |

A record without a reading has `reading: null` and `none: "<reason>"`
(`notation-does-not-read-back` with the member `part`, `reading-not-checked` — the check of
what is left unsaid did not run to its end, or, with the member `part`, a text form does
not carry what the check took as said —, `names-not-unique` with `part`, a failed
read-back comparison, `exception: …`). In the present run two constructed cases have none
(a private constant of another module inside a `match`); no record of the three real
corpora.

`Node`:

    { "kind": "forall" | "tele" | "forall-step" | "premises" | "conclusion" | "exists" | "and"
              | "or" | "not" | "iff" | "atom" | "term" | "premise-named",
      "rule": "<phrase id>",
      "path": "<path of the sub-term>",
      "head": [ Seg ],            // the line of this node; empty for a block of steps
      "items": [ Node ],          // nested lines
      "expand": null | { "definition", "lean", "formula", "reading": Node } }   // unfolded definition

`premise-named` is a premise whose proof has a name (rule `prem-named`; its one item is
the reading of the premise, or the premise in Lean's notation with the reason
`binder-type` when it could not be read). `tele` is a block of steps (`forall-step`, `premises`, `conclusion`) and has an empty
`head`; `forall` is the one-line form used when there is no premise; `term` occurs in the
glossary only.

A node with an empty `head` that is a member of a list is shown under the frame phrase
`nested`.

`Seg` (a piece of a line), by `t`:

| `t` | members | meaning |
|---|---|---|
| `fixed` | `s` | text of a fixed phrase |
| `var` | `s` | a bound variable (a later variable of the same name is `name#2`, …; a variable of an unfolded definition whose name is in scope gets a prime; a variable named like a word of a fixed phrase is `name#変数`); escaped as described above |
| `const` | `s`, `n` | a constant by its short name, with its full name |
| `lit` | `s` | a literal; a string as Lean writes it, with `"`, `\` and line breaks escaped; a character as `'a'` |
| `type` | `s`, `parts` | a type in Lean's notation, in the printing that reads back; a part that names a constant is `[full, shown]` |
| `lean` | `s`, `why` | a part left in Lean's notation, with the reason code |
| `sub` | `path`, `rule`, `cls`, `segs` | the reading of the sub-term at `path` by `rule`; `cls` is `fixed`, `named`, `var`, `lit`, `lean` or `benign` |
| `alias` | `id`, `inner` | a display alias `【式id】`; `inner` is the reading it stands for |

Paths are child positions in the display model, the same tree as `formula`: `/0`, `/1`
are children of an operator or the shown arguments of an application, `/f` its function,
`/0` under a binder its body; `/let` and `/in` the two parts of a `let`; a segment `!`
starts the term of an unfolded definition, whose own `formula` is in `expand`. Equal paths
in `reading`, `table` and `formula` name the same sub-term, which is what mutual
highlighting needs.

Classes of a proposition (`stats.class`): `A` read by fixed phrases only; `B1` also shows
constants by name, each with a `意味:` text of its author; `B2` at least one constant shown
by name has none — a constant of the Lean distribution without a phrase is such a name;
`C` some part other than a type is left in Lean's notation (a proof term that is not a
variable included); `D` no reading.

`GlossaryEntry` (every constant a reading names, with those their definitions name):
`name`, `kind` (`definition`, `field`, `constructor`, `type`, …), `type`, `author`, and for
a definition that can be read its `formula`, `reading`, `text`, `proposition`; otherwise
`reading: null` and `none` (`field`, `constructor`, `type`, `recursive`, `too-large`,
`notation-does-not-read-back`, …).

## Reason codes of parts left in Lean's notation

`match` (a `match` or recursor application), `type`, `proof`, `let` (a `let` whose parts
do not read back), `projection-primitive`, `literal`, `open-term`, `recursor`,
`internal-constant`, `exists-without-binder`, `operator-shape`, `applied-function-literal`,
`no-rule`, `rule-without-phrase`, `instance-without-phrase` (the instance of a guarded
phrase is not one a phrase was written for), `binder-type` (a premise with a named proof
that could not be read), `proposition` (a proposition given as an argument that could not
be read), `hidden-instance` (an instance argument the reading has to say), `hidden-argument`
(a value argument the reading has to say and could not read), `numeral-of-other-type`.

## Files

- `Readback/Model.lean` — the reading model, `read` / `unread`, the unfolding of defined
  predicates;
- `Readback/Vocab.lean` — the fixed phrases, their guards and the notes per type;
- `Readback/Said.lean` — what a reading may leave unsaid (the term with holes and its
  check), Lean's notation that reads back, the escaping of emitted text;
- `Readback/Render.lean` — segments, nodes, text and JSON;
- `Readback/Main.lean` — the corpora, aliases, the table form, the exchanged-variant
  check, the must-differ check, statistics, the output;
- `ReadbackCases.lean`, `ReadbackCases/Third.lean` (after the cases of the third review),
  `ReadbackCases/PrivA.lean`, `PrivB.lean` (private constants of the same name in two
  modules), `ReadbackCases/Inst.lean` (an instance of high priority declared in one
  module), `ReadbackCases/Fourth.lean` (after the cases of the fourth review),
  `ReadbackCases/Notation.lean` (notations declared in one module), `ReadbackCases/Vocab.lean`
  (the product generator's dictionary: a phrase whose template equals the word of a field is
  reported as a problem of exactly those entries, and the other words stay), `cases/must-differ.txt` — the constructed propositions and the pairs that must
  read differently.
