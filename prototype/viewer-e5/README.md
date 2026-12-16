# Viewer prototype of E5-B

**A prototype for the owner's review of the information design of the viewer. Not product code, not the
requirement catalog, and not part of the formal specification.** The design it illustrates is
`docs/viewer-e5-design.md` (Japanese). Nothing here changes a product command, the product's `app.js` /
`style.css` or the published catalog.

The output is one self-contained HTML file, `out/prototype/index.html` (git-ignored, never committed). Every
screen carries a permanent banner saying that it is a prototype (試作), and every item on a screen is marked
with where its content comes from.

## Build

    python prototype/viewer-e5/build.py [--out out/prototype/index.html] [--verdicts <verdicts.json>] [--readings <readings.json>]

Python 3.10 or later, standard library only. The script reads `data/` and `assets/` and writes the page; it
runs no product command and no Lean. Open the file in a browser (as a local file or from any static host).

## What is real and what is mock

| Mark on screen | Meaning | Where it comes from |
|---|---|---|
| 実データ | Output of the product, unchanged in content | `data/real/` (below) |
| 仮データ | Written by hand for this prototype; fenced with a dashed border | `data/mock/` |
| 固定文 | Fixed Japanese wording the viewer would own (draft) | `assets/*.js` |

Real data (`data/real/`, source revision and file list in `PROVENANCE.json`):

* `flowtract.json` — from the catalog data of this repository's own specification
  (`flowtract-dev catalog --requirements formal …`): the purpose tree, all 32 requirements in summary, and
  REQ-01 and REQ-08 in full with the display model of their formulas, variables, referred definitions, author
  texts and Lean source; the symbol reference.
* `shop.json` — from the catalog data of the fixture project `testdata/shop/dataform/flowtract`, the
  requirement system as written in `Shop/Requirements.lean`, the compiled SQL of `mart.valid_orders`, and the
  replaced SQL of the scenes.
* `valid-orders.json` — the report of `verify --format json` for the fixture's `Shop.systems` on the real
  Dataform artifact (established).
* `scene1-filter-removed.json`, `scene1-cancelled-order.json`, `scene3-run-time-error.json`, `scene3-abs.json`,
  `scene6-row-the-filter-drops.json`, `scene6-cause-stated.json` — reports of `verify --format json`
  (`flowtract-verify-output/2`) produced by the scene generators of `scripts/check_counterexample.py` (compile
  results with replaced SQL, which are not the output of Dataform; confirmed counterexamples). The confirmed
  cause of a run-time error (`outcome.cause`), the evaluator's auxiliary output (`outcome.auxiliary`), the
  realizability statement and the typed values come from these reports. Scene 6 is there twice: its data
  without a stated cause and with one.
* `scene9-common.json`, `scene9-individual.json` — reports of `verify` (both established) for the projects
  scene 9 builds: the small test system `Shop.PipelineTest` with one assumption written once as a common and
  once as an individual assumption, on replaced SQL. They are the real source of the display of common and
  individual assumptions; they are not reports about `mart.valid_orders`, and the screen says so.
* `translate-valid-orders.json` — the answer of `translate --format json` (dependency closure, input schema).
* `example-verdicts.json` — the verdict tables printed by the research prototype `research/example-judgement`
  (format `flowtract-example-judgement-prototype/1`). Real output of that study, **not a product function**.

To produce the real data again with the product as it is built now — one command (the Lean executables built
in formal/, the fixture project built, a command line built with the analyzer bundle, the Lean toolchain on
PATH):

    python prototype/viewer-e5/regenerate.py <flowtract-dev> <dir of the Lean executables> <analyzer bundle dir> <revision label> [<work dir>]

It runs `flowtract-dev catalog` twice, `flowtract-dev translate`, `collect_real.py`, `extract.py` and `build.py`,
and writes the commands and the revision label into `data/real/PROVENANCE.json`. The embedded reports are those
of that revision; the page says so on the screens of scope and of saved results and in every provenance mark of
a report, and compares them with no later product. When the product changes again, run the command again.

Readings (`data/real/readings.json`): REAL output of the read-back research prototype (research/readback, commit
827c2ad, the fifth version, written after four independent reviews that each found different propositions with
the same reading in constructed check propositions; format `flowtract-readback-prototype/1`); a research
prototype, not a product function. A fifth independent review, of this version, found no pair of propositions
with different truth values that read alike and left findings that were not fixed (F-1 to F-4; they are stated
in words on `#/readings` and in docs/viewer-e5-design.md §17); a review is not a proof, no review is called
passed, and the study (docs/readback-study.md §8.1) says that "different propositions give different texts"
cannot be claimed. The full output has 1070 records (787 propositions of the projects and 283 constructed
test propositions of the prototype, corpus `cases`) and is not committed here; `build.py --readings <full
readings.json>` selects the 78 records the screens show (the theorems of the conditions of REQ-01 and REQ-08,
`Flowtract.report_ignores_unformalized`, the two corrected map-lookup theorems, of the fixture three statements,
four generated goals and one assumption, one more generated goal of normal execution, and 29 test propositions
(two of them records without a reading, `reading: null`, shown as "読み下し無し" with the reason code and the part;
ten of them pairs of the fourth review)
shown on `#/readings` only and labelled as test cases of the prototype) and writes them to
`data/real/readings.json` (table nodes that repeat a node of the reading are
stored as a reference to it; nothing else is changed; `build.py` also counts, from the full output, the
records of the projects, those of them with `said` = 0 and the records without a reading per reason). The page renders the segments of a reading in the given
order and changes no word of a segment. Display aliases and the table form are those of the research output.
Words the page itself puts around a reading (fixed, page-owned, never presented as part of the reading's
sentence): in the table form the headings 対象 / 前提 / 結論（すべてが成り立つ）/ 結論（すべての行が成り立つ）/ 項目 /
期待値 and the column heads 種類 / 名前 / 型 / 範囲 / 役割（著者の記述）/ 型の意味（著者の記述）, the quantifier labels
引数 / すべての / …に現れるすべての, 「—」 and 「書かれていない」 for an empty cell; the legend sentence of the display
aliases (「ここで、次の別名を使う（表示上の略記であり、命題の一部ではない）。」) and the 「＝」 between a label and
its reading; the note after a part left in Lean's notation (「〔この部分は Lean の表記のまま。理由のコード: …〕」);
the note for an unknown kind; the heading and the 「＝」 of the block of names (the names themselves are the
`names` member of the record, unchanged; the fold below it lists full names the page picked from the segments
and says so); the labels of the read-back checks, of the class and of the size. The frame sentence, the
parameter line, the `nested` and `unfold` phrases and every plain-text form are taken from the research output.
A node or segment kind the page has no rule for is shown raw with the words
"不明な種類" and is never dropped. The readings were computed at 827c2ad and are shown
beside catalog data of another, earlier revision (see `PROVENANCE.json`); nothing compares the two, and the provenance
mark of a reading names its own commit. A proposition
without a record is shown as "読み下し無し" with the reason. `#/readings` shows three good and three weak
records side by side and the class counts of all records, taken from the data.

Mock data (`data/mock/`): use scenes (`scenes.json`), the Lean-notation notes (`leanref.json`), the difference example
(`diff.json`), items no real report has (`overlays.json`: a user-written assumption in the classes "unused" and
"undetermined", a larger pipeline, the split of a saved result) and the hostile strings (`hostile.json`).

No longer mock: common and individual assumptions (the two reports of scene 9) and the emphasis in a
counterexample of normal execution (exactly the row of the confirmed cause in the input table, and the
select-list column and the argument values of the failing call in the cause box). The mock emphasis of a cell
in a business-rule counterexample was dropped: the report states no cause for one, and no cell is emphasised.

Not real in any screen: the state of a saved result (the page does not compare a report with a specification;
a switch simulates the four states), and every difference.

## Where the report format is known

`build.py` is the only place that knows the formats of the product (`adapt_report`, `adapt_translate`) and of
the example study (`adapt_examples`). The page works on the adapted shape. A value of a report is
`{"type": …, "value": …}` with an INT64 as a decimal string; the string is handed on and displayed as it is and
is never read as a number, in Python or in the page. `#/hostile` has a check, on real reports, that
9223372036854775807, -9223372036854775808 and 9007199254740993 are in the displayed cells unchanged.

## Page safety

What the page does:

* One file; no external address of any kind (no script, style, font, image, frame or request). A
  `Content-Security-Policy` meta element allows only the one inline script and the one inline style, by hash
  (`default-src 'none'`), and forbids `base` and form targets.
* The data is embedded as JSON in a `script` element of type `application/json`, with `<`, `>`, `&`, U+2028 and
  U+2029 written as `\u` escapes, so that no content can end the element. It is read with `JSON.parse`.
* The application (`assets/*.js`, plain ES) builds the DOM with `createElement` and text nodes only. It assigns
  no markup, evaluates nothing, sets no event-handler attribute, and writes an `href` only when the value begins
  with `#` (in-page routes). All data is treated as untrusted text.
* Bidirectional control characters and zero-width characters (U+200B to U+200F, U+202A to U+202E, U+2060 to
  U+2069, U+061C, U+FEFF, U+00AD) in data are shown as visible `U+XXXX` marks instead of being applied, in text,
  in attribute values such as `title`, and in the document title.
* No value of the data becomes a class name or an attribute name: every such value goes through a fixed
  allow-list held in an object without a prototype; a value that is not listed gets a fixed neutral class and
  is shown as text ("不明な値: ..."). The embedded data is parsed into objects without a prototype, and routes
  are looked up with own-property checks; an unknown route shows a plain "no such page" and never a stack trace.
* Long texts are folded behind a control and wrap anywhere.

How it was tested (a finite check in one browser, not a proof): `data/mock/hostile.json` holds script elements,
event-handler attributes, `javascript:` addresses, escaped entities, bidirectional controls and very long
strings, shown on the screen `#/hostile` and in a data table. With that screen open, the page was asked for:
`window.__pwned` (undefined), the number of `script` elements (the two of the page itself), elements with an
`on…` attribute (0), links whose `href` does not begin with `#` (0), and `img` / `iframe` / `object` / `embed`
/ `form` / `link` / `base` elements (0); the browser console had no message and the only network request was
the page itself. The sources contain none of `innerHTML`, `outerHTML`, `insertAdjacentHTML`, `document.write`,
`eval`, `new Function`.

Added after the independent review (fourth pass; the fixes have not been re-reviewed, and the review is not
called passed): `#/hostile` runs class-list values, `__proto__`, `constructor`, zero-width characters and a
boolean `false` through the real rendering functions and states the result; the routes `#/p/__proto__`,
`#/p/constructor` and `#/p/toString/reqs` show "no such page" and leave `Object.prototype` without added keys;
all 54 routes at three reader levels in the five states of a saved report rendered without a failure (900
renders); at 375 px no route overflowed horizontally (108 renders, all folds open).

## States of a saved report

The page has no code that compares a report with the present specification or implementation. The bar "保存さ
れた報告の状態" is a display switch only. Colours and the marks of a verdict are used only in the state
"current"; in the states "needs re-verification" and "cannot confirm" every piece of report content is worded
as what the saved report states, with the qualification; in the state "not provided" no report content is
shown anywhere; the default state says that the prototype did not check the correspondence. Numbers the page
itself counts (aggregates of the purpose tree, counts of verdicts and premises, sums of reading classes) carry
the mark "試作の集計" and not the mark of real data. The rules proposed for the product are in
docs/viewer-e5-design.md, section 12.

Not claimed: that the page is safe against every input; that the CSP is a substitute for the hosting's access
control; anything about the product's viewer.

## Screens (URL fragments)

`#/` entry · `#/p/flowtract` · `#/p/flowtract/req/REQ-01?c=1` (`?c=n` opens condition n) ·
`#/p/flowtract/req/REQ-08?c=5` · `#/p/shop` · `#/p/shop/reqs` · `#/p/shop/normal` · `#/p/shop/premises` ·
`#/p/shop/pipeline` · `#/p/shop/examples` · `#/p/shop/scope` · `#/p/shop/saved` · `#/p/cx-filter` ·
`#/p/cx-filter/cx/0` · `#/p/cx-overflow` · `#/p/cx-overflow/cx/0` · `#/p/cx-guarded/cx/0` · `#/diff` ·
`#/ref/states` · `#/ref/notation` · `#/hostile`
