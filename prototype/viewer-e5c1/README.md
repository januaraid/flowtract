# Screen prototype of E5-C1: requirement pages with readings

A prototype for the owner's operation of the screens of E5-C1, not the product catalog and not an output of
`flowtract docs`. It is one self-contained HTML page assembled from catalog data that the product's generator wrote
(`flowtract docs`, or `flowtract-dev catalog` for this repository). The earlier prototype of E5-B
(`prototype/viewer-e5`, published at `/prototype-e5/`) is unchanged.

## What the page shows

Every requirement of every project given, with Flowtract's own REQ-01 condition 1 and REQ-08 condition 5 as the entry
points of the start page (named on the command line, `--entry`; nothing else depends on them), and a list in the side
bar to reach every other requirement. Per condition, in this order:

1. the condition's title, its summary and its scene of use, where the author wrote them (structured descriptions,
   `description` of the catalog);
2. per formal proposition, the reading (`reading/<n>.json`, docs/readback-design.md section 9), drawn from `lines`
   and `nodes` exactly: one element per line and per segment, nothing added, changed or dropped. The head of a line
   (full-width spaces and the bullet) is drawn as it is; each level of nesting gets a thin guide line, and a long line
   wraps behind its head, so that wrapping and nesting can be told apart. Lines that govern nested parts (by `logic`)
   can be folded; the toggles stand in one column at the left, and pointing at one shades the lines it folds. Under
   the reading, the names that stay in Lean's form in the text (`bare`) are listed;
3. the author's limits of that condition in place (out of scope, limits of the model, what to confirm outside);
4. on demand: the structure table (`table`, `fields`), the formula (the catalog's display model, `views.math`), the
   printed Lean (`lean`) and the source text of the file, related declarations and technical detail.

Reading, table, formula and printed Lean are linked by place (`place` / `p`): hovering, focusing or tapping a part
marks every part of the other displays whose place begins with it; where a display has none, the parts of the longest
place that begins it. The line that introduces an alias is marked only when the part pointed at lies inside the
aliased expression (not when it merely encloses the place of the alias's first occurrence). A click or tap keeps the mark. The source text of the file is not marked. Keyboard: one tab stop
per display, arrow keys move inside it (up and down by line in the reading), Enter opens a term.

A term (phrase, definition, field, variable, alias, and the logical words that have an explanation) opens its
explanation at the side on wide screens (1180 px and more) and at the bottom on narrower ones, without moving the
page. From there other declarations can be followed, "戻る" goes back, Escape closes and the focus returns. Variables
and aliases show their Lean name (an alias has none and shows the Lean expression of its place instead). Parts not
read (`unread`) show the Lean text and the generator's reason; a proposition whose reading is not shown (`extent`
`none`) says so with the reason. Constants, variables and fields that keep their Lean name are set in the monospace
face, so that they do not look like Japanese vocabulary (for a field: when the field's Lean name, the reference of
its node, is listed in `bare`). Every field links to its declaration by that reference. A variable name the generator made from a Lean name to tell
variables apart (`x2`, `p2`, …; neither the Lean name nor a word) is set in italics with an underline, and the help
says what it is; its panel gives the Lean name.

The text of readings, table cells and quoted lines keeps its spaces as given (`white-space: pre-wrap`). An alias marks
every one of its occurrences. Opening the panel keeps the chosen term where it was (side column) or above the sheet
(narrow screens). The fold toggles are in the keyboard order of the reading. Long unbroken author text wraps.

After the conditions, the propositions the requirement lists outside its conditions (supporting and related
theorems, as the product catalog calls them) are in one block, closed at first, each with its reading drawn by the
same code when it is opened; a proposition the catalog does not have is named as such. The author's attributes of
the requirement and the catalog's description problems (in place: at the proposition, the variable explanation or
the requirement or condition they concern, matched by the whole subject key, and all of them on the project page with the catalog's diagnostics) are shown.

A condition with more than two propositions first lists them; each proposition is then a block that opens and closes
(the first open, "すべて開く" opens all). A closed block still holds its whole reading. General explanations are in one place, "このページについて".

What the page draws from is only what the product's catalog data holds. It shows no verification result. A
declaration page (`#/p/<project>/d/<name>`) shows one declaration with its reading.

## Build and check

```sh
python prototype/viewer-e5c1/build.py --catalogs <dir of project catalogs> --out <page.html> \
  --entry flowtract:REQ-01:1 --entry flowtract:REQ-08:5
python prototype/viewer-e5c1/check.py <page.html> <dir of project catalogs> [--browser <chrome>]
```

The catalog directories are what the generator writes, one per project, for example:

```sh
flowtract-dev catalog --requirements formal --out out/e5c1/flowtract --generator formal/.lake/build/bin/flowtract-model
flowtract-dev catalog --requirements testdata/shop/dataform/flowtract --out out/e5c1/shop --generator formal/.lake/build/bin/flowtract-model
flowtract-dev catalog --requirements samples/sales --out out/e5c1/sales --generator formal/.lake/build/bin/flowtract-model
```

`build.py` embeds `catalog.json`, `readings.json`, `external.json`, `decl/` and `reading/` of each project after
comparing each part with the SHA-256 that `catalog.json` lists; it leaves out `full/` (Lean's generated declarations;
the page says so when such a declaration is asked for), `closure.json` and `diff.json`. Standard library only; the same
inputs give the same bytes.

`check.py` checks the assembly (one policy allowing exactly the page's script and style; no external address; no
markup built from strings; no style attribute; no requirement identifier or stated proposition named in the script;
the page marked as a prototype; every embedded part equal to its file) and the drawing: it opens the page headless
at `#/selftest`, where the page's own drawing code draws every reading of the data, every requirement page with every
block opened (checking that every listed proposition is drawn) and the term panel of every listed proposition, and
compares every drawn line, table and fields cell, fields subject, quoted line and part kept in Lean with the data, by
text content and by rendered text (innerText). A finite check of the
drawing in one browser engine, not a proof; it does not judge whether a reading is right.

`.github/workflows/catalog.yml` generates the three catalogs from the pushed commit, builds the page twice, compares
the two, runs `check.py` and publishes it under `/prototype-e5c1/`, beside the catalog and the earlier prototype.
