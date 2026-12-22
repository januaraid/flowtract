# Stage 1 of the viewer in Lean: the measurements

A bench, not product code: `Bench.lean` draws, reads and compares parts of a real catalog with the definitions of
`Flowtract.Viewer`; `Small.lean` is the smallest root, for trying another version of Lean. Results: docs/ui-design.md.

1. C of the bench: `lake env lean -R <this dir> -o <x>.olean -c <dir>/Bench.c <this dir>/Bench.lean` in `formal/`,
   after `lake build Flowtract.Viewer.Encode Flowtract.Viewer.Bytes Flowtract.Verify.Status`.
2. Module: `python3 viewer/build.py … --ir <dir> --ir formal/.lake/build/ir --root Bench --define BENCH --out bench.wasm`.
3. Page: `python page.py <flowtract-catalog.html> bench.wasm shell.js page.html <diff.json of a catalog>`.
4. `node first.js page.html <runs> <width> <height> <mobile 0|1> <processor slowdown>` (first display),
   `node operations.js page.html <width> <height> <mobile> <slowdown>` (operations),
   `node present.js <flowtract-catalog.html> <runs> <width> <height> <mobile> <slowdown>` (the present page).

`cdp.js` starts a headless Chrome with a profile of its own and removes it.
