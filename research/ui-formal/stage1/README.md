# Measurements of the catalog page

`node present.js <flowtract-catalog.html> <runs> <width> <height> <mobile 0|1> <processor slowdown>` measures the first
display of the overview of the project `flowtract`, a requirement page and the way back; it works on the page of `app.js`
(up to commit 20638497) and on the page made from Lean. `cdp.js` starts a headless Chrome with a profile of its own and
removes it. Results: docs/ui-design.md.

The bench of stage 1 (a page that drew, read and compared parts of a catalog, and the smallest module for trying other
versions of Lean) was removed when the page itself was moved; it is in the Git history up to commit 053aaa8f.
