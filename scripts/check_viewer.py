#!/usr/bin/env python3
"""Checks the drawing of the catalog page in a real browser engine (a check of this repository, not a product function).

    python scripts/check_viewer.py <flowtract-catalog.html> <catalogs dir> [--browser <chrome, chromium or edge executable>]

`scripts/check_catalog.py` checks the assembly of the page (policy, parts, digests, no markup from strings). This script
checks what neither it nor a proof covers: the drawing by the page's own script in a browser.
1. The script and the style name no requirement identifier and no stated proposition of the data, so that nothing on the
   page can branch on one.
2. The page is opened headless at #/selftest. Its own code then, for every project: draws every reading of the data with
   the functions the page uses and compares every drawn line with `lines` of the data, by text content and by rendered
   text (innerText: collapsed spaces or parts hidden by the style would differ); checks that every field listed in
   `bare` and every constant is drawn in the code face, that every part marked as a variable carries the binder the
   generator recorded for its node (not its text), the cells of the structure and fields tables, the parts kept in Lean
   and the printed Lean; draws the overview with the purpose tree opened to its conditions, the requirement list, the
   difference and the reference; draws every requirement page with every block opened, checks that every proposition
   the requirement lists is drawn and compares each reading on it again; draws the difference of every changed
   requirement; and draws the term panel of every listed proposition and compares its reading.
3. On the overview (purpose tree opened), the requirement list, the side bar and every requirement page, every drawn state
   of proof names what it is about (target, requirement, condition by position, proposition by position) and is compared
   with the `status` data Lean computed: the same state, a present state only from a saved result about the present object
   and a record only from one that is not, its words or its icon on it, and "保存時の記録" exactly on a record; every
   present state of a requirement is drawn in the side bar. Every drawn count of conditions (tree, list, overview) is
   compared with the counts of the data (`status.goals`, `conditionCounts`), and every purpose, goal, means and
   requirement with conditions has its count drawn.
4. On the overview, every outside premise of a present saved result (the declared schemas apart) is in an item of
   `modelConditions`, every item is drawn and named among what has to be confirmed; on a requirement page, every text the
   author wrote about the requirement as a whole is drawn under its role; beside every counterexample of a present result
   the SQL of every node the result records is drawn as recorded. On a requirement page that begins with the list of its
   conditions, every condition is closed at first, and its text, its own premises, what it leaves out and its limits are
   outside of what is closed.
5. The page is opened at #/selftest/side in a wide and in a narrow window (REQ-51). Its own code operates the edge of the
   navigation with pointer and key events and compares what is laid out: the width follows, stays inside its limits, is
   the same on other screens with the selected requirement still marked, and is taken up again from what the browser
   kept; the edge is not covered and nothing is wider than the window; in the narrow window there is no edge, the
   document has the whole width and the navigation opens as a drawer. A second opening of the page with the same browser
   profile, the only other sign that a real visit keeps the width, is not part of it.
It is a finite check of the drawing in one browser engine; it does not judge whether a reading, a title or a state is right.
Standard library only.
"""
import json
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

FAILS = []


def check(cond, what):
    if not cond:
        FAILS.append(what)
    return cond


def browser(given):
    if given:
        return given
    for name in ("google-chrome", "chromium", "chromium-browser", "chrome"):
        p = shutil.which(name)
        if p:
            return p
    for p in (r"C:\Program Files\Google\Chrome\Application\chrome.exe", r"C:\Program Files (x86)\Microsoft\Edge\Application\msedge.exe",
              "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"):
        if Path(p).exists():
            return p
    return None


def static(html, catalogs):
    scripts = re.findall(r"<script>(.*?)</script>", html, re.S)
    styles = re.findall(r"<style>(.*?)</style>", html, re.S)
    if not check(len(scripts) == 1 and len(styles) == 1, "one executed script and one style sheet"):
        return
    code = scripts[0] + styles[0]
    names = set()
    for d in sorted(Path(catalogs).iterdir()):
        if not (d / "catalog.json").is_file():
            continue
        cat = json.loads((d / "catalog.json").read_bytes())
        for r in cat.get("requirements", []):
            names.add(r["item"]["id"])
            names.update(s["name"] for s in r.get("statements", []) if s.get("name"))
    found = sorted(n for n in names if n and (("'" + n + "'") in code or ('"' + n + '"') in code or ("." in n and n in code)))
    check(not found, "no name of a requirement or of a stated proposition in the script or the style: " + ", ".join(found[:5]))


def selfcheck(page, exe, route, *options):
    with tempfile.TemporaryDirectory() as tmp:
        url = Path(page).resolve().as_uri() + route
        cmd = [exe, "--headless=new", "--disable-gpu", "--no-first-run", "--no-default-browser-check", f"--user-data-dir={tmp}", *options,
               "--virtual-time-budget=1800000", "--run-all-compositor-stages-before-draw", "--dump-dom", url]
        out = subprocess.run(cmd, capture_output=True, timeout=3600).stdout.decode("utf-8", "replace")
    m = re.search(r'<pre id="selftest">(.*?)</pre>', out, re.S)
    if not check(m is not None, f"the self-check of the page ran ({route})"):
        return None
    text = m.group(1).replace("&quot;", '"').replace("&lt;", "<").replace("&gt;", ">").replace("&amp;", "&")
    if not check(text != "running", f"the self-check of the page finished ({route})"):
        return None
    res = json.loads(text)
    if not check("error" not in res, f"the self-check ended without an error ({route}): " + str(res.get("error"))):
        return None
    return res


def navigation(page, exe):
    for size, narrow in ((1280, False), (600, True)):
        res = selfcheck(page, exe, "#/selftest/side", f"--window-size={size},900")
        if res:
            check(res["narrow"] == narrow, f"the window of {size} is {'narrow' if narrow else 'wide'} (it was {res['width']})")
            check(not res["mismatches"], f"navigation, window {res['width']}: " + "; ".join(res["mismatches"][:5]))
            print(f"navigation: window {res['width']} px, {res['checks']} checks, {len(res['mismatches'])} failed")


def drawn(page, exe):
    res = selfcheck(page, exe, "#/selftest")
    if not res:
        return None
    check(res["readings"] > 0 and res["pageReadings"] > 0, "readings were drawn")
    check(not res["mismatches"], f"{len(res['mismatches'])} drawn texts differ from the data: " + "; ".join(res["mismatches"][:5]))
    return res


def main(argv):
    if len(argv) < 2:
        print(__doc__)
        return 2
    page, catalogs = argv[0], argv[1]
    exe = browser(argv[argv.index("--browser") + 1] if "--browser" in argv else None)
    html = Path(page).read_text(encoding="utf-8")
    static(html, catalogs)
    if exe:
        navigation(page, exe)
        res = drawn(page, exe)
        if res:
            print(f"drawn: {res['readings']} readings ({res['none']} not shown, {res['part']} partly in Lean), {res['lines']} lines, "
                  f"{res['varParts']} parts marked as variables; {res['overviews']} overviews; {res['pages']} requirement pages listing "
                  f"{res['listed']} propositions, {res['pageReadings']} readings drawn on them; {res['panels']} term panels; {res.get('states', 0)} drawn states and {res.get('counts', 0)} counts compared with the data; "
                  f"{res['facts']} facts to confirm, {res['texts']} texts about requirements, {res['sql']} SQL texts beside counterexamples, {res['listedConditions']} conditions listed closed, {res['differences']} requirements in differences; "
                  f"{len(res['mismatches'])} differences")
    else:
        FAILS.append("no browser found for the drawing check (give --browser)")
    for f in FAILS:
        print("FAIL:", f)
    print("ok" if not FAILS else f"{len(FAILS)} failed")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
