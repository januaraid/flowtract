#!/usr/bin/env python3
"""Checks the screen prototype of E5-C1 (a check of this repository, not a product function).

    python prototype/viewer-e5c1/check.py <page.html> <catalogs dir> [--browser <chrome or chromium executable>]
                                          [--allow-unnamed-fields]

What it checks, and why (what no proof covers: the assembly of the page and the drawing in a browser):
1. The page: one Content-Security-Policy that allows exactly its one script and one style sheet by their SHA-256; no
   external address in the script or the style; the script builds no markup from strings (no innerHTML, outerHTML,
   insertAdjacentHTML, document.write, eval, Function) and sets no style attribute; the script and the style contain no requirement identifier
   and no name of a declaration of the data, so nothing can branch on one; the page is marked as a prototype.
2. The data: every embedded part expands to the bytes of the file of the same name in the catalog directory, and
   every part the page uses (catalog.json, readings.json, external.json, decl/, reading/) is embedded.
3. The drawing (with --browser, or a Chrome found on the usual places): the page is opened headless at #/selftest;
   its own script draws every reading of every project with the functions the page uses and compares every drawn
   line with `lines` of the data, by its text content and by its rendered text (innerText: collapsed spaces or parts
   hidden by the style would differ), and that every field listed in `bare` and every constant is drawn in the code
   face; it counts the field nodes without their Lean name (data older than the field references) and fails on
   any unless --allow-unnamed-fields is given; likewise the cells of the structure tables and of the fields tables, the subject
   of a fields table, the lines quoted in the panel of a name, and the parts kept in Lean. Then it draws every
   requirement page with every block opened, checks that every proposition the requirement lists is drawn and
   compares each reading on it again, and draws the term panel (the view of a declaration page) of every listed
   proposition and compares the reading in it. The check reads the result and fails on any
   difference. It is a check of the drawing, by the page's own code in a real browser engine; it does not judge
   whether a reading is right.
Standard library only.
"""
import base64
import gzip
import json
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

FAILS = []
ALLOW_UNNAMED = False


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
    m = re.findall(r'<meta http-equiv="Content-Security-Policy" content="([^"]*)">', html)
    check(len(m) == 1, "exactly one Content-Security-Policy")
    scripts = re.findall(r"<script>(.*?)</script>", html, re.S)
    styles = re.findall(r"<style>(.*?)</style>", html, re.S)
    check(len(scripts) == 1 and len(styles) == 1, "one executed script and one style sheet")
    import hashlib
    def h(t):
        return "'sha256-" + base64.b64encode(hashlib.sha256(t.encode("utf-8")).digest()).decode() + "'"
    if m and scripts and styles:
        csp = m[0]
        check(f"script-src {h(scripts[0])};" in csp and f"style-src {h(styles[0])};" in csp and csp.startswith("default-src 'none';"),
              "the policy allows exactly the page's script and style")
    code = (scripts[0] if scripts else "") + (styles[0] if styles else "")
    check(not re.search(r"https?://(?!www\.w3\.org/1998/Math/MathML)", code), "no external address in script or style")
    check(not re.search(r"innerHTML|outerHTML|insertAdjacentHTML|document\.write|\beval\(|new Function", code), "no markup built from strings")
    check(not re.search(r"\bstyle\s*:\s*'|setAttribute\('style'", scripts[0] if scripts else ""), "no style attribute (the policy would block it)")
    check("試作" in html.split("<body>")[0] and "試作" in (scripts[0] if scripts else ""), "the page is marked as a prototype")
    parts = dict(re.findall(r'<script type="application/gzip" data-part="([^"]+)">([^<]*)</script>', html))
    names = set()
    for d in sorted(Path(catalogs).iterdir()):
        if not (d / "catalog.json").is_file():
            continue
        cat = json.loads((d / "catalog.json").read_bytes())
        pid = cat["project"]["id"]
        for r in cat.get("requirements", []):
            names.add(r["item"]["id"])
            names.update(s["name"] for s in r.get("statements", []))
        wanted = ["catalog.json"] + [p[0] for p in cat["parts"] if re.match(r"^(readings\.json|external\.json|decl/\d+\.json|reading/\d+\.json)$", p[0])]
        for w in wanted:
            key = f"projects/{pid}/{w}"
            if check(key in parts, f"part {key} embedded"):
                check(gzip.decompress(base64.b64decode(parts[key])) == (d / w).read_bytes(), f"part {key} has the bytes of the file")
    script = scripts[0] if scripts else ""
    found = sorted(n for n in names if n and (("'" + n + "'") in script or ('"' + n + '"') in script or n in script and "." in n))
    check(not found, "no name of a requirement or of a stated proposition in the script: " + ", ".join(found[:5]))
    return len(parts)


def drawn(page, exe):
    with tempfile.TemporaryDirectory() as tmp:
        url = Path(page).resolve().as_uri() + "#/selftest"
        cmd = [exe, "--headless=new", "--disable-gpu", "--no-first-run", "--no-default-browser-check", f"--user-data-dir={tmp}",
               "--virtual-time-budget=600000", "--run-all-compositor-stages-before-draw", "--dump-dom", url]
        out = subprocess.run(cmd, capture_output=True, timeout=1200).stdout.decode("utf-8", "replace")
    m = re.search(r'<pre id="selftest">(.*?)</pre>', out, re.S)
    if not check(m is not None, "the self-check of the page ran"):
        return None
    text = m.group(1).replace("&quot;", '"').replace("&lt;", "<").replace("&gt;", ">").replace("&amp;", "&")
    if not check(text != "running", "the self-check of the page finished"):
        return None
    res = json.loads(text)
    check("error" not in res, "the self-check ended without an error: " + str(res.get("error")))
    check(res["readings"] > 0 and res["pageReadings"] > 0, "readings were drawn")
    check(res.get("unnamedFields", 0) == 0 or ALLOW_UNNAMED, f"{res.get('unnamedFields')} field nodes without their Lean name")
    check(not res["mismatches"], f"{len(res['mismatches'])} drawn texts differ from the data: " + "; ".join(res["mismatches"][:5]))
    return res


def main(argv):
    if len(argv) < 2:
        print(__doc__)
        return 2
    global ALLOW_UNNAMED
    page, catalogs = argv[0], argv[1]
    ALLOW_UNNAMED = "--allow-unnamed-fields" in argv
    exe = browser(argv[argv.index("--browser") + 1] if "--browser" in argv else None)
    html = Path(page).read_text(encoding="utf-8")
    n = static(html, catalogs)
    print(f"page: {len(html.encode('utf-8'))} bytes, {n} embedded parts")
    if exe:
        res = drawn(page, exe)
        if res:
            print(f"drawn: {res['readings']} readings ({res['none']} not shown, {res['part']} partly in Lean), {res['lines']} lines; "
                  f"{res['pages']} requirement pages listing {res['listed']} propositions, {res['pageReadings']} readings drawn on them; "
                  f"{res['panels']} term panels; {res.get('unnamedFields', 0)} field nodes without their Lean name; "
                  f"{len(res['mismatches'])} differences")
    else:
        FAILS.append("no browser found for the drawing check (give --browser)")
    for f in FAILS:
        print("FAIL:", f)
    print("ok" if not FAILS else f"{len(FAILS)} failed")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
