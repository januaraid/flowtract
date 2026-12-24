#!/usr/bin/env python3
"""Checks the drawing of the catalog page in a real browser engine (a check of this repository, not a product function).

    python scripts/check_viewer.py <flowtract-catalog.html> <catalogs dir> --native <flowtract-viewer executable> [--browser <chrome, chromium or edge executable>] [--jobs <n>]

`scripts/check_catalog.py` checks the assembly of the page (policy, parts, digests, no markup from strings). This script
checks what neither it nor a proof covers: the drawing by the page in a browser.
1. The script and the style name no requirement identifier and no stated proposition of the data, so that nothing on the
   page can branch on one.
2. scripts/viewer_drawn.js, put into a copy of the page, reads the data the page carries by itself and opens the pages by
   their addresses. For every project: it opens the page of every declaration with a reading and compares every drawn
   line with `lines` of the data, by text content and by rendered text (innerText: collapsed spaces or parts hidden by the
   style would differ); checks that every field listed in `bare` and every constant is drawn in the code face, that every
   part marked as a variable carries the binder the generator recorded for its node (not its text), the parts kept in Lean
   and the printed Lean; opens the overview with the purpose tree opened to its conditions, the requirement list, the
   difference and the reference; opens every requirement page with every block opened, checks that every proposition the
   requirement lists is drawn, compares each reading on it again and the cells of its structure and fields tables; opens
   the difference of every changed requirement; and opens the explanation of every listed proposition that another
   declaration refers to and compares its reading.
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
5. The page is opened in a wide and in a narrow window (REQ-51). The same script operates the edge of the navigation
   with pointer and key events and compares what is laid out: the width follows, stays inside its limits, is
   the same on other screens with the selected requirement still marked, and is taken up again from what the browser
   kept; the edge is not covered and nothing is wider than the window; in the narrow window there is no edge, the
   document has the whole width and the navigation opens as a drawer. The next visit is a real one: the page is loaded
   again in between.
6. What the page has to show and to offer is compared with lists it had no part in (REQ-51). scripts/viewer_walk.js, put
   into a copy of the page, walks it from outside with links, buttons and keys. In a wide window it does all that follows;
   in a narrow one (at most 860 px) it opens every requirement page, the overview, the list, the difference and the pages
   with a warning about a source, the drawer with the list and the explanations of terms: the purpose tree, the way back,
   the stable addresses, the keyboard, linked marks and the two forms of a source difference are operated in the wide one
   only. The width a window really has is printed. From
   the catalog data (`wanted`): every condition of every requirement, with or without a proposition, is seen on the page
   of its requirement and, where a purpose names the requirement, in the purpose tree, in its order, with its state; every
   count of the tree is the number of the conditions drawn below it. The word of the state (written, or the label of the
   sign) is compared with the data for every requirement in the list beside the page, every condition and every
   proposition; of an old result the page has to say what is wrong, and its states stand there only as a record. The titles and states of the conditions, their scenes
   and the reasons, confirmations and limits written for them, and every premise of their propositions, must be readable where they stand: drawn, of a size, not
   transparent, moved or cut away, not in the colour of the background, not covered, without a filter (at one point of
   every piece of text; what a transformation does to the letters is not seen). From KEPT below, one entry per condition of
   REQ-51: the operations the condition names are offered and have their effect. A condition of REQ-51 without an entry, an entry
   without a condition, and an operation that was looked at nowhere fail. That something is no longer there is found by
   such a comparison only: a check, or a proof, about what is drawn says nothing about it.
7. What the overview, the requirement pages and the difference have to say is one list of texts with their place, derived
   from the data (scripts/viewer_facts.py) and compared with what is visible by one function (`facts`), in both windows:
   first sentence, state of the target, conditions per state, what is not guaranteed, premises by class, declared schemas,
   output columns, the record of the comparison; input, output or error and the confirmed violation or cause of every
   counterexample; the rows, mark words and old and new sides of the difference. Pairs are compared as pairs: a title
   with its state, a proposition with its title and its reading, an old text with the old side. A text that is lost,
   exchanged between rows or moved to another section fails; a text that is there too much is found where the entries of
   a place are counted. Not compared: general explanations, the folds of a counterexample that say more than its tables
   (values and steps, ground of the check), and what no catalog of the two pages contains. The abnormal cases come from
   the display samples, so both pages have to be checked.
8. scripts/viewer_broken.js, put before the page's own script into copies of the page, makes something fail: a step of the
   module, the change of the page in the middle, the start, a part of the data, the function that expands it. After an
   error nothing of the former page may be left, at no later address; a part that cannot be read says so where it stands.
   It counts calls into the module from inside a turn, and loads the page again to see the purpose tree as it was.
9. With --native (`lake build flowtract-viewer` in formal/): scripts/check_viewer_module.py replay, the comparison of the
   module, the shell and the page in the browser with the Lean definitions. Without it the conditions of REQ-51 that rest
   on it fail as not looked at.
It is a finite check of the drawing in one browser engine; it does not judge whether a reading, a title or a state is right.
`--jobs n` lets up to n browsers work at the same time (up to four of them share the pages of point 2; each on a copy of the page and a profile of its own; the time inside a
page is virtual, so that what is found does not depend on the load of the machine). How a run ends:
scripts/check_sections.py. Standard library only.
"""
import base64
import hashlib
import json
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from viewer_facts import WORDS, Facts, named  # noqa: E402
import check_sections as sections  # noqa: E402

FAILS = []

# The kept list: for every condition of REQ-51 the checks that have to run and pass, "side:*" of the page's own check of
# the navigation (5.) and the others of viewer_walk.js. The words are those of the specification; a condition that is
# reworded, added or removed there has to be looked at here.
KEPT = {
    "横の一覧の幅を、ポインターでもキーボードでも変えられる": ["side:wide"],
    "変えた一覧の幅は、画面を移っても変わらず、選んでいる要件も失われない": ["side:wide"],
    "プロジェクトの中のどの画面からも、横の一覧で、ほかの主な画面とすべての要件へ直接移れる": ["side", "narrow"],
    "目的ツリーは、段ごとにも枝ごとにも開閉でき、要件のページから戻ったときに、開いた枝と位置が元のままである": ["tree", "levels", "branch", "reload"],
    "要件のページは、結論になる文と状況を先に示し、構造・数式・Lean の原文・技術的な説明は、読む人が開いたときに示す": ["page", "seen", "disclosure", "pairs", "sources"],
    "畳んで示したものは、どれもその場で開いて、省かずに読める": ["folded"],
    "ブラウザーの「戻る」で、前の画面が、読んでいた位置と、開いていた内容のままに戻る": ["back", "overview", "takeover"],
    "要件と条件には、それぞれを指す安定したアドレスがあり、開くとその要件または条件が表示される": ["address"],
    "証明の状況の印はどの画面でも同じで、差分の印は記号か言葉で示し、どちらも、色が分からなくても区別できる": ["signs", "states", "list", "marks"],
    "狭い画面でも、横にはみ出さずに要件を読め、一覧は、呼び出したときだけ本文の上に開く": ["side:narrow", "narrow"],
    "変数を選ぶと、同じ変数の出現だけに印が付き、別の束縛による同じ名前の変数には付かない": ["variables"],
    "命題の一部分を選ぶと、開いているほかの表示（読み下し、構造の表、数式、Lean の標準の表記）でも、対応する部分に同時に印が付く": ["linked"],
    "用語と記号と定義の一覧があり、読んでいる文の中の語句からも、その一覧の画面からも、意味を調べられる": ["terms", "reference", "help"],
    "読み下しは、キーボードだけでも、部分から部分へ移り、語句の説明を開いて、元の語へ戻れる": ["keyboard", "further"],
    "変更された命題と定義の Lean の原文を、比較対象と現在とで左右に並べて、または 1 列で、違う部分に印を付けて読める": ["source", "unchanged"],
    "複数のプロジェクトのカタログを 1 つのページにまとめて、プロジェクトの間を移れる": ["projects"],
    "原文の違いが 2 か所以上あるとき、次の違いと前の違いへ、順に移れる": ["changes"],
    "画面に出ているものは、いつも、その時点の状態から形式仕様の定義が作ったページで、出ている操作はどれも選べる": ["replayed", "pages", "wired", "parts", "nested", "title"],
    "画面のプログラムが途中で止まったときは、古い内容を残さず、表示を終えたことだけを示す": ["broken"],
}
# The texts of 7. belong to no single condition of REQ-51; "inert" belongs to the condition of REQ-30 about foreign texts.
ALWAYS = ["facts", "inert"]
RAN = {}
LOCK = threading.Lock()


def ran(name, n):
    with LOCK:
        RAN[name] = RAN.get(name, 0) + n


def check(cond, what):
    sections.count()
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


def selfcheck(page, exe, route, *options, found="selftest"):
    with tempfile.TemporaryDirectory() as tmp:
        url = Path(page).resolve().as_uri() + route
        cmd = [exe, "--headless=new", "--disable-gpu", "--no-first-run", "--no-default-browser-check", f"--user-data-dir={tmp}", *options,
               "--virtual-time-budget=1800000", "--run-all-compositor-stages-before-draw", "--dump-dom", url]
        out = subprocess.run(cmd, capture_output=True, timeout=3600).stdout.decode("utf-8", "replace")
    m = re.search(rf'<pre id="{found}"[^>]*>(.*?)</pre>', out, re.S)
    if not check(m is not None, f"the self-check of the page ran ({route})"):
        return None
    text = m.group(1).replace("&quot;", '"').replace("&lt;", "<").replace("&gt;", ">").replace("&amp;", "&")
    if not check(text != "running", f"the self-check of the page finished ({route})"):
        return None
    res = json.loads(text)
    if not check("error" not in res, f"the self-check ended without an error ({route}): " + str(res.get("error"))):
        return None
    return res


def added(html, code, first=False):
    """The page with a script in it, after its own or before it: the content policy names the added script, nothing else is changed."""
    digest = base64.b64encode(hashlib.sha256(code.encode("utf-8")).digest()).decode()
    if not check(html.count("script-src ") == 1 and html.count("</body>") == 1, "the policy and the end of the page are found once"):
        return None
    html = html.replace("script-src ", f"script-src 'sha256-{digest}' ")
    if first:
        return html.replace("<body>", "<body><script>" + code + "</script>", 1) if check(html.count("<body>") == 1, "the beginning of the page is found once") else None
    return html.replace("</body>", "<script>" + code + "</script></body>")


def broken(html, want, exe):
    """The page when something fails, and when it is loaded again (scripts/viewer_broken.js)."""
    all_ = [p for p in want if len(p["reqs"]) > 2]
    name = {"step": "broken", "patch": "broken", "start": "broken", "bare": "broken", "part": "parts", "nested": "nested", "reload": "reload"}
    fits = {"part": lambda p: p["formal"], "nested": lambda p: p["anyReading"], "reload": lambda p: len(p["goals"]) > 2}
    for mode in name:
        P = next(filter(fits.get(mode, lambda p: True), all_), None)
        if P is None:
            print(f"when something fails, {mode}: no project of this page fits")
            continue
        small = {k: P[k] for k in ("id", "formal", "anyReading")} | {"reqs": [{"n": r["n"], "title": r["title"]} for r in P["reqs"][:3]]}
        code = f"var MODE = {json.dumps(mode)}, P = " + json.dumps(small, ensure_ascii=False).replace("<", "\\u003c") + ";\n"
        page = added(html, code + (Path(__file__).resolve().parent / "viewer_broken.js").read_text(encoding="utf-8"), first=True)
        if not page:
            return
        with tempfile.TemporaryDirectory() as tmp:
            copy = Path(tmp) / "broken.html"
            copy.write_text(page, encoding="utf-8", newline="")
            res = selfcheck(copy, exe, "#/", "--window-size=1280,900", found="broken")
        if res:
            ran(name[mode], res["seen"])
            check(not res["mismatches"], f"when something fails, {mode}: " + "; ".join(res["mismatches"][:5]))
            print(f"when something fails, {mode}: {res['seen']} looked at, {len(res['mismatches'])} failed")


def visited(html, exe, mode, *options, only=None, share=(0, 1)):
    """What scripts/viewer_drawn.js found in one of its two parts."""
    code = f"var MODE = {json.dumps(mode)}, ONLY = {json.dumps(only)}, SHARE = {json.dumps(share)};\n" + (Path(__file__).resolve().parent / "viewer_drawn.js").read_text(encoding="utf-8")
    page = added(html, code)
    if not page:
        return None
    with tempfile.TemporaryDirectory() as tmp:
        copy = Path(tmp) / "drawn.html"
        copy.write_text(page, encoding="utf-8", newline="")
        return selfcheck(copy, exe, "#/", *options)


def navigation(html, exe):
    for size, narrow in ((1280, False), (600, True)):
        res = visited(html, exe, "side", f"--window-size={size},900")
        if res:
            check(res["narrow"] == narrow, f"the window of {size} is {'narrow' if narrow else 'wide'} (it was {res['width']})")
            ran("side:narrow" if narrow else "side:wide", res["checks"])
            check(not res["mismatches"], f"navigation, window {res['width']}: " + "; ".join(res["mismatches"][:5]))
            print(f"navigation: window {res['width']} px, {res['checks']} looked at, {len(res['mismatches'])} failed")


def longest(rows):
    """The longest run of rows both texts have."""
    best = run = 0
    for x in rows:
        run = run + 1 if x[0] == "=" else 0
        best = max(best, run)
    return best


def wanted(catalogs):
    """What a reader has to find, from the catalog data alone."""
    def data(p):
        return json.loads(p.read_text(encoding="utf-8")) if p.is_file() else None

    out = []
    for d in sorted(Path(catalogs).iterdir()):
        cat = data(d / "catalog.json")
        if not cat:
            continue
        targets = (cat.get("status") or {}).get("targets", [])
        now = {tuple(r["key"]): r for t in targets if t["correspondence"] == "corresponds" for r in t["requirements"]}
        by = {t["target"]: t for t in targets}
        said = lambda target, status: WORDS[named(by[target], status)]
        states = {k: {c["index"]: c["status"] for c in r["conditions"]} for k, r in now.items()}
        old = {t["target"]: t["headlineJa"] for t in targets if t["correspondence"] != "corresponds"}
        record = {tuple(r["key"]): [said(t["target"], c["status"]) for c in r["conditions"]] for t in targets if t["target"] in old for r in (t["recorded"] or {}).get("requirements", [])}
        decls = [x for part in sorted((d / "decl").glob("*.json")) for x in data(part)]
        titles = {x["name"]: x.get("title") or x["name"].split(".")[-1] for x in (data(d / "external.json") or []) + decls}
        reqs, at = [], {}
        for n, r in enumerate(cat["requirements"]):
            it = r["item"]
            at[(it["group"], it["target"], it["id"])] = n
            conds = []
            common = [a for note in it.get("notes") or [] if note[0] == "Flowtract.Spec.System.commonAssumptions" for a in note[1]]
            for i, c in enumerate(it["parts"], 1):
                formal = len(c["statements"])
                state = said(it["target"], states[(it["target"], it["id"])][i]) if (it["target"], it["id"]) in states else None if formal else WORDS["unformalized"]
                texts = [t for s in c.get("description") or [] for t in
                         ([s["who"], s["situation"], s["wants"]] if s["role"] == "scene" else
                          [x["what"] for x in s["checks"]] if s["role"] == "confirm" and not formal else
                          [t for b in s["blocks"] for t in (b[1] if b[0] == "ul" else [b[1]])] if s["role"] in ("notFormal", "limits") else [])]
                props = [said(it["target"], p["status"]) for x in now[(it["target"], it["id"])]["conditions"] if x["index"] == i
                         for p in sorted(x["propositions"], key=lambda p: p["position"])] if (it["target"], it["id"]) in now else None
                conds.append({"title": c["title"], "formal": formal, "state": state, "props": props,
                              "premises": [titles[str(a)] for q in c.get("propositions") or [] for a in common + q["assumptions"]], "mark": state or "形式化済み", "texts": texts})
            reqs.append({"n": n, "id": "" if any(a[0] == "addedBy" for a in it.get("attributes") or []) else it["id"], "title": it["title"], "conds": conds,
                         "state": said(it["target"], now[(it["target"], it["id"])]["status"]) if (it["target"], it["id"]) in now else None,
                         "old": old.get(it["target"]), "record": record.get((it["target"], it["id"]), [])})
        items = {g: [at[tuple(k)] for k in ks] for g, ks in cat["goalItems"]}
        goals = [{"id": g["id"], "parent": g["parent"], "kind": g["kind"], "title": g["title"], "reqs": items.get(g["id"], [])} for g in cat["goals"]]
        kind = {g["id"]: g["kind"] for g in goals}
        diff, rd = data(d / "diff.json"), data(d / "readings.json")
        changed = [tuple(x["key"]) for x in diff["diff"]["review"]] + [tuple(x["item"][k] for k in ("group", "target", "id")) for x in diff["diff"]["added"]] if diff else []
        readings = {}
        text = {n: rows for n, rows in (diff or {}).get("text", {}).items() if any(e[0] == n and e[2] != 2 for e in cat["index"])}
        twins, one = [], []
        for part in sorted((d / "reading").glob("*.json")) if (d / "reading").is_dir() else []:
            for name, R in sorted(data(part).items()):
                readings.setdefault(name, R)
                ids = {}
                for ln in R.get("lines") or []:
                    for s in ln[1:]:
                        nd = R["nodes"][s[1]] if s[1] is not None and 0 <= s[1] < len(R["nodes"]) else None
                        if nd and nd[1] in ("var", "name") and len(nd) > 3:
                            ids.setdefault(s[0], set()).add(nd[3])
                if any(len(v) > 1 for v in ids.values()):
                    twins.append(name)
                elif ids:
                    one.append(name)
        tables = [[x["name"], x["views"]["table"]["inputs"]] for x in decls if ((x.get("views") or {}).get("table") or {}).get("folded")]
        F = Facts(cat, data(d / cat["savedResults"]) if cat.get("savedResults") else [], diff, titles, readings, [x["name"] for x in decls if x.get("dependenciesAvailable") is False])
        for q, r in zip(reqs, cat["requirements"]):
            q["facts"], q["said"], q["unsure"] = F.requirement(r), F.propositions(r), F.unsure(r)
        screens = [["", F.overview()]] + ([["/reqs", F.list()], ["/diff", F.difference()]] + [[f"/r/{k}/diff", F.changed(cat["requirements"][k])] for k in sorted({at[k] for k in changed if k in at})] if diff else [])
        # of every source text that is compared: one line of the older and one of the present text that differ
        before = {o["name"]: (o.get("source") or "").split("\n") for o in diff["diff"]["oldDecls"]} if diff else {}
        after = {x["name"]: (x.get("source") or "").split("\n") for x in decls}
        runs = {n: sum(x[0] != "=" and (i == 0 or text[n][i - 1][0] == "=") for i, x in enumerate(text[n])) for n in text}
        texts = sorted(text)[:3] + [n for n in sorted(text)[3:] if runs[n] > 1][:2]
        lines = {n: [next((before[n][x[1] - 1] for x in text[n] if x[0] in "~-" and before[n][x[1] - 1].strip()), None),
                     next((after[n][x[2] - 1] for x in text[n] if x[0] in "~+" and after[n][x[2] - 1].strip()), None)] for n in texts}
        marks = F.marks() if diff else {}
        out.append({"id": d.name, "screens": screens, "sources": F.sources(), "sideMarks": [[at[k], w] for k, w in marks.items() if k in at and w != "表示の文だけ"], "tables": tables[:2], "title": cat["project"]["title"] or d.name, "goals": goals, "reqs": reqs, "compared": diff is not None,
                    "flat": any(g["reqs"] and g["kind"] != "means" or g["kind"] == "means" and kind.get(g["parent"]) != "goal" for g in goals),
                    "anyFormal": any(reqs[k]["conds"] and any(c["formal"] for c in reqs[k]["conds"]) for g in goals for k in g["reqs"]),
                    "changed": sorted({at[k] for k in changed if k in at}), "changedText": texts, "changedLines": lines, "changedRuns": runs, "unchanged": {n: [sum(x[0] == "=" for x in text[n]), longest(text[n])] for n in texts},
                    "changedWords": [n for n, rows in text.items() if any(x[0] == "~" for x in rows)],
                    "twins": twins[:3], "anyReading": one[:1], "formal": [s["name"] for r in cat["requirements"] for s in r["statements"] if s["name"]][:1], "phrases": sorted({x[1] for x in rd["phrases"]}) if rd else [],
                    "symbols": sorted({x["sym"] for x in cat.get("symbols") or []}), "modules": [m["name"] for m in cat["modules"]], "functions": F.functions()})
    return out


def walk(html, want, exe, size):
    want = json.dumps(want, ensure_ascii=False).replace("<", "\\u003c")
    code = "var WANT = " + want + ";\n" + (Path(__file__).resolve().parent / "viewer_walk.js").read_text(encoding="utf-8")
    page = added(html, code)
    if not page:
        return
    with tempfile.TemporaryDirectory() as tmp:
        copy = Path(tmp) / "walk.html"
        copy.write_text(page, encoding="utf-8", newline="")
        res = selfcheck(copy, exe, "#/", f"--window-size={size},900", found="walk")
        if res:
            for k, n in res["seen"].items():
                ran(k, n)
            check(not res["mismatches"], f"walk, window {res['width']}: {len(res['mismatches'])} failed: " + "; ".join(res["mismatches"][:5]))
            print(f"walk: window {res['width']} px, " + ", ".join(f"{k} {n}" for k, n in res["seen"].items()) + f"; {len(res['mismatches'])} failed")


def kept(catalogs):
    """REQ-51 and KEPT name the same conditions, and every check of KEPT looked at something."""
    f = Path(catalogs) / "flowtract" / "catalog.json"
    if not f.is_file():
        return
    parts = [c["title"] for r in json.loads(f.read_text(encoding="utf-8"))["requirements"] if r["item"]["id"] == "REQ-51" for c in r["item"]["parts"]]
    for t in sorted(set(parts) ^ set(KEPT)):
        check(False, ("a condition of REQ-51 has no entry in KEPT: " if t in parts else "an entry of KEPT is no condition of REQ-51: ") + t)
    for n in ALWAYS:
        check(RAN.get(n), f"nothing was looked at by the check {n}")
    for t, names in KEPT.items():
        for n in names:
            check(RAN.get(n), f"nothing was looked at by the check {n} ({t})")


def drawn(html, exe, only=None, share=(0, 1)):
    return visited(html, exe, "drawn", "--window-size=1280,900", only=only, share=share)


def judged(shares):
    """What the browsers found that shared the pages: together they opened everything the data has."""
    if not shares or not all(shares):
        check(False, "a browser that compares the drawn pages gave no result")
        return None
    res = {k: v if k.startswith("all") else sum((s[k] for s in shares), type(v)()) for k, v in shares[0].items() if type(v) in (int, list)}
    check(all(s[k] == res[k] for s in shares for k in res if k.startswith("all")), "every browser found the same data in the page")
    for done, there, what in ((res["readings"], res["allReadings"], "readings"), (res["pages"], res["allPages"], "requirement pages"), (res["panels"] + res["noWay"], res["allPanels"], "listed propositions")):
        check(done == there, f"{done} of {there} {what} were looked at")
    check(res["readings"] > 0 and res["pageReadings"] > 0, "readings were drawn")
    check(not res["mismatches"], f"{len(res['mismatches'])} drawn texts differ from the data: " + "; ".join(res["mismatches"][:5]))
    return res


def main(argv):
    if len(argv) < 2:
        print(__doc__)
        return 2
    jobs = sections.number(argv, "--jobs", 1)
    page, catalogs = argv[0], argv[1]
    exe = browser(argv[argv.index("--browser") + 1] if "--browser" in argv else None)
    html = Path(page).read_text(encoding="utf-8")
    static(html, catalogs)
    if exe:
        want, res, shares = wanted(catalogs), [], min(jobs, 4)
        # the longest first
        parts = {f"drawn {i + 1}/{shares}": lambda i=i: res.append(drawn(html, exe, share=(i, shares))) for i in range(shares)} | {"walk, wide": lambda: walk(html, want, exe, 1280), "walk, narrow": lambda: walk(html, want, exe, 600)}
        if "--native" in argv:
            import check_viewer_module as module
            parts["replay"] = lambda: module.replay([page, argv[argv.index("--native") + 1], "--browser", exe])
        parts |= {"when something fails": lambda: broken(html, want, exe), "navigation": lambda: navigation(html, exe)}

        def timed(name):
            began = time.perf_counter()
            parts[name]()
            return f"{name} {time.perf_counter() - began:.0f} s"

        with ThreadPoolExecutor(max_workers=jobs) as pool:
            took = list(pool.map(timed, parts))  # an exception in a part ends the script here
        if "--native" in argv:
            FAILS.extend(module.V.FAILS)
            RAN.update(module.SEEN)
        kept(catalogs)
        res = judged(res)
        print("parts: " + "; ".join(took) + (f"; up to {jobs} at the same time" if jobs > 1 else ""))
        if res:
            print(f"drawn: {res['readings']} readings ({res['none']} not shown, {res['part']} partly in Lean, {res['words']} the word alone), {res['lines']} lines, "
                  f"{res['varParts']} parts marked as variables; {res['overviews']} overviews; {res['pages']} requirement pages listing "
                  f"{res['listed']} propositions, {res['pageReadings']} readings drawn on them; {res['tables']} structure tables; {res['panels']} term panels ({res['noWay']} propositions no declaration refers to); {res.get('states', 0)} drawn states and {res.get('counts', 0)} counts compared with the data; "
                  f"{res['facts']} facts to confirm, {res['texts']} texts about requirements, {res['sql']} SQL texts beside counterexamples, {res['listedConditions']} conditions listed closed, {res['differences']} requirements in differences; "
                  f"{len(res['mismatches'])} differences")
    else:
        FAILS.append("no browser found for the drawing check (give --browser)")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    sys.exit(sections.recorded(lambda: main(sys.argv[1:]), lambda: sum(RAN.values()), lambda: FAILS))
