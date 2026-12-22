"""The loss experiment on copies of the PRESENT viewer: each change is made to a copy of its script or style, put into a
copy of an assembled page (the content policy's digests are computed again, as the product's assembly would), and the
present checks run on it. The side bar grip, which the present viewer has lost, is first put back into the copy.

    python loss_present.py <repo root> <page.html> <catalogs dir> <work dir>      PLAYWRIGHT, CHANNEL for present_ui.js
It works on a repository root up to commit 20638497, where the page was still made by `app.js`.
"""
import base64
import hashlib
import shutil
import subprocess
import sys
from pathlib import Path

repo, page, cats, work = (Path(a).resolve() for a in sys.argv[1:5])
here = Path(__file__).resolve().parent
work.mkdir(parents=True, exist_ok=True)
assets = repo / "crates" / "flowtract-core" / "assets"
JS, CSS = ((assets / n).read_text(encoding="utf-8") for n in ("app.js", "style.css"))
PAGE = page.read_text(encoding="utf-8")


def h(s):
    return "'sha256-" + base64.b64encode(hashlib.sha256(s.encode()).digest()).decode() + "'"


def sub(s, a, b):
    if s.count(a) != 1:
        sys.exit(f"the place of a change occurs {s.count(a)} times: {a[:70]}")
    return s.replace(a, b)


GRIP_AT = "    app.appendChild(h('div', { class: 'body' }, side, main, panel.el));\n"
GRIP = """    var W = 280, kept = parseInt(readKeep('flowtract.side.width'), 10);
    function setW(x) { W = Math.max(180, Math.min(640, x)); }
    function applyW() { document.documentElement.style.setProperty('--side', W + 'px'); }
    if (kept) setW(kept);
    var grip = h('div', { class: 'grip', role: 'separator', 'aria-orientation': 'vertical', 'aria-label': '一覧の幅を変える', tabindex: '0' });
    grip.addEventListener('pointerdown', function (ev) {
      ev.preventDefault();
      function move(e) { setW(Math.round(e.clientX)); applyW(); }
      function up() { window.removeEventListener('pointermove', move); window.removeEventListener('pointerup', up); keepW(); }
      window.addEventListener('pointermove', move); window.addEventListener('pointerup', up);
    });
    grip.addEventListener('keydown', function (ev) { if (ev.key !== 'ArrowLeft' && ev.key !== 'ArrowRight') return; ev.preventDefault(); setW(W + (ev.key === 'ArrowLeft' ? -16 : 16)); applyW(); keepW(); });
    function keepW() { try { window.localStorage.setItem('flowtract.side.width', String(W)); } catch (e) { /* not kept */ } }
    function readKeep(k) { try { return window.localStorage.getItem(k); } catch (e) { return null; } }
    app.appendChild(grip);
    applyW();
"""
BASE_JS = sub(JS, GRIP_AT, GRIP_AT + GRIP)
BASE_CSS = CSS + "\n.grip { position: fixed; top: var(--top); bottom: 0; left: calc(var(--side) - 4px); width: 8px; cursor: col-resize; background: #8c8c8c; }\n@media (max-width: 899px) { .grip { display: none; } }\n"

S = "var st = P.reqStatus.get(stKey(r.item));\n        return h('li', null, link(reqRoute(P, r)"
C = "      var cs = condStatus(P, r, i), items = condStatements(r, c);"
F = "    it.parts.forEach(function (c, i) {\n      var desc = c.description || [], sec ="
CASES = [
    ("base", "変更なし（つまみを戻した写し）", []),
    ("1", "変更要素の削除", [("js", "    app.appendChild(grip);\n", "")]),
    ("2", "イベント接続の削除", [("js", "window.addEventListener('pointermove', move); window.addEventListener('pointerup', up);\n    });", "\n    });")]),
    ("3", "状態遷移の削除", [("js", "function setW(x) { W = Math.max(180, Math.min(640, x)); }", "function setW(x) { }")]),
    ("4", "状態は変わるが表示に反映しない", [("js", "function applyW() { document.documentElement.style.setProperty('--side', W + 'px'); }", "function applyW() { }")]),
    ("5", "CSS で操作要素を隠す", [("css", None, "\n.grip { display: none; }\n")]),
    ("6a", "別の要件の状態を出す（出所の印は正しい要件のまま）", [("js", S, S.replace("stKey(r.item)", "stKey(xs[0].item)"))]),
    ("6b", "別の要件の状態を、その要件の出所の印ごと出す", [("js", S, S.replace("stKey(r.item)", "stKey(xs[0].item)")),
     ("js", "st ? stIcon(st.status, ofReq(r.item)) : staleMark(P, r.item),\n          DMARK", "st ? stIcon(st.status, ofReq(xs[0].item)) : staleMark(P, r.item),\n          DMARK")]),
    ("7a", "未形式化の条件を要件のページから除く", [("js", F, F.replace("(c, i) {\n", "(c, i) {\n      if (!c.statements.length) return;\n"))]),
    ("7b", "未形式化の条件をツリーから除く", [("js", C, C + "\n          if (!c.statements.length) return null;")]),
    ("8", "ツリーの「条件まで」のボタンを消す", [("js", "['req', '要件まで'], ['cond', '条件まで'], ", "['req', '要件まで'], ")]),
]

broken = []


def run(cmd):
    p = subprocess.run([str(c) for c in cmd], capture_output=True, stdin=subprocess.DEVNULL, timeout=600)
    text = (p.stdout + p.stderr).decode("utf-8", "replace").strip()
    line = next((x for x in text.splitlines() if x.startswith(("FAIL", "PROBLEM", "  - ", "- "))), text.splitlines()[-1] if text else "")
    return p.returncode, line[:230]


for key, name, changes in CASES:
    js, css = BASE_JS, BASE_CSS
    for kind, a, b in changes:
        if kind == "js":
            js = sub(js, a, b)
        else:
            css = css + b if a is None else sub(css, a, b)
    s = sub(PAGE, "<style>" + CSS + "</style>", "<style>" + css + "</style>")
    s = sub(s, "<script>" + JS + "</script>", "<script>" + js + "</script>")
    s = sub(sub(s, h(JS), h(js)), h(CSS), h(css))
    f = work / f"present-{key}.html"
    f.write_text(s, encoding="utf-8", newline="")
    print(f"== {key} {name}")
    # check_catalog compares the page with the assets beside the script: a tree with the changed ones
    tree = work / f"tree-{key}"
    (tree / "crates/flowtract-core/assets").mkdir(parents=True, exist_ok=True)
    (tree / "crates/flowtract-core/assets/app.js").write_text(js, encoding="utf-8", newline="")
    (tree / "crates/flowtract-core/assets/style.css").write_text(css, encoding="utf-8", newline="")
    shutil.copytree(repo / "scripts", tree / "scripts", dirs_exist_ok=True, ignore=shutil.ignore_patterns("__pycache__"))
    for label, cmd in (("check_catalog", [sys.executable, tree / "scripts" / "check_catalog.py", f, cats]),
                       ("check_viewer", [sys.executable, tree / "scripts" / "check_viewer.py", f, cats]),
                       ("node --check", None),
                       ("present_ui.js (D の試作)", ["node", here / "present_ui.js", f])):
        if cmd is None:
            g = work / "x.js"
            g.write_text(js, encoding="utf-8")
            cmd = ["node", "--check", g]
        rc, line = run(cmd)
        if rc == 0:
            text = "通る"
        elif label == "node --check" or line.startswith(("FAIL", "PROBLEM", "  - ", "- ")):
            text = "検出 " + line
        else:
            text = "実行できなかった: " + line
        if text != "通る" and (key == "base" or not text.startswith("検出")):
            broken.append(f"{key} {label}")
        print(f"   {label}: {text}", flush=True)

for x in broken:
    print("BROKEN " + x)
sys.exit(1 if broken else 0)
