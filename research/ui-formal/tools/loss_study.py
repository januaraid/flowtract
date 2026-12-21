"""The loss experiment on copies of the study's page. Every change is made to a fresh copy; every stage runs, also when an
earlier one has found the change, so that the table says what each stage can see.

    python loss_study.py <repo root> <data file> <trace file> <expected states .json> <work dir> [case ...]
"""
import os
import shutil
import subprocess
import sys
from pathlib import Path

repo, data, trace, expected, work = (Path(a).resolve() for a in sys.argv[1:6])
only = set(sys.argv[6:])
study = repo / "research" / "ui-formal"
tools = study / "tools"
work.mkdir(parents=True, exist_ok=True)

# what a person or an AI would mend when the separator is gone: two proofs about other things that went through its place
MEND = [("lean/UiStudy/Props.lean", """    · simp only [factsL_cons, factsL_nil, List.append_nil, List.mem_append] at hf
      rcases hf with hf | hf
      · exact hside f hf
      · simp [grip] at hf
""", "    · simp only [factsL_cons, factsL_nil, List.append_nil] at hf\n      exact hside f hf\n")]
CASES = [
    ("base", "変更なし", []),
    ("1", "変更要素の削除（Lean の view）", [("lean/UiStudy/App.lean", "then [side a, grip a]", "then [side a]")]),
    ("1s", "変更要素を描かない（JS の殻）", [("shell/shell.js", "      for (let j = 0; j < n; j++) draw(e, j);",
      "      for (let j = 0; j < n; j++) draw(e, j);\n      e.querySelectorAll('.c-separator').forEach(x => x.remove());")]),
    ("1w", "変更要素を受け渡しの形式で落とす（Lean の toks）", [("lean/UiStudy/Wire.lean",
      "  | .control c l on ks => controlWords l c ++ \" \".intercalate (on.map onWord)",
      "  | .control (.separator ..) _ _ _ => [\"T\", \"\"]\n  | .control c l on ks => controlWords l c ++ \" \".intercalate (on.map onWord)")]),
    ("2", "イベント接続の削除（Lean の view）", [("lean/UiStudy/App.lean", "[.drag .resize, .key .left", "[.key .left")]),
    ("2s", "イベント接続の削除（JS の殻）", [("shell/shell.js", "  root.addEventListener('pointermove', ev => { if (held)", "  root.addEventListener('pointermovex', ev => { if (held)")]),
    ("3", "状態遷移の削除（Lean の update）", [("lean/UiStudy/App.lean", "  | .resize x => { a with width := clamp x }", "  | .resize _ => a")]),
    ("3t", "状態遷移の場合ごと削除（Lean の update）", [("lean/UiStudy/App.lean", "  | .resize x => { a with width := clamp x }\n", "")]),
    ("4", "状態は変わるが表示に反映しない（Lean の view）", [("lean/UiStudy/App.lean", ".box .side (some a.width)", ".box .side (some 300)")]),
    ("4s", "状態は変わるが表示に反映しない（JS の殻）", [("shell/shell.js", "e.style.width = v; e.style.flex", "e.style.flex")]),
    ("5", "CSS で隠す（Lean の様式、幅を 1px に）", [("lean/UiStudy/Css.lean", "(.separator, [.wide 7, .grab, .paper .line])", "(.separator, [.wide 0, .grab, .paper .page])")]),
    ("5r", "CSS で隠す（様式の出力に生の規則を足す）", [("css", "", ".c-separator{display:none}")]),
    ("5o", "CSS で隠す（別の要素で覆う）", [("css", "", ".b-body{position:relative}.b-main{margin-left:-10px;background:#fff;z-index:1}")]),
    ("6", "別の要件の状態を出す（Lean の view）", [("lean/UiStudy/App.lean", "a.data.reqs.mapIdx fun r q => pageLink r (reqFact r q)",
      "a.data.reqs.mapIdx fun r q => pageLink r (.req r q.id q.title (countMarks ((a.data.reqs.map (·.marks)).headD [])))")]),
    ("6d", "別の要件の状態を出す（データの変換）", [("data", "", "")]),
    ("7", "未形式化の条件を除く（Lean の要件ページ）", [("lean/UiStudy/App.lean", "staleView r q ++ q.conds.mapIdx (condView a r q)",
      "staleView r q ++ (q.conds.filter (·.props ≠ [])).mapIdx (condView a r q)")]),
    ("7t", "未形式化の条件を除く（Lean のツリー）", [("lean/UiStudy/App.lean", "[box .kids (q.conds.mapIdx fun", "[box .kids ((q.conds.filter (·.props ≠ [])).mapIdx fun")]),
    ("8", "要件ごと削除（一覧の項目・定理・要素）", [("lean/UiStudy/App.lean", "then [side a, grip a]", "then [side a]"),
      ("lean/UiStudy/Reqs.lean", ("  [{ id := \"SIDE-1\"", "   { id := \"SIDE-2\""), "  [{ id := \"SIDE-2\""),
      ("lean/UiStudy/Props.lean", ("theorem grip_mem", "/-- **Changing the width changes nothing"), "")]),
    ("8r", "要件ごと削除し、壊れた別の証明も直す", [("lean/UiStudy/App.lean", "then [side a, grip a]", "then [side a]"),
      ("lean/UiStudy/Reqs.lean", ("  [{ id := \"SIDE-1\"", "   { id := \"SIDE-2\""), "  [{ id := \"SIDE-2\""),
      ("lean/UiStudy/Props.lean", ("theorem grip_mem", "/-- **Changing the width changes nothing"), ""), *MEND]),
    ("9", "定理だけ削除（要件の一覧に名は残る）", [("lean/UiStudy/Props.lean", ("/-- **The same by the keyboard**", "/-- **Changing the width changes nothing"), "")]),
    ("10", "定理の結論を弱め（True）、壊れた別の証明も直す", [*MEND, ("lean/UiStudy/App.lean", "then [side a, grip a]", "then [side a]"),
      ("lean/UiStudy/Props.lean", ("theorem grip_mem", "/-- **Changing the width changes nothing"),
       "theorem resize_available (_ : App) : True := trivial\ntheorem resize_by_key (_ : App) : True := trivial\n\n")]),
    ("11", "要件に書いていない機能の削除（ツリーの行の開閉ボタン）", [("lean/UiStudy/App.lean",
      "box .node (box .row [opener a (.req g r), pageLink r (reqFact r q)]", "box .node (box .row [pageLink r (reqFact r q)]"),
      ("lean/UiStudy/Props.lean", "simp only [treeReq, box, opener, pageLink, facts_box, factsL_cons, facts_control, facts_text, facts_fact, factsL_nil,\n    List.append_nil, List.nil_append,",
       "simp only [treeReq, box, pageLink, facts_box, factsL_cons, facts_control, facts_fact, factsL_nil,\n    List.append_nil,")]),
    ("12", "生成した JS の土台の誤り（自然数の引き算が負になる）", [("js/prim.js", "return a < b ? 0 : a - b;", "return a - b;")]),
    ("12b", "生成した JS の土台の誤り（自然数の < が ≤ になる）", [("js/prim.js", "return a < b ? 1 : 0;", "return a <= b ? 1 : 0;")]),
    ("12c", "生成した JS の土台の誤り（3 バイト文字の復号）", [("js/prim.js", "(c & 0x0f) << 12", "(c & 0x07) << 12")]),
    ("12d", "生成した JS の土台の誤り（配列への追加が、前の値にも見える）", [("js/prim.js", "const b = a.b.length === a.n ? a.b : a.b.slice(0, a.n);", "const b = a.b;")]),
    ("13", "生成器の誤り（case の既定の枝を落とす）", [("js/EmitJs.lean", "{ind}default: \\{\\n", "{ind}case 99: \\{\\n")]),
]


def run(cmd, cwd=None):
    p = subprocess.run([str(c) for c in cmd], cwd=cwd, capture_output=True, stdin=subprocess.DEVNULL, timeout=900)
    return p.returncode, (p.stdout + p.stderr).decode("utf-8", "replace")


def first(text, *marks):
    return next((x.strip() for x in text.splitlines() if any(m in x for m in marks)), text.strip().splitlines()[-1] if text.strip() else "")[:200]


for key, name, changes in CASES:
    if only and key not in only:
        continue
    d = work / key
    if d.exists():
        sys.exit(f"{d} exists: give an empty work directory")
    shutil.copytree(study, d)
    lake = d / "lean" / "lakefile.toml"
    lake.write_text(lake.read_text().replace('"../../../formal"', f'"{(repo / "formal").as_posix()}"'))
    man = d / "lean" / "lake-manifest.json"
    man.write_text(man.read_text().replace('"../../../formal"', f'"{(repo / "formal").as_posix()}"'))
    raw_css, my_data = "", data
    for f, a, b in changes:
        if f == "css":
            raw_css += b
        elif f == "data":
            # the converter gives every proposition of the first requirement the verdict of a proposition that was not proved
            t = data.read_text(encoding="utf-8").split("\x1f")
            t[t.index("proved")] = "notProved"
            my_data = d / "data.txt"
            my_data.write_text("\x1f".join(t), encoding="utf-8", newline="")
        else:
            p = d / f
            s = p.read_text(encoding="utf-8")
            if isinstance(a, tuple):
                i = s.index(a[0])
                j = s.index(a[1], i)
                s = s[:i] + b + s[j + (len(a[1]) if b.endswith('SIDE-2"') else 0):]
            else:
                if s.count(a) != 1:
                    sys.exit(f"{key}: the place of the change occurs {s.count(a)} times in {f}: {a[:60]}")
                s = s.replace(a, b)
            p.write_text(s, encoding="utf-8", newline="\n")
    lean = d / "lean"
    print(f"== {key} {name}", flush=True)
    rc, out = run(["lake", "build", "ui-native"], lean)
    print(f"   型検査: {'通る' if rc == 0 else '検出 ' + first(out, 'error:')}", flush=True)
    typed = rc == 0
    rc, out = run(["lake", "build", "UiStudy"], lean)
    print(f"   証明: {'通る' if rc == 0 else '検出 ' + first(out, 'error:')}", flush=True)
    if rc == 0:
        _, out = run(["lake", "env", "lean", "--run", "../tools/Claims.lean"], lean)
        kept = (study / "lean" / "claims.txt").read_text(encoding="utf-8").replace("\r\n", "\n")
        gone = [x for x in kept.splitlines() if x not in out.replace("\r\n", "\n").splitlines()]
        print(f"   要件の一覧の比較: {'同じ' if out.replace(chr(13), '') == kept else '検出 ' + (gone[0] if gone else '追加')[:120]}", flush=True)
    else:
        print("   要件の一覧の比較: 実行できない（証明が通らない）", flush=True)
    if not typed:
        print("   以降: 実行できない（型検査が通らない）", flush=True)
        continue
    native = lean / ".lake" / "build" / "bin" / "ui-native.exe"
    _, out = run([sys.executable, d / "tools" / "inventory.py", native, my_data, trace])
    kept = (study / "inventory.txt").read_text(encoding="utf-8").splitlines()
    gone = [x for x in kept if x not in out.splitlines()]
    print(f"   操作の一覧の比較: {'同じ' if not gone else '検出 消えた: ' + gone[0]}", flush=True)
    rc, out = run(["lake", "env", "lean", "--run", "../js/EmitJs.lean", "UiStudy.Wire", "../js/prim.js", d / "gen.js",
                   *(f"UiStudy.Wire.ui{a}={b}" for a, b in (("Start", "start"), ("Event", "event"), ("Env", "env"), ("View", "view"), ("Width", "width")))], lean)
    if rc:
        print("   JS の生成: 検出 " + first(out, "error", ":"), flush=True)
        continue
    try:
        rc, out = run([sys.executable, d / "tools" / "probe.py", lean, native, d / "js" / "prim.js", d / "probe.js"])
        print(f"   土台の関数の境界値の比較: {'同じ' if rc == 0 else '検出 ' + out.strip().splitlines()[-1][:150]}", flush=True)
    except subprocess.TimeoutExpired:
        print("   土台の関数の境界値の比較: 検出 終わらない", flush=True)
    a = subprocess.run([str(native), "run", str(my_data), str(trace), "300"], capture_output=True, stdin=subprocess.DEVNULL)
    try:
        b = subprocess.run(["node", str(d / "tools" / "run_core.js"), str(d / "gen.js"), str(my_data), str(trace), "300"],
                           capture_output=True, stdin=subprocess.DEVNULL, timeout=60)
        same = a.stdout.replace(b"\r\n", b"\n") == b.stdout and a.returncode == b.returncode == 0
        print(f"   生成 JS とネイティブの比較: {'同じ' if same else '検出 違いがある'}", flush=True)
    except subprocess.TimeoutExpired:
        # run() has killed the program; the page would hang the same way, so the browser is not started
        print("   生成 JS とネイティブの比較: 検出 60 秒で終わらない", flush=True)
        print("   以降: 実行しない（画面も止まる）", flush=True)
        continue
    rc, out = run([sys.executable, d / "tools" / "check_states.py", native, my_data, expected])
    print(f"   製品の状態との比較: {'同じ' if rc == 0 else '検出 ' + first(out, 'page', 'Error')}", flush=True)
    css = subprocess.run([str(native), "css"], capture_output=True, stdin=subprocess.DEVNULL).stdout.decode("utf-8") + raw_css
    (d / "ui.css").write_text(css, encoding="utf-8", newline="")
    (d / "core.js").write_text((d / "gen.js").read_text(encoding="utf-8") + (d / "shell" / "core_js.js").read_text(encoding="utf-8"), encoding="utf-8", newline="")
    run([sys.executable, d / "tools" / "make_page.py", "js", d / "core.js", my_data, d / "ui.css", d / "page.html"])
    os.environ.update(MODEL=str(d / "core.js"), DATA=str(my_data))
    rc, out = run(["node", d / "tools" / "browser_check.js", d / "page.html", "40", "7"])
    probs = [x[8:] for x in out.splitlines() if x.startswith("PROBLEM ")]
    gen = [x for x in probs if not x.startswith("width:")]
    named = [x for x in probs if x.startswith("width:")]
    print(f"   ブラウザ（汎用: 読み戻し・到達・操作）: {'通る' if not gen else '検出 ' + gen[0][:170]}", flush=True)
    print(f"   ブラウザ（要件を名指し: 幅）: {'通る' if not named else '検出 ' + named[0][:150]}", flush=True)
