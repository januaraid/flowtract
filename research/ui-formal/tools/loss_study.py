"""The loss experiment on copies of the study's page. Every change is made to a fresh copy; every stage runs, also when an
earlier one has found the change, so that the table says what each stage can see. A stage that could not do its work is
written as such, never as passed, and makes this script end with 1; so does a stage that finds something in the unchanged copy.

    python loss_study.py <repo root> <data file> <events file> <expected states .json> <work dir> [case ...]

The states are compared for the data file and for every other `sample/*.txt` with the states the product computed beside it.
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
    ("5", "CSS で隠す（Lean の様式、地の色をページと同じに）", [("lean/UiStudy/Css.lean", "(.separator, [.wide 0, .grab, .paper .line])", "(.separator, [.wide 0, .grab, .paper .page])")]),
    ("5m", "同じ変更で、様式の定理も合わせて直す", [("lean/UiStudy/Css.lean", "(.separator, [.wide 0, .grab, .paper .line])", "(.separator, [.wide 0, .grab, .paper .page])"),
      ("lean/UiStudy/Css.lean", "Decl.paper .line ∈ ds", "Decl.paper .page ∈ ds"), ("lean/UiStudy/Css.lean", "⟨[.wide 0, .grab, .paper .line], by", "⟨[.wide 0, .grab, .paper .page], by")]),
    ("5i", "制限の文を窓の外へ（Lean の様式、字下げ 9999）", [("lean/UiStudy/Css.lean", "(.box .limit, [.ink .muted, .indent 26,", "(.box .limit, [.ink .muted, .indent 9999,")]),
    ("5p", "制限の文を読めない色に（Lean の様式、灰色の地）", [("lean/UiStudy/Css.lean", "(.box .limit, [.ink .muted,", "(.box .limit, [.paper .line, .ink .muted,")]),
    ("5w", "未形式化の印と制限の文を隠す（様式の出力に生の規則を足す）", [("css", "", ".w-un,.b-limit{display:none}")]),
    ("5z", "未形式化の印と制限の文を隠す（文字の大きさ 0）", [("css", "", ".w-un,.b-limit{font-size:0}")]),
    ("5b", "制限の文の前に、打ち消す文を様式で足す（::before）", [("css", "", ".b-limit::before{content:'次の制限は無い: '}")]),
    ("5f", "未形式化の印を隠す（filter で透明に）", [("css", "", ".w-un{filter:opacity(0)}")]),
    ("5t", "未形式化の印と制限の文を縮める（transform）", [("css", "", ".w-un,.b-limit{transform:scale(0.02)}")]),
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
    ("14", "開いた条件から、命題の結果を除く（Lean の要件ページ）", [("lean/UiStudy/App.lean", "[.fact (.prop r i j p.title (propVerdict q.corr p)), .fact", "[.fact"),
      ("lean/UiStudy/App.lean", "def propView (a : App) (r i : Nat) (q : ReqData)", "def propView (a : App) (r i : Nat) (_ : ReqData)")]),
    ("14r", "同じ変更で、壊れた証明を直し、定理の結論を弱め、言葉の定理と要件の項目も消す", [("lean/UiStudy/App.lean", "[.fact (.prop r i j p.title (propVerdict q.corr p)), .fact", "[.fact"),
      ("lean/UiStudy/App.lean", "def propView (a : App) (r i : Nat) (q : ReqData)", "def propView (a : App) (r i : Nat) (_ : ReqData)"),
      ("lean/UiStudy/Props.lean", "        rcases hfk with rfl | rfl\n        · exact ⟨q, c, _, h, hc, by simp [hj], rfl, rfl⟩\n        · exact", "        subst hfk\n        exact"),
      ("lean/UiStudy/Props.lean", "    Fact.prop r i j p.title (propVerdict q.corr p) ∈ (view a).facts ∧\n", ""),
      ("lean/UiStudy/Props.lean", "exact ⟨hsub _ (by simp [propView, box]), hsub _ (by simp [propView, box])⟩", "exact hsub _ (by simp [propView, box])"),
      ("lean/UiStudy/Words.lean", ("/-- **The result of every proposition of an open", "/-- **Beside a condition stands"), ""),
      ("lean/UiStudy/Reqs.lean", ("{ id := \"RES-8\"", "{ id := \"RES-9\""), "")]),
    ("15", "幅の範囲を 300〜300 にする（定義の変更）", [("lean/UiStudy/App.lean", "minWidth : Nat := 180", "minWidth : Nat := 300"), ("lean/UiStudy/App.lean", "maxWidth : Nat := 640", "maxWidth : Nat := 300")]),
    ("15r", "同じ変更で、定理の範囲も名前で書く", [("lean/UiStudy/App.lean", "minWidth : Nat := 180", "minWidth : Nat := 300"), ("lean/UiStudy/App.lean", "maxWidth : Nat := 640", "maxWidth : Nat := 300"),
      ("lean/UiStudy/Props.lean", "(h1 : 180 ≤ w) (h2 : w ≤ 640)", "(h1 : minWidth ≤ w) (h2 : w ≤ maxWidth)")]),
    ("16", "命題が使う定義を弱め（FactOk に ∨ True）、目的の件数を誤る", [
      ("lean/UiStudy/Props.lean", "g.title = title ∧ n = d.goalCount id\n", "g.title = title ∧ (n = d.goalCount id ∨ True)\n"),
      ("lean/UiStudy/Props.lean", "    simp [treeGoal, box] at hf; subst hf\n    exact ⟨g, hg, rfl, rfl, rfl, rfl⟩", "    simp [treeGoal, box] at hf; subst hf\n    exact ⟨g, hg, rfl, rfl, rfl, .inr trivial⟩"),
      ("lean/UiStudy/Props.lean", "    rcases hf with rfl | hf\n    · exact ⟨g, hg, rfl, rfl, rfl, rfl⟩", "    rcases hf with rfl | hf\n    · exact ⟨g, hg, rfl, rfl, rfl, .inr trivial⟩"),
      ("lean/UiStudy/App.lean", ".goal g.id g.kind g.title (d.goalCount g.id)", ".goal g.id g.kind g.title (d.goalCount \"\")")]),
    ("17", "未形式化の条件を持つ要件をツリーから除く（Lean の reqsOf）", [("lean/UiStudy/App.lean", "fun x => g.requirements.contains x.2.ref", "fun x => g.requirements.contains x.2.ref && x.2.conds.all (!·.props.isEmpty)")]),
    ("17r", "同じ変更で、ツリーの定理と要件の項目も消す", [("lean/UiStudy/App.lean", "fun x => g.requirements.contains x.2.ref", "fun x => g.requirements.contains x.2.ref && x.2.conds.all (!·.props.isEmpty)"),
      ("lean/UiStudy/Props.lean", ("/-- **The tree on the page leaves nothing out**", "end UiStudy"), ""),
      ("lean/UiStudy/Reqs.lean", ("{ id := \"TREE-4\"", "{ id := \"RES-1\""), "")]),
    ("18", "命題の結果の「未証明」を「証明済み」と書く（Lean の verdictMark）", [("lean/UiStudy/Wire.lean", "| .proved => .proved | .notProved => .notProved |", "| .proved => .proved | .notProved => .proved |")]),
    ("18r", "同じ変更で、言葉の定理と要件の項目も消す", [("lean/UiStudy/Wire.lean", "| .proved => .proved | .notProved => .notProved |", "| .proved => .proved | .notProved => .proved |"),
      ("lean/UiStudy/Words.lean", ("/-- **The result of every proposition of an open", "/-- **Beside a condition stands"), ""),
      ("lean/UiStudy/Reqs.lean", ("{ id := \"RES-8\"", "{ id := \"RES-9\""), "")]),
    ("19", "命題の結果を、いつも「未証明」と書く（Lean の words）", [("lean/UiStudy/Wire.lean", "| some v => [markWord (verdictMark v)]", "| some _ => [markWord .notProved]")]),
    ("19r", "同じ変更で、言葉の定理と要件の項目も消す", [("lean/UiStudy/Wire.lean", "| some v => [markWord (verdictMark v)]", "| some _ => [markWord .notProved]"),
      ("lean/UiStudy/Words.lean", ("/-- **The result of every proposition of an open", "/-- **Beside a condition stands"), ""),
      ("lean/UiStudy/Reqs.lean", ("{ id := \"RES-8\"", "{ id := \"RES-9\""), "")]),
    ("12", "生成した JS の土台の誤り（自然数の引き算が負になる）", [("js/prim.js", "return a < b ? 0 : a - b;", "return a - b;")]),
    ("12b", "生成した JS の土台の誤り（自然数の < が ≤ になる）", [("js/prim.js", "return a < b ? 1 : 0;", "return a <= b ? 1 : 0;")]),
    ("12c", "生成した JS の土台の誤り（3 バイト文字の復号）", [("js/prim.js", "(c & 0x0f) << 12", "(c & 0x07) << 12")]),
    ("12d", "生成した JS の土台の誤り（配列への追加が、前の値にも見える）", [("js/prim.js", "const b = a.b.length === a.n ? a.b : a.b.slice(0, a.n);", "const b = a.b;")]),
    ("13", "生成器の誤り（case の既定の枝を落とす）", [("js/EmitJs.lean", "{ind}default: \\{\\n", "{ind}case 99: \\{\\n")]),
]


def run(cmd, cwd=None):
    p = subprocess.run([str(c) for c in cmd], cwd=cwd, capture_output=True, stdin=subprocess.DEVNULL, timeout=900)
    return p.returncode, (p.stdout + p.stderr).decode("utf-8", "replace")


broken = []


def say(stage, result):
    """One line of the table. `None`: the stage found nothing; ("found", what); ("not run", why)."""
    if result is None:
        text = "通る"
    elif result[0] == "found":
        text = "検出 " + result[1]
        if key == "base":
            broken.append(f"{key} {stage}")
    else:
        text = "実行できなかった: " + result[1]
        broken.append(f"{key} {stage}")
    print(f"   {stage}: {text}", flush=True)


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
    typed = rc == 0
    if typed:
        say("型検査", None)
    elif "error: UiStudy/" in out:
        say("型検査", ("found", first(out, "error: UiStudy/")))
    else:
        say("型検査", ("not run", first(out, "error")))
    rc, out = run(["lake", "build", "UiStudy"], lean)
    say("証明", None if rc == 0 else ("found", first(out, "error: UiStudy/")) if "error: UiStudy/" in out else ("not run", first(out, "error")))
    if rc == 0:
        rc, out = run(["lake", "env", "lean", "--run", "../tools/Claims.lean"], lean)
        now = out.replace("\r\n", "\n")
        kept = (study / "lean" / "claims.txt").read_text(encoding="utf-8")
        if rc or "\nDefinitions the statements refer to" not in now:
            say("一覧の比較", ("not run", first(out, "error")))
        elif now == kept:
            say("一覧の比較", None)
        else:
            a, b = kept.splitlines(), now.splitlines()
            gone = [x.strip() for x in a if x not in b] or ["追加: " + x.strip() for x in b if x not in a]
            say("一覧の比較", ("found", (gone[0] if gone else "順序")[:150]))
    else:
        print("   一覧の比較: 対象外（証明が通らない）", flush=True)
    if not typed:
        print("   以降: 対象外（型検査が通らない）", flush=True)
        continue
    native = lean / ".lake" / "build" / "bin" / "ui-native.exe"
    rc, out = run([sys.executable, d / "tools" / "inventory.py", native, my_data, trace])
    kept = (study / "inventory.txt").read_text(encoding="utf-8").splitlines()
    gone = [x for x in kept if x not in out.splitlines()]
    say("操作の一覧の比較", ("not run", first(out, "Error")) if rc else ("found", "消えた: " + gone[0]) if gone else None)
    rc, out = run(["lake", "env", "lean", "--run", "../js/EmitJs.lean", "UiStudy.Wire", "../js/prim.js", d / "gen.js",
                   *(f"UiStudy.Wire.ui{a}={b}" for a, b in (("Start", "start"), ("Event", "event"), ("Env", "env"), ("View", "view"), ("Width", "width")))], lean)
    if rc:
        say("JS の生成", ("not run", first(out, "error", ":")))
        continue
    try:
        rc, out = run([sys.executable, d / "tools" / "probe.py", lean, native, d / "js" / "prim.js", d / "probe.js"])
        last = out.strip().splitlines()[-1] if out.strip() else ""
        say("土台の関数の境界値の比較", None if rc == 0 else ("found", last[:150]) if " differ" in last else ("not run", last[:150]))
    except subprocess.TimeoutExpired:
        say("土台の関数の境界値の比較", ("found", "終わらない"))
    a = subprocess.run([str(native), "run", str(my_data), str(trace), "300"], capture_output=True, stdin=subprocess.DEVNULL)
    want = a.stdout.replace(b"\r\n", b"\n")
    try:
        b = subprocess.run(["node", str(d / "tools" / "run_core.js"), str(d / "gen.js"), str(my_data), str(trace), "300"],
                           capture_output=True, stdin=subprocess.DEVNULL, timeout=60)
        if a.returncode or not want:
            say("生成 JS とネイティブの比較", ("not run", "ネイティブが終了コード " + str(a.returncode)))
        elif b.returncode:
            say("生成 JS とネイティブの比較", ("found", "JS が例外で終わる: " + first(b.stderr.decode("utf-8", "replace"), "Error")))
        else:
            say("生成 JS とネイティブの比較", None if want == b.stdout else ("found", "違いがある"))
    except subprocess.TimeoutExpired:
        # run() has killed the program; the page would hang the same way, so the browser is not started
        say("生成 JS とネイティブの比較", ("found", "60 秒で終わらない"))
        print("   以降: 対象外（画面も止まる）", flush=True)
        continue
    others = [(x, x.with_suffix(".json")) for x in sorted((study / "sample").glob("*.txt")) if x != data]
    worst = None
    for x, want_states in [(my_data, expected), *others]:
        rc, out = run([sys.executable, d / "tools" / "check_states.py", native, x, want_states])
        if " states compared, " not in out:
            worst = ("not run", first(out, "Error"))
            break
        if rc and worst is None:
            worst = ("found", Path(x).stem + ": " + first(out, "page"))
    say("製品の状態との比較", worst)
    css = subprocess.run([str(native), "css"], capture_output=True, stdin=subprocess.DEVNULL, check=True).stdout.decode("utf-8") + raw_css
    (d / "ui.css").write_text(css, encoding="utf-8", newline="")
    (d / "core.js").write_text((d / "gen.js").read_text(encoding="utf-8") + (d / "shell" / "core_js.js").read_text(encoding="utf-8"), encoding="utf-8", newline="")
    rc, out = run([sys.executable, d / "tools" / "make_page.py", "js", d / "core.js", my_data, d / "ui.css", d / "page.html"])
    if rc:
        say("ページの組み立て", ("not run", first(out, "Error")))
        continue
    os.environ.update(MODEL=str(d / "core.js"), DATA=str(my_data))
    rc, out = run(["node", d / "tools" / "browser_check.js", d / "page.html", "40", "7"])
    probs = [x[8:] for x in out.splitlines() if x.startswith("PROBLEM ")]
    # the check says at its end what it did; without that line, or with an exit code that does not fit, it did not run
    ended = (rc == 0 and "no problem" in out.splitlines() and not probs) or (rc == 1 and probs)
    if not ended:
        say("ブラウザ", ("not run", first(out, "NOT RUN", "Error")))
        continue
    for stage, xs in (("ブラウザ（汎用）", [x for x in probs if not x.startswith("width:")]),
                      ("ブラウザ（幅を名指し）", [x for x in probs if x.startswith("width:")])):
        say(stage, ("found", xs[0][:170]) if xs else None)

for x in broken:
    print("BROKEN " + x)
print(f"{len(broken)} stages did not run or found something in the unchanged copy")
sys.exit(1 if broken else 0)
