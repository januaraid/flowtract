#!/usr/bin/env python3
"""The fictional projects of the published review page and their saved verification results (a tool of this
repository, not a product function).

    python scripts/review_projects.py make <out dir>
    python scripts/review_projects.py docs <out dir> <catalogs dir> <flowtract-dev> <flowtract-model> <flowtract-verify> [--revision <label>]
    python scripts/review_projects.py save <out dir> <flowtract-dev> <flowtract-model> <flowtract-verify> <analyzer bundle dir>
    python scripts/review_projects.py samples <catalogs dir> <samples catalogs dir> <out dir> <flowtract-dev> <flowtract-model>

`samples` writes the artificial catalogs of the display samples (SAMPLES: end and states of a result changed by hand;
COMPARED: a real comparison with a baseline changed by hand), for a page of their own; each says that it is artificial.

The published page shows, beside Flowtract's own specification, what a user sees for a data pipeline: requirements
that are proved, a confirmed counterexample, a counterexample to normal execution, saved results that correspond to
the present object, that do not, and whose correspondence cannot be confirmed. Every one of these is a real output of
the product: `verify --save-result` wrote the results (`save`, run by a developer; the files are committed in
testdata/shop/review/results, as a user would keep them in Git), and `docs --results` compares them with the present
object when the catalog is generated (`docs`, run by the catalog workflow). Nothing here writes a result by hand, and
the page says which project is which.

`make` writes the projects into <out dir>/<name> (the directory must lie three levels below the repository root, for example out/review/p, as
the fixture projects do, so that their path to formal/ resolves): copies of the shop fixture of testdata/shop whose
flowtract.toml names an identifier and a title of their own and, for some, other modules; the files of
testdata/shop/review/<name> are copied over them. It also writes the Dataform compile result with replaced SQL that
the case `shop-runerror` is about (<out dir>/artifacts/runerror.json; generated, never presented as the output of
Dataform).

Cases (project identifier: what it shows):
  shop             the dataform fixture itself (no copy): proved, one condition without a proposition
  shop-dbt         the dbt fixture with an identifier of its own: the same requirements through dbt
  shop-cx          the committed counterexample of the fixture (Shop.CounterexampleTest): a confirmed counterexample
  shop-cx-moved    shop-cx with a condition inserted before the violated one after the result was saved: the result still
                   corresponds, and the violated condition is no longer at the position the result recorded
  shop-runerror    `amount_cents + 1` in the SQL: a counterexample to normal execution with its cause
  shop-premises    an assumption stated for R-01 that no proof uses: an assumption unused in this run's proofs
  shop-common      a common assumption no proof uses, and an assumption of R-01 its proof uses (Shop.CommonReview)
  shop-changed     the result saved for shop compared with the SQL of shop-runerror: needs re-verification, its states
                   shown as the record of the saved object
  shop-stale       the fixture compared with the result saved for shop-cx: needs re-verification
  shop-unconfirmed the fixture, its result compared without the compiled artifacts: cannot be confirmed
  shop-tree        the fixture with purposes, goals and means (Shop.Tree): the state of proof on the purpose tree
  shop-contracts   mart.churn_scores of testdata/shop/contracts: proved under a contract of ML.PREDICT
  shop-replies     mart.review_replies there: two counterexamples that assume answers of ML.GENERATE_TEXT
The title and the description each project gets (in Japanese, the language of the page) say which situation it shows.
Standard library only.
"""
import hashlib
import json
import shutil
import subprocess
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
SHOP = REPO / "testdata" / "shop"
REVIEW = SHOP / "review"
REAL = SHOP / "artifacts" / "real"
TARGET = "flowtract-fixture.mart.valid_orders"
AXES = ["--dialect", "googlesql", "--engine", "bigquery"]
SQL_RUNERROR = ("SELECT order_id, customer_id, amount_cents + 1 AS amount_cents FROM `flowtract-fixture.raw.orders` "
                "WHERE NOT is_cancelled AND 0 < amount_cents")

# name: (fixture, identifier, title, namespace of the [verify] modules or None, results compared, artifacts)
CASES = {
    "shop": ("dataform", None, None, None, "dataform", "dataform"),
    "shop-dbt": ("dbt", "shop-dbt", "ショップの検証例（dbt）", None, "dbt", "dbt"),
    "shop-cx": ("dataform", "shop-cx", "ショップの検証例：確認された反例", "Shop.CounterexampleTest", "counterexample", "dataform"),
    "shop-cx-moved": ("dataform", "shop-cx-moved", "ショップの検証例：反例を保存した後に条件が増えた", "Shop.CounterexampleTest", "counterexample", "dataform"),
    "shop-runerror": ("dataform", "shop-runerror", "ショップの検証例：正常実行の反例", None, "runerror", "runerror"),
    "shop-premises": ("dataform", "shop-premises", "ショップの検証例：どの証明も使わなかった前提", "Shop.PremiseReview", "premises", "dataform"),
    "shop-common": ("dataform", "shop-common", "ショップの検証例：共通の前提と、証明が使った前提", "Shop.CommonReview", "common", "dataform"),
    "shop-changed": ("dataform", "shop-changed", "ショップの検証例：保存の後に SQL が変わった", None, "dataform", "runerror"),
    "shop-stale": ("dataform", "shop-stale", "ショップの検証例：別の対象について保存した結果", None, "counterexample", "dataform"),
    "shop-unconfirmed": ("dataform", "shop-unconfirmed", "ショップの検証例：一致を確認できない保存結果", None, "unconfirmed", None),
    "shop-tree": ("dataform", "shop-tree", "ショップの検証例：目的ツリーと検証結果", None, "tree", "dataform"),
    "shop-contracts": ("contracts", "shop-contracts", "ショップの検証例：外部の処理の契約のもとでの証明", None, "contracts", "contracts"),
    "shop-replies": ("contracts", "shop-replies", "ショップの検証例：外部の処理の答えを仮定した反例", None, "replies", "contracts"),
}
# the final table of a project, where it is not TARGET, and the configuration of its fixture copied over flowtract.toml
TARGETS = {"shop-contracts": "flowtract-fixture.mart.churn_scores", "shop-replies": "flowtract-fixture.mart.review_replies"}
CONFIG = {"shop-replies": "review_replies.toml"}
# what each project shows, for the list of projects (the fictional shop; the situation of its saved result)
ABOUT = {
    "shop-dbt": "dbt でコンパイルした同じ要件体系で、保存した検証結果は現在の検証対象と一致する。架空のショップで、実在のデータや業務は無い。",
    "shop-cx": "保存した検証結果は現在の検証対象と一致し、わざと満たされない命題 X-01 に確認された反例がある（X-02 は前提を明示した命題）。架空のショップで、実在のデータや業務は無い。",
    "shop-cx-moved": "shop-cx の検証結果を保存した後に、反例のある条件の前へ、形式命題の無い条件を 1 件加えた例で、検証結果は現在の検証対象と一致する。架空のショップで、実在のデータや業務は無い。",
    "shop-runerror": "SQL の金額を amount_cents + 1 にした例で、保存した検証結果は一致し、正常実行に原因つきの反例がある。架空のショップで、実在のデータや業務は無い。",
    "shop-premises": "R-01 に、どの証明も使わない前提を明示した例で、保存した検証結果は一致する。架空のショップで、実在のデータや業務は無い。",
    "shop-common": "要件体系の共通の前提（注文のテーブルが在る）をどの証明も使わず、R-01 の命題だけの前提（金額が 0 の注文は無い）を R-01 の証明が使った例で、保存した検証結果は一致する。架空のショップで、実在のデータや業務は無い。",
    "shop-changed": "shop で保存した検証結果を SQL を変えた後の対象と比べた例で、一致しない（再検証が必要）ので、状況は保存時の記録としてだけ示す。架空のショップで、実在のデータや業務は無い。",
    "shop-stale": "別の要件体系（shop-cx）で保存した検証結果を比べた例で、一致しないので状況は示さない。架空のショップで、実在のデータや業務は無い。",
    "shop-unconfirmed": "保存した検証結果をコンパイル済み成果物なしで比べた例で、一致を確認できないので、状況は保存時の記録としてだけ示す。架空のショップで、実在のデータや業務は無い。",
    "shop-tree": "目的・目標・手段を書いた例で、保存した検証結果は一致し、目的ツリーにも証明状況が出る。架空のショップで、実在のデータや業務は無い。",
    "shop-contracts": "機械学習の関数 ML.PREDICT を呼ぶ最終テーブルの例で、証明は、作成者が宣言した契約（入力の 1 行に結果が 1 行あり、失敗しない）のもとで成り立つ。架空のショップで、実在のデータや業務は無い。モデルは存在せず、契約が実際の関数に合うことは確かめていない。",
    "shop-replies": "文章を生成する関数 ML.GENERATE_TEXT を呼ぶ最終テーブルの例で、契約が許す答えを仮定した 2 つの反例（返信が NULL になる、呼び出しが失敗する）がある。架空のショップで、実在のデータや業務は無い。モデルは存在せず、契約が実際の関数に合うことは確かめていない。",
}
# texts of a copied source that are replaced: (the text of the fixture, the text of the copy)
EDITS = {"shop-cx-moved": {"Shop/CounterexampleTest/Requirements.lean": [
    ('              [ { text := "どの行も、金額が 100 以上の整数である。"',
     '              [ { text := "少額の注文は、この表に入れない（検証結果を保存した後に加えた条件）。"\n                  propositions := [] },\n'
     '                { text := "どの行も、金額が 100 以上の整数である。"')]}}
# lines added to the [catalog] table of a project (the module of the purposes, Shop.Tree, is imported by the root module of the
# catalog only and is not in [verify] specification: `docs --results` counts the requirements below the goals of the tree the
# catalog shows, wherever its module is named)
CATALOG_EXTRA = {"shop-tree": ['goals = "Shop.Tree.purposes"']}
# Display samples: artificial catalog data for looking at the page with a failure of processing and with conflicting
# evidence, which a sound run of the product does not produce on the fixture and which a saved result cannot be made to
# say (`docs --results` refuses a saved result whose end contradicts its content). Each is a copy of the real catalog of a
# review project whose `status` member is changed by hand to how Lean gives an abnormal run (no states of proof; the kind
# of end and its text). They are never a result of the product: the title and the description of each say so, the text of
# the end says so, and they go to catalogs and a page of their own, never with the real results.
SAMPLES = {
    "sample-failure": ("technicalAnomaly", "【表示確認用の人工データ】処理の失敗",
                       "実際の検証結果ではない。本物のカタログの終わり方の項目を、処理の失敗（終了コード 5）に手で書き換えた、画面の確認のための人工のデータ。架空のショップで、実在のデータや業務は無い。"),
    "sample-conflict": ("conflictingEvidence", "【表示確認用の人工データ】食い違う証拠",
                        "実際の検証結果ではない。本物のカタログの終わり方の項目を、証拠の食い違い（終了コード 5）に手で書き換えた、画面の確認のための人工のデータ。架空のショップで、実在のデータや業務は無い。"),
    # one condition with propositions in different states, which none of the real results has: the word beside each
    # proposition is compared with its state (scripts/check_viewer.py)
    "sample-states": ("states", "【表示確認用の人工データ】1 つの条件の中で状況の違う命題",
                      "実際の検証結果ではない。本物のカタログの命題の並びと証明の状況を、証明済み・未証明・反例ありが混ざり、正常実行が未証明になるように手で書き換えた、画面の確認のための人工のデータ。架空のショップで、実在のデータや業務は無い。"),
    # columns of the SQL that are not the stated ones, and source texts the generator could not confirm or not find: none
    # of the other catalogs has them
    "sample-columns": ("columns", "【表示確認用の人工データ】SQL の出力の列が仕様と違い、Lean の原文を確認できない",
                       "実際の検証結果ではない。本物の保存結果の出力の列を仕様と違う名前に、原文を確認できた印を確認できない印に、手で書き換えた、画面の確認のための人工のデータ。架空のショップで、実在のデータや業務は無い。"),
    # a result that rests on a contract, with premises of all four origins and a counterexample with assumed answers of
    # external processing that rests on early evaluation: no committed result of the review projects has these together
    "sample-contracts": ("contracts", "【表示確認用の人工データ】外部の処理の契約に頼る結果",
                         "実際の検証結果ではない。本物の保存結果に、外部の処理の契約、実行環境の容量についての前提、仮定した外部の処理の答え、入れ子の型を手で書き加えた、画面の確認のための人工のデータ。架空のショップで、実在のデータや業務は無い。"),
}
# Differences with changed premises, output columns, input schemas and contracts, which the other comparisons do not have. The
# data is what the generator gives for two fictional projects: a review project, and a copy of it in which texts are the older
# ones: (origin, title, about, the older texts, root modules written anew, what is built). See `compared`.
OLDER = {
    "Shop/CommonReview/Requirements.lean": [
        ("commonAssumptions := [``Shop.CommonReview.ordersPresent]", "commonAssumptions := []"),
        ("some orders ∧\n      ∀ order ∈ orders, order[2]? ≠ some (Value.int 0) }", "some orders }"),
        ("売上の集計が、取消された注文や金額の無い注文を含まず", "売上の集計が、取消された注文を含まず"),
        ("purpose := \"有効な注文が欠けると、売上が過小になる。\"", "purpose := \"有効な注文が欠けると困る。\""),
        ("              [ { text := \"どの行も、取消でなく", "              [ { text := \"取消の理由は、集計に使わない。\", propositions := [] },\n                { text := \"どの行も、取消でなく")],
    "Shop/Requirements.lean": [("\"customer_id\"", "\"client_id\"")],
    "Shop/Inputs.lean": [("name := \"country\"", "name := \"region\"")],
}
COMPARED = {
    "sample-difference": ("shop-common", "【表示確認用の人工データ】前提と列が変わった差分",
                          "画面の確認のために、架空の仕様と、その前提・出力の列・スキーマ・条件を手で書き換えた写しとを比べた差分。検証結果は無い。架空のショップで、実在のデータや業務は無い。",
                          OLDER, {"Shop.lean": "import Shop.Inputs\nimport Shop.CommonReview.Requirements\nimport Shop.Words\n"},
                          ["Shop", "Shop.CommonReview.Requirements"]),
    # the requirements are the same on both sides: the only difference is what the project assumes of external processing
    "sample-contract-difference": ("shop-contracts", "【表示確認用の人工データ】外部の処理の契約だけが変わった差分",
                                   "画面の確認のために、架空の仕様と、外部の処理の契約だけを手で書き換えた写しとを比べた差分（1 件は強くなり、1 件は加わり、1 件は無くなった）。検証結果は無い。架空のショップで、実在のデータや業務は無い。",
                                   {"Contracts/Inputs.lean": [
                                       ("  rows := { min := 1, max := some 1 }\n  fails := Clause.never\n", "  rows := { min := 1, max := some 1 }\n"),
                                       ("def replyWriter : Contract where", "def draftWriter : Contract where"),
                                       ("[churnPrediction, textEmbedding, replyWriter]", "[churnPrediction, textEmbedding, draftWriter]")]},
                                   {"Contracts.lean": "import Contracts.Inputs\nimport Contracts.ChurnScores.Requirements\n"},
                                   ["Contracts", "Contracts.ChurnScores.Requirements"]),
}
ARTIFICIAL = "【表示確認用の人工データ。実際の実行の結果ではない】"
# which project's result each saved result is made from
SAVED = {"dataform": "shop", "dbt": "shop-dbt", "counterexample": "shop-cx", "runerror": "shop-runerror", "premises": "shop-premises", "common": "shop-common",
         "unconfirmed": "shop-unconfirmed", "tree": "shop-tree", "contracts": "shop-contracts", "replies": "shop-replies"}


def project_dir(out, name):
    if name == "shop":
        return SHOP / "dataform" / "flowtract"
    return Path(out) / name


def toml_edit(text, ident, title, ns):
    out = []
    for line in text.split("\n"):
        if line.startswith("title = ") and title:
            out.append(f'title = "{title}"')
            out.append(f'id = "{ident}"')
            out.extend(CATALOG_EXTRA.get(ident, []))
            continue
        if line.startswith("about = ") and ident in ABOUT:
            out.append(f'about = "{ABOUT[ident]}"')
            continue
        if ns and line.split(" = ")[0] in ("systems", "evidence", "specification", "proofs", "goals"):
            line = line.replace('"Shop.', f'"{ns}.')
        out.append(line)
    return "\n".join(out)


def edit(file, texts):
    text = file.read_text(encoding="utf-8")
    for old, new in texts:
        if text.count(old) != 1:
            sys.exit(f"review_projects.py: {file.name} has {text.count(old)} places with: {old}")
        text = text.replace(old, new)
    file.write_text(text, encoding="utf-8", newline="\n")


def make(out):
    out = Path(out).resolve()
    if len(out.relative_to(REPO).parts) != 3:
        sys.exit("review_projects.py: <out dir> must lie three levels below the repository root (as testdata/shop/dataform/flowtract)")
    for name, (fixture, ident, title, ns, _, _) in CASES.items():
        if name == "shop":
            continue
        d = out / name
        if d.exists():
            shutil.rmtree(d)
        src = SHOP / fixture / "flowtract"
        shutil.copytree(src, d, ignore=shutil.ignore_patterns(".lake", ".flowtract"))
        if (src / ".lake").is_dir():
            shutil.copytree(src / ".lake", d / ".lake")
        toml = d / "flowtract.toml"
        if name in CONFIG:
            shutil.copyfile(src / CONFIG[name], toml)
        toml.write_text(toml_edit(toml.read_text(encoding="utf-8"), ident, title, ns), encoding="utf-8", newline="\n")
        over = REVIEW / name
        if over.is_dir():
            for f in sorted(over.rglob("*")):
                if f.is_file():
                    t = d / f.relative_to(over)
                    t.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(f, t)
        for file, texts in EDITS.get(name, {}).items():
            edit(d / file, texts)
    graph = json.loads((REAL / "dataform" / "compile.json").read_text(encoding="utf-8"))
    for t in graph["tables"]:
        if t["target"]["name"] == "valid_orders":
            t["query"] = SQL_RUNERROR
    art = out / "artifacts" / "runerror.json"
    art.parent.mkdir(parents=True, exist_ok=True)
    art.write_text(json.dumps(graph, indent=2, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
    for name, (fixture, _, _, ns, _, _) in CASES.items():
        if name != "shop":
            # the root module, which the catalog is made from (`docs` asks lake whether both are up to date), and the
            # modules [verify] names, which the root module of the fixture need not import
            extra = [f"{ns}.Requirements", f"{ns}.Proofs"] if ns else []
            subprocess.run(["lake", "build", "Contracts" if fixture == "contracts" else "Shop", *extra], cwd=out / name, check=True, stdout=subprocess.DEVNULL)


def artifacts(out, which):
    if which == "dataform":
        return ["--framework", "dataform", *AXES, "--compiled", str(REAL / "dataform" / "compile.json")]
    if which == "runerror":
        return ["--framework", "dataform", *AXES, "--compiled", str(Path(out).resolve() / "artifacts" / "runerror.json")]
    if which == "contracts":
        return ["--framework", "dataform", *AXES, "--compiled", str(REAL / "contracts" / "dataform" / "compile.json")]
    if which == "dbt":
        return ["--framework", "dbt", *AXES, "--compiled", str(REAL / "dbt" / "creation"), "--compiled-incremental", str(REAL / "dbt" / "incremental"),
                "--compiled-full-refresh", str(REAL / "dbt" / "full-refresh")]
    return []


def docs(out, catalogs, dev, model, verify, revision):
    for name, (_, _, _, _, results, arts) in CASES.items():
        target = Path(catalogs) / name
        if target.exists():
            shutil.rmtree(target)
        cmd = [dev, "catalog", "--generator", model, "--verifier", verify, "--requirements", str(project_dir(out, name)), "--out", str(target),
               "--results", str(REVIEW / "results" / results), *artifacts(out, arts)]
        if revision:
            cmd += ["--revision", revision]
        p = subprocess.run(cmd, capture_output=True)
        if p.returncode != 0:
            sys.exit(f"docs of {name} ended with {p.returncode}: {p.stdout.decode('utf-8', 'replace')[-600:]}")
        print(name, json.loads((target / "results.json").read_text(encoding="utf-8"))[0]["correspondence"])


def mixed(cat):
    """The states of the sample `sample-states`: R-01 has one condition with a proved, a not proved and a refuted
    proposition, R-02 one with a proved and a not proved one, R-03 stays as it is, and normal
    execution is not proved; the numbers follow from that."""
    reqs = {r["item"]["id"]: r for r in cat["requirements"]}
    target = cat["status"]["targets"][0]
    rows = {r["key"][1]: r for r in target["requirements"]}
    own = {k: (reqs[k]["statements"][0], reqs[k]["item"]["parts"][0]["propositions"][0], rows[k]["conditions"][0]["propositions"][0])
           for k in ("R-01", "R-02", "R-03")}
    none = {"proved": 0, "notProved": 0, "counterexample": 0, "unformalized": 0}
    for k, words, whole in (("R-01", ("proved", "notProved", "counterexample"), "counterexample"), ("R-02", ("notProved", "proved"), "notProved")):
        given = [own[x] for x in [k] + [x for x in own if x != k]][:len(words)]
        part, row = reqs[k]["item"]["parts"][0], rows[k]
        reqs[k]["statements"] = [s for s, _, _ in given]
        part["statements"], part["propositions"] = [s["digest"] for s, _, _ in given], [p for _, p, _ in given]
        row["conditions"][0].update({"status": whole, "propositions": [dict(q, position=i + 1, status=w) for i, ((_, _, q), w) in enumerate(zip(given, words))]})
        row.update({"status": whole, "breakdown": dict(none, **{whole: 1})})
    total = lambda ks: {w: sum(rows[k]["breakdown"][w] for k in ks) for w in none}
    target.update({"headline": "counterexample", "headlineJa": ARTIFICIAL + "条件に反する反例があります", "breakdown": dict(total(own), formalized=0)})
    # the note a proved condition needs then: it speaks of runs that succeed
    normal = rows[target["normalExecutionOf"]]
    normal.update({"status": "notProved", "breakdown": dict(none, notProved=1)})
    for c in normal["conditions"]:
        c.update({"status": "notProved", "propositions": [dict(q, status="notProved") for q in c["propositions"]]})
    target["normalExecution"] = "notProved"
    for r in rows.values():
        r["normalExecution"] = "notProved"
    below = {g: {k[2] for k in ks} for g, ks in cat["goalItems"]}
    parent = {g["id"]: g["parent"] for g in cat["goals"]}
    for g in cat["status"]["goals"]:
        found = set()
        for h, ks in below.items():
            up = h
            while up and up != g["id"]:
                up = parent[up]
            found |= ks if up else set()
        g["breakdown"] = dict(total(found), formalized=0)


def contracted(cat, sr):
    """What a result that rests on a contract has beside the others, in the form the report gives it (all artificial)."""
    res, target = sr["result"], cat["status"]["targets"][0]
    called, idle = "contract:ML.PREDICT with model flowtract-fixture.ml.churn", "contract:ML.GENERATE_TEXT with model flowtract-fixture.ml.writer"
    texts = {"behaves": (ARTIFICIAL + "The external processing behaves as its contract says.", ARTIFICIAL + "外部の処理 ML.PREDICT は、契約に書いたとおりの行数と型の結果を返す。"),
             "count": (ARTIFICIAL + "Every number of rows fits INT64.", ARTIFICIAL + "数えた行数は INT64 に収まる。"),
             "rows": (ARTIFICIAL + "Shown only for empty input tables.", ARTIFICIAL + "前提が、行のある入力テーブルで成り立ちうることは、確認できていません。")}
    sr["textsJa"] = (sr.get("textsJa") or []) + [list(x) for x in texts.values()]
    digest = "sha256:" + "0" * 64
    contract = {"kind": "contract", "origin": "externalContract", "name": called, "callee": {"function": "ML.PREDICT", "model": "flowtract-fixture.ml.churn"},
                "constant": "Shop.Artificial.contracts", "position": 0, "digest": digest, "text": texts["behaves"][0]}
    capacity = {"kind": "executionEnvironment", "origin": "executionEnvironment", "size": "count", "nodes": [res["target"]], "text": texts["count"][0]}
    # a nested type in a declared schema
    schema = next(q for q in res["outsidePremises"] if q["kind"] == "inputSchema")
    schema["columns"].append({"name": "items", "mode": "REPEATED", "params": [], "collation": None, "type": {"kind": "STRUCT", "fields": [
        {"name": "sku", "type": {"kind": "STRING"}, "mode": "REQUIRED"}, {"name": "tags", "type": {"kind": "ARRAY", "element": {"kind": "STRING"}}, "mode": "NULLABLE"}]}})
    res["outsidePremises"] += [contract, capacity]
    res["contracts"] = {"used": [called], "text": ARTIFICIAL, "notCalled": [{"name": idle, "position": 1, "digest": digest}]}
    target["contracts"] = [called]
    # as Lean gives the states of such a result: every state names the contract, and the counts say how many rest on it
    for r in target["requirements"]:
        r["breakdown"]["underContracts"] = r["breakdown"]["proved"]
        for x in [r] + r["conditions"] + [q for c in r["conditions"] for q in c["propositions"]]:
            x["contracts"] = [called]
    for g in cat["status"]["goals"]:
        g["breakdown"]["underContracts"] = g["breakdown"]["proved"]
    # the generator puts each of these premises under the condition of the model it belongs to
    for name, q in (("外部の処理の契約", contract), ("実行環境の容量", capacity)):
        target["modelConditions"].append({"name": name, "textJa": ARTIFICIAL, "known": True, "tables": [], "candidates": [], "sources": [q["text"]]})
    target["headlineJa"] = ARTIFICIAL + target["headlineJa"]
    # the counterexample of the result: answers it assumes, and that it rests on early evaluation
    found = next(e["counterexample"]["content"] for q in res["propositions"] + [res["normalExecution"]] for e in q["evidence"] if e.get("counterexample") and e["counterexample"].get("content"))
    text, whole = {"type": "STRING", "value": "\"JP\" & <b>"}, {"type": "INT64", "value": "1"}
    call = {"node": res["target"], "path": [0], "callee": contract["callee"], "constants": [{"type": "ARRAY", "value": [whole, None]}], "input": [[whole, text]]}
    found["assumedAnswers"] = {"text": ARTIFICIAL, "answers": [
        dict(call, answer={"kind": "rows", "rows": [[{"type": "STRUCT", "value": [whole, text]}, None]]}), dict(call, path=[1], answer={"kind": "failure", "rows": []})]}
    found["days"] = [{"node": res["target"], "day": "2026-01-31"}]
    found["evaluation"] = dict(found.get("evaluation") or {}, reference="earlyEvaluation", text=ARTIFICIAL)
    for q in res["propositions"]:
        for e in q["evidence"]:
            if e.get("accepted"):
                e["witnessRows"] = {"code": "onlyEmptyTables", "text": texts["rows"][0]}


def compared(out, projects, dev, model):
    """The catalogs of COMPARED: `catalog` run on a copy of a review project and on its older form."""
    for name, (origin, title, about, older, roots, wanted) in COMPARED.items():
        now, old = Path(projects) / name, Path(projects) / (name + "-baseline")
        for d in (now, old):
            if d.exists():
                shutil.rmtree(d)
            shutil.copytree(Path(projects) / origin, d)
        toml = now / "flowtract.toml"
        lines = [f'title = "{title}"' if x.startswith("title = ") else f'about = "{about}"' if x.startswith("about = ") else f'id = "{name}"' if x.startswith("id = ") else x
                 for x in toml.read_text(encoding="utf-8").split("\n")]
        toml.write_text("\n".join(lines), encoding="utf-8", newline="\n")
        for file, texts in older.items():
            edit(old / file, texts)
        # only what states the requirements: the proofs of the copy speak about the newer form. The root module names them, so
        # a copy that would not compile with them gets one without them
        for file, text in roots.items():
            for d in ((now, old) if origin == "shop-contracts" else (old,)):
                (d / file).write_text(text, encoding="utf-8", newline="\n")
        for d in (now, old):
            subprocess.run(["lake", "build", *wanted], cwd=d, check=True, stdout=subprocess.DEVNULL)
        target = Path(out) / name
        if target.exists():
            shutil.rmtree(target)
        p = subprocess.run([dev, "catalog", "--generator", model, "--requirements", str(now), "--baseline", str(old), "--baseline-revision", "older", "--out", str(target)],
                           capture_output=True)
        if p.returncode != 0:
            sys.exit(f"the catalog of {name} ended with {p.returncode}: {p.stdout.decode('utf-8', 'replace')[-600:]}")
        cat = json.loads((target / "catalog.json").read_text(encoding="utf-8"))
        cat["project"]["displaySample"] = True
        if cat["contracts"] is None:
            # no project of the repository declares contracts that cannot be read: how the page says it
            cat["contracts"] = {"why": ARTIFICIAL + "契約の定数の値を読み取れません。", "contracts": []}
        (target / "catalog.json").write_text(as_data(cat), encoding="utf-8", newline="\n")
        print(name, "compared")


def unsure(cat, target):
    """One module whose source text is not confirmed, one without a file, and there a declaration whose references were not read."""
    cat["diagnostics"] += [{"kind": "reported", "what": w, "subject": m, "detail": ARTIFICIAL} for w, m in (("source-unconfirmed", "Shop.Requirements"), ("source-missing", "Shop.Tree"))]
    name = f"decl/{next(i for i, m in enumerate(cat['modules']) if m['name'] == 'Shop.Tree')}.json"
    decls = json.loads((target / name).read_text(encoding="utf-8"))
    for d in decls:
        d["source"] = None
    decls[0].update({"dependenciesAvailable": False, "references": []})
    rewrite(cat, target, name, decls)


def as_data(value):
    """JSON as the generator writes it: no character that could end an element of the page (scripts/check_catalog.py)."""
    text = json.dumps(value, ensure_ascii=False)
    for c in "<>&\u2028\u2029":
        text = text.replace(c, f"\\u{ord(c):04x}")
    return text


def rewrite(cat, target, name, value):
    """A part of a catalog with other content: its digest and size in the catalog follow."""
    text = as_data(value)
    (target / name).write_text(text, encoding="utf-8", newline="\n")
    cat["parts"] = [[name, hashlib.sha256(text.encode("utf-8")).hexdigest(), len(text.encode("utf-8"))] if q[0] == name else q for q in cat["parts"]]


def samples(catalogs, out):
    """The display samples: copies of the real catalog of the review project shop-tree in <catalogs> (made by `docs`), each
    with its `status` changed to an abnormal end of the run, written into <out> (a catalogs directory of their own)."""
    for name, (run, title, about) in SAMPLES.items():
        # the counterexample with a cause is the one of shop-runerror
        src = Path(catalogs) / ("shop-runerror" if run == "contracts" else "shop-tree")
        target = Path(out) / name
        if target.exists():
            shutil.rmtree(target)
        shutil.copytree(src, target)
        cat = json.loads((target / "catalog.json").read_text(encoding="utf-8"))
        cat["project"]["id"], cat["project"]["title"], cat["project"]["about"] = name, title, about
        # the list of projects of the page carries this marker, and the page says on its first screen that it is artificial
        cat["project"]["displaySample"] = True
        if run == "states":
            mixed(cat)
            (target / "catalog.json").write_text(as_data(cat), encoding="utf-8", newline="\n")
            print(name, run)
            continue
        if run == "contracts":
            res = json.loads((target / "results.json").read_text(encoding="utf-8"))
            contracted(cat, res[0])
            rewrite(cat, target, "results.json", res)
            (target / "catalog.json").write_text(as_data(cat), encoding="utf-8", newline="\n")
            print(name, run)
            continue
        if run == "columns":
            cat["status"]["targets"][0].update({"headline": "columnsDiffer", "headlineJa": ARTIFICIAL + "SQL の出力の列が、仕様の述べる出力の列と一致しません"})
            unsure(cat, target)
        for t in [] if run == "columns" else cat["status"]["targets"]:
            # as Lean gives a run that did not end normally: no states of proof, the kind of end and its text
            t.update({"headline": "abnormal", "headlineJa": ARTIFICIAL + ("証拠が互いに矛盾しています" if run == "conflictingEvidence" else "検証は処理の失敗で終わりました"), "breakdown": None, "changes": [],
                      "run": run, "runText": ARTIFICIAL, "runTextJa": ARTIFICIAL + "終わり方の種類だけを、画面の確認のために書き換えた。",
                      "normalExecution": None, "requirements": [], "recorded": None, "incomplete": None})
        # the saved result as the page shows it: the same change of the end (the part's digest and size are written again)
        res = json.loads((target / "results.json").read_text(encoding="utf-8"))
        for r in res:
            if run == "columns":
                cols = r["result"]["outputColumns"]
                cols["sql"][1]["name"] = "client_id"
                cols.update({"agree": False, "differences": [{"position": 1, "stated": cols["stated"][1], "sql": cols["sql"][1]}]})
                r["result"].update({"established": False, "exit": 1, "reason": {"code": "artificialSample"}, "message": ARTIFICIAL + r["result"].get("message", "")})
                continue
            r["result"].update({"established": False, "exit": 5, "reason": {"code": "evidenceConsistent" if run == "conflictingEvidence" else "artificialSample"},
                                "message": ARTIFICIAL + r["result"].get("message", "")})
            if run == "conflictingEvidence":
                # which evidence conflicted, as a report of such a run lists it: the first proposition gets the reason and,
                # beside its accepted proof, a confirmed counterexample candidate (both artificial: no run produced them)
                q = r["result"]["propositions"][0]
                q.update({"result": "notProved", "reasons": [{"code": "conflictingEvidence", "text": "the evidence for this proposition contradicts itself"}]})
                q["evidence"] = q["evidence"][:1] + [{"proposition": q["id"], "kind": q["kind"], "proof": ARTIFICIAL + "Shop.Artificial.counterexample_refutes",
                                                     "role": "counterexampleCandidate", "accepted": None,
                                                     "counterexample": {"data": ARTIFICIAL + "Shop.Artificial.counterexample", "confirmed": True}}]
        rewrite(cat, target, "results.json", res)
        for g in [] if run == "columns" else cat["status"]["goals"]:
            # without a state a condition is counted only as formalized or not (Status.goalBreakdown)
            g["breakdown"] = dict(next(b for i, b in cat["conditionCounts"]["goals"] if i == g["id"]))
        (target / "catalog.json").write_text(as_data(cat), encoding="utf-8", newline="\n")
        print(name, run)


def tidy(directory):
    """`instruct` also writes the work package and the instructions; the review projects keep only the goals module
    (a saved result identifies every source file of the project, so the projects of `make` must have the same files)."""
    for f in ("FLOWTRACT-INSTRUCTIONS.md", "flowtract-work-package.json"):
        if (directory / f).exists():
            (directory / f).unlink()


def save(out, dev, model, verify, bundle):
    sys.path.insert(0, str(REPO / "scripts"))
    import check_counterexample as cx  # the same Lean text of counterexamples as the product check writes
    d = Path(out) / "shop-runerror"
    run = [dev, "instruct", "--verifier", verify, "--generator", model, "--analyzer-bundle", bundle, "--task", "prove",
           *artifacts(out, "runerror"), "--project", str(d), "--target", TARGET, "--out", str(d / "Shop"), "--overwrite", "yes"]
    subprocess.run(run, check=True, stdout=subprocess.DEVNULL)
    tidy(d / "Shop")
    top = 9223372036854775807
    row = [cx.i(1), cx.i(10), cx.i(top), cx.F]
    stated = cx.cause(2, row)
    body = (cx.data("boundAmount", [row], None, "The computed amount is outside INT64 for this order.", stated)
            + "\ntheorem boundAmount_refutes : runRefutes Shop.Goals.model [] [] boundAmount :=\n  " + cx.RUN_COMPUTED + "\n")
    text = cx.proofs_module("Shop", body, [cx.item("Shop", cx.RUN_ID, "boundAmount", kind=cx.RUN_KIND)])
    for f in ("Shop/Goals.lean", "Shop/Proofs.lean"):
        if f.endswith("Proofs.lean"):
            (d / f).write_text(text, encoding="utf-8", newline="\n")
        t = REVIEW / "shop-runerror" / f
        t.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(d / f, t)
    subprocess.run(["lake", "build"], cwd=d, check=True, stdout=subprocess.DEVNULL)
    # the generated goals modules of the variants with stated assumptions (their proofs are committed by hand)
    for name, sub in (("shop-premises", "PremiseReview"), ("shop-common", "CommonReview")):
        d = Path(out) / name
        subprocess.run([dev, "instruct", "--verifier", verify, "--generator", model, "--analyzer-bundle", bundle, "--task", "prove", *artifacts(out, "dataform"),
                        "--project", str(d), "--target", TARGET, "--out", str(d / "Shop" / sub), "--overwrite", "yes"], check=True, stdout=subprocess.DEVNULL)
        tidy(d / "Shop" / sub)
        shutil.copyfile(d / "Shop" / sub / "Goals.lean", REVIEW / name / "Shop" / sub / "Goals.lean")
        subprocess.run(["lake", "build", f"Shop.{sub}.Proofs"], cwd=d, check=True, stdout=subprocess.DEVNULL)
    for results, name in SAVED.items():
        target = REVIEW / "results" / results
        if target.exists():
            shutil.rmtree(target)
        target.mkdir(parents=True)
        arts = CASES[name][5] or "dataform"
        p = subprocess.run([dev, "verify", "--verifier", verify, "--generator", model, "--analyzer-bundle", bundle, *artifacts(out, arts),
                            "--project", str(project_dir(out, name)), "--target", TARGETS.get(name, TARGET), "--save-result", str(target)], capture_output=True)
        print(results, "verify ended with", p.returncode)


def main(argv):
    if not argv:
        print(__doc__)
        return 2
    # executables and directories named relative to the current directory
    argv = [argv[0]] + [str(Path(a).resolve()) if not a.startswith("--") and Path(a).exists() else a for a in argv[1:]]
    if argv[0] == "make" and len(argv) == 2:
        make(argv[1])
    elif argv[0] == "docs" and len(argv) in (6, 8):
        docs(argv[1], argv[2], argv[3], argv[4], argv[5], argv[7] if len(argv) == 8 else None)
    elif argv[0] == "samples" and len(argv) == 6:
        samples(argv[1], argv[2])
        compared(*argv[2:])
    elif argv[0] == "save" and len(argv) == 6:
        save(*argv[1:])
    else:
        print(__doc__)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
