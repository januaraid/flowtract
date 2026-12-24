import Principles.Checks.Proofs

/-!
# Principles.Checks.Table — the parts of this repository and its checks

The one place that says which checks exist, what each reads, when it is asked for, on which systems,
and how its result is read. `scripts/checks.py` runs from it. `scripts/checks.py self` says
which files belong to no part, which patterns and modules name nothing, and which scripts of a check
it is not said to read. That `uses` names every dependency is read, not checked.
What each check is kept for in detail, and which theorems stand beside it: docs/check-inventory.md.
-/

namespace Principles.Checks

/-- The programs take their modules by `roots`. `Generator.Formal` is not followed: it embeds a hash
of every compiled module of the specification, by which a run refuses another formal package; what
the checks of a program see does not depend on the values of these hashes. In the same way `shell`
does not contain the page (`page`), which only `docs-site` writes out. -/
def parts : List Part :=
  [ { id := "lean", paths := ["formal/lean-toolchain", "formal/lakefile.toml", "formal/lake-manifest.json"] },
    { id := "spec", paths := ["formal/Flowtract/", "formal/Flowtract.lean"], uses := ["lean"] },
    { id := "spec-audit", paths := ["formal/scripts/", "scripts/check_viewer_module.py"], uses := ["lean", "spec"] },
    { id := "read-program", roots := ["Reader.Main"], uses := ["lean"] },
    { id := "translate-program", roots := ["Translator.Main"], uses := ["lean"] },
    { id := "verify-program", roots := ["Verifier.Main"], uses := ["lean"] },
    { id := "model-program", roots := ["Generator.Main", "ReadingsMain"], paths := ["formal/flowtract.toml"], uses := ["lean"] },
    { id := "viewer-program", roots := ["ViewerMain"], uses := ["lean"] },
    { id := "shell", paths := ["crates/flowtract-cli/", "crates/flowtract-core/src/", "crates/flowtract-core/Cargo.toml",
        "crates/flowtract-analyzer/",
        "crates/flowtract-analyzer-compile-tests/", "Cargo.toml", "Cargo.lock", "rust-toolchain.toml"] },
    { id := "page", paths := ["crates/flowtract-core/assets/", "viewer/"], uses := ["lean", "viewer-program"] },
    { id := "analyzer", paths := ["analyzer/"] },
    { id := "shop", paths := ["testdata/shop/dataform/", "testdata/shop/dbt/", "testdata/shop/artifacts/",
        "testdata/shop/contracts/", "testdata/shop/tools/", "testdata/shop/README.md", "testdata/shop/.git*"] },
    { id := "shop-mathlib", paths := ["testdata/shop/mathlib-example/"], uses := ["shop"] },
    { id := "shop-review", paths := ["testdata/shop/review/", "scripts/review_projects.py"], uses := ["shop"] },
    { id := "samples", paths := ["samples/"] },
    { id := "principles", paths := ["principles/Principles/", "principles/Principles.lean", "principles/scripts/verify.sh",
        "principles/scripts/Audit.lean", "principles/lakefile.toml", "principles/lake-manifest.json",
        "principles/lean-toolchain", "principles/flowtract.toml", "principles/Decide.lean", "principles/Checks.lean",
        "principles/scripts/decide.py", "principles/scripts/decide_cases.py"], uses := ["lean", "spec"] },
    { id := "decisions", paths := ["principles/decisions/"] },
    { id := "corpus", paths := ["research/googlesql-analyzer/corpus/", "research/googlesql-full/inventory/"] },
    { id := "readback", paths := ["research/readback/"] },
    { id := "release-tools", paths := ["scripts/release_*", "scripts/lean_package_tag.py", "distribution/", "LICENSE",
        "NOTICE", "CHANGELOG.md", "skills/", "docs/verify-guide.md", "docs/translate-guide.md", "docs/assess-guide.md",
        ".github/workflows/release.yml"] },
    { id := "check-common", paths := ["scripts/check_verify.py", "scripts/check_sections.py"], uses := ["check-translate"] },
    { id := "check-scripts", paths := ["scripts/checks.py", ".gitignore", ".github/workflows/product.yml", ".github/workflows/analyzer.yml",
        ".github/workflows/analyzer-module.yml", ".github/workflows/catalog.yml", "docs/check-inventory.md"] },
    { id := "check-read", paths := ["scripts/check_sections.py", "scripts/check_read.py"] },
    { id := "check-translate", paths := ["scripts/check_sections.py", "scripts/check_translate.py"] },
    { id := "check-corpus", paths := ["scripts/check_sections.py", "scripts/check_translate_corpus.py", "scripts/translate-corpus-cases.txt"] },
    { id := "check-assess", paths := ["scripts/check_sections.py", "scripts/check_assess.py"] },
    { id := "check-counterexample", paths := ["scripts/check_counterexample.py"] },
    { id := "check-saved", paths := ["scripts/check_saved_results.py"] },
    { id := "check-mathlib", paths := ["scripts/check_verify_mathlib.py"] },
    { id := "check-page", paths := ["scripts/check_catalog.py", "scripts/check_viewer*.py", "scripts/viewer_*",
        "scripts/make_catalog.py", "scripts/check_sections.py", "scripts/condition_evaluation.py"] },
    { id := "check-agreement", paths := ["scripts/check_sections.py", "scripts/check_agreement.py"] },
    { id := "check-generator", paths := ["scripts/check_sections.py", "scripts/check_generator_work.py"] },
    { id := "check-binary", paths := ["scripts/check_sections.py", "scripts/check_no_*", "scripts/check_lean_programs.py"] },
    { id := "documents", paths := ["docs/", "README.md", "CLAUDE.md", ".github/ISSUE_TEMPLATE/", ".gitignore", ".gitattributes", "evidence/"],
      unread := "文章。機械的な検査の対象ではなく、独立レビューと人が読む。" },
    { id := "studies", paths := ["research/", "prototype/"],
      unread := "過去の調査と試作の記録。製品も検査も読まない（corpus と readback を除く。catalog.yml は、公開中の試作の頁を prototype/ から作り直す）。" } ]

private def programs := ["lean", "read-program", "translate-program", "verify-program", "shell", "analyzer", "shop"]
private def passed := "CHECK PASSED"
private def count := "(\\d+) checks"

def checks : List Check :=
  [ { id := "spec", confirms := "仕様がすべて組み上がり、抜け道・許していない公理・足りない定理が無いこと",
      reads := ["spec", "spec-audit", "page"], stages := [.work, .push, .phase, .release], least := 1000
      command := "bash formal/scripts/verify.sh commit"
      counted := "theorems: (\\d+)", ended := "VERIFY commit: PASS" },
    { id := "spec-replay", confirms := "証明を、作ったときと独立な 2 つの検査器が受け入れること",
      reads := ["spec", "spec-audit"], stages := [.push, .phase, .release], least := 10000
      command := "bash formal/scripts/verify.sh phase"
      counted := "Checked (\\d+) declarations", ended := "VERIFY phase: PASS" },
    { id := "principles", confirms := "判断と検査の規則の証明が通り、どの条件も分類されていること",
      reads := ["principles"], stages := [.work, .push, .phase], least := 90
      command := "bash principles/scripts/verify.sh"
      counted := "conditions: (\\d+)", ended := "VERIFY principles: PASS" },
    { id := "checks", confirms := "この表が挙げるファイルとスクリプトが、実際のものに合い、検査の道具が失敗を記録に届けること",
      reads := ["check-scripts", "principles", "spec", "read-program", "translate-program", "verify-program", "model-program",
        "viewer-program"], stages := [.work, .push, .phase], least := 100
      command := "python scripts/checks.py self", counted := count, ended := passed },
    { id := "decisions", confirms := "この工程の判断事項が、すべて判定を受け、記録の無い変化が残っていないこと",
      -- every change can need a matter, so a pass holds for no other content of the repository
      reads := parts.map (·.id), stages := [.push, .phase], least := 1
      command := "python principles/scripts/decide.py --current"
      counted := "全 (\\d+) 件", ended := "全事項を判定した" },
    { id := "rust", confirms := "ファイル・JSON・起動・資源の制限など、証明の無い Rust の部分",
      -- one test reads the sources of the Lean programs, others the real compiled artifacts
      reads := ["shell", "page", "analyzer", "spec", "read-program", "translate-program", "verify-program", "model-program", "shop"], stages := [.work, .push, .pushed, .phase, .release], systems := .each, least := 35
      command := "cargo test --release --locked", counted := "test result: ok\\. (\\d+) passed", ended := "test result: ok[^\\n]*\\s*$" },
    { id := "read", confirms := "実際の成果物の読み取りが、ファイルから出力まで変わらずに届くこと",
      reads := ["check-read", "lean", "read-program", "shell", "shop"], stages := [.work, .push, .pushed, .phase, .release]
      systems := .each, least := 690, command := "python scripts/check_read.py {dev} {read} testdata/shop", counted := count, ended := passed },
    { id := "translate", confirms := "SQL の変換が、解析器・Lean・Rust を通って届くこと",
      reads := ["check-translate", "lean", "read-program", "translate-program", "model-program", "shell", "analyzer", "shop"]
      stages := [.push, .pushed, .phase, .release], systems := .each, least := 300, command := "python scripts/check_translate.py {dev} {translate} {model} {bundle} testdata/shop --jobs {light}", counted := count, ended := passed },
    { id := "corpus", confirms := "解析器の実際の答えと、壊した答えを、読み取りの部分が正しく扱うこと",
      reads := ["check-corpus", "lean", "translate-program", "shell", "analyzer", "shop", "corpus"]
      stages := [.push, .phase, .release], least := 500, command := "python scripts/check_translate_corpus.py {dev} {translate} {model} {bundle} testdata/shop --jobs {heavy}", counted := count, ended := passed },
    { id := "assess", confirms := "適用診断が、変換と同じ答えを出し、秘密を要約に出さないこと",
      reads := ["check-assess", "corpus"] ++ programs, stages := [.push, .pushed, .phase, .release], systems := .each
      least := 360, command := "python scripts/check_assess.py {dev} {translate} {model} testdata/shop", counted := count, ended := "CHECK PASSED|, 0 failed" },
    { id := "verify", confirms := "検証の経路の全体: 差し替え・古い結果・中断・資源の制限・各 OS のファイルの扱い",
      reads := ["check-common", "model-program"] ++ programs, stages := [.push, .pushed, .phase, .release], systems := .one
      least := 1300, command := "python scripts/check_verify.py {dev} {verify} {model} {bundle} testdata/shop --jobs {heavy}", counted := count, ended := passed },
    -- The least number is for the checks without repetition: every program the sections are divided among makes the
    -- four closing checks again, so that Windows (29 programs) counts 1164 and macOS (2 programs) 1078 for the same sections.
    { id := "verify-os", confirms := "検証の経路のうち、OS によって結果が変わりうる部分",
      reads := ["check-common", "model-program"] ++ programs, stages := [.push, .pushed, .phase, .release], systems := .each
      least := 1050, command := "python scripts/check_verify.py {dev} {verify} {model} {bundle} testdata/shop --jobs {heavy} --os-only", counted := count, ended := passed, within := "verify" },
    { id := "counterexample", confirms := "反例の確認が、仕様の定めたとおりに利用者まで届くこと",
      reads := ["check-common", "check-counterexample", "model-program"] ++ programs, stages := [.push, .pushed, .phase, .release]
      systems := .one, least := 425, command := "python scripts/check_counterexample.py {dev} {verify} {model} {bundle} testdata/shop --jobs {heavy}", counted := count, ended := passed },
    { id := "counterexample-os", confirms := "反例の確認のうち、OS によって結果が変わりうる部分",
      reads := ["check-common", "check-counterexample", "model-program"] ++ programs, stages := [.push, .pushed, .phase, .release]
      systems := .each, least := 120, command := "python scripts/check_counterexample.py {dev} {verify} {model} {bundle} testdata/shop --jobs {heavy} --os-only", counted := count, ended := passed, within := "counterexample" },
    { id := "saved-results", confirms := "保存した検証結果の書き込みと照合",
      reads := ["check-common", "check-saved", "check-page", "model-program", "page"] ++ programs, stages := [.push, .pushed, .phase, .release]
      systems := .one, least := 310, command := "python scripts/check_saved_results.py {dev} {verify} {model} {bundle} testdata/shop --jobs {heavy}", counted := count, ended := passed },
    { id := "saved-results-os", confirms := "保存した結果の扱いのうち、OS によって結果が変わりうる部分",
      reads := ["check-common", "check-saved", "check-page", "model-program", "page"] ++ programs, stages := [.push, .pushed, .phase, .release]
      systems := .each, least := 190, command := "python scripts/check_saved_results.py {dev} {verify} {model} {bundle} testdata/shop --jobs {heavy} --os-only", counted := count, ended := passed, within := "saved-results" },
    { id := "mathlib", confirms := "外部の Lean パッケージを使う証明を検証できること",
      reads := ["check-common", "check-mathlib", "model-program", "shop-mathlib"] ++ programs, stages := [.phase, .release]
      least := 10, command := "python scripts/check_verify_mathlib.py {dev} {verify} {model} {bundle} testdata/shop", counted := count, ended := passed },
    { id := "generator", confirms := "カタログの生成の手間が、入力の大きさに見合うこと",
      reads := ["check-generator", "model-program", "readback"], stages := [.push, .phase], least := 1
      command := "python scripts/check_generator_work.py {model}", counted := count, ended := passed },
    { id := "catalog", confirms := "全プロジェクトの頁が組み上がり、読み下しに名前の欠けが無く、実際のブラウザーで描いて操作できること",
      reads := ["check-page", "spec", "page", "model-program", "verify-program", "shell", "shop", "shop-review", "samples", "principles"]
      stages := [.push, .pushed, .phase], least := 300000
      command := "python scripts/check_viewer_module.py identity && python scripts/make_catalog.py --out out/catalog --fresh --times 2 --check"
      counted := count, ended := "PAGES CHECKED" },
    { id := "binary", confirms := "実行ファイルに、作った機械のパス・コンパイラ・通信の命令・Lean に付く部品が無いこと",
      reads := ["check-binary", "shell", "page", "analyzer", "spec", "read-program", "translate-program", "verify-program", "model-program"]
      stages := [.push, .pushed, .phase, .release], systems := .each, least := 4
      command := "python scripts/check_no_local_paths.py {cli} {dev} && python scripts/check_no_compiler.py {cli} {dev} && python scripts/check_no_network.py && python scripts/check_lean_programs.py {read} {translate} {verify} {model}"
      counted := count, ended := passed },
    { id := "agreement", confirms := "対応する OS のあいだで、製品の答えがバイト単位で同じであること"
      reads := ["check-agreement", "check-common", "check-counterexample", "check-saved", "check-page", "page", "model-program"] ++ programs
      stages := [.pushed, .phase, .release], least := 22
      command := "python scripts/check_agreement.py out/answers", runBy := ".github/workflows/product.yml", counted := count, ended := passed },
    { id := "release", confirms := "配布物の中身・ライセンス・利用者の導入",
      reads := ["release-tools", "samples"] ++ programs, stages := [.release], systems := .each
      least := 1, command := "", runBy := ".github/workflows/release.yml", counted := count, ended := passed } ]

/-- Checks that only a workflow makes and that leave no record: a stage says nothing about them, and
`scripts/checks.py status` names them. -/
def outside : List (String × String) :=
  [ ("analyzer.yml", "解析器の部品を元から作り直すと同じバイト列になること、3 つの OS での自己検査。解析器の入力が変わったときに動く"),
    ("catalog.yml", "画面の部品を元から作り直すと同じバイト列になること、2 つの試作の頁"),
    ("product.yml", "実行時にコンパイラを使う試験（flowtract-analyzer-compile-tests）、検査がコンパイラを見つけられることの確認、Windows の実行ファイルが読み込むライブラリ") ]

def table : Table := ⟨parts, checks⟩

/-- 題名: 部分の依存先は、依存先の依存先まで書かれている -/
theorem table_is_closed : table.closed = true := by decide +kernel

/-- 題名: 検査が読む部分は、どれも表にある -/
theorem checks_read_known_parts :
    (checks.all fun c => c.reads.all fun r => parts.any (·.id == r)) = true := by decide +kernel

/-- 題名: どの部分も、どれかの検査が読むか、読まない理由が書かれている -/
theorem every_part_is_read_or_explained :
    (parts.all fun p => !p.unread.isEmpty || checks.any fun c => (table.subject c).contains p.id) = true := by
  decide +kernel

/-- 題名: 検査の対象が空では合格にならず、どの検査も、工程の完了か公開の前に求められる -/
theorem checks_are_not_empty :
    (checks.all fun c => decide (0 < c.least) && (c.stages.contains .phase || c.stages.contains .release)) = true := by
  decide +kernel

/-- 題名: 別の検査の一部として合格を記録する検査は、その検査と同じ部分を読み、同じ段階で求められる -/
theorem within_reads_the_same :
    (checks.all fun c => c.within.isEmpty || checks.any fun d => d.id == c.within && d.within.isEmpty
      && d.reads == c.reads && d.stages == c.stages) = true := by decide +kernel

/-- 題名: 部分と検査の名前は、重ならない -/
theorem ids_differ : (parts.map (·.id)).Nodup ∧ (checks.map (·.id)).Nodup := by decide +kernel

end Principles.Checks
