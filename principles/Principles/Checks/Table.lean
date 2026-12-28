import Principles.Checks.Proofs

/-!
# Principles.Checks.Table — the parts of this repository and its checks

The one place that says which checks exist, which contract each looks at, what can break that
contract, and on which systems. `scripts/checks.py` runs from it; `scripts/checks.py self` says
which files belong to no part and which patterns name nothing. That `reads` names everything that can
break a contract is read, not checked.
What became of the tests of the time before: Principles.Checks.Removed. In words: docs/check-inventory.md.
-/

namespace Principles.Checks

/-- A file may belong to several parts: `shell` is all Rust, and `area` the files of it that keep
the build area. -/
def parts : List Part :=
  [ { id := "lean", paths := ["formal/lean-toolchain", "formal/lakefile.toml", "formal/lake-manifest.json"] },
    { id := "spec", paths := ["formal/Flowtract/", "formal/Flowtract.lean", "formal/scripts/"], uses := ["lean"] },
    { id := "shell", paths := ["crates/flowtract-cli/", "crates/flowtract-core/src/", "crates/flowtract-core/Cargo.toml",
        "crates/flowtract-analyzer/", "crates/flowtract-analyzer-compile-tests/", "Cargo.toml", "Cargo.lock", "rust-toolchain.toml"] },
    { id := "user-files", paths := ["crates/flowtract-cli/src/setup.rs", "crates/flowtract-cli/src/provision.rs",
        "crates/flowtract-cli/src/toolchain.rs"], uses := ["transport"] },
    { id := "area", paths := ["crates/flowtract-cli/src/area.rs", "crates/flowtract-cli/src/claim.rs", "crates/flowtract-cli/src/output.rs",
        "crates/flowtract-cli/src/packages.rs", "crates/flowtract-cli/src/places.rs", "crates/flowtract-cli/src/stamp.rs",
        "crates/flowtract-cli/src/workspace.rs", "formal/Verifier/Project.lean", "formal/Verifier/Judge.lean"] },
    -- the files the list `ALLOWED` of packages.rs names; the crates it names are in `shell`
    { id := "lake-texts", paths := ["formal/Verifier/Instructions.lean", "formal/Verifier/Authoring.lean", "formal/Flowtract/Verify/Render.lean",
        "formal/Flowtract/Verify/ReportJa.lean", "formal/Flowtract/Traceability.lean"] },
    { id := "processes", paths := ["crates/flowtract-cli/src/bounded.rs", "crates/flowtract-cli/src/toolchain.rs"] },
    -- what every shell program and every Lean program beside it hands its data through
    { id := "transport", paths := ["crates/flowtract-core/src/value.rs", "crates/flowtract-core/src/sha256.rs", "crates/flowtract-cli/src/main.rs",
        "crates/flowtract-cli/src/lib.rs"] },
    -- what reads a user's Lean project: shared by the verifier, the translator and the generator
    { id := "loading", paths := [
        "formal/Generator/Budget.lean", "formal/Generator/Contracts.lean", "formal/Generator/Describe.lean", "formal/Generator/Formal.lean",
        "formal/Generator/Literal.lean", "formal/Generator/Read.lean", "formal/Generator/Schemas.lean", "formal/Generator/Sha256.lean", "formal/Generator/Types.lean",
        "formal/Verifier/Closure.lean"] },
    { id := "verifier", paths := ["formal/Verifier/", "crates/flowtract-cli/src/verify.rs"], uses := ["transport", "loading"] },
    { id := "saving", paths := ["formal/Verifier/SavedResults.lean", "formal/Verifier/Acceptance.lean", "formal/Verifier/Terms.lean", "crates/flowtract-cli/src/saved.rs", "crates/flowtract-cli/src/stamp.rs",
        "crates/flowtract-core/src/catalog.rs"], uses := ["transport", "loading"] },
    { id := "reader", paths := ["formal/Reader/", "crates/flowtract-cli/src/read.rs", "crates/flowtract-core/src/read.rs"],
      uses := ["transport"] },
    { id := "translator", paths := ["formal/Translator/Main.lean", "formal/Translator/Transport.lean", "crates/flowtract-cli/src/translate.rs",
        "crates/flowtract-analyzer/src/lib.rs", "crates/flowtract-analyzer/src/inspect.rs"], uses := ["transport", "loading"] },
    { id := "assessor", paths := ["formal/Translator/Assess.lean", "crates/flowtract-cli/src/assess.rs"], uses := ["transport", "loading"] },
    { id := "generator", paths := ["formal/Generator/", "formal/ReadingsMain.lean", "formal/flowtract.toml"], uses := ["transport", "loading"] },
    { id := "page", paths := ["crates/flowtract-core/assets/", "crates/flowtract-core/src/site.rs", "crates/flowtract-core/src/gzip.rs", "viewer/",
        "formal/ViewerMain.lean"], uses := ["lean"] },
    { id := "screen", paths := ["formal/Flowtract/Viewer/", "crates/flowtract-core/assets/style.css"] },
    { id := "linked", paths := ["Cargo.toml", "Cargo.lock", "rust-toolchain.toml", "crates/flowtract-analyzer/build.rs", "crates/flowtract-analyzer/Cargo.toml"],
      uses := ["lean"] },
    { id := "embedding", paths := ["crates/flowtract-analyzer/", "crates/flowtract-analyzer-compile-tests/"] },
    { id := "analyzer", paths := ["analyzer/"] },
    { id := "principles", paths := ["principles/Principles/", "principles/Principles.lean", "principles/scripts/verify.sh",
        "principles/scripts/Audit.lean", "principles/lakefile.toml", "principles/lake-manifest.json",
        "principles/lean-toolchain", "principles/flowtract.toml", "principles/Decide.lean", "principles/Checks.lean",
        "principles/scripts/decide.py", "principles/scripts/decide_cases.py"], uses := ["lean"] },
    { id := "decisions", paths := ["principles/decisions/"] },
    { id := "release-tools", paths := ["scripts/release_*", "scripts/lean_package_tag.py", "distribution/", "install.sh", "install.ps1", "LICENSE",
        "NOTICE", "CHANGELOG.md", "skills/", ".github/workflows/release.yml"] },
    { id := "examples", paths := ["testdata/", "samples/", "research/", "prototype/", "evidence/"],
      unread := "検査に渡す入力の例と、過去の調査の記録。変わっても、製品の保証は変わらない。" },
    { id := "check-tools", paths := ["scripts/", ".github/workflows/", ".gitignore"],
      unread := "検査と作成の道具。変わっても、製品の保証は変わらない。表との対応と、失敗が記録に届くことは scripts/checks.py self が見る。" },
    { id := "documents", paths := ["docs/", "README.md", "CLAUDE.md", ".github/ISSUE_TEMPLATE/", ".gitattributes"],
      unread := "文章。機械的な検査の対象ではなく、独立レビューと人が読む。" } ]

private def passed := "CHECK PASSED"
private def count := "(\\d+) checks"
private def verify := "python scripts/check_verify.py {dev} {verify} {model} {bundle} testdata/shop --jobs {heavy} --only "

def checks : List Check :=
  [ { id := "spec", kind := .proof, contract := "仕様がすべて組み上がり、抜け道・許していない公理・足りない定理が無い"
      reads := ["spec", "page"], stages := [.work, .phase, .release]
      command := "bash formal/scripts/verify.sh commit"
      counted := "theorems: (\\d+)", ended := "VERIFY commit: PASS" },
    { id := "spec-replay", kind := .proof, contract := "証明を、作ったときと独立な 2 つの検査器が受け入れる"
      reads := ["spec"], stages := [.phase, .release]
      command := "bash formal/scripts/verify.sh phase"
      counted := "Checked (\\d+) declarations", ended := "VERIFY phase: PASS" },
    { id := "principles", kind := .proof, contract := "判断と検査の規則の証明が通り、どの条件も分類され、検査の表が実際のファイルに合う"
      reads := ["principles"], stages := [.work, .phase]
      command := "bash principles/scripts/verify.sh && python scripts/checks.py self"
      counted := "conditions: (\\d+)", ended := passed },
    { id := "decisions", kind := .proof, contract := "この工程の判断事項が、すべて判定を受けている"
      reads := ["decisions", "principles"], stages := [.phase]
      command := "python principles/scripts/decide.py --current"
      counted := "全 (\\d+) 件", ended := "全事項を判定した" },

    { id := "rust", kind := .contract, contract := "Rust の各部品が、その部品だけの約束を守る（厳密な JSON、SHA-256、置き場所の比較、解析器の呼び出し、時間の上限）"
      reads := ["shell"], stages := [.work, .phase], systems := .each
      command := "cargo test --release --locked", counted := "test result: ok\\. (\\d+) passed", ended := "test result: ok[^\\n]*\\s*$" },
    { id := "lake-texts", kind := .contract, contract := "lake の使い方を言う文が、Rust の側の一覧のとおりである。一覧にある文が、Lean の側で変わったり消えたりしていない"
      reads := ["lake-texts"], stages := [.work, .phase]
      command := "cargo test --locked -p flowtract-cli --lib no_other_text_sends_the_user_to_lake", counted := "test result: ok\\. (\\d+) passed", ended := "test result: ok[^\\n]*\\s*$" },
    { id := "embedding", kind := .contract, contract := "埋め込んだ解析器の機械語が、同じ設定で作ったものでなければ断る。そのために、実行時にコンパイラを使う試験を、製品の外で動かす"
      reads := ["embedding", "linked"], stages := [.phase]
      command := "cargo test --release --locked --manifest-path crates/flowtract-analyzer-compile-tests/Cargo.toml --target-dir target/compile-tests"
      counted := "test result: ok\\. (\\d+) passed", ended := "test result: ok[^\\n]*\\s*$" },
    { id := "area", kind := .contract
      contract := "ビルド領域: 検証するのは、いまのソースから作ったものだけである。利用者のファイルを変えない。中断と同時の実行で壊れない。読む場所へ書かない"
      reads := ["area", "lean"], stages := [.phase], systems := .each
      command := verify ++ "compiled-replaced,left-over,race,identity,cache,edited,read-file,package-read-file,packages,git-packages,formal-package,package-places,named-paths,lakefile,layouts,build-time-code,removal,output-places,users-build,concurrent,interrupted,signals"
      counted := count, ended := passed },
    { id := "processes", kind := .contract, contract := "起動したプログラムを上限で止め、残さない。ツールチェーンが無いときは、そう言って終わる"
      reads := ["processes"], stages := [.phase], systems := .each
      command := verify ++ "memory,without-toolchain", counted := count, ended := passed },
    { id := "user-files", kind := .contract
      contract := "init と upgrade は、利用者の書いたものを置き換えない。setup は、自分のものと分かる場所だけを消し、決めた SHA-256 と違う書庫を展開しない"
      reads := ["user-files"], stages := [.phase], systems := .each
      command := "python scripts/check_setup.py {dev} {translate}", counted := count, ended := passed },
    { id := "evidence", kind := .contract
      contract := "カーネルに尋ねて事実を集めるプログラムが、証拠と反例の候補の種類ごとに、事実のとおりに答え、報告と作業パッケージに届ける"
      reads := ["verifier", "lean"], stages := [.phase]
      command := "python scripts/check_counterexample.py {dev} {verify} {model} {bundle} testdata/shop --jobs {heavy} --only committed,scene3,scene4 && "
        ++ verify ++ "established,fixture,instruct,cases,draft,contract"
      counted := count, ended := passed },
    { id := "saving", kind := .contract, contract := "保存した結果が、書いたとおりに読み戻され、変わったものを変わったと見る。ほかのファイルを変えない"
      reads := ["saving"], stages := [.phase], systems := .each
      command := "python scripts/check_saved_results.py {dev} {verify} {model} {bundle} testdata/shop --jobs {heavy}", counted := count, ended := passed },
    { id := "reading", kind := .contract, contract := "成果物のファイルの内容が、変わらずに Lean へ届き、答えが変わらずに出る"
      reads := ["reader"], stages := [.phase]
      command := "python scripts/check_read.py {dev} {read} testdata/shop", counted := count, ended := passed },
    { id := "translation", kind := .contract, contract := "解析器への問いと答え、識別、変換の結果が、変わらずに受け渡される"
      reads := ["translator"], stages := [.phase]
      command := "python scripts/check_translate.py {dev} {translate} {model} {bundle} testdata/shop --jobs {light} --only valid-orders,catalog-record", counted := count, ended := passed },
    { id := "assessment", kind := .contract, contract := "診断の入力と結果が、変わらずに受け渡され、起動したプログラムが通信しない"
      reads := ["assessor"], stages := [.phase]
      command := "python scripts/check_assess.py {dev} {translate} {model} testdata/shop --skip-translate", counted := count, ended := "CHECK PASSED|, 0 failed" },
    { id := "generation", kind := .contract, contract := "カタログの生成が、終わらない定義のあるプロジェクトでも終わる。要件の差分が、変わった前提とスキーマを漏らさず、読めなかったものを「変更なし」としない"
      reads := ["generator", "lean"], stages := [.phase]
      command := "python scripts/check_generator_work.py {model} && python scripts/check_saved_results.py {dev} {verify} {model} {bundle} testdata/shop --only difference", counted := count, ended := passed },
    { id := "page", kind := .contract
      contract := "画面の部品が、いまの定義から作ったもので、ブラウザーでも Lean と同じ答えを出す。短いプログラムが、出来事と差し替えを取り違えずに運び、止まったときは古い画面を残さない。頁は、渡されたデータだけを持ち、外から何も読まない"
      reads := ["page"], stages := [.phase]
      command := "python scripts/check_viewer_module.py identity && python scripts/make_catalog.py --out out/catalog --fresh --skip-own --check contract"
      counted := count, ended := "PAGES CHECKED" },
    { id := "words", kind := .contract, contract := "この仕様の読み下しに、言葉の無い名前が残らず、人向けの文がすべて読み取れる（別の版の仕様でなく、いまの仕様について）"
      reads := ["spec"], stages := [.phase]
      command := "python scripts/make_catalog.py --out out/words --fresh --only-own --check contract", counted := count, ended := "PAGES CHECKED" },
    { id := "linked", kind := .contract, contract := "実行ファイルに、作った機械のパス・コンパイラ・通信の命令・Lean に付く部品が無い"
      reads := ["linked", "shell"], stages := [.phase, .release], systems := .each
      command := "python scripts/check_no_local_paths.py {cli} {dev} && python scripts/check_no_compiler.py {cli} {dev} && python scripts/check_no_network.py && python scripts/check_lean_programs.py {read} {translate} {verify} {model}"
      counted := count, ended := passed },

    { id := "screen", kind := .unproved
      contract := "定理がまだ述べていない画面の内容: 文と表と印が、データのとおりの場所に、見えるように出る。定理が述べた分から、この検査を減らす"
      reads := ["screen"], stages := [.phase]
      command := "python scripts/make_catalog.py --out out/screen --fresh --skip-own --check screen", counted := count, ended := "PAGES CHECKED" },

    { id := "analyzer-answers", kind := .study
      contract := "公式の解析器の実際の答えが、読み取りの置いた約束（docs/implementation-notes.md）に合う。解析器の版、修正、設定を変えたときに調べる"
      reads := ["analyzer"], stages := [.phase]
      command := "python scripts/check_translate_corpus.py {dev} {translate} {model} {bundle} testdata/shop --jobs {heavy} && python scripts/check_translate.py {dev} {translate} {model} {bundle} testdata/shop --jobs {light} --only cases"
      counted := count, ended := passed },
    { id := "outside-package", kind := .study, contract := "外部の大きな Lean のパッケージ（Mathlib）を使う証明を検証できる。Lean の版を変えたときに調べる"
      reads := ["lean"], stages := [.phase]
      command := "python scripts/check_verify_mathlib.py {dev} {verify} {model} {bundle} testdata/shop", counted := count, ended := passed },

    { id := "release", kind := .distribution, contract := "配布物の中身・ライセンス・識別が正しく、配布物だけで、導入からサンプルの検証まで進める"
      reads := ["release-tools"], stages := [.release], systems := .each
      command := "", runBy := ".github/workflows/release.yml", counted := count, ended := passed } ]

/-- What is no check of this table, and where it is done. -/
def outside : List (String × String) :=
  [ ("push", "機密情報の走査。公開の前に、毎回行う"),
    ("analyzer.yml", "解析器の部品を元から作り直すと同じバイト列になること、3 つの OS での自己検査。解析器の入力が変わったときに、手で始める"),
    ("catalog.yml", "カタログの公開。画面の部品を元から作り直すと同じバイト列になること") ]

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

/-- 題名: どの検査も、確かめる契約を述べ、工程の完了か公開の前に求められる -/
theorem checks_have_a_contract :
    (checks.all fun c => !c.contract.isEmpty && (c.stages.contains .phase || c.stages.contains .release)) = true := by
  decide +kernel

/-- 題名: 仕様の定義が変わっただけで求めるのは、証明の検査と、文章がそろっていることの確認だけである（画面の定義を除く） -/
theorem a_change_of_the_specification_asks_for_proofs :
    (checks.filter fun c => (table.subject c).contains "spec").map (·.id) = ["spec", "spec-replay", "words"] := by
  decide +kernel

/-- 題名: 部分と検査の名前は、重ならない -/
theorem ids_differ : (parts.map (·.id)).Nodup ∧ (checks.map (·.id)).Nodup := by decide +kernel

end Principles.Checks
