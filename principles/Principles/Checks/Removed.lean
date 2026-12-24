import Principles.Checks.Table
import Flowtract

/-!
# Principles.Checks.Removed — what became of the existing tests

The assessment of all tests from zero (owner decision 2026-12-24, 18th directive, chapter 6.5), one
entry per group of tests that rest on the same ground. The six classes are `Fate`; which one a group
is in is the implementer's judgement. What the groups looked at in detail is in the history of Git
(docs/check-inventory.md and the scripts at aa3318b6).
-/

namespace Principles.Checks

def assessed : List Assessed := [
  -- 1: guaranteed by proof
  { what := "check_verify: pipe-syntax, required, ordering, shared と、contracts・capacity の種類ごとの例"
    fate := .proved
    provedBy := [``Flowtract.Verify.verified_run, ``Flowtract.Translate.step_preserved, ``Flowtract.Verify.goals_input_premise]
    reason := "目標は、この実行の変換の結果と宣言から定義が作り、カーネルが項の一致を確かめる。種類ごとの例は、証明済みの判定の繰り返しである。" },
  { what := "check_verify: output-columns — 列の名前・型・順序の違いが報告に出る"
    fate := .proved
    provedBy := [``Flowtract.mem_columnDifferences, ``Flowtract.columnDifferences_nil_iff, ``Flowtract.columns_differences_listed, ``Flowtract.established_columns]
    reason := "違いを挙げる定義が、過不足なく挙げることを証明している。" },
  { what := "check_verify: display-texts — 表示の文を変えても結果が変わらない"
    fate := .proved, provedBy := [``Flowtract.Verify.outcome_display_irrelevant]
    reason := "判定が表示の文に依らないことの定理である。計算された文や読めない文に出会うプログラムの側は、定理の外にあり、もう確かめていない。読めなければ、検証は成立せずに終わる。" },
  { what := "check_verify: usage、check_translate: usage — 誤った使い方の終了コード"
    fate := .proved, provedBy := [``Flowtract.Verify.reportJson_exit, ``Flowtract.Cli.exit_verify]
    reason := "引数の解釈と終了の区分は、仕様の定義（Flowtract.Cli）をそのまま動かす。" },
  { what := "check_counterexample: scene1, 2, 5〜10 — 要件違反、欠けた行、版の取り違え、上流、複数の候補などの場面"
    fate := .proved
    provedBy := [``Flowtract.Verify.unconfirmed_not_counterexample, ``Flowtract.Verify.confirmed_printed]
    reason := "確認されたものだけが反例になり、確認したとおりに報告されることの定理がある。場面の違いは、どれも同じ判定を通る。候補を読むプログラムは evidence が、断る場面（scene4）と値の両端（scene3）で見る。予約した名前や改行の扱いなど、場面だけが通っていたプログラムの部分は、証明ではなく信頼に残る。" },
  { what := "check_saved_results: contract-change, records, reserved, counterexample, untitled と、画面に出る列や題名の例"
    fate := .proved
    provedBy := [``Flowtract.Verify.Saved.read_accepted, ``Flowtract.Verify.Saved.consistent_expected, ``Flowtract.Verify.Saved.corresponds_iff, ``Flowtract.Verify.Saved.missing_not_corresponds]
    reason := "受け入れと照合の判定は定義で、性質は定理である。識別を計算するファイルの部分は saving が見る。" },
  { what := "check_assess: translate との全対象の比較、妨げの列挙、要約に名前が出ないこと"
    fate := .proved
    provedBy := [``Flowtract.Assess.result_inRange_translates, ``Flowtract.Assess.obstacle_class_listed, ``Flowtract.Assess.analysed_reasons, ``Flowtract.Assess.lines_fixed, ``Flowtract.Assess.toJson_fixed]
    reason := "「範囲内」が変換の成功を意味すること、妨げを隠さないこと、要約に入りうる文が決まっていることは定理である。" },
  { what := "check_viewer: walk, drawn, facts, navigation のうち、REQ-51 の定理が述べる操作と内容"
    fate := .proved
    provedBy := [``Flowtract.Viewer.screen_follows, ``Flowtract.Viewer.screen_whole, ``Flowtract.Viewer.operation_runs, ``Flowtract.Viewer.moving_keeps, ``Flowtract.Viewer.back_restores,
      ``Flowtract.Viewer.navigation_there, ``Flowtract.Viewer.conditions_there, ``Flowtract.Viewer.hidden_opens, ``Flowtract.Viewer.states_present]
    reason := "画面は定義が作った頁であり、出ている操作が選べることは定理である。ブラウザーに運ぶ短いプログラムは page が見る。" },
  -- 2: to be proved
  { what := "check_viewer: 定理がまだ述べていない内容（読み下し・表・反例・差分の文が、データのとおりの場所に出ること）"
    fate := .toProve, now := ["screen"]
    reason := "作るのは Lean の定義なので、証明できる。画面は次の改善工程まで変えないので、それまで検査は動かない。その工程で定理を足し、検査を消す。信頼境界には移さない。" },
  -- 3: contracts of the connecting layers
  { what := "check_verify: ビルド領域の 21 節（置き換えられた、または古いコンパイル結果、キャッシュ、同時の実行、中断、リンク、パッケージ）"
    fate := .contract, now := ["area"]
    reason := "ファイル、lake、git、プロセスとの接続である。この部分か Lean の版が変わったときだけ動かす。" },
  { what := "check_verify: memory, without-toolchain", fate := .contract, now := ["processes"]
    reason := "OS のプロセスと上限との接続である。" },
  { what := "check_verify: established, fixture, instruct, cases, draft、check_counterexample: committed, scene3, scene4"
    fate := .contract, now := ["evidence"]
    reason := "カーネルに尋ねるプログラムと、ファイルに書くプログラムの確認である。判定の規則は証明済みで、確かめるのは、事実が種類ごとに正しく集まることである。" },
  { what := "check_saved_results: saving, writing, changes, directories, texts-read", fate := .contract, now := ["saving"]
    reason := "識別を計算するファイル、時刻、改行、リンクとの接続である。" },
  { what := "check_read", fate := .contract, now := ["reading"], reason := "ファイルと JSON から Lean への受け渡しである。" },
  { what := "check_translate: valid-orders, catalog-record", fate := .contract, now := ["translation"], reason := "Rust、解析器、Lean の間の受け渡しである。" },
  { what := "check_assess: 残り", fate := .contract, now := ["assessment"], reason := "診断の入力（文字の符号、メタデータ）と結果の受け渡しと、通信の有無である。" },
  { what := "check_catalog, check_viewer_module, check_viewer: broken", fate := .contract, now := ["page", "words"]
    reason := "頁の組み立て、WebAssembly の部品、ブラウザーとの接続である。全プロジェクトの頁を 2 回作ることはやめ、小さい頁で見る。" },
  { what := "check_generator_work", fate := .contract, now := ["generation"], reason := "カーネルの計算を打ち切る部分の確認である。" },
  { what := "cargo test", fate := .contract, now := ["rust"], reason := "Rust の部品ごとの約束である。Rust を変えたときだけ動かす。" },
  { what := "check_no_network, check_no_compiler, check_no_local_paths, check_lean_programs", fate := .contract, now := ["linked", "release"]
    reason := "つなぐ部品が変わったときと、配布物を作ったときに、実行ファイルを調べる。" },
  { what := "check_verify: usage の中の、init・upgrade（いまは user-files）と、instruct の要件の作業（いまは evidence）", fate := .contract, now := ["user-files", "evidence"]
    reason := "利用者のファイルを置き換えないことは、実際のディレクトリを見るプログラムにかかっている。" },
  { what := "check_verify: contracts のうち、契約が報告に届くこと", fate := .contract, now := ["evidence"]
    reason := "契約を挙げない報告は、無条件の保証に見える。1 つの表で見る。実行環境の容量の前提も同じ一覧で運ばれるが、届くことを見る例は無い。" },
  { what := "check_saved_results: difference", fate := .contract, now := ["generation"]
    reason := "変わった前提とスキーマを集めるのは、証明の無いプログラムである。漏らすと、変わった要件が変わっていないように見える。" },
  -- 4: studies of what others made
  { what := "check_translate_corpus（239 の文と、壊した答え）、check_translate: cases", fate := .study, now := ["analyzer-answers"]
    reason := "公式の解析器が実際に返すものの調査である。解析器を替えたときに行う。変換の定義を変えただけでは行わない。" },
  { what := "check_verify_mathlib", fate := .study, now := ["outside-package"], reason := "外部のパッケージと Lean の版の組み合わせの調査である。" },
  { what := "check_verify: measure、check_translate: --measure-runs", fate := .study, reason := "測定であり、検査ではない。必要なときに動かす。" },
  { what := "check_verify, check_counterexample, check_saved_results: --os-only と、3 つの OS の答えの全件の比較（check_agreement）", fate := .study
    reason := "解釈と判定は、同じ定義と同じ解析器の部品が決め、OS を入力に持たない。コンパイルした Lean と WebAssembly がどの OS でも同じに動くことは、定理ではなく、もとからの信頼境界である。解析器を替えたときは analyzer.yml が 3 つの OS で答えを比べ、配布物では各 OS でサンプルの検証まで動かす。" },
  -- 5: what is handed out
  { what := "release_check, release_smoke", fate := .distribution, now := ["release"], reason := "配布物だけで動くかは、配布物を作ったときに分かる。" } ]

/-- 題名: 再評価したどの検査にも、理由と、区分に合う行き先（定理か、残る検査）が書かれている。恒久的な検査は無い -/
theorem assessed_are_accounted : (assessed.all (·.accounted table)) = true := by decide +kernel

end Principles.Checks
