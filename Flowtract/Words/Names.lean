import Flowtract.Words
import Flowtract.Words.Engine
import Flowtract.Effects
import Flowtract.Obligations
import Flowtract.Rejections
import Flowtract.Examples.Incremental
import Flowtract.Examples.Interface
import Flowtract.Verify.Counterexample
import Flowtract.Verify.EndToEnd

/-!
# Flowtract.Words.Names — names of the variables of the propositions of REQ-11 to REQ-24

What a variable of a proposition is called in its reading, where the type alone does not
name it. Written per proposition after reading its statement.
-/

namespace Flowtract.Words

reading_names Flowtract.Adapter.declared_framework_checked : cfg => "読み取った実行設定"
reading_names Flowtract.Adapter.normalize_neutral : refs => "SQL参照の算出関数", "h" => "識別値の計算", "e" => "一方の読み取り結果", "e'" => "もう一方の読み取り結果"
reading_names Flowtract.Adapter.verification_framework_independent : refs => "SQL参照の算出関数", store => "成果物の置き場", "store'" => "もう一方の成果物の置き場"
reading_names Flowtract.Assist.exit_check : messages => "ツールの出力", "p" => "成果物"
reading_names Flowtract.AssumptionDef.about_iff : target => "対象テーブル名"
reading_names Flowtract.AssumptionDef.initialState_absent : target => "対象テーブル名"
reading_names Flowtract.AssumptionDef.otherInputs_any_prestate : target => "対象テーブル名", pre => "更新前の状態"
reading_names Flowtract.AssumptionDef.preState_scope_undetermined : target => "対象テーブル名", "d₁" => "テーブルの無い場合の前提", "d₂" => "テーブルのある場合の前提"
reading_names Flowtract.Cli.combination_checked : cfg => "読み取った実行設定", framework => "成果物の作成元フレームワーク"
reading_names Flowtract.Cli.combination_exit : cfg => "読み取った実行設定", framework => "成果物の作成元フレームワーク"
reading_names Flowtract.Cli.framework_mismatch_rejected : cfg => "読み取った実行設定", framework => "成果物の作成元フレームワーク"
reading_names Flowtract.Effects.area_confined : name => "ファイル名", packages => "ローカルパスのパッケージ", project => "プロジェクトのディレクトリ"
reading_names Flowtract.Effects.generated_unchanged : body => "生成した本文", hash => "ハッシュ関数"
reading_names Flowtract.Effects.generated_unchanged_of_hash : body => "生成した本文", hash => "ハッシュ関数"
reading_names Flowtract.Effects.inputs_not_written : dir => "ディレクトリ", name => "ファイル名"
reading_names Flowtract.Effects.no_overwrite_unless_explicit : dir => "ディレクトリ", name => "ファイル名"
reading_names Flowtract.Effects.permitted_safe : trace => "働きかけの並び", "e" => "働きかけ"
reading_names Flowtract.Effects.removal_confined : project => "プロジェクトのディレクトリ"
reading_names Flowtract.Effects.removal_only : dir => "出力先のディレクトリ", name => "ファイル名", project => "プロジェクトのディレクトリ"
reading_names Flowtract.Effects.reading_confined : dir => "ディレクトリ", packages => "パッケージのディレクトリの一覧", project => "プロジェクトのディレクトリ"
reading_names Flowtract.Effects.safePath_stays : n => "相対パス", c => "パスの部分"
reading_names Flowtract.Effects.recordedFiles_generated : body => "本文", hash => "ハッシュ関数", names => "ファイル名の一覧", record => "記録の内容"
reading_names Flowtract.Effects.save_only_verify : dir => "保存先のディレクトリ"
reading_names Flowtract.Effects.unchanged_generated : body => "本文", content => "ファイルの内容", hash => "ハッシュ関数"
reading_names Flowtract.Effects.writable_iff : dir => "ディレクトリ", name => "ファイル名"
reading_names Flowtract.Effects.writeEffect_allowed : dir => "ディレクトリ", existing => "既存のファイルの内容", hash => "ハッシュ関数", input => "入力ファイルかどうかの別", name => "ファイル名"
reading_names Flowtract.Effects.writeEffect_input : body => "本文", content => "既存のファイルの内容", dir => "ディレクトリ", hash => "ハッシュ関数", name => "ファイル名", overwrite => "上書きの指定", regen => "毎回の再生成の有無"
reading_names Flowtract.Effects.outputs_keep_inputs : after => "書いた後のファイル一式", content => "ファイルの内容", files => "書く前のファイル一式", hash => "ハッシュ関数", input => "入力ファイルの判定", outs => "出力ファイルの一覧", overwrite => "上書きの指定", regen => "毎回の再生成の有無"
reading_names Flowtract.Effects.catalog_keeps_inputs : after => "書いた後のファイル一式", content => "ファイルの内容", files => "書く前のファイル一式", input => "入力ファイルの判定", outs => "出力ファイルの一覧", recorded => "以前のカタログのファイルの場所"
reading_names Flowtract.Effects.writeEffect_keeps_changes : body => "本文", content => "既存のファイルの内容", dir => "ディレクトリ", hash => "ハッシュ関数", input => "入力ファイルかどうかの別", name => "ファイル名", regen => "毎回の再生成の有無"
reading_names Flowtract.Effects.write_confined : dir => "ディレクトリ", name => "ファイル名"
reading_names Flowtract.Effects.write_writable : dir => "ディレクトリ", name => "ファイル名"
reading_names Flowtract.Examples.Incremental.prestate_proof_coverage : rep => "報告書", "rep'" => "未受理の証明の場合の報告書"
reading_names Flowtract.Examples.Incremental.stated_prestate_assumption_listed : rep => "報告書"
reading_names Flowtract.Examples.Incremental.usage_undetermined_without_proof : rep => "報告書"
reading_names Flowtract.Examples.Incremental.other_semantics_not_counted : alone => "別の意味論の証拠だけの報告書", both => "別の意味論の証拠も含む報告書"
reading_names Flowtract.Examples.Interface.combination_not_guessed : named => "一覧中の組合せの呼び出し", other => "一覧外の組合せの呼び出し"
reading_names Flowtract.Obligations.limits_refines : inv => "コマンドの呼び出し", "f" => "上限の読み取りの実装"
reading_names Flowtract.Obligations.outcome_refines : out => "結果の組み立ての実装"
reading_names Flowtract.GoogleSql.Expr.run_sound : env => "評価環境"
reading_names Flowtract.GoogleSql.Expr.sem_error_of_callErr : env => "評価環境", vs => "引数の値"
reading_names Flowtract.GoogleSql.Query.rowErr_of_partErr : env => "評価環境"
reading_names Flowtract.GoogleSql.srcSem_of_failsOn : env => "評価環境", rows => "参照元の行"
reading_names Flowtract.GoogleSql.srcSem_of_output : env => "評価環境", rows => "参照元の行", "t" => "計算した出力"
reading_names Flowtract.Verify.Counterexample.caused_call : vs => "引数の値"
reading_names Flowtract.Verify.admissible_data : db => "与えられた入力データ", as => "前提の定義一覧", inputs => "入力テーブルの内容の並び", "a" => "前提", "n" => "テーブルの名前"
reading_names Flowtract.Verify.certPostRefutes_iff : as => "前提の定義一覧"
reading_names Flowtract.Verify.certRunRefutes_iff : as => "前提の定義一覧"
reading_names Flowtract.Verify.confirmed_counterexample : ds => "前提の定義一覧", sp => "反例の対象の命題"
reading_names Flowtract.Verify.confirmed_counterexample_realizable : U => "対象外の列の値の型", u => "対象外の列の値の例", db => "完全な入力データベース", ds => "前提の定義一覧", sha => "ハッシュ関数", sp => "反例の対象の命題", toFile => "ファイル出力の指定", "a" => "前提"
reading_names Flowtract.Verify.counterexample_realizable : as => "前提の定義一覧", db => "完全な入力データベース", sha => "ハッシュ関数", toFile => "ファイル出力の指定", "u" => "除いた列の中身", "a" => "前提"
reading_names Flowtract.Verify.counterexample_run : as => "前提の定義一覧", db => "入力データベース", sha => "ハッシュ関数", toFile => "ファイル出力の指定"
reading_names Flowtract.Verify.postRefutes_no_cause : as => "前提の定義一覧"
reading_names Flowtract.Verify.postRefutes_not_goal : as => "前提の定義一覧"
reading_names Flowtract.Verify.postRefutes_of_runs : as => "前提の定義一覧", "a" => "前提"
reading_names Flowtract.Verify.runRefutes_cause : as => "前提の定義一覧"
reading_names Flowtract.Verify.runRefutes_not_goal : as => "前提の定義一覧"
reading_names Flowtract.Verify.runRefutes_not_success : as => "前提の定義一覧"
reading_names Flowtract.Verify.runRefutes_of_cause : as => "前提の定義一覧", "a" => "前提"
reading_names Flowtract.Verify.runRefutes_of_runs : as => "前提の定義一覧", "a" => "前提"
reading_names Flowtract.Verify.runRefutes_of_select_error : as => "前提の定義一覧", rows => "参照元の行", rs => "SELECT式の評価結果", "r" => "データの行", "a" => "前提"
reading_names Flowtract.asDenote_any_prestate : target => "対象テーブル名", pre => "更新前の状態"
reading_names Flowtract.asDenote_initialState : target => "対象テーブル名"
reading_names Flowtract.carriesSat_current_goal : used => "証明の使用前提", "S" => "前提の集合"
reading_names Flowtract.coverageOf_spec : abouts => "使う前提の区分", result => "命題の結果", "u" => "前提の区分"
reading_names Flowtract.coverage_every_prestate : cv => "証明の及ぶ範囲", db => "入力データ", sem => "実装の版の意味", pre => "更新前の状態", "t" => "結果のテーブル"
reading_names Flowtract.coverage_only_proved : cv => "証明の及ぶ範囲"
reading_names Flowtract.coverage_update_nothing : cv => "証明の及ぶ範囲"
reading_names Flowtract.exitClass_single_split : cls => "条件別の不成立時の大分類", post => "後ろの条件", pre => "前の条件"
reading_names Flowtract.mem_coveringRows_iff : cv => "証明の及ぶ範囲", sel => "実行の種類の選択"
reading_names Flowtract.mem_rowUsed_iff : prf => "証明の識別値", "a" => "前提"
reading_names Flowtract.mismatch_or_audit_failure_error : aS => "明示された前提の充足可能性", ok => "再検査および監査の合否", uS => "使った前提の充足可能性", "w" => "明示された前提だけかの判定"
reading_names Flowtract.mkReport_assumptionRows : row => "前提の行"
reading_names Flowtract.mkReport_pass : row => "命題の行"
reading_names Flowtract.mkReport_proved_sound : row => "命題の行"
reading_names Flowtract.mkReport_refuted_sound : row => "命題の行"
reading_names Flowtract.observeWith_refuted : aS => "明示された前提の充足可能性の提出物", ap => "明示された前提", dg => "申告した証明目標", go => "証明目標の生成関数", uS => "使った前提の充足可能性の提出物"
reading_names Flowtract.partialCorrect_iff_no_postViolation : run => "実行の意味", "c" => "要件の契約"
reading_names Flowtract.partialCorrect_of_noSuccess : run => "実行の意味", "c" => "要件の契約"
reading_names Flowtract.refuted_semantics : sem => "実装の版の意味"
reading_names Flowtract.report_ignores_unformalized : read => "もう一つの仕様の読取り器", "__src" => "元の仕様", "u" => "別の一覧"
reading_names Flowtract.rowResult_refuted_real : sem => "実装の版の意味"
reading_names Flowtract.statementCoverage_reported : cv => "証明の及ぶ範囲", sc => "文単位の集約"
reading_names Flowtract.totalSuccess_iff_no_successViolation : run => "実行の意味", "c" => "要件の契約"
reading_names Flowtract.unsupported_environment_rejected : cfg => "読み取った実行設定", "g" => "検証の判定", "r" => "検証の依頼"
reading_names Flowtract.verify_ignores_unformalized : read => "もう一つの仕様の読取り器", "__src" => "元の仕様", "u" => "別の一覧"
reading_names Flowtract.versionOk_split : order => "確かめるノード名の並び", target => "対象テーブル名"

reading_names Flowtract.Pipeline.dropTable_withPre : pre => "更新前の状態"
reading_names Flowtract.Pipeline.withPre : pre => "更新前の状態"
reading_names Flowtract.row_covers_every_prestate : pre => "更新前の状態"

end Flowtract.Words
