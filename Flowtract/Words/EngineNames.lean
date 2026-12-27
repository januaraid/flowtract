import Flowtract.Words.EngineMore
import Flowtract.Adapter.DbtMacros
import Flowtract.Adapter.DbtVersion
import Flowtract.Verify.InputPremises
import Flowtract.Translate.Refusal
import Flowtract.Schema.Nested
import Flowtract.Rejections
import Flowtract.Verify.Render

/-!
# Flowtract.Words.EngineNames — names of the variables of the engine's propositions

What a variable of a proposition of the verification engine (the SQL model, the pipeline,
the reading of artifacts, the conversion, the translation, the protocol buffers, the declared
schemas) is called in its reading, where its type alone does not say its role. Written per
proposition after reading its statement. Variables of one letter with their type beside them
are left as they are.
-/

namespace Flowtract.Words

/-! ## The model of a pipeline -/


/-! ## The dependency graph and the reading of artifacts -/

reading_names Flowtract.Dependency.checkClosure_refs : "root" => "起点の名前", "refs" => "SQLの参照", "S" => "依存の順", "n" => "ノードの名前"
reading_names Flowtract.Dependency.checkClosure_acyclic : "root" => "起点の名前", "S" => "依存の順", "n" => "届く名前"
reading_names Flowtract.Dependency.checkClosure_unique_names : "root" => "起点の名前", "S" => "依存の順"
reading_names Flowtract.Dependency.checkClosure_incremental_declared : "root" => "起点の名前", "S" => "依存の順", "n" => "ノードの名前"
reading_names Flowtract.Dependency.checkClosure_closed : "root" => "起点の名前", "S" => "依存の順", "n" => "届く名前"
reading_names Flowtract.Adapter.rejected_artifact_blocks_verification : "refs" => "SQL参照の算出関数", "store" => "成果物の置き場", "h" => "識別値の計算", "e" => "読み取り結果"
reading_names Flowtract.Adapter.incrementalProblem_none_iff : "inc" => "増分更新の宣言", "q" => "増分クエリ"
reading_names Flowtract.Adapter.candidates_toGraph : "refs" => "SQL参照の算出関数", "ref" => "探す名前"
reading_names Flowtract.Adapter.definition_external : "a" => "一方のノード", "b" => "もう一方のノード"
reading_names Flowtract.Adapter.missing_sql_rejected : "refs" => "SQL参照の算出関数", "h" => "識別値の計算"
reading_names Flowtract.Adapter.incomplete_incremental_rejected : "refs" => "SQL参照の算出関数", "inc" => "増分更新の宣言", "h" => "識別値の計算"
reading_names Flowtract.Adapter.ordered_acyclic : "refs" => "SQL参照の算出関数", "h" => "識別値の計算", "S" => "依存の順", "n" => "任意の名前"
reading_names Flowtract.Adapter.targetClosure_sound : "target" => "対象の名前", "C" => "依存閉包", "d" => "依存先の名前", "m" => "依存するノードの名前"
reading_names Flowtract.Adapter.normalize_acyclic : "refs" => "SQL参照の算出関数", "h" => "識別値の計算", "n" => "任意の名前"
reading_names Flowtract.Adapter.normalize_nodes : "refs" => "SQL参照の算出関数", "h" => "識別値の計算"
reading_names Flowtract.Adapter.toGraph_edge : "refs" => "SQL参照の算出関数"
reading_names Flowtract.Adapter.resolveTarget_toGraph : "refs" => "SQL参照の算出関数", "name" => "対象の名前", "h" => "識別値の計算"
reading_names Flowtract.Adapter.normalize_ok_iff : "refs" => "SQL参照の算出関数", "h" => "識別値の計算"
reading_names Flowtract.Adapter.normalize_incremental_delivered : "refs" => "SQL参照の算出関数", "sql" => "作成のSQL", "inc" => "増分更新の宣言", "h" => "識別値の計算", "q" => "増分クエリ"
reading_names Flowtract.Adapter.Dataform.resting_read : "j" => "文書", "t" => "テーブルの要素", "w" => "警告", "n" => "読み取ったノード"
reading_names Flowtract.Adapter.Dataform.jit_table_read : "j" => "文書", "t" => "テーブルの要素", "n" => "読み取ったノード", "x" => "対応範囲外の理由"
reading_names Flowtract.Adapter.Dataform.jit_key_unsupported : "j" => "文書", "t" => "テーブルの要素", "n" => "ノード", "k" => "キー", "v" => "キーの値", "f" => "キーの定義", "defaults" => "既定値の一覧"
reading_names Flowtract.Adapter.Dataform.atRun_other : "j" => "文書", "t" => "テーブルの要素", "n" => "ノード"
reading_names Flowtract.Adapter.Dataform.table_read : "inc" => "増分更新の宣言", "j" => "文書", "t" => "テーブルの要素"
reading_names Flowtract.Adapter.Dbt.ephemeral_problem_unsupported : "c" => "作成のコンパイル結果", "i" => "増分実行のコンパイル結果", "f" => "全件更新のコンパイル結果", "m" => "マニフェスト", "kv" => "読む側の要素", "b" => "一時的なモデルの要素", "id" => "書かれた識別名", "n" => "読み取ったノード"
reading_names Flowtract.Adapter.Dbt.dependency_kept : "c" => "作成のコンパイル結果", "i" => "増分実行のコンパイル結果", "f" => "全件更新のコンパイル結果", "m" => "マニフェスト", "sec" => "節の名前", "kv" => "節の要素", "n" => "読み取ったノード", "id" => "書かれた識別名", "x" => "たどり着く識別名", "y" => "残った一時的なモデル"
reading_names Flowtract.Adapter.Dbt.function_problem_unsupported : "c" => "作成のコンパイル結果", "i" => "増分実行のコンパイル結果", "f" => "全件更新のコンパイル結果", "m" => "マニフェスト", "kv" => "関数の要素", "x" => "理由", "n" => "読み取ったノード"
reading_names Flowtract.Adapter.pointer_taken_unsupported : "r" => "読み取り結果", "p" => "ツールの書くビュー", "n" => "読み取ったノード"
reading_names Flowtract.Adapter.Dbt.entries_read : "sec" => "節の名前", "kv" => "節の要素", "c" => "作成のコンパイル結果", "i" => "増分実行のコンパイル結果", "f" => "全件更新のコンパイル結果"
reading_names Flowtract.Adapter.Dbt.wrong_role_unusable : "cm" => "作成の状態のマニフェスト", "ic" => "増分の状態のコンパイル結果", "fc" => "全件更新のコンパイル結果", "xm" => "もう一方のマニフェスト", "ym" => "全件更新のマニフェスト", "id" => "実行の識別名", "rr" => "全件更新の実行結果", "rr#2" => "作成の状態の実行結果", "rr#3" => "増分の状態の実行結果", "c" => "作成のコンパイル結果", "i" => "増分実行のコンパイル結果"
reading_names Flowtract.Adapter.Dbt.runProblems_flag : "label" => "結果の名前", "rr" => "実行結果の文書"
reading_names Flowtract.Adapter.Dbt.runProblems_noflag : "label" => "結果の名前", "rr" => "実行結果の文書"
reading_names Flowtract.Adapter.Dbt.runProblems_ne_nil : "label" => "結果の名前", "wantFlag" => "求める全件更新の指定", "rr" => "実行結果の文書", "ok" => "受け付ける値"
reading_names Flowtract.Adapter.Dbt.run_unusable : "rr" => "実行結果の文書", "ok" => "受け付ける値", "c" => "作成のコンパイル結果", "i" => "増分実行のコンパイル結果", "f" => "全件更新のコンパイル結果", "m" => "マニフェスト", "k" => "引数の名前", "v" => "書かれた値"
reading_names Flowtract.Adapter.Dbt.flag_dependent_unsupported : "ctx" => "読み取りの文脈", "inc" => "増分実行のコンパイル結果", "fr" => "全件更新のコンパイル結果"
reading_names Flowtract.Adapter.Dbt.changed_rendering_unsupported : "ctx" => "読み取りの文脈", "inc" => "増分実行のコンパイル結果", "fr" => "全件更新のコンパイル結果", "e" => "モデルの要素", "o" => "増分実行のコンパイル結果の同じモデル"
reading_names Flowtract.Adapter.Dbt.changed_config_unsupported : "ctx" => "読み取りの文脈", "inc" => "増分実行のコンパイル結果", "fr" => "全件更新のコンパイル結果", "e" => "モデルの要素", "o" => "ほかのコンパイル結果の同じモデル"
reading_names Flowtract.Adapter.Dbt.source_of_node_unsupported : "m" => "マニフェスト", "inc" => "増分実行のコンパイル結果", "fr" => "全件更新のコンパイル結果", "e" => "モデルの要素", "s" => "ソースの要素", "id" => "ソースの識別名"
reading_names Flowtract.Adapter.Dbt.kept_over_replaced_unsupported : "ctx" => "読み取りの文脈", "inc" => "増分実行のコンパイル結果", "fr" => "全件更新のコンパイル結果", "e" => "ビューの要素", "b" => "土台のテーブルの要素", "id" => "テーブルの識別名"
reading_names Flowtract.Adapter.Dbt.seed_problem_unsupported : "m" => "マニフェスト", "inc" => "増分実行のコンパイル結果", "fr" => "全件更新のコンパイル結果", "e" => "モデルの要素", "s" => "シードの要素", "id" => "シードの識別名"
reading_names Flowtract.Adapter.Dbt.snapshot_seed_unsupported : "m" => "マニフェスト", "inc" => "増分実行のコンパイル結果", "fr" => "全件更新のコンパイル結果", "e" => "モデルの要素", "s" => "シードの要素", "id" => "シードの識別名"
reading_names Flowtract.Adapter.Dbt.seed_read : "kv" => "マニフェストのnodesの項目", "m" => "マニフェスト", "c" => "作成のコンパイル結果", "i" => "増分実行のコンパイル結果", "f" => "全件更新のコンパイル結果"
reading_names Flowtract.Adapter.Dbt.flag_dependence_warned : "kv" => "マニフェストのnodesの項目"
reading_names Flowtract.Adapter.Dbt.function_flag_warned : "kv" => "マニフェストのnodesの項目"
reading_names Flowtract.Adapter.Dbt.incremental_without_refresh_missing : "ctx" => "読み取りの文脈", "inc" => "増分実行のコンパイル結果", "e" => "モデルの要素"
reading_names Flowtract.Adapter.Dbt.incremental_without_result_missing : "ctx" => "読み取りの文脈", "fr" => "全件更新のコンパイル結果", "e" => "モデルの要素"
reading_names Flowtract.Adapter.Dbt.program_key_unsupported : "ctx" => "読み取りの文脈", "inc" => "増分実行のコンパイル結果", "fr" => "全件更新のコンパイル結果", "e" => "モデルの要素", "n" => "ノード", "table" => "キーの表", "obj" => "JSONオブジェクト", "pre" => "キーの前置き", "k" => "キー", "v" => "キーの値", "f" => "キーの定義", "defaults" => "既定値の一覧"
reading_names Flowtract.Adapter.Dbt.program_table_read : "id" => "識別名", "c" => "作成のコンパイル結果", "i" => "増分実行のコンパイル結果", "f" => "全件更新のコンパイル結果", "m" => "マニフェスト", "e" => "モデルの要素", "n" => "読み取ったノード", "x" => "対応範囲外の理由"
reading_names Flowtract.Adapter.Dbt.node_read : "id" => "識別名", "inc" => "増分更新の宣言", "c" => "作成のコンパイル結果", "i" => "増分実行のコンパイル結果", "f" => "全件更新のコンパイル結果", "m" => "マニフェスト", "e" => "モデルの要素"
reading_names Flowtract.Adapter.Dbt.snapshot_read : "id" => "識別名", "inc" => "増分更新の宣言", "c" => "作成のコンパイル結果", "i" => "増分実行のコンパイル結果", "f" => "全件更新のコンパイル結果", "m" => "マニフェスト", "e" => "snapshotの要素", "n" => "読み取ったノード", "q" => "コンパイル済みコード", "u" => "読んだ宣言"
reading_names Flowtract.Adapter.Dbt.snapshot_unread_unsupported : "ctx" => "読み取りの文脈", "inc" => "増分実行のコンパイル結果", "fr" => "全件更新のコンパイル結果", "e" => "snapshotの要素"
reading_names Flowtract.Adapter.Dbt.snapshot_unclassified_key : "ctx" => "読み取りの文脈", "inc" => "増分実行のコンパイル結果", "fr" => "全件更新のコンパイル結果", "e" => "snapshotの要素", "k" => "キーの名前", "v" => "書かれた値"
reading_names Flowtract.Adapter.Dbt.snapshot_outside_hook : "ctx" => "読み取りの文脈", "inc" => "増分実行のコンパイル結果", "fr" => "全件更新のコンパイル結果", "e" => "snapshotの要素", "key" => "フックのキー", "h" => "フックの要素", "s" => "書かれたSQL"
reading_names Flowtract.Adapter.Dbt.snapshot_warned : "c" => "作成のコンパイル結果", "i" => "増分実行のコンパイル結果", "f" => "全件更新のコンパイル結果", "m" => "マニフェスト", "kv" => "マニフェストのnodesの項目", "s" => "確認する事実", "w" => "警告"
reading_names Flowtract.Adapter.Dbt.nodeKind_supported : "inc" => "増分実行のコンパイル結果", "fr" => "全件更新のコンパイル結果"
reading_names Flowtract.Adapter.judgeTarget_kind : "same" => "増分も作成も同じSQLのノード"
reading_names Flowtract.Adapter.missing_result_unusable : "same" => "増分も作成も同じSQLのノード", "t" => "対象の指定", "x" => "ノードの名前", "C" => "依存閉包"
reading_names Flowtract.Adapter.read_delivered : "rep" => "読み取りの報告"

/-! ## The conversion, the translation, the protocol buffers, the declared schemas -/

reading_names Flowtract.Translate.final_file_only_on_success : "readMessage" => "読み取りの答えの文の作り方"
reading_names Flowtract.Proto.Descriptors.ofFileDescriptorSet_wf : "ds" => "型の表"
reading_names Flowtract.Proto.Wire.parseRange_sound : "start" => "開始位置", "stop" => "終了位置", "items" => "読んだフィールド"
reading_names Flowtract.Proto.decode_encodes : "ds" => "型の表", "type" => "メッセージ型の名前"
reading_names Flowtract.Proto.decode_faithful : "ds" => "型の表", "type" => "メッセージ型の名前", "d" => "記述子集合のバイト列", "b" => "一方のバイト列", "b'" => "もう一方のバイト列"
reading_names Flowtract.Proto.decode_injective : "ds" => "型の表", "type" => "メッセージ型の名前"
reading_names Flowtract.Proto.WireEquiv.same_elements : "ds" => "型の表", "type" => "メッセージ型の名前", "fs" => "一方のフィールド", "fs'" => "もう一方のフィールド", "es" => "共通の要素"
reading_names Flowtract.Schema.required_field_null_not_admitted : "fs" => "項目の宣言", "vs" => "項目の値", "es" => "配列の要素", "i" => "必須の項目の位置", "n" => "項目の名前"
reading_names Flowtract.Schema.nullCause_parent : "fs" => "項目の宣言", "i" => "項目の位置"
reading_names Flowtract.Schema.nullCause_requiredField_not_admitted : "fs" => "項目の宣言", "i" => "項目の位置"
reading_names Flowtract.Schema.parent_null_admitted : "fs" => "項目の宣言"

end Flowtract.Words
