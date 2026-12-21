import Flowtract.Words.EngineMore
import Flowtract.Traceability

/-!
# Flowtract.Words.EngineNames — names of the variables of the engine's propositions

What a variable of a proposition of the verification engine (the SQL model, the pipeline,
the reading of artifacts, the conversion, the translation, the protocol buffers, the declared
schemas) is called in its reading, where its type alone does not say its role. Written per
proposition after reading its statement. Variables of one letter with their type beside them
are left as they are.
-/

namespace Flowtract.Words

/-! ## The SQL model -/

reading_names Flowtract.GoogleSql.safe_arg_error : "sp" => "SAFE.版の定め", "rs" => "引数の評価結果"
reading_names Flowtract.GoogleSql.safe_success : "sp" => "SAFE.版の定め", "vs" => "引数の値"
reading_names Flowtract.GoogleSql.safe_no_caught_error : "sp" => "SAFE.版の定め", "vs" => "引数の値"
reading_names Flowtract.GoogleSql.safe_uncaught_remains : "sp" => "SAFE.版の定め", "vs" => "引数の値"
reading_names Flowtract.GoogleSql.Registry.apply_typed : "rs" => "引数の評価結果"
reading_names Flowtract.GoogleSql.Registry.apply_total : "rs" => "引数の評価結果", "res" => "呼び出しの結果"
reading_names Flowtract.GoogleSql.Registry.apply_form : "rule" => "独自の評価規則", "fv" => "値の上の関数", "rs" => "引数の評価結果", "res" => "呼び出しの結果"
reading_names Flowtract.GoogleSql.Registry.apply_eager : "sem" => "関数の意味の定め", "rs" => "引数の評価結果", "res" => "呼び出しの結果"
reading_names Flowtract.GoogleSql.Expr.type_sound : "env" => "評価環境"
reading_names Flowtract.GoogleSql.Expr.type_progress : "env" => "評価環境"
reading_names Flowtract.GoogleSql.Expr.exact_sem : "env" => "評価環境"
reading_names Flowtract.GoogleSql.lowerE_iff : "env" => "評価環境", "ie" => "中間表現の式"
reading_names Flowtract.GoogleSql.lowerE_typeOf : "ie" => "中間表現の式"
reading_names Flowtract.GoogleSql.lowerCore_fails : "env" => "評価環境"
reading_names Flowtract.GoogleSql.lowerQ_fails : "env" => "評価環境"
reading_names Flowtract.GoogleSql.SigSpec.exactFn_spec : "fn" => "厳密な関数", "vs" => "引数の値", "res" => "呼び出しの結果"
reading_names Flowtract.GoogleSql.exact_sem : "env" => "評価環境", "rows" => "読むテーブルの行"
reading_names Flowtract.GoogleSql.success_of_rowFun : "env" => "評価環境", "rows" => "読むテーブルの行"
reading_names Flowtract.GoogleSql.conn_sem : "env" => "評価環境", "res" => "結合の結果", "ra" => "左の評価結果", "rb" => "右の評価結果"

/-! ## The model of a pipeline -/

reading_names Flowtract.Pipeline.exactView_read : "env" => "評価環境", "views" => "ビューの定義の並び", "cat" => "テーブル別の列の型の表", "db" => "元の入力データ", "db'" => "並び順だけ違う入力データ"
reading_names Flowtract.Pipeline.closureSem_asTables : "sem" => "クエリの解釈", "reads" => "読むテーブル名の求め方", "unf" => "絞り込みの除去", "nodes" => "ノードの並び", "target" => "対象テーブル名"
reading_names Flowtract.Pipeline.withViews_view_failure : "sem" => "クエリの解釈", "reads" => "読むテーブル名の求め方", "unf" => "絞り込みの除去", "av" => "ビューのクエリ", "earlier" => "それより前のビュー", "db" => "入力データ"
reading_names Flowtract.Pipeline.withViews_unread : "sem" => "クエリの解釈", "reads" => "読むテーブル名の求め方", "unf" => "絞り込みの除去", "av" => "ビューのクエリ", "earlier" => "それより前のビュー"
reading_names Flowtract.Pipeline.closureSem_views_exact : "env" => "評価環境", "typed" => "型付け後の列の型", "cat" => "テーブルの列の型", "nodes" => "閉包のノード", "target" => "対象の名前"
reading_names Flowtract.Pipeline.stepExact_schema : "env" => "評価環境", "os" => "出力の列の型", "cat" => "テーブルの列の型"
reading_names Flowtract.Pipeline.Catalog.set : "cat" => "元の列の型の表"
reading_names Flowtract.Pipeline.inlined_permitted : "env" => "評価環境", "qv" => "ビューのクエリ"

/-! ## The dependency graph and the reading of artifacts -/

reading_names Flowtract.Dependency.checkClosure_refs : "root" => "起点の名前", "refs" => "SQLの参照", "S" => "依存の順", "n" => "ノードの名前"
reading_names Flowtract.Dependency.checkClosure_acyclic : "root" => "起点の名前", "S" => "依存の順", "n" => "届く名前"
reading_names Flowtract.Dependency.checkClosure_unique_names : "root" => "起点の名前", "S" => "依存の順"
reading_names Flowtract.Dependency.checkClosure_incremental_declared : "root" => "起点の名前", "S" => "依存の順", "n" => "ノードの名前"
reading_names Flowtract.Dependency.checkClosure_closed : "root" => "起点の名前", "S" => "依存の順", "n" => "届く名前"
reading_names Flowtract.Adapter.rejected_artifact_blocks_verification : "refs" => "SQL参照の算出関数", "store" => "成果物の置き場", "h" => "識別値の計算", "e" => "読み取り結果"
reading_names Flowtract.Adapter.incrementalProblem_none_iff : "inc" => "増分更新の宣言", "q" => "増分クエリ"
reading_names Flowtract.Adapter.candidates_toGraph : "refs" => "SQL参照の算出関数", "ref" => "探す名前"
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
reading_names Flowtract.Adapter.Dataform.table_read : "inc" => "増分更新の宣言", "j" => "文書", "t" => "テーブルの要素"
reading_names Flowtract.Adapter.Dbt.entries_read : "sec" => "節の名前", "kv" => "節の要素", "c" => "作成のコンパイル結果", "i" => "増分実行のコンパイル結果", "f" => "全件更新のコンパイル結果"
reading_names Flowtract.Adapter.Dbt.wrong_role_unusable : "cm" => "作成の状態のマニフェスト", "ic" => "増分の状態のコンパイル結果", "fc" => "全件更新のコンパイル結果", "xm" => "もう一方のマニフェスト", "ym" => "全件更新のマニフェスト", "id" => "実行の識別名", "rr" => "全件更新の実行結果", "rr#2" => "作成の状態の実行結果", "rr#3" => "増分の状態の実行結果", "c" => "作成のコンパイル結果", "i" => "増分実行のコンパイル結果"
reading_names Flowtract.Adapter.Dbt.runProblems_flag : "label" => "結果の名前", "rr" => "実行結果の文書"
reading_names Flowtract.Adapter.Dbt.runProblems_noflag : "label" => "結果の名前", "rr" => "実行結果の文書"
reading_names Flowtract.Adapter.Dbt.runProblems_ne_nil : "label" => "結果の名前", "wantFlag" => "求める全件更新の指定", "rr" => "実行結果の文書", "ok" => "受け付ける値"
reading_names Flowtract.Adapter.Dbt.run_unusable : "rr" => "実行結果の文書", "ok" => "受け付ける値", "c" => "作成のコンパイル結果", "i" => "増分実行のコンパイル結果", "f" => "全件更新のコンパイル結果", "m" => "マニフェスト", "k" => "引数の名前", "v" => "書かれた値"
reading_names Flowtract.Adapter.Dbt.flag_dependent_unsupported : "map" => "名前の対応表", "inc" => "増分実行のコンパイル結果", "fr" => "全件更新のコンパイル結果"
reading_names Flowtract.Adapter.Dbt.flag_dependence_warned : "kv" => "マニフェストのnodesの項目"
reading_names Flowtract.Adapter.Dbt.incremental_without_refresh_missing : "map" => "名前の対応表", "inc" => "増分実行のコンパイル結果", "e" => "モデルの要素"
reading_names Flowtract.Adapter.Dbt.incremental_without_result_missing : "map" => "名前の対応表", "fr" => "全件更新のコンパイル結果", "e" => "モデルの要素"
reading_names Flowtract.Adapter.Dbt.node_read : "id" => "識別名", "inc" => "増分更新の宣言", "c" => "作成のコンパイル結果", "i" => "増分実行のコンパイル結果", "f" => "全件更新のコンパイル結果", "m" => "マニフェスト", "e" => "モデルの要素"
reading_names Flowtract.Adapter.Dbt.nodeKind_supported : "inc" => "増分実行のコンパイル結果", "fr" => "全件更新のコンパイル結果"
reading_names Flowtract.Adapter.judgeTarget_kind : "same" => "増分も作成も同じSQLのノード"
reading_names Flowtract.Adapter.missing_result_unusable : "same" => "増分も作成も同じSQLのノード", "t" => "対象の指定", "x" => "ノードの名前", "C" => "依存閉包"
reading_names Flowtract.Adapter.read_delivered : "rep" => "読み取りの報告"

/-! ## The conversion, the translation, the protocol buffers, the declared schemas -/

reading_names Flowtract.GoogleSql.Resolved.derived_types_eq : "schemas" => "入力テーブルの宣言一覧", "cs" => "出力の列", "t" => "読むテーブルの宣言"
reading_names Flowtract.GoogleSql.Resolved.derived_names_eq : "cs" => "出力の列"
reading_names Flowtract.GoogleSql.Resolved.convert_preserves : "env" => "評価環境", "schemas" => "入力テーブルの宣言一覧", "db" => "全列の入力データ"
reading_names Flowtract.GoogleSql.Resolved.unread_irrelevant : "env" => "評価環境", "schemas" => "入力テーブルの宣言一覧", "db" => "全列の入力データ", "db'" => "もう一方の全列の入力データ"
reading_names Flowtract.GoogleSql.Resolved.message_fields_allowed : "allowed" => "許す項目の名前"
reading_names Flowtract.GoogleSql.Resolved.builtinName_of_builtin : "name" => "解析器の関数名", "id" => "シグネチャの番号"
reading_names Flowtract.GoogleSql.Resolved.Examples.chain_sound : "env" => "評価環境", "stamp" => "時刻の列の値"
reading_names Flowtract.Translate.translate_closure_sound : "env" => "評価環境", "sources" => "入力テーブルの宣言一覧", "items" => "変換したノードの並び", "target" => "対象の名前", "it" => "変換したノード", "db" => "全列の入力データ"
reading_names Flowtract.Translate.translate_dag_sound : "env" => "評価環境", "sources" => "入力テーブルの宣言一覧", "items" => "変換したノードの並び", "target" => "対象の名前", "db" => "全列の入力データ"
reading_names Flowtract.Translate.run_translated : "env" => "評価環境", "items" => "変換したノードの並び", "db" => "全列の入力データ"
reading_names Flowtract.Translate.translate_node_sound : "env" => "評価環境", "schemas" => "入力テーブルの宣言一覧", "db" => "全列の入力データ"
reading_names Flowtract.Translate.srcSem_success_typed : "env" => "評価環境", "os" => "出力の列の型", "k" => "テーブルの列の型"
reading_names Flowtract.Translate.final_file_only_on_success : "readMessage" => "読み取りの答えの文の作り方"
reading_names Flowtract.Translate.step_sound : "sha" => "SHA-256の計算", "toFile" => "ファイルへ書くかどうか", "db" => "全列の入力データ"
reading_names Flowtract.Translate.step_translated : "sha" => "SHA-256の計算", "toFile" => "ファイルへ書くかどうか"
reading_names Flowtract.Translate.static_responses : "sha" => "SHA-256の計算", "rs" => "差し替えた答えの一覧"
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
