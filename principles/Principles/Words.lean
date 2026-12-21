import Principles.Structure

/-!
# Principles.Words — the words of the readings

What the definitions and variables in the propositions of this project are called when the
catalog reads them in Japanese. Most words come with the formal package; the definitions of the
product named here have none there, because no requirement of the product refers to them.
-/

namespace Principles

open Flowtract Flowtract.Reading

reading_noun requirementWords : "判断原則" := Requirement
reading_noun conditionWords : "原則の条件" := Condition
reading_noun requirementsWords : "判断原則の一覧" := requirements
reading_phrase requirementConditions (r : Requirement) : "{r}の条件の一覧" := r.conditions
reading_phrase conditionStatements (c : Condition) : "{c}に挙げた形式命題の一覧" := c.statements
reading_phrase conditionDescription (c : Condition) : "{c}の説明" := c.description

/-! ## Variables -/

reading_names written_proof_counts_after_check : "i" => "検証の入力", "p" => "要件体系の命題", "used" => "使う前提", "en" => "証拠の組", "d" => "充足可能性の識別値"
reading_names open_conditions_say_how_to_check : "r" => "対象の原則", "c" => "対象の条件", "k" => "記載事項"
reading_names product_open_conditions_give_reason : "r" => "対象の要件", "c" => "対象の条件"
reading_names product_open_conditions_say_how_to_check : "r" => "対象の要件", "c" => "対象の条件", "k" => "記載事項"
reading_names proved_requirement_has_no_open_condition : "cs" => "条件別の結果", "c" => "条件の結果"
reading_names present_state_needs_correspondence : "ts" => "対象別の内容", "tg" => "対象の名前", "x" => "要件の状況", "t" => "対象の内容"
reading_names writes_stay_in_named_places : "dir" => "出力先", "name" => "ファイル名"
reading_names shared_condition_is_counted_once : "marks" => "要件別の条件印", "refs" => "要件の参照の並び"
reading_names internal_name_in_reading_is_listed : "x" => "検査の材料", "p" => "対象の場所", "d" => "対象の宣言", "r" => "対象の記録", "n" => "残った名前", "f" => "該当の指摘"
reading_names catalog_keeps_every_condition : "group" => "索引名", "x" => "対象の要件", "c" => "対象の条件", "i" => "カタログの項目", "p" => "項目の条件"
reading_names rewording_does_not_change_outcome : "s" => "元の要件体系", "t" => "改稿後の要件体系"
reading_names same_reading_same_proposition : "ix" => "文法の索引", "meaning" => "項の組み立て方", "ans" => "命題Aへの答え", "ans'" => "命題Bへの答え", "l" => "構造A", "l'" => "構造B", "a" => "命題A", "b" => "命題B"
reading_names task_rules_have_one_source : "c" => "検査器", "ctx" => "ツールの情報", "w" => "渡す作業", "d" => "作業の説明"
reading_names dropped_requirement_is_listed : "old" => "前の版の要件一覧", "new" => "今の版の要件一覧", "o" => "前の版の要件", "n" => "今の版の要件"

end Principles
