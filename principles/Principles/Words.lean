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

/-! ## Descriptions and requirement systems -/

reading_phrase confirmOf (d : Describe.ConditionText) : "{d}に書いた、基準と確かめ方の一覧" := d.confirm
reading_noun confirmNoun : "確認事項" := Describe.Confirm
reading_phrase confirmWhat (k : Describe.Confirm) : "{k}の基準" := k.what
reading_phrase confirmHow (k : Describe.Confirm) : "{k}の確かめ方" := k.how
reading_phrase systemItemsWords (g : String) (s : Spec.System) :
    "{s}を、索引{g}のカタログの項目にしたもの" := Describe.Check.systemItems g s
reading_phrase conditionText (c : Spec.Condition) : "{c}の文" := c.text
reading_phrase specConditionDescription (c : Spec.Condition) : "{c}の説明" := c.description
reading_phrase nameText (n : Lean.Name) : "{n}を文字で書いたもの" := n.toString

/-! ## The quality check of the readings -/

reading_noun qualityInput : "品質検査の入力" := Quality.Input
reading_noun qualityPlace : "掲載場所" note "命題が挙がっている、要件とその条件。" := Quality.Place
reading_noun qualityDecl : "検査する宣言" := Quality.Decl
reading_noun qualityFacts : "読み下しの記録" note "宣言 1 つの読み下しについて、カタログを作るプログラムが見つけたこと。" := Quality.ReadingFacts
reading_noun qualityFinding : "品質検査の指摘" := Quality.Finding
reading_phrase inputPlaces (x : Quality.Input) : "{x}にある掲載場所の一覧" := x.places
reading_phrase inputDecls (x : Quality.Input) : "{x}にある宣言の一覧" := x.decls
reading_phrase declName (d : Quality.Decl) : "{d}の名前" := d.name
reading_phrase placeDeclaration (p : Quality.Place) : "{p}に挙げた命題の名前" := p.declaration
reading_phrase declReading (d : Quality.Decl) : "{d}の読み下しの記録" := d.reading
reading_phrase factsBare (r : Quality.ReadingFacts) : "{r}にある、内部の名前のまま残った語の一覧" := r.bare
reading_phrase qualityFindings (x : Quality.Input) : "{x}についての指摘の一覧" := Quality.findings x
reading_phrase findingPlace (f : Quality.Finding) : "{f}が指す掲載場所" := f.place
reading_phrase findingIssue (f : Quality.Finding) : "{f}の内容" := f.issue
reading_phrase issueBareName (n : String) : "内部の名前{n}が残っているという指摘" := Quality.Issue.bareName n

/-! ## Variables -/

reading_names open_conditions_say_how_to_check : "r" => "対象の原則", "c" => "対象の条件", "k" => "記載事項"
reading_names proved_requirement_has_no_open_condition : "cs" => "条件別の結果", "c" => "条件の結果"
reading_names claimed_origin_does_not_change_verdict : "b" => "書き換えた来歴"
reading_names present_state_needs_correspondence : "ts" => "対象別の内容", "tg" => "対象の名前", "x" => "要件の状況", "t" => "対象の内容"
reading_names unused_only_when_established : "a" => "前提"
reading_names writes_stay_in_named_places : "dir" => "出力先", "name" => "ファイル名"
reading_names shared_requirement_is_counted_once : "state" => "状況の求め方", "refs" => "要件の参照の並び"
reading_names internal_name_in_reading_is_listed : "x" => "検査の材料", "p" => "対象の場所", "d" => "対象の宣言", "r" => "対象の記録", "n" => "残った名前", "f" => "該当の指摘"
reading_names catalog_keeps_every_condition : "group" => "索引名", "r" => "対象の要件", "c" => "対象の条件", "i" => "カタログの項目", "p" => "項目の条件", "x" => "命題"
reading_names rewording_does_not_change_outcome : "s" => "元の要件体系", "t" => "改稿後の要件体系"
reading_names same_reading_same_proposition : "ix" => "文法の索引", "meaning" => "項の組み立て方", "ans" => "命題Aへの答え", "ans'" => "命題Bへの答え", "l" => "構造A", "l'" => "構造B", "a" => "命題A", "b" => "命題B"

end Principles
