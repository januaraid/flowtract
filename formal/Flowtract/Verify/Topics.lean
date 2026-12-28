import Flowtract.Translate.Step
import Flowtract.Verify.Asks

/-!
# Flowtract.Verify.Topics — the fact an outside premise is about

Several premises of a report say the same fact, or a part of it. This module names the facts and puts the premises of one fact together.
The text report (`premiseLines`) and the catalog (`ModelConditions.json`) use it. What somebody has to confirm is told by the asks the
premises are built from (`Flowtract.Ask`); no fact has a text of its own beside them.

意味: 外部の前提を、同じ事実ごとに 1 つにまとめる。文の報告とカタログが、同じまとめ方を使う。
確認することは、前提の文を組み立てている一覧（`Flowtract.Ask`）から書き、事実ごとの文を別には持たない。
-/

namespace Flowtract.Verify.ModelConditions

open Flowtract.Adapter (Json)

/-- **The fact an entry is about.** The rule for an unknown entry is `other`: it keeps its text.

意味: 実行環境について確認する事実の種類。知らない文は `other` として、その文のまま持つ。 -/
inductive Topic where
  | artifacts
  | interference
  | update
  | macros
  | retry
  | compileState
  | refreshFlag
  | version
  | execution
  | expiration
  | timeZone
  | statements
  | inputs
  | visible
  | viewReading
  | earlier
  | refreshedRows
  | collation
  | inputSchema
  | existingSchema
  | contracts
  | capacity
  | moment
  | other (text : String)
  deriving DecidableEq, Repr

/-- 意味: 事実の短い呼び名（日本語）。 -/
def Topic.nameJa : Topic → String
  | .artifacts => "成果物"
  | .interference => "ほかの処理からの書き込み"
  | .update => "作成・更新の処理"
  | .macros => "プロジェクトのマクロ"
  | .retry => "ジョブの送り直し"
  | .compileState => "コンパイル時の状態"
  | .refreshFlag => "フルリフレッシュの指定"
  | .version => "ツールのバージョン"
  | .execution => "ノードの実行"
  | .expiration => "テーブルと行の期限"
  | .timeZone => "既定のタイムゾーン"
  | .statements => "ノードが送る文の条件"
  | .inputs => "1 つの文が何度も読みうる入力"
  | .visible => "行と値を隠す設定"
  | .viewReading => "ビューを読む時点"
  | .earlier => "過去の時点の内容"
  | .refreshedRows => "ビューが返す行の時点"
  | .collation => "既定の照合順序"
  | .inputSchema => "外部入力テーブルのスキーマ"
  | .existingSchema => "既にあるテーブルのスキーマ"
  | .contracts => "外部の処理の契約"
  | .capacity => "実行環境の容量"
  | .moment => "実行の時点"
  | .other _ => "その他"

/-- 意味: 事実の短い呼び名（英語）。文の報告と、案内の「何で確かめるか」の表で使う。 -/
def Topic.nameEn : Topic → String
  | .artifacts => "Compiled artifacts"
  | .interference => "Other writers"
  | .update => "Statements of the framework"
  | .macros => "Macros of the project"
  | .retry => "Jobs sent again"
  | .compileState => "Compile results of dbt"
  | .refreshFlag => "Full-refresh flag"
  | .version => "Tool version"
  | .execution => "The run"
  | .expiration => "Expiration"
  | .timeZone => "Default time zone"
  | .statements => "Statements of single nodes"
  | .inputs => "Inputs that one statement may read several times"
  | .visible => "Hidden rows and values"
  | .viewReading => "Reading the view"
  | .earlier => "Contents at an earlier point in time"
  | .refreshedRows => "Contents behind the rows of the view"
  | .collation => "Default collation"
  | .inputSchema => "Input tables"
  | .existingSchema => "Existing tables"
  | .contracts => "Contracts"
  | .capacity => "Capacity of the environment"
  | .moment => "Moment of the run"
  | .other _ => "Other"

/-- Every fact once, in a fixed order; the last one stands for every text no fact is known of.

意味: 事実の一覧。決まった順に並ぶ。最後の「その他」は、知らない文のどれをも代表する。 -/
def Topic.all : List Topic :=
  [.artifacts, .interference, .update, .macros, .retry, .compileState, .refreshFlag, .version, .execution, .expiration, .timeZone, .statements,
    .inputs, .visible, .viewReading, .earlier, .refreshedRows, .collation, .inputSchema, .existingSchema, .contracts, .capacity, .moment,
    .other ""]

theorem Topic.nameEn_listed (t : Topic) : t.nameEn ∈ Topic.all.map Topic.nameEn := by
  cases t <;> simp [Topic.all, Topic.nameEn]

/-- 意味: 事実が、パイプラインのテーブルや設定ごとに違うか、どの実行でも同じことを求めるか、信頼するだけのものか。 -/
inductive Place where
  | pipeline
  | everyRun
  | trusted
  deriving DecidableEq, Repr

/-- 意味: 文の報告で、事実を挙げる場所（`Verify.groupPlace` が、名前を挙げる項目などを、このパイプラインのところに移す）。知らない文は、このパイプラインについてのものとして挙げる。 -/
def Topic.place : Topic → Place
  | .artifacts | .interference | .retry | .compileState | .version | .execution | .capacity | .moment => .everyRun
  | .update => .trusted
  | _ => .pipeline

/-- 意味: ノードが送る文についての項目に、初めに書く文。文ごとに違う条件はもとの文が挙げるので、そのことを述べる。 -/
def Topic.leadJa : Topic → List String
  | .statements => ["ノードが送る文について、もとの文が挙げる条件が成り立つこと。例えば、期限の付いた途中のテーブルを、期限より前に読み終えること、前からあるテーブルの列の制限が、作成の文より厳しくないこと。"]
  | _ => []

/-- **What a text asks for, in Japanese; the text itself where the list has no Japanese for it**, so that a premise is never passed over in silence, for
example the text of a saved result that another version wrote.

意味: 前提の文 `t` が確認するよう求めることの、日本語。行も列も変えない文についての前提は、まとめて 1 つの文にする。日本語の無い文（ほかの版が
保存した結果の文など）は、書かれていたまま。 -/
def asksJa (t : String) : List String :=
  if GoogleSql.Tree.isPassed t then ["対象に挙げたテーブルでは、権限や説明などを設定する文も成功すること。"]
  else
    let js := (asksOf t).map (·.ja)
    if js.contains "" then [t] else js

theorem asksJa_said {t : String} (h : t ≠ "") : asksJa t ≠ [] ∧ ∀ x ∈ asksJa t, x ≠ "" := by
  unfold asksJa
  split
  · exact ⟨by simp, fun x hx => by rw [List.mem_singleton.1 hx]; decide +kernel⟩
  · dsimp only
    split
    · exact ⟨by simp, fun x hx => by rw [List.mem_singleton.1 hx]; exact h⟩
    · rename_i hc
      exact ⟨by simpa using asksOf_ne t, fun x hx e => hc (List.contains_iff_mem.2 (e ▸ hx))⟩

/-- 意味: 報告の外部の前提 1 件。種類の語、文、関わるテーブル。 -/
structure Entry where
  kind : String
  text : String
  tables : List String := []
  deriving DecidableEq, Repr

/-- 意味: 外部の前提 1 件に記録された、関わるテーブル。 -/
def tablesIn (premise : Json) : List String :=
  ((premise.get? "tables").bind Json.strs?).getD (premise.getStr? "table").toList

/-- 意味: 外部の前提 1 件の JSON の値から、事実ごとにまとめるのに要る項目を取り出したもの。 -/
def entryOf (premise : Json) : Entry :=
  ⟨(premise.getStr? "kind").getD "", (premise.getStr? "text").getD "", tablesIn premise⟩

/-- The texts of the reading (`Adapter.outsidePremises`) and of the environment (`Tree.environmentPremises`), each with the fact it is about.

意味: 成果物と SQL の読み取りが挙げる前提の文と、それが述べる事実。 -/
def readingTopics : List (String × Topic) :=
  [ (Adapter.unmodifiedPremise, .artifacts),
    (Adapter.noInterferencePremise, .interference),
    (Adapter.standardStatementsPremise, .update),
    (Adapter.ownMacrosPremise, .macros),
    (Adapter.retryPremise, .retry),
    (Adapter.emptyTablePremise, .update),
    (Adapter.plainObjectsPremise, .execution),
    (Adapter.viewOverViewPremise, .execution),
    (Adapter.incrementalOverPremise, .execution),
    (Adapter.snapshotOverPremise, .execution),
    (Adapter.materializedOverPremise, .execution),
    (Adapter.compileStatePremise, .compileState),
    (Adapter.compileSamePremise, .compileState),
    (Adapter.fullRefreshPremise, .refreshFlag),
    (Adapter.versionPremise, .version),
    (Adapter.completeRunPremise, .execution),
    (Adapter.expirationPremise, .expiration),
    (GoogleSql.Tree.zonePremise, .timeZone),
    (GoogleSql.Tree.stampPremise, .timeZone),
    (GoogleSql.Tree.datetimePremise, .timeZone),
    (Translate.zoneReadingPremise, .timeZone),
    (Adapter.undeclaredExpirationPremise, .expiration),
    (Translate.defaultCollationPremise, .collation) ]

/-- 意味: 前提 1 件が述べる事実。報告の前提は種類の語で（文が成功するという前提は、行も列も変えない文についてなら、実行の成功の一部とする）、読み取りの前提と、ビューを読む時点の前提と、過去の時点の内容の前提は、文の完全一致で決める。どちらでもなければ、その文のままの項目にする。 -/
def topicOf (e : Entry) : Topic :=
  if e.kind = "noInterference" then .interference
  else if e.kind = "standardUpdate" then .update
  else if e.kind = "sqlValidity" then .execution
  else if e.kind = "statementSuccess" then (if GoogleSql.Tree.isPassed e.text then .execution else .statements)
  else if e.kind = "inputSchema" then .inputSchema
  else if e.kind = "existingSchema" then .existingSchema
  else if e.kind = "contract" then .contracts
  else if e.kind = "executionEnvironment" then .capacity
  else if e.kind = "currentTime" then .moment
  else if e.kind = "inputsUnchanged" then .inputs
  else if e.kind = "rowsVisible" then .visible
  else if e.text = Translate.viewReadingPremise ∨ e.text = Translate.materializedReadingPremise then .viewReading
  else if e.text = Translate.staleReadingPremise then .refreshedRows
  else if e.text = Translate.versionPremise then .earlier
  else if e.text = Translate.droppedPremise then .execution
  else match readingTopics.find? (·.1 == e.text) with
    | some x => x.2
    | none => .other e.text

/-- 意味: まとめた項目 1 つ。事実、関わるテーブル、もとの前提の文。 -/
structure Item where
  topic : Topic
  tables : List String
  sources : List String
  deriving DecidableEq, Repr

/-- The asks of the texts, each once; the entries of the item stand beside it with their full texts.

意味: 項目について確認すること（日本語）。もとの前提の文を組み立てている一覧から、同じものを 1 度ずつ書く。ノードが送る文の項目では、
日本語の無い文の代わりに、もとの文を見るように述べる文が初めに立つ。 -/
def Item.said (i : Item) : List String :=
  match i.topic.leadJa with
  | [] => (i.sources.flatMap asksJa).eraseDups
  | l => l ++ (i.sources.flatMap fun s => ((asksOf s).map (·.ja)).filter (· != "")).eraseDups

def Item.textJa (i : Item) : String := String.join i.said

theorem join_ne {l : List String} (h : ∃ x ∈ l, x ≠ "") : String.join l ≠ "" := by
  obtain ⟨x, hx, hn⟩ := h
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hx
  intro e
  have e := congrArg String.toList e
  simp only [String.toList_join, List.flatMap_append, List.flatMap_cons, String.toList_empty, List.append_eq_nil_iff] at e
  exact hn (String.toList_eq_nil_iff.1 e.2.1)

/-- 題名: まとめた項目は、もとの前提の文が 1 つでも空でなければ、確認することを必ず述べる（名前だけの項目にならない）

変数:
* `i` — まとめた項目。例: ほかの版が保存した結果の、文の変わった前提だけの項目 -/
theorem Item.textJa_said (i : Item) (h : ∃ s ∈ i.sources, s ≠ "") : i.textJa ≠ "" := by
  apply join_ne
  unfold Item.said
  split
  · obtain ⟨s, hs, hn⟩ := h
    obtain ⟨h1, h2⟩ := asksJa_said hn
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h1
    exact ⟨x, List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨s, hs, hx⟩), h2 x hx⟩
  · rename_i hl
    unfold Topic.leadJa at hl ⊢
    split at hl
    · exact ⟨_, List.mem_append_left _ (List.mem_singleton.2 rfl), by decide +kernel⟩
    · exact absurd rfl hl

/-- 意味: 一覧 `xs` を、事実 `f` ごとにまとめたもの。事実は、最初に現れた順に並ぶ。カタログ（`itemsOf`）と文の報告（`premiseGroups`）が使う。 -/
def grouped {α : Type} (f : α → Topic) (xs : List α) : List (Topic × List α) :=
  (xs.map f).eraseDups.map fun t => (t, xs.filter (f · = t))

theorem grouped_covers {α : Type} (f : α → Topic) (xs : List α) :
    (∀ x ∈ xs, ∃ g ∈ grouped f xs, g.1 = f x ∧ x ∈ g.2) ∧ (∀ g ∈ grouped f xs, g.2 ≠ [] ∧ ∀ x ∈ g.2, x ∈ xs ∧ f x = g.1) := by
  refine ⟨fun x hx => ⟨_, List.mem_map_of_mem (List.mem_eraseDups.2 (List.mem_map_of_mem hx)), rfl, List.mem_filter.2 ⟨hx, by simp⟩⟩, fun g hg => ?_⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hg
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 ht)
  exact ⟨List.ne_nil_of_mem (List.mem_filter.2 ⟨hx, by simp⟩), fun y hy => by simpa using List.mem_filter.1 hy⟩

/-- **The entries, one item per fact**, in the order in which the facts first occur.

意味: 前提の一覧を、事実ごとに 1 項目にまとめたもの。最初に現れた順に並べる。 -/
def itemsOf (es : List Entry) : List Item :=
  (grouped topicOf es).map fun g =>
    { topic := g.1
      tables := (g.2.flatMap (·.tables)).eraseDups
      sources := (g.2.map (·.text)).eraseDups }

/-- 題名: 報告が挙げる前提は、どれも、まとめた項目のどれかに、文もテーブルも残ったまま入る

**Nothing is lost by putting the entries together**: every entry is in the item of its fact, with
its text and its tables; and every text an item lists is the text of an entry about that fact.

**前提をまとめても、漏れるものは無い。** どの前提も、その事実の項目に、文とテーブルが残る。項目が挙げる
文は、どれも、その事実についての前提の文である。

変数:
* `es` — 報告が挙げる前提の一覧。例: 他からの書き込みが無いこと、標準の更新であること -/
theorem itemsOf_covers (es : List Entry) :
    (∀ e ∈ es, ∃ i ∈ itemsOf es, i.topic = topicOf e ∧ e.text ∈ i.sources ∧
      ∀ t ∈ e.tables, t ∈ i.tables) ∧
    (∀ i ∈ itemsOf es, ∀ s ∈ i.sources, ∃ e ∈ es, topicOf e = i.topic ∧ e.text = s) := by
  constructor
  · intro e he
    obtain ⟨g, hg, h1, h2⟩ := (grouped_covers topicOf es).1 e he
    exact ⟨_, List.mem_map_of_mem hg, h1, List.mem_eraseDups.2 (List.mem_map_of_mem h2),
      fun t ht => List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨e, h2, ht⟩)⟩
  · intro i hi s hs
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hi
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 hs)
    obtain ⟨h1, h2⟩ := ((grouped_covers topicOf es).2 g hg).2 e he
    exact ⟨e, h1, h2, rfl⟩

/- The constants are compared by their names: unfolding the texts would be slow. -/
local macro "in_topics" : tactic =>
  `(tactic| (simp only [readingTopics, List.map_cons, List.map_nil]; repeat (first | with_reducible exact List.mem_cons_self | with_reducible apply List.mem_cons_of_mem)))

/-- 題名: 成果物の読み取りが挙げる前提には、どれも、決まった事実が対応する（「その他」にならない）

**Every premise the reading lists is about a known fact.** So a changed wording of the reading
without its entry here is noticed when the specification is built, not on a page.

**成果物の読み取りが挙げる前提は、どれも、この表にある。**

変数:
* `r` — 読み取りの結果。例: dbt のコンパイル結果 1 つを読んだ結果
* `p` — 読み取りが挙げる前提の文 -/
theorem reading_known (r : Adapter.Reading) (p : String) (h : p ∈ Adapter.outsidePremises r) :
    p ∈ readingTopics.map (·.1) := by
  unfold Adapter.outsidePremises at h
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (((h | h | h | h | h | h) | h) | h) | h
  iterate 6 (rw [h]; in_topics)
  · split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h | h | h <;> (rw [h]; in_topics)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h <;> (rw [h]; in_topics)
  · split at h
    · cases h
    · (rw [List.mem_singleton.1 h]; in_topics)
  · split at h
    · (rw [List.mem_singleton.1 h]; in_topics)
    · cases h

/-- 題名: 閉包について挙げる前提にも、どれも、決まった事実が対応する（「その他」にならない） -/
theorem closure_known (r : Adapter.Reading) (nodes : List Adapter.RawNode) (declared : Bool) (p : String)
    (h : p ∈ Adapter.closurePremises r nodes declared) : p ∈ readingTopics.map (·.1) := by
  obtain ⟨q, hq, h⟩ := List.mem_filterMap.1 h
  unfold Adapter.premiseFor at h
  split at h
  · split at h <;> cases h
    in_topics
  · split at h <;> cases h
    · in_topics
    · exact reading_known r p hq

/-- 題名: 実行環境について挙げる前提には、どれも、決まった事実が対応する（「その他」にならない） -/
theorem environment_known : ∀ t ∈ GoogleSql.Tree.environmentPremises, t ∈ readingTopics.map (·.1) := by
  intro t ht
  simp only [GoogleSql.Tree.environmentPremises, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with h | h | h <;> (rw [h]; in_topics)

end Flowtract.Verify.ModelConditions
