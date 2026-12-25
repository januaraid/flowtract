import Flowtract.Verify.Saved

/-!
# Flowtract.Verify.ModelConditions — what has to be confirmed of the real environment

A verification report lists, under `outsidePremises`, what the formal model needs from the
environment the pipeline runs in, besides the declared schemas: some entries come from the
report, some from the reading of the artifacts, and several say the same fact in other words.
This module names the fact each entry is about and puts the entries of one fact together, so
that a reader is told every fact once. Nothing is left out: an entry whose text is not known
is an item of its own (`itemsOf_covers`), and the entries of an item stay with it.

That the short Japanese text of a fact says what its entries say is not proved: it is a text for
people and a review matter. The entries are kept beside it.

意味: 検証の報告が挙げる外部の前提のうち、宣言されたスキーマ以外のもの（形式モデルが実際の動作と
合うための条件）を、同じ事実ごとに 1 つにまとめる。知らない文はそれだけで 1 項目にするので、漏れない。
-/

namespace Flowtract.Verify.ModelConditions

open Flowtract.Adapter (Json)

/-- **The fact an entry is about.** The rule for an unknown entry is `other`: it keeps its text.

意味: 実行環境について確認する事実の種類。知らない文は `other` として、その文のまま持つ。 -/
inductive Topic where
  | artifacts
  | interference
  | update
  | validity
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
  | other (text : String)
  deriving DecidableEq, Repr

/-- 意味: 事実の短い呼び名（日本語）。 -/
def Topic.nameJa : Topic → String
  | .artifacts => "成果物"
  | .interference => "ほかの処理からの書き込み"
  | .update => "作成・更新の処理"
  | .validity => "SQL の有効性と実行環境の障害"
  | .compileState => "コンパイル時の状態"
  | .refreshFlag => "フルリフレッシュの指定"
  | .version => "ツールのバージョン"
  | .execution => "ノードの実行"
  | .expiration => "テーブルと行の期限"
  | .timeZone => "既定のタイムゾーン"
  | .statements => "ノードが送る文の条件"
  | .inputs => "実行中の入力テーブル"
  | .visible => "行と値を隠す設定"
  | .viewReading => "ビューを読む時点"
  | .earlier => "過去の時点の内容"
  | .refreshedRows => "ビューが返す行の時点"
  | .other _ => "その他"

/-- 意味: 確認する内容を述べる文（日本語）。知らない文は、書かれていたまま。 -/
def Topic.textJa : Topic → String
  | .artifacts => "検証した成果物が、実行するプロジェクトを実行時と同じ設定でコンパイルした、公式 CLI の出力そのものであること。"
  | .interference => "検証対象に含まれない処理（ほかのジョブやフック、ほかのプロジェクト、手作業）が、検証したテーブルに書き込まないこと。"
  | .update => "テーブルとビューを作成・更新するためにフレームワークが実際に送る文が、Flowtract が成果物から書いた文と、内容も順序も同じであること。"
  | .validity => "SQL が、実行する BigQuery で構文や型のエラーにならないこと。権限、割り当て、資源の上限、基盤の障害による失敗は、検証の対象外であること。"
  | .compileState => "渡したコンパイル結果がそれぞれ申告どおりの状態でコンパイルされたもので、SQL が実行時の変数や環境によって変わらないこと。"
  | .refreshFlag => "テーブルとビュー、再作成しないモデルの SQL が、フルリフレッシュの指定によって変わらないこと。"
  | .version => "使用したバージョンの成果物の形式と実行される文が、動作を確認したバージョンと同じであること。"
  | .execution => "検証したテーブルを作る処理が、依存の順に、コンパイル時と同じ変数や指定で実行され、すべて成功すること。"
  | .expiration => "期限のあるテーブルは、その時刻より前に読むこと。宣言に無い分割の期限（入力テーブル、既存のテーブル、データセットの設定）によって、検証したテーブルや入力テーブルの行が消えないこと。"
  | .timeZone => "SQL を実行する環境の既定のタイムゾーンが UTC であること（プロジェクト、組織、ジョブのどれにも、別の既定が設定されていないこと）。検証したビューが既定のタイムゾーンを使うなら、ビューを読むクエリでも同じであること。"
  | .statements => "ノードが送る文について、もとの文が挙げる条件が成り立つこと。例えば、権限や説明を設定する文が成功すること、期限の付いた途中のテーブルを、期限より前に読み終えること、前からあるテーブルの列の制限が、作成の文より厳しくないこと。"
  | .inputs => "外部の入力テーブルの行が、1 回の実行の間に変わらないこと。変わると、パイプラインのテーブルが、違う時点の行から作られる。1 つの文だけが読む入力は、その文の中で同じであればよい。同じ入力を読む文は、ビューを読む人の文も含め、どれも同じ行と値を見ること（同じアカウントで実行するか、アクセスの設定が見えるものを違えない）。"
  | .visible => "パイプラインを実行するアカウントに、行を次の実行に持ち越すテーブルの、すべての行が本当の値で見えること。行アクセスポリシーやデータマスキングが隠すと、後の文が、書かれたものと違う行や値を読む。"
  | .viewReading => "ビューを読むとき、もとのテーブルが 1 回の実行の結果のままで、ビューが直接読む外部の入力テーブルも、その実行のときと同じ行を持つこと。INFORMATION_SCHEMA のビューと __TABLES__ は、ビューの 1 回の評価の中で同じであればよい。"
  | .earlier => "SQL が過去の時点の内容で読むテーブルについて、時点が計算でき、NULL でも未来でもなく、テーブルのタイムトラベルの期間の中にあること。読まれるものが、その時点に、ビューではなくテーブルで、過去の版として宣言した列を持っていたこと。"
  | .refreshedRows => "マテリアライズドビューは、もとのテーブルより古い行を返すことがある。1 回の答えのもとになった内容が、もとのテーブルごと、パーティションごとに時点が違っていても、書き込まれたばかりの行が欠けていても、宣言したスキーマと明示した前提を満たすこと。パイプラインのテーブルを読むなら、その内容は、いまの SQL の、最後まで終わった 1 回の実行が残したものであること。返る行が最新であることは、検証していない。"
  | .other t => t

/-- 意味: 報告の外部の前提 1 件。種類の語、文、関わるテーブル。 -/
structure Entry where
  kind : String
  text : String
  tables : List String := []
  deriving DecidableEq, Repr

/-- The texts of the reading (`Adapter.outsidePremises`) and of the environment (`Tree.environmentPremises`), each with the fact it is about.

意味: 成果物と SQL の読み取りが挙げる前提の文と、それが述べる事実。 -/
def readingTopics : List (String × Topic) :=
  [ ("The compiled artifacts are the unmodified output of the official CLI for the project that is run, compiled with the settings of the run.", .artifacts),
    (Adapter.noInterferencePremise, .interference),
    (Adapter.standardStatementsPremise, .update),
    ("dbt: each compile result was compiled in the state the option names (--compiled: the incremental tables do not exist; --compiled-incremental: they exist; --compiled-full-refresh: with the full-refresh flag), and the SQL does not depend on anything else that differs between compile and run (variables, target, environment, time, results of queries during rendering).", .compileState),
    ("dbt: the SQL of no table, no view and no model declared never to be rebuilt (full_refresh: false) depends on the full-refresh request of a run (flags.FULL_REFRESH reaches the body of every model; the formal model has one query for a table or view and no full-refresh run for a model that is never rebuilt). Without --compiled-full-refresh nothing was compared; with it one rendering under the flag was compared. The models concerned are named in warnings (flag_dependence_not_checked, flag_dependence_one_rendering).", .refreshFlag),
    ("The tool version is not the examined one: compatibility of the artifact format and of the executed statements is assumed, not confirmed.", .version),
    ("Every node of the dependency closure that a run executes succeeds, and the nodes are run in the order of their dependencies, with the variables, target and flags of the compile results. After a failure, a run of a part of the closure or a run in another order, the tables are not those of the formal model.", .execution),
    ("Nothing removes rows or tables of the closure by age while they are read, beyond the loss of rows the project declares (a partition expiration in the settings of a node, or the member expires of an input table): every table or view with an expiration, also one that comes from a default of its dataset, is read before that time, and no table, neither an input nor one that the pipeline makes, has a partition expiration that is not declared, neither of its own nor from the default partition expiration of its dataset, which every new partitioned table takes. Such settings are not in the compiled artifacts. Where a declared expiration is used to tell which rows can be gone, the table has the declared partitioning, its expiration is and was never shorter than declared, every statement has read its rows within 24 hours after it began, and every reader of the results reads them within 24 hours after the last statement that wrote them began.", .expiration),
    (GoogleSql.Tree.zonePremise, .timeZone),
    (GoogleSql.Tree.datetimePremise, .timeZone),
    (Translate.zoneReadingPremise, .timeZone) ]

/-- 意味: 前提 1 件が述べる事実。報告の前提は種類の語で、読み取りの前提と、ビューを読む時点の前提と、過去の時点の内容の前提は、文の完全一致で決める。どちらでもなければ、その文のままの項目にする。 -/
def topicOf (e : Entry) : Topic :=
  if e.kind = "noInterference" then .interference
  else if e.kind = "standardUpdate" then .update
  else if e.kind = "sqlValidity" ∨ e.kind = "sqlValidityScope" then .validity
  else if e.kind = "statementSuccess" then .statements
  else if e.kind = "inputsUnchanged" then .inputs
  else if e.kind = "rowsVisible" then .visible
  else if e.text = Translate.viewReadingPremise ∨ e.text = Translate.materializedReadingPremise then .viewReading
  else if e.text = Translate.staleReadingPremise then .refreshedRows
  else if e.text = Translate.versionPremise then .earlier
  else match readingTopics.find? (·.1 == e.text) with
    | some x => x.2
    | none => .other e.text

/-- 意味: まとめた項目 1 つ。事実、関わるテーブル、もとの前提の文。 -/
structure Item where
  topic : Topic
  tables : List String
  sources : List String
  deriving DecidableEq, Repr

/-- **The entries, one item per fact**, in the order in which the facts first occur.

意味: 前提の一覧を、事実ごとに 1 項目にまとめたもの。最初に現れた順に並べる。 -/
def itemsOf (es : List Entry) : List Item :=
  (es.map topicOf).eraseDups.map fun t =>
    { topic := t
      tables := ((es.filter (topicOf · = t)).flatMap (·.tables)).eraseDups
      sources := ((es.filter (topicOf · = t)).map (·.text)).eraseDups }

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
    refine ⟨_, List.mem_map.2 ⟨topicOf e, List.mem_eraseDups.2 (List.mem_map_of_mem he), rfl⟩,
      rfl, ?_, ?_⟩
    · exact List.mem_eraseDups.2 (List.mem_map_of_mem (List.mem_filter.2 ⟨he, by simp⟩))
    · intro t ht
      exact List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨e, List.mem_filter.2 ⟨he, by simp⟩, ht⟩)
  · intro i hi s hs
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hi
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 hs)
    obtain ⟨he, ht⟩ := List.mem_filter.1 he
    exact ⟨e, he, by simpa using ht, rfl⟩

-- With `reading_known`: every premise the reading lists has a Japanese text.
#guard readingTopics.all fun t => (ReportJa.ja t.1).isSome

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
  simp only [readingTopics, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
  rcases h with ((h | h | h | h | h) | h) | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
  · split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr (.inl h))))
    · cases h
  · split at h
    · cases h
    · exact .inr (.inr (.inr (.inr (.inr (.inl (List.mem_singleton.1 h))))))

/-- 題名: 実行環境について挙げる前提には、どれも、決まった事実が対応する（「その他」にならない） -/
theorem environment_known : ∀ t ∈ GoogleSql.Tree.environmentPremises, t ∈ readingTopics.map (·.1) := by
  intro t ht
  simp only [GoogleSql.Tree.environmentPremises, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;> simp only [readingTopics, List.map_cons, List.map_nil, List.mem_cons, true_or, or_true]

/-- **Whether a premise of this kind is a condition of the model as a whole**, told in the list of this module. Every other kind, among them
every kind nobody has thought of yet, has a row of its own in the table of the premises (`Viewer.premise_there`): the list of kinds stands
here once, and what is not in it is not lost.

意味: 外部の前提 1 件の種類が、形式モデル全体が実際の動作と合うための条件か。そうなら、実行環境について確認することの一覧に、事実ごとにまとめて
示す。ほかの種類は、知らない種類も含めて、前提の表に 1 件ずつ示す。 -/
def general (premise : Json) : Bool :=
  ["noInterference", "standardUpdate", "sqlValidity", "sqlValidityScope", "statement", "statementSuccess", "inputsUnchanged", "rowsVisible"].contains
    ((premise.getStr? "kind").getD "")

/-- 意味: 外部の前提 1 件に記録された、関わるテーブル。 -/
def tablesIn (premise : Json) : List String :=
  ((premise.get? "tables").bind Json.strs?).getD (premise.getStr? "table").toList

/-- 意味: 保存した検証結果の外部の前提のうち、形式モデル全体についての条件（`general`）。ほかは、画面の前提の表に出す。 -/
def entriesIn (content : Json) : List Entry :=
  (((content.get? "outsidePremises").bind Json.items?).getD []).filterMap fun p =>
    if general p then some ⟨(p.getStr? "kind").getD "", (p.getStr? "text").getD "", tablesIn p⟩ else none

/-- **The facts to confirm of the real environment, as the catalog carries them**: name and text,
the tables concerned, for interference the nodes found outside the closure (their SQL was not
analysed), and the entries of the report.

意味: 実行環境について確認することの一覧を、カタログのデータにしたもの。 -/
def json (content : Json) : Json :=
  let outside := ((((content.get? "notAnalysed").bind Json.items?).getD []).filterMap
    (·.getStr? "node")).eraseDups
  .arr ((itemsOf (entriesIn content)).map fun i =>
    .obj [("name", .str i.topic.nameJa), ("textJa", .str i.topic.textJa),
      ("known", .bool (match i.topic with | .other _ => false | _ => true)),
      ("tables", .arr (i.tables.map .str)),
      ("candidates", .arr (if i.topic = .interference then outside.map .str else [])),
      ("sources", .arr (i.sources.map .str))])

/-! The template of `ReportJa` repeats the first words of `existingSchemaText`; the rest is one constant. If they part, the build stops here. -/
#guard (ReportJa.ja (existingSchemaText ⟨"p.d.t", [⟨some "a", .int64⟩, ⟨some "b", .string⟩]⟩)).isSome

end Flowtract.Verify.ModelConditions
