import Flowtract.Translate.Step

/-!
# Flowtract.Verify.Topics — the fact an outside premise is about

Several premises of a report say the same fact, or a part of it. This module names the facts, gives each a short text in English and
Japanese, and puts the premises of one fact together. The text report (`premiseLines`) and the catalog (`ModelConditions.json`) use it.
That a short text says what the full texts say is not proved; the full texts stay in the JSON report, in saved results and in the catalog.

意味: 外部の前提を、同じ事実ごとに 1 つにまとめる。文の報告とカタログが、同じまとめ方を使う。短い文が、もとの文と同じことを言うことは、
証明していない（人向けの文として、レビューの対象である）。もとの文は、JSON の報告と保存した結果とカタログに残る。
-/

namespace Flowtract.Verify.ModelConditions

open Flowtract.Adapter (Json)

/-- **The fact an entry is about.** The rule for an unknown entry is `other`: it keeps its text.

意味: 実行環境について確認する事実の種類。知らない文は `other` として、その文のまま持つ。 -/
inductive Topic where
  | artifacts
  | interference
  | update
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
  | .retry => "ジョブの送り直し"
  | .compileState => "コンパイル時の状態"
  | .refreshFlag => "フルリフレッシュの指定"
  | .version => "ツールのバージョン"
  | .execution => "ノードの実行"
  | .expiration => "テーブルと行の期限"
  | .timeZone => "既定のタイムゾーン"
  | .statements => "ノードが送る文の条件"
  | .inputs => "1 つの文が何度も参照する入力"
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
  | .retry => "Jobs sent again"
  | .compileState => "Compile results of dbt"
  | .refreshFlag => "Full-refresh flag"
  | .version => "Tool version"
  | .execution => "The run"
  | .expiration => "Expiration"
  | .timeZone => "Default time zone"
  | .statements => "Statements of single nodes"
  | .inputs => "Inputs that one statement reads several times"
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

/-- 意味: 事実が、パイプラインのテーブルや設定ごとに違うか、どの実行でも同じことを求めるか、信頼するだけのものか。 -/
inductive Place where
  | pipeline
  | everyRun
  | trusted
  deriving DecidableEq, Repr

/-- 意味: 文の報告で、事実を挙げる場所。知らない文は、このパイプラインについてのものとして挙げる。 -/
def Topic.place : Topic → Place
  | .artifacts | .interference | .retry | .compileState | .version | .execution | .capacity | .moment => .everyRun
  | .update => .trusted
  | _ => .pipeline

/-- What only some entries of a fact ask for stands with the entry (`PrintedPremise.detail`).

意味: 確認する内容を述べる文（英語）。人が確かめるか守ることは、もとの文にあるものをすべて書く。一部の前提だけが求めることは、その前提の行に書く。
知らない文は、書かれていたまま。 -/
def Topic.textEn : Topic → String
  | .artifacts => "They are the unmodified output of the official CLI for the project that is run, compiled with the settings of the run (Dataform: the settings of the project and every override; dbt: variables, target and flags, except the full-refresh flag of --compiled-full-refresh)."
  | .interference => "Nothing outside the closure (another action, hook or operation, another project, somebody by hand) writes or alters a table of the closure, sets a masking on its columns, or creates, replaces or drops a function the SQL of the closure calls. Flowtract did not look at what the nodes outside the closure write."
  | .update => "The framework sends exactly the statements Flowtract writes for the declared settings: the same texts, order and division into jobs. The artifacts do not hold them; this was compared with a finite number of runs, not proved."
  | .retry => "When a job of one of these nodes stops part way, it is not sent again: the statements already carried out would be carried out twice. Dataform can send it again with --action-retry-limit and after an internal error of BigQuery, dbt with job_retries."
  | .compileState => "The SQL does not depend on anything that differs between compile and run (variables, target, environment, time, the tables that exist, results of queries during rendering)."
  | .refreshFlag => "The SQL of these nodes does not depend on whether a run asks for a full refresh (flags.FULL_REFRESH). Warnings name the nodes for which nothing, or one rendering only, was compared."
  | .version => "The tool is not of the examined version: the format of its artifacts and the statements it sends are the same as with that version."
  | .execution => "BigQuery accepts the SQL of every node without an error of syntax or types, and the nodes of the closure run in the order of their dependencies and all succeed. After a failure, a run of a part or a run in another order, the tables are not those that were verified."
  | .expiration => "Nothing removes rows or tables by age before they are read. Every table or view with an expiration, also one from a default of its dataset, is read before that time. No input table and no table of the pipeline has a partition expiration that is not declared, neither of its own nor from the default of its dataset."
  | .timeZone => "The default time zone is UTC where the statements run: neither the project nor its organization has the option default_time_zone with another zone."
  | .statements => "The following holds of the statements these nodes send."
  | .inputs => "Each is a table BigQuery stores, or at least does not change while one statement runs (an external table over files can, and so can a view whose rows differ from one evaluation to the next). A change between two statements is covered."
  | .visible => "The account that runs the pipeline sees every row of these tables with its real values: no row access policy and no data masking hides any. On a table that is replaced, no policy or masking of columns set outside the project stays that would."
  | .viewReading => "The view is read when the tables of the pipeline it depends on hold what one run of the closure left. The external inputs it reads itself, the time and the user may differ from the run."
  | .earlier => "The point in time of FOR SYSTEM_TIME AS OF can be computed, is not NULL, not in the future and inside the time travel window; what is read was then a table, not a view, with the columns declared for the version. Where the point in time is a text without a time zone (a time of America/Los_Angeles, unless SET @@time_zone stands before it in the script), neither the project nor its organization has the option default_time_zone set."
  | .refreshedRows => "An answer may rest on contents older than the base tables, of different moments per table or partition, and without rows just streamed in. Whatever it rests on has the declared schemas and satisfies the stated assumptions. An assumption about single rows that is true at every moment holds of it; one about several rows or tables (a key in another table, a total) can fail: where one is stated, set no max_staleness, or do not rely on this result. Where the view reads a table of the pipeline, a complete run of the present SQL, on inputs that satisfy the premises, left that content. No table the view reads was deleted or replaced since the view was created. A query on a view that was not refreshed for more than three days can fail."
  | .collation => "No dataset in which the pipeline creates a table has a default collation (DEFAULT COLLATE): new STRING columns would take it over and ignore letter case in comparisons, joins, groups and orders."
  | .inputSchema => "Each table has exactly these columns, in this order, with these types and modes, the fields inside a STRUCT included. A column listed without a collation has none, also not through a default, and no field inside a STRUCT has one. What is REQUIRED holds no NULL. If the real table declares constraints BigQuery does not enforce (PRIMARY KEY, FOREIGN KEY), its data do not violate them."
  | .existingSchema => "Where one of these exists before the run, it is a table with exactly these columns, in this order (what the SQL makes). Every column is NULLABLE, an array REPEATED; none has a length, a precision, a scale or a collation of its own, and no field inside a STRUCT has a collation. Excepted are limits the statements creating the table write; they are listed with the statements."
  | .contracts => "The external processing satisfies its contract."
  | .capacity => "The numbers of this run stay within INT64."
  | .moment => "Every statement that uses the current date or time, and the one that makes the target, begins from 2000-01-01 00:00:00 on and before 2100-01-01 00:00:00 (UTC). These statements begin in the order of the run: none before an earlier one of its node, or before one of a node that its node reads, directly or through others."
  | .other t => t

/-- The sentences that say what somebody has to do or to check come first and leave no such condition of the full text out; a limit of what is
verified follows them.

意味: 確認する内容を述べる文（日本語）。人が確かめるか守ることは、もとの文にあるものをすべて、初めの方に書く。知らない文は、書かれていたまま。 -/
def Topic.textJa : Topic → String
  | .artifacts => "検証した成果物が、実行するプロジェクトを実行時と同じ設定でコンパイルした、公式 CLI の出力そのものであること。"
  | .interference => "検証対象に含まれない処理（ほかのジョブやフック、ほかのプロジェクト、手作業）が、検証したテーブルに書き込まず、変更もしないこと（列のマスキングの設定も、変更に数える）。検証した SQL が呼ぶ関数を、作ったり、置き換えたり、消したりもしないこと。"
  | .update => "テーブルとビューを作成・更新するためにフレームワークが実際に送る文が、Flowtract が成果物から書いた文と、内容も順序も、ジョブへの分け方も同じであること。"
  | .retry => "対象のノードで、途中で止まったジョブを、自動でもう一度送らないこと（Dataform は `--action-retry-limit` と BigQuery の内部エラーの後に、dbt は `job_retries` で、送り直すことがある）。途中までの文が、2 度実行される。"
  | .compileState => "SQL が、コンパイルと実行の間で違いうるもの（変数、対象、環境、時刻、在るテーブル、コンパイル中のクエリの結果）によって変わらないこと。増分更新のモデルがあるときは、渡したコンパイル結果がそれぞれ、申告どおりの状態でコンパイルされたものであること。"
  | .refreshFlag => "テーブル、ビュー、スナップショット、再作成しないモデルの SQL が、フルリフレッシュの指定によって変わらないこと。"
  | .version => "使用したバージョンの成果物の形式と実行される文が、動作を確認したバージョンと同じであること。"
  | .execution => "検証したテーブルを作る SQL が、実行する BigQuery で構文や型のエラーにならず、処理が依存の順に実行され、すべて成功すること。対象に挙げたテーブルでは、権限や説明などを設定する文も成功すること。"
  | .expiration => "期限のあるテーブルやビューは、その時刻より前に読むこと。宣言に無い分割の期限（入力テーブル、既存のテーブル、データセットの設定）によって、検証したテーブルや入力テーブルの行が消えないこと。分割の期限を宣言したテーブルでは、分割が宣言どおりで、期限が宣言より短かったことが無く、文も結果の読み手も、24 時間以内に行を読み終えること。"
  | .timeZone => "SQL を実行する環境の既定のタイムゾーンが UTC であること（プロジェクト、組織、ジョブのどれにも、別の既定が設定されていないこと）。検証したビューが既定のタイムゾーンを使うなら、ビューを読むクエリでも、マテリアライズドビューならこれまでの更新でも、同じであること。"
  | .statements => "ノードが送る文について、もとの文が挙げる条件が成り立つこと。例えば、期限の付いた途中のテーブルを、期限より前に読み終えること、前からあるテーブルの列の制限が、作成の文より厳しくないこと。"
  | .inputs => "1 つの文が 2 度以上参照する外部の入力の行が、その文を実行する間は変わらないこと。BigQuery が保存するテーブルなら、成り立つ。ファイルの上の外部テーブルや、評価のたびに行が変わるビューでは、確かめる。文と文の間に変わることは、検証に含まれている。"
  | .visible => "パイプラインを実行するアカウントに、行を次の実行に持ち越すテーブルの、すべての行が本当の値で見えること。作り直されるテーブルでも、プロジェクトの外で設定した列のポリシーやマスキングが残るなら、同じ。行アクセスポリシーやデータマスキングが隠すと、後の文が、書かれたものと違う行や値を読む。"
  | .viewReading => "ビューを読むとき、もとのテーブルが 1 回の実行の結果のままであること。マテリアライズドビューでは、もとのテーブルが、ビューの作成の後に削除も置き換えもされていないこと（されると、作り直すまで読めない）。なお、ビューが直接読む外部の入力テーブルは、その実行のときと違う行を持っていてよい。"
  | .earlier => "SQL が過去の時点の内容で読むテーブルについて、時点が計算でき、NULL でも未来でもなく、テーブルのタイムトラベルの期間の中にあること。読まれるものが、その時点に、ビューではなくテーブルで、過去の版として宣言した列を持っていたこと。時点をタイムゾーンの無い文字列で書いているなら、プロジェクトにも組織にも `default_time_zone` を設定していないこと。その文字列は、スクリプトの前の方に `SET @@time_zone` が無ければ、米国太平洋時間として読まれる。"
  | .refreshedRows => "マテリアライズドビューが返す行のもとになった内容が、宣言したスキーマと明示した前提を満たすこと。この内容は、もとのテーブルより古いことがあり、テーブルやパーティションごとに時点が違うことも、書き込まれたばかりの行が欠けることもある。1 行ごとの前提で、いつも成り立つものなら、それでも成り立つ。複数の行やテーブルにわたる前提（別のテーブルにキーがあること、合計など）があるなら、`max_staleness` を設定しないか、この結果に頼らないこと。パイプラインのテーブルを読むなら、その内容は、いまの SQL の、最後まで終わった 1 回の実行が残したものであること。もとのテーブルが、ビューの作成の後に削除も置き換えもされていないこと（されると、作り直すまで読めない）。3 日を超えて更新されていないビューを読むクエリは、失敗しうる。"
  | .collation => "パイプラインがテーブルを作るどのデータセットにも、既定の照合順序（default collation）が設定されていないこと。設定があると、新しいテーブルの文字列の列がそれを受け継ぎ、比較、結合、グループ化、並べ替えで、大文字と小文字が区別されなくなる。"
  | .inputSchema => "外部入力テーブルが、宣言のとおりの列を持つこと。"
  | .existingSchema => "増分更新のテーブルなどが実行の前に在るなら、作成の文が作るとおりの列を持つこと。"
  | .contracts => "外部の処理が、契約を守ること。"
  | .capacity => "実行の中の件数や長さが、INT64 に収まること。"
  | .moment => "現在の日付や時刻を使う文と、対象を作る文が、2000 年から 2099 年までに、実行の順に始まること。"
  | .other t => t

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
    (Adapter.retryPremise, .retry),
    (Adapter.compileStatePremise, .compileState),
    (Adapter.compileSamePremise, .compileState),
    (Adapter.fullRefreshPremise, .refreshFlag),
    (Adapter.versionPremise, .version),
    (Adapter.completeRunPremise, .execution),
    (Adapter.expirationPremise, .expiration),
    (GoogleSql.Tree.zonePremise, .timeZone),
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
  else match readingTopics.find? (·.1 == e.text) with
    | some x => x.2
    | none => .other e.text

/-- 意味: まとめた項目 1 つ。事実、関わるテーブル、もとの前提の文。 -/
structure Item where
  topic : Topic
  tables : List String
  sources : List String
  deriving DecidableEq, Repr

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
  rcases h with ((h | h | h | h | h | h) | h) | h
  iterate 6 simp only [h, true_or, or_true]
  · split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h <;> simp only [h, true_or, or_true]
    · cases h
  · split at h
    · cases h
    · simp only [List.mem_singleton.1 h, true_or, or_true]

/-- 題名: 閉包について挙げる前提にも、どれも、決まった事実が対応する（「その他」にならない） -/
theorem closure_known (r : Adapter.Reading) (nodes : List Adapter.RawNode) (declared : Bool) (p : String)
    (h : p ∈ Adapter.closurePremises r nodes declared) : p ∈ readingTopics.map (·.1) := by
  obtain ⟨q, hq, h⟩ := List.mem_filterMap.1 h
  unfold Adapter.premiseFor at h
  split at h
  · split at h <;> cases h
    simp only [readingTopics, List.map_cons, List.map_nil, List.mem_cons, true_or, or_true]
  · split at h <;> cases h
    · simp only [readingTopics, List.map_cons, List.map_nil, List.mem_cons, true_or, or_true]
    · exact reading_known r p hq

/-- 題名: 実行環境について挙げる前提には、どれも、決まった事実が対応する（「その他」にならない） -/
theorem environment_known : ∀ t ∈ GoogleSql.Tree.environmentPremises, t ∈ readingTopics.map (·.1) := by
  intro t ht
  simp only [GoogleSql.Tree.environmentPremises, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;> simp only [readingTopics, List.map_cons, List.map_nil, List.mem_cons, true_or, or_true]

end Flowtract.Verify.ModelConditions
