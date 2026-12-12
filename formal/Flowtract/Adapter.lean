import Flowtract.Cli
import Flowtract.Rejections

/-!
# Flowtract.Adapter — from the compiled artifact of a framework to the common graph

Flowtract does not read Dataform or dbt project sources and does not run their compilers.
Its input is the **official compiled artifact** the framework's own CLI wrote. An adapter
— one per framework — reads that artifact and extracts an `Extraction`: the nodes with
their names, kinds, aliases, declared dependencies, the references found in the compiled
SQL, and the compiled SQL itself, plus the declared sources. For an incremental node it
also extracts what the artifact and the run settings declare about the update
(`RawIncremental`: the compiled incremental query, the declared strategy, the declared
unique key, the full-refresh setting), and for every node the declared features that have
no formal meaning (`RawNode.declaredUnsupported`).

What is specified here is everything **after** the extraction:

* `normalize` checks the extraction and turns it into the framework-neutral
  `Dependency.Graph`. It rejects — never repairs — a node without compiled SQL, a node
  name used twice, a declared dependency that is neither a node nor a source, a name
  that is both a node and a source, and an incremental node whose declaration of the
  update is missing or incomplete: no declaration, no compiled incremental query, no
  full-refresh setting — nothing of this is filled in with a default (`normalize_ok_iff`,
  `incomplete_incremental_rejected`). The digest of a node covers its whole definition:
  the creation query and the declaration of the update (`normalize_nodes`,
  `normalize_incremental_delivered`).
* A declared feature without formal meaning (a partition overwrite, extra merge
  predicates, a handling of schema changes, statements run before or after the query, …)
  is carried into the graph and makes the node unsupported: the verification is never
  established (`declared_unsupported_rejected`) and the report names the node and the
  feature (`Flowtract.declared_unsupported_located`). It is unsupported (exit code 4), not
  unusable input: the artifact was read, and says something the semantics does not cover.
* The framework the invocation names is compared with the framework of the extraction
  before anything is processed (`declared_framework_checked`); a mismatch is unusable
  input, never processed on a guess.
* Nothing after that check reads the framework: `normalize` does not
  (`normalize_neutral`), and the verifications see only the graph, so two extractions
  with the same content give the same result whatever framework they came from
  (`verification_framework_independent`).
* A request whose artifact is missing or rejected is never accepted
  (`rejected_artifact_blocks_verification`).

**Trust boundary.** Whether an adapter extracts faithfully — whether the `Extraction`
says what the official artifact says, and whether the artifact says what the framework
would run — is not established by any theorem here. It is an external obligation of each
adapter, to be discharged by review against the framework's official artifact format and
by conformance tests on that boundary. The specification does not fix the artifact
formats. Part of that obligation: a node whose kind the adapter does not know is passed as
`NodeKind.other` with the name the artifact gives the kind — never as one of the known
kinds — so that it is rejected as unsupported (`other_kind_unsupported`).
-/

namespace Flowtract.Adapter

open Flowtract Flowtract.Dependency

/-- What the artifact and the run settings declare about the update of an incremental
node, as written. Nothing here is interpreted: which update method the declaration means
(append, merge by key, something without formal meaning) is decided when the node's
definition is resolved (`Checkers.resolve`), not here.

意味: 増分更新のノードについて、成果物と実行設定が宣言している内容。書かれているまま持ち、解釈は
しない（どの更新方式に当たるかは、ノードの定義を解決するときに決まる）。コンパイル済みの増分
クエリ、宣言された更新の方式の名前、宣言されたキーの列名、全件更新の指定からなる。

例: Dataform の増分テーブルで `uniqueKey: ["order_id"]`、方式の宣言なし、全件更新の指定なし。 -/
structure RawIncremental where
  /-- The compiled incremental query; `none` if the artifact does not have it. Dataform
  writes both queries into its compiled result. The compiled SQL of dbt is one of the two
  — which one depends on whether the table existed when the project was compiled — so a
  dbt adapter that has only that artifact cannot deliver both, and has to say so here
  (or for the creation query) with `none`; it is then rejected, not guessed.

  意味: コンパイル済みの増分クエリ。成果物に無ければ「なし」。Dataform のコンパイル結果は作成の
  クエリと増分クエリの両方を持つ。dbt のコンパイル済み SQL はどちらか一方（コンパイル時に対象の
  テーブルがあったかどうかで決まる）なので、その成果物だけでは両方を渡せない。渡せない側は
  「なし」とし、推測で補わない（そのノードは受け付けられない）。 -/
  query : Option String
  /-- The declared update strategy, by the name the artifact gives it; `none` if none is
  declared (the tool's default then applies; which default that is, is knowledge of the
  resolver, not a value filled in here). dbt: `incremental_strategy`. Dataform:
  `incrementalStrategy`.

  意味: 宣言された更新の方式の名前（成果物に書かれたまま）。宣言が無ければ「なし」（ツールの
  既定が適用される。ここで既定値を書き込むことはしない）。例: dbt の `merge`、`insert_overwrite`。 -/
  strategy : Option String
  /-- The declared unique key: column names, as written. Empty if none is declared. dbt:
  `unique_key`. Dataform: `uniqueKey`.

  意味: 宣言されたキーの列名の一覧（成果物に書かれたまま）。宣言が無ければ空。例: `order_id`。 -/
  uniqueKey : List String
  /-- The run setting: is a full refresh of this node requested? `none` if the setting was
  not given to the adapter. It is never taken to be "no" by default.

  意味: この実行で、このノードの全件更新（作り直し）が指定されているかどうか。アダプターに設定が
  渡されていなければ「なし」で、「指定なし」とみなすことはしない（そのノードは受け付けられない）。
  例: `--full-refresh` を付けた実行なら「あり・true」。 -/
  fullRefresh : Option Bool
  deriving DecidableEq, Repr

/-- The compiled definition of a node: what its digest covers.

意味: ノードのコンパイル済みの定義。識別値（ダイジェスト）を計算する対象で、作成のクエリの
コンパイル済み SQL と、増分更新のノードならその宣言（増分クエリ、方式、キー、全件更新の指定）。

例: 作成の SQL `SELECT … FROM stg.orders` と、増分クエリ・キー `order_id`・全件更新なしの宣言。 -/
structure Definition where
  /-- 意味: テーブルを作るクエリのコンパイル済み SQL。 -/
  createSql : String
  /-- 意味: 増分更新の宣言。増分更新でないノードでは「なし」。 -/
  incremental : Option RawIncremental
  deriving DecidableEq, Repr

/-- What an adapter extracts about one node.

意味: フレームワーク（Dataform または dbt）の公式のコンパイル結果から、ノード一つについて
読み取った内容。名前、種別、別名、宣言された依存先、SQL の中の参照、コンパイル済み SQL。

例: 名前 `mart.sales`、種別はテーブル、依存先 `stg.orders`、コンパイル済み SQL
`SELECT ... FROM stg.orders` のノード。 -/
structure RawNode where
  name : String
  /-- 意味: ノードの種別。アダプターが知らない種別は、当てはめずに「その他」（成果物に書かれた
  種別の名前つき）とする。例: テーブル。dbt の `snapshot` は「その他」。 -/
  kind : NodeKind
  aliases : List String
  /-- 意味: このノードが依存すると宣言されている相手の名前の一覧。例: `stg.orders`。 -/
  declaredDeps : List String
  /-- References found in the compiled SQL that creates the node's table. -/
  sqlRefs : List String
  /-- The compiled SQL of the query that creates the node's table, as written in the
  artifact; `none` if the artifact has none for this node. For an incremental node this is
  the creation query (first run and full refresh); the incremental query and the rest of
  the declaration are in `incremental`.

  意味: コンパイル結果に書かれている、このノードのテーブルを作るクエリのコンパイル済み SQL。
  コンパイル結果にこのノードの SQL がなければ「なし」。増分更新のノードでは作成のクエリ（初回の
  作成と全件更新に使う）で、増分クエリとそのほかの宣言は `incremental` に持つ。 -/
  compiledSql : Option String
  /-- References found in the compiled incremental query; `none` if the artifact has no
  incremental query for this node.

  意味: 増分クエリの中の参照の一覧。コンパイル結果にこのノードの増分クエリがなければ「なし」。
  例: `stg.orders` と、自分自身 `mart.sales`。 -/
  incrementalRefs : Option (List String) := none
  /-- The declaration of the update of an incremental node; `none` for every other node.
  A node of kind incremental without it, or with a part of it missing, is rejected
  (`incrementalProblem`).

  意味: 増分更新のノードの、更新についての宣言。増分更新でないノードでは「なし」。種別が増分更新
  なのにこれが無い、または一部が欠けているノードは、受け付けられない。 -/
  incremental : Option RawIncremental := none
  /-- Features the artifact declares for this node that have no formal meaning, each with
  its name and what is declared, as written. An adapter lists here everything it reads
  about the node that the extraction has no other place for and that changes what the node
  does: partition overwrite and its settings, extra merge predicates
  (`incremental_predicates`, `updatePartitionFilter`), a subset of update columns
  (`merge_update_columns`, `merge_exclude_columns`), a handling of schema changes other
  than "ignore" (`on_schema_change`, `onSchemaChange`), statements run before or after the
  query (`pre_hook`, `post_hook`, `preOps`, `postOps`). It never drops such a declaration.

  意味: 成果物がこのノードについて宣言している機能のうち、形式的な意味を定めていないものの一覧
  （名前と、宣言されている内容。書かれたまま）。パーティションの置換、MERGE の追加の述語、更新列の
  限定、スキーマ変更の扱い（無視以外）、クエリの前後に実行する文などが当たる。アダプターはこれらを
  読み飛ばさず、ここに挙げる。一つでもあれば、そのノードは「対応範囲外」になる。
  例: （`on_schema_change`、`append_new_columns`）。 -/
  declaredUnsupported : List (String × String) := []
  deriving DecidableEq, Repr

/-- 意味: 読み取ったノードの、コンパイル済みの定義（識別値を計算する対象）。作成の SQL と、増分
更新の宣言。

例: 作成の SQL と、増分クエリ・キー・全件更新の指定。 -/
def RawNode.definition (n : RawNode) : Definition := ⟨n.compiledSql.getD "", n.incremental⟩

/-- The content of an extraction: what the verification is about.

意味: 読み取った内容のうち、検証の対象になる部分。ノードの一覧と、宣言されたソースの名前の
一覧。どのフレームワークから来たかは含まない。

例: ノード `mart.sales`、`stg.orders` とソース `raw.orders`。 -/
structure Content where
  /-- 意味: 読み取ったノードの一覧。 -/
  nodes : List RawNode
  /-- 意味: 宣言されたソース（パイプラインの外から与えられる入力テーブル）の名前の一覧。
  例: `raw.orders`。 -/
  sources : List String
  deriving DecidableEq, Repr

/-- What an adapter extracts from one official compiled artifact.

意味: 一つの公式のコンパイル結果から読み取ったもの全体。どのフレームワークか、コンパイル
結果を書いた CLI の名前と版、そして検証の対象になる内容。

例: dbt の CLI（版 1.9）が書いたコンパイル結果から読み取った、ノード 2 個とソース 1 個。 -/
structure Extraction where
  framework : Cli.Framework
  /-- Name and version of the CLI that wrote the artifact, as recorded in it. -/
  producer : String × String
  /-- 意味: 読み取ったもののうち、検証の対象になる内容（ノードとソース）。 -/
  content : Content
  deriving DecidableEq, Repr

/-- 意味: 読み取った内容を受け付けない理由の種類。コンパイル済み SQL のないノード、同じ名前の
ノードの重複、ノードでもソースでもない依存先、ノードでもありソースでもある名前、増分更新の
宣言の欠落（宣言そのもの、増分クエリ、全件更新の指定）、増分更新でないノードに付いた増分更新の
宣言、のいずれか。

例: ノード `mart.sales` が、どこにもない `stg.customers` に依存すると宣言している。増分更新の
ノード `mart.sales` に、コンパイル済みの増分クエリが無い。 -/
inductive AdapterError where
  | missingCompiledSql (node : String)
  | duplicateNode (name : String)
  | danglingDependency (node dependency : String)
  | sourceIsNode (name : String)
  /-- 意味: 種別が増分更新なのに、増分更新の宣言が無い。 -/
  | missingIncrementalDeclaration (node : String)
  /-- 意味: 増分更新の宣言に、コンパイル済みの増分クエリが無い。 -/
  | missingIncrementalQuery (node : String)
  /-- 意味: 増分更新の宣言に、全件更新の指定（実行設定）が無い。 -/
  | missingFullRefresh (node : String)
  /-- 意味: 種別が増分更新でないノードに、増分更新の宣言が付いている。 -/
  | incrementalOnOtherKind (node : String)
  deriving DecidableEq, Repr

/-- 意味: ノード一つの、増分更新の宣言についての欠陥。欠陥が無ければ「なし」。種別が増分更新なら、
宣言があり、コンパイル済みの増分クエリと全件更新の指定がどちらもあること。種別が増分更新で
なければ、宣言が無いこと。欠けているものを既定値で補うことはしない。

例: 種別が増分更新で、宣言の増分クエリが「なし」なら「増分クエリが無い」。 -/
def incrementalProblem (n : RawNode) : Option AdapterError :=
  match n.incremental with
  | none =>
    if n.kind = .incremental then some (.missingIncrementalDeclaration n.name) else none
  | some inc =>
    if n.kind ≠ .incremental then some (.incrementalOnOtherKind n.name)
    else if inc.query.isNone then some (.missingIncrementalQuery n.name)
    else if inc.fullRefresh.isNone then some (.missingFullRefresh n.name)
    else none

/-- **増分更新の宣言に欠陥が無いのは、次のとき、ちょうどそのときである。** 種別が増分更新で
あることと宣言があることが一致し、宣言があるなら、コンパイル済みの増分クエリと全件更新の指定が
どちらもある。

変数:
* `n` — 読み取ったノード。例: 増分更新のノード `mart.sales`
* `inc` — そのノードの増分更新の宣言。例: 増分クエリ、キー `order_id`、全件更新なし
* `q` — コンパイル済みの増分クエリ。例: `SELECT … WHERE day > (SELECT MAX(day) FROM mart.sales)`
* `fr` — 全件更新の指定。例: false -/
theorem incrementalProblem_none_iff (n : RawNode) :
    incrementalProblem n = none ↔
      (n.kind = .incremental ↔ n.incremental.isSome = true) ∧
        ∀ inc, n.incremental = some inc → ∃ q fr, inc.query = some q ∧ inc.fullRefresh = some fr := by
  unfold incrementalProblem
  cases hi : n.incremental with
  | none => by_cases hk : n.kind = .incremental <;> simp [hk]
  | some inc =>
    by_cases hk : n.kind = .incremental
    · cases hq : inc.query <;> cases hf : inc.fullRefresh <;> simp [hk, hq, hf]
    · simp [hk]

/-- 意味: 読み取った内容に含まれるノードの名前の一覧。

例: `mart.sales`、`stg.orders`。 -/
def Content.names (e : Content) : List String := e.nodes.map (·.name)

/-- The defects of an extraction, in a fixed order. -/
def problems (e : Content) : List AdapterError :=
  (e.nodes.filter (·.compiledSql.isNone)).map (fun n => .missingCompiledSql n.name) ++
  (e.names.filter fun n => decide (1 < e.names.count n)).map .duplicateNode ++
  (e.nodes.flatMap fun n =>
    (n.declaredDeps.filter fun d => !(e.names.contains d || e.sources.contains d)).map
      (.danglingDependency n.name)) ++
  (e.sources.filter e.names.contains).map .sourceIsNode ++
  e.nodes.filterMap incrementalProblem

/-- A consistent extraction.

意味: 読み取った内容が整合していること。どのノードにもコンパイル済み SQL があり、ノード名に
重複がなく、宣言された依存先がすべてノードかソースであり、ノードでもソースでもある名前が
なく、増分更新の宣言に欠落が無いこと（増分更新のノードには、増分クエリと全件更新の指定を含む
宣言があり、ほかのノードには宣言が無い）。

例: ノード `mart.sales`（依存先 `stg.orders`）、`stg.orders`（依存先 `raw.orders`）とソース
`raw.orders` からなり、両方のノードに SQL がある内容。 -/
structure Consistent (e : Content) : Prop where
  /-- Every node has its compiled SQL. -/
  compiled : ∀ n ∈ e.nodes, n.compiledSql.isSome = true
  /-- No node name twice. -/
  unique : e.names.Nodup
  /-- Every declared dependency is a node or a declared source. -/
  resolved : ∀ n ∈ e.nodes, ∀ d ∈ n.declaredDeps, d ∈ e.names ∨ d ∈ e.sources
  /-- No name is both a node and a source. -/
  disjoint : ∀ s ∈ e.sources, s ∉ e.names
  /-- The declaration of the update is there, complete, exactly for the incremental nodes. -/
  incremental : ∀ n ∈ e.nodes, incrementalProblem n = none

theorem problems_eq_nil_iff (e : Content) : problems e = [] ↔ Consistent e := by
  simp only [problems, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff,
    List.flatMap_eq_nil_iff, decide_eq_true_eq, Nat.not_lt, Bool.not_eq_true',
    Bool.not_eq_false, Bool.or_eq_true, List.contains_iff_mem, Bool.not_eq_true,
    Option.isNone_eq_false_iff, List.filterMap_eq_nil_iff]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    refine ⟨fun n hn => by simpa using h1 n hn, ?_, h3, fun s hs hm => ?_, h5⟩
    · rw [List.nodup_iff_count]
      intro a
      by_cases ha : a ∈ e.names
      · exact h2 a ha
      · rw [List.count_eq_zero.2 ha]
        exact Nat.zero_le _
    · have := h4 s hs
      simp [hm] at this
  · intro hc
    refine ⟨⟨⟨⟨fun n hn => by simpa using hc.compiled n hn, fun a _ => ?_⟩, hc.resolved⟩,
      fun s hs => ?_⟩, hc.incremental⟩
    · exact List.nodup_iff_count.1 hc.unique a
    · simpa using hc.disjoint s hs

/-- The common graph of an extraction. The digest of a node is the digest of its compiled
definition (`h`): the creation query and, for an incremental node, the declaration of the
update. The declared features without formal meaning are carried over as they are.

意味: 読み取った内容を、フレームワークによらない共通の依存グラフに写したもの。ノードと
ソースはそのまま移し、各ノードにはコンパイル済みの定義（作成の SQL と増分更新の宣言）の識別値
（`h` で計算）を付ける。意味を定めていない宣言された機能の一覧は、そのまま運ぶ。

例: ノード `mart.sales`、`stg.orders` とソース `raw.orders` の内容から作った、同じノードと
ソースを持つ依存グラフ。 -/
def toGraph (h : Definition → Digest) (e : Content) : Graph :=
  { nodes := e.nodes.map fun n =>
      { name := n.name, kind := n.kind, aliases := n.aliases, declaredDeps := n.declaredDeps
        sqlRefs := n.sqlRefs, sqlDigest := h n.definition
        incrementalRefs := n.incrementalRefs, declaredUnsupported := n.declaredUnsupported }
    sources := e.sources }

def normalizeContent (h : Definition → Digest) (e : Content) : Except AdapterError Graph :=
  match problems e with
  | [] => .ok (toGraph h e)
  | p :: _ => .error p

/-- From an extraction to the common graph, or the first defect.

意味: 読み取ったものを確かめて共通の依存グラフにする。内容に欠陥があれば、直さずに最初の
欠陥を理由として返す。フレームワークの種類は見ない。

例: 整合した内容なら依存グラフが得られ、SQL のないノードがあれば「コンパイル済み SQL が
ない」という理由が返る。 -/
def normalize (h : Definition → Digest) (e : Extraction) : Except AdapterError Graph :=
  normalizeContent h e.content

/-- **An extraction is accepted exactly if it is consistent**, and then the graph is the
graph of its content: nothing is added, dropped or repaired.

変数:
* `h` — ノードのコンパイル済みの定義（作成の SQL と増分の宣言）から識別値を計算する関数。例: 正準な直列化の SHA-256
* `e` — 公式のコンパイル結果から読み取ったもの。例: dbt のコンパイル結果から読み取ったノード 2 個とソース 1 個
* `g` — 受け付けた結果として得られる共通の依存グラフ。例: ノード `mart.sales`、`stg.orders` とソース `raw.orders` のグラフ -/
theorem normalize_ok_iff (h : Definition → Digest) (e : Extraction) (g : Graph) :
    normalize h e = .ok g ↔ Consistent e.content ∧ g = toGraph h e.content := by
  unfold normalize normalizeContent
  cases hp : problems e.content with
  | nil =>
    simp only [Except.ok.injEq]
    exact ⟨fun hg => ⟨(problems_eq_nil_iff _).1 hp, hg.symm⟩, fun hg => hg.2.symm⟩
  | cons p ps =>
    simp only [reduceCtorEq, false_iff]
    rintro ⟨hc, _⟩
    rw [(problems_eq_nil_iff _).2 hc] at hp
    cases hp

/-- A node without compiled SQL is rejected.

変数:
* `h` — ノードのコンパイル済みの定義（作成の SQL と増分の宣言）から識別値を計算する関数。例: 正準な直列化の SHA-256
* `e` — 公式のコンパイル結果から読み取ったもの。例: Dataform のコンパイル結果から読み取ったノード 2 個とソース 1 個
* `n` — 読み取ったノードのうち、コンパイル済み SQL のないもの。例: SQL が書かれていないノード `stg.orders`
* `g` — 任意の依存グラフ（読み取ったものがこれとして受け付けられることはない）。例: ノード `mart.sales`、`stg.orders` のグラフ -/
theorem missing_sql_rejected (h : Definition → Digest) (e : Extraction) (n : RawNode)
    (hn : n ∈ e.content.nodes) (hs : n.compiledSql = none) (g : Graph) :
    normalize h e ≠ .ok g := fun hg => by
  have := ((normalize_ok_iff h e g).1 hg).1.compiled n hn
  simp [hs] at this

/-- A declared dependency that is neither a node nor a source is rejected.

変数:
* `h` — ノードのコンパイル済みの定義（作成の SQL と増分の宣言）から識別値を計算する関数。例: 正準な直列化の SHA-256
* `e` — 公式のコンパイル結果から読み取ったもの。例: dbt のコンパイル結果から読み取ったノード 2 個とソース 1 個
* `n` — 読み取ったノードの一つ。例: ノード `mart.sales`
* `d` — そのノードが宣言している依存先で、ノードでもソースでもない名前。例: `stg.customers`
* `g` — 任意の依存グラフ（読み取ったものがこれとして受け付けられることはない）。例: ノード `mart.sales`、`stg.orders` のグラフ -/
theorem dangling_dependency_rejected (h : Definition → Digest) (e : Extraction) (n : RawNode)
    (hn : n ∈ e.content.nodes) (d : String) (hd : d ∈ n.declaredDeps)
    (h1 : d ∉ e.content.names) (h2 : d ∉ e.content.sources) (g : Graph) :
    normalize h e ≠ .ok g := fun hg => by
  rcases ((normalize_ok_iff h e g).1 hg).1.resolved n hn d hd with h' | h'
  · exact h1 h'
  · exact h2 h'

/-- In an accepted graph every node is a node of the extraction, with its kind, its
dependencies and references, the references of its incremental query and its declared
features without formal meaning unchanged, and with the digest of its compiled definition:
the creation query together with the declaration of the update.

**受け付けたグラフのどのノードも、読み取ったノードの一つであり、種別・依存先・参照・増分クエリの
中の参照・意味を定めていない宣言された機能はそのままで、識別値は、作成の SQL と増分更新の宣言を
合わせた定義から計算した値である。** 正規化は、これらの項目を落とさず、書き換えない。

変数:
* `h` — ノードのコンパイル済みの定義（作成の SQL と増分の宣言）から識別値を計算する関数。例: 正準な直列化の SHA-256
* `e` — 公式のコンパイル結果から読み取ったもの。例: Dataform のコンパイル結果から読み取ったノード 2 個とソース 1 個
* `g` — 受け付けた結果として得られる共通の依存グラフ。例: ノード `mart.sales`、`stg.orders` のグラフ
* `nd` — そのグラフのノードの一つ。例: `mart.sales`
* `n` — 対応する、読み取ったノード。例: 読み取った `mart.sales`
* `sql` — そのノードの作成のクエリのコンパイル済み SQL。例: `SELECT … FROM stg.orders` -/
theorem normalize_nodes (h : Definition → Digest) (e : Extraction) (g : Graph)
    (hg : normalize h e = .ok g) (nd : Node) (hnd : nd ∈ g.nodes) :
    ∃ n ∈ e.content.nodes, ∃ sql, n.compiledSql = some sql ∧ nd.name = n.name ∧
      nd.kind = n.kind ∧
      nd.declaredDeps = n.declaredDeps ∧ nd.sqlRefs = n.sqlRefs ∧
      nd.sqlDigest = h ⟨sql, n.incremental⟩ ∧
      nd.incrementalRefs = n.incrementalRefs ∧
      nd.declaredUnsupported = n.declaredUnsupported := by
  obtain ⟨hc, rfl⟩ := (normalize_ok_iff h e g).1 hg
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hnd
  have := hc.compiled n hn
  cases hs : n.compiledSql with
  | none => simp [hs] at this
  | some sql => exact ⟨n, hn, sql, hs, rfl, rfl, rfl, rfl, by simp [RawNode.definition, hs], rfl, rfl⟩

/-- **For every incremental node of an accepted graph, the extraction delivered the whole
declaration of the update, and the node's digest covers it.** Both compiled queries, the
declared strategy, the declared key and the full-refresh setting are there — none of them
missing, none filled in — and the digest of the node is computed from all of them. A node
that is not incremental has no such declaration.

**受け付けたグラフの増分更新のノードには、必ず、作成のクエリと増分クエリの両方のコンパイル済み
SQL、宣言された方式とキー、全件更新の指定がそろっており、ノードの識別値はそのすべてから計算
されている。** 欠けたまま、または既定値で補われて受け付けられることはない。増分更新でない
ノードには、増分更新の宣言が無い。

変数:
* `h` — ノードのコンパイル済みの定義（作成の SQL と増分の宣言）から識別値を計算する関数。例: 正準な直列化の SHA-256
* `e` — 公式のコンパイル結果から読み取ったもの。例: Dataform のコンパイル結果から読み取ったもの
* `g` — 受け付けた結果として得られる共通の依存グラフ。例: ノード `mart.sales`、`stg.orders` のグラフ
* `nd` — そのグラフのノードの一つ。例: 増分更新のノード `mart.sales`
* `n` — 対応する、読み取ったノード。例: 読み取った `mart.sales`
* `sql` — 作成のクエリのコンパイル済み SQL。例: `SELECT … FROM stg.orders`
* `inc` — 増分更新の宣言。例: 増分クエリ、キー `order_id`、全件更新なし
* `q` — コンパイル済みの増分クエリ。例: `SELECT … WHERE day > (SELECT MAX(day) FROM mart.sales)`
* `fr` — 全件更新の指定。例: false -/
theorem normalize_incremental_delivered (h : Definition → Digest) (e : Extraction) (g : Graph)
    (hg : normalize h e = .ok g) (nd : Node) (hnd : nd ∈ g.nodes) :
    ∃ n ∈ e.content.nodes, nd.name = n.name ∧
      (nd.kind = .incremental →
        ∃ sql inc q fr, n.compiledSql = some sql ∧ n.incremental = some inc ∧
          inc.query = some q ∧ inc.fullRefresh = some fr ∧
          nd.sqlDigest = h ⟨sql, some inc⟩) ∧
      (nd.kind ≠ .incremental → n.incremental = none) := by
  obtain ⟨n, hn, sql, hsql, hname, hkind, -, -, hdig, -, -⟩ := normalize_nodes h e g hg nd hnd
  have hinc := (incrementalProblem_none_iff n).1
    (((normalize_ok_iff h e g).1 hg).1.incremental n hn)
  refine ⟨n, hn, hname, fun hk => ?_, fun hk => ?_⟩
  · rw [hkind] at hk
    have hsome := hinc.1.1 hk
    cases hi : n.incremental with
    | none => simp [hi] at hsome
    | some inc =>
      obtain ⟨q, fr, hq, hfr⟩ := hinc.2 inc hi
      exact ⟨sql, inc, q, fr, hsql, rfl, hq, hfr, by rw [hdig, hi]⟩
  · rw [hkind] at hk
    cases hi : n.incremental with
    | none => rfl
    | some inc => exact absurd (hinc.1.2 (by simp [hi])) hk

/-- **An incremental node whose declaration of the update is missing or incomplete is
rejected**, and so is a declaration of an update on a node that is not incremental. What
is missing is not filled in: no default strategy, no assumed "no full refresh", no reuse of
the creation query as the incremental one.

**増分更新の宣言が欠けている、または不完全なノードを含む読み取り結果は、受け付けられない。**
種別が増分更新なのに宣言が無い、コンパイル済みの増分クエリが無い、全件更新の指定が無い、の
いずれか、または増分更新でないノードに宣言が付いている場合である。欠けているものを既定値で
補うことはない。

変数:
* `h` — ノードのコンパイル済みの定義（作成の SQL と増分の宣言）から識別値を計算する関数。例: 正準な直列化の SHA-256
* `e` — 公式のコンパイル結果から読み取ったもの。例: dbt のコンパイル結果から読み取ったもの
* `n` — 読み取ったノードのうち、増分更新の宣言に欠陥のあるもの。例: 増分クエリを得られなかった `mart.sales`
* `inc` — そのノードの増分更新の宣言（あれば）。例: 増分クエリが「なし」の宣言
* `g` — 任意の依存グラフ（読み取ったものがこれとして受け付けられることはない）。例: ノード `mart.sales`、`stg.orders` のグラフ -/
theorem incomplete_incremental_rejected (h : Definition → Digest) (e : Extraction) (n : RawNode)
    (hn : n ∈ e.content.nodes)
    (hbad : (n.kind = .incremental ∧ n.incremental = none) ∨
      ∃ inc, n.incremental = some inc ∧
        (inc.query = none ∨ inc.fullRefresh = none ∨ n.kind ≠ .incremental)) (g : Graph) :
    normalize h e ≠ .ok g := fun hg => by
  obtain ⟨hiff, hall⟩ := (incrementalProblem_none_iff n).1
    (((normalize_ok_iff h e g).1 hg).1.incremental n hn)
  rcases hbad with ⟨hk, hnone⟩ | ⟨inc, hi, hq | hf | hk⟩
  · have := hiff.1 hk
    simp [hnone] at this
  · obtain ⟨q, _, hq', _⟩ := hall inc hi
    rw [hq] at hq'
    cases hq'
  · obtain ⟨_, fr, _, hf'⟩ := hall inc hi
    rw [hf] at hf'
    cases hf'
  · exact hk (hiff.2 (by simp [hi]))

/-- **`normalize` does not read the framework**: only the content of the extraction.

変数:
* `h` — ノードのコンパイル済みの定義（作成の SQL と増分の宣言）から識別値を計算する関数。例: 正準な直列化の SHA-256
* `e` — 一方の、コンパイル結果から読み取ったもの。例: Dataform のコンパイル結果から読み取ったもの
* `e'` — もう一方の、内容が `e` と同じ読み取り結果。例: 同じノードとソースを持つ、dbt のコンパイル結果から読み取ったもの -/
theorem normalize_neutral (h : Definition → Digest) (e e' : Extraction)
    (hc : e.content = e'.content) : normalize h e = normalize h e' := by
  unfold normalize
  rw [hc]

/-! ## The verifications see the common graph only -/

/-- The graph reader of the checkers, backed by adapters: the artifact with the given
digest, extracted and normalized. A missing or rejected artifact gives no graph. -/
def graphReader (h : Definition → Digest) (store : Digest → Option Extraction) :
    Digest → Option Graph :=
  fun d => (store d).bind fun e => (normalize h e).toOption

/-- 意味: 検査の一式 `c` の「依存グラフの読み取り」を、コンパイル結果の置き場 `store` から
読み取って共通の依存グラフにする方式に差し替えたもの。コンパイル結果がないか、受け付け
られない場合は、依存グラフは得られない。

例: 識別値からコンパイル結果の読み取り結果を引ける置き場を、製品の検査の一式に組み込む。 -/
def withArtifacts (c : Checkers) (h : Definition → Digest) (store : Digest → Option Extraction) :
    Checkers :=
  { c with graph := graphReader h store }

/-- **Verification after the conversion is independent of the framework**: two artifact
stores whose extractions have the same content — whatever framework and CLI version they
came from — give the same result for every requirement verification.

変数:
* `c` — 判定に使う検査の一式。例: 製品が実装する検査の一式
* `h` — ノードのコンパイル済みの定義（作成の SQL と増分の宣言）から識別値を計算する関数。例: 正準な直列化の SHA-256
* `store` — 一方の、コンパイル結果の置き場（識別値から読み取り結果を引く）。例: Dataform のコンパイル結果から読み取ったものを収めた置き場
* `store'` — もう一方の、どの識別値についても内容が `store` と同じ置き場。例: 同じ内容を、dbt のコンパイル結果から読み取ったものとして収めた置き場
* `d` — コンパイル結果の任意の識別値。例: ある版のコンパイル結果の要約値 -/
theorem verification_framework_independent (c : Checkers) (h : Definition → Digest)
    (store store' : Digest → Option Extraction)
    (hs : ∀ d, (store d).map (·.content) = (store' d).map (·.content)) :
    verify (withArtifacts c h store) = verify (withArtifacts c h store') := by
  have : graphReader h store = graphReader h store' := by
    funext d
    have hd := hs d
    unfold graphReader
    cases h1 : store d <;> cases h2 : store' d <;> simp only [h1, h2, Option.map_none,
      Option.map_some, reduceCtorEq, Option.some.injEq] at hd
    · rfl
    · simp only [Option.bind_some]
      rw [normalize_neutral h _ _ hd]
  unfold withArtifacts
  rw [this]

/-- **A missing or rejected artifact cannot pass**: if the artifact the request names is
absent, or its extraction is not consistent, the verification does not accept the request.

変数:
* `c` — 判定に使う検査の一式。例: 製品が実装する検査の一式
* `h` — ノードのコンパイル済みの定義（作成の SQL と増分の宣言）から識別値を計算する関数。例: 正準な直列化の SHA-256
* `store` — コンパイル結果の置き場（識別値から読み取り結果を引く）。例: プロジェクトのコンパイル結果から読み取ったものを収めた置き場
* `r` — 検証の依頼（その実装のコンパイル結果が置き場にないか、整合していない）。例: 対象テーブル `sales_daily`、実装の版 v12 の検証の依頼
* `e` — 置き場にある、依頼が指すコンパイル結果の読み取り結果（あれば、整合していない）。例: SQL のないノードを含む読み取り結果 -/
theorem rejected_artifact_blocks_verification (c : Checkers) (h : Definition → Digest)
    (store : Digest → Option Extraction) (r : Request)
    (hbad : ∀ e, store r.impl.compiledArtifact = some e → ¬ Consistent e.content) :
    verify (withArtifacts c h store) r ≠ true := by
  refine missing_graph_rejected (withArtifacts c h store) _
    (fun r hr => verify_sound _ r hr) r ?_
  show graphReader h store r.impl.compiledArtifact = none
  unfold graphReader
  cases hst : store r.impl.compiledArtifact with
  | none => rfl
  | some e =>
    simp only [Option.bind_some]
    cases hn : normalize h e with
    | error _ => rfl
    | ok g => exact absurd ((normalize_ok_iff h e g).1 hn).1 (hbad e hst)

/-- In a list without repeated names, looking a member up by its name finds that member. -/
theorem find_by_name (l : List RawNode) (hu : (l.map (·.name)).Nodup) (n : RawNode)
    (hn : n ∈ l) : l.find? (fun m => m.name == n.name) = some n := by
  induction l with
  | nil => cases hn
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at hu
    rcases List.mem_cons.1 hn with rfl | hn'
    · simp
    · have hne : a.name ≠ n.name := fun he => hu.1 (he ▸ List.mem_map.2 ⟨n, hn', rfl⟩)
      have hb : (a.name == n.name) = false := by simpa using hne
      rw [List.find?_cons, hb]
      exact ih hu.2 hn'

/-- **A declared feature without formal meaning never passes**: if the artifact the
request names declares, for a node of the closure, a feature that has no formal meaning,
the verification is not established — whatever the specification states and whatever
evidence is presented. The declaration is neither dropped nor read as something close to
it. (If the extraction is otherwise usable the run ends as unsupported, exit code 4, and
the report names the node and the feature: `Flowtract.declared_unsupported_located`.)

**成果物が、依存閉包のノードについて、形式的な意味を定めていない機能を宣言していれば、検証は
成立しない。** 仕様と証拠が何であっても成立しない。宣言を読み飛ばして受け付けることも、近い
機能に読み替えて受け付けることもない。

変数:
* `c` — 判定に使う検査の一式。例: 製品が実装する検査の一式
* `h` — ノードのコンパイル済みの定義（作成の SQL と増分の宣言）から識別値を計算する関数。例: 正準な直列化の SHA-256
* `store` — コンパイル結果の置き場（識別値から読み取り結果を引く）。例: プロジェクトのコンパイル結果から読み取ったものを収めた置き場
* `r` — 検証の依頼。例: 対象テーブル `sales_daily`、実装の版 v12 の検証の依頼
* `e` — 置き場にある、依頼が指すコンパイル結果の読み取り結果。例: dbt のコンパイル結果から読み取ったもの
* `n` — 読み取ったノードのうち、意味を定めていない機能が宣言されているもの。例: `incremental_predicates` を宣言した `mart.sales`
* `f` — その機能の名前と内容。例: （`incremental_predicates`、述語の文） -/
theorem declared_unsupported_rejected (c : Checkers) (h : Definition → Digest)
    (store : Digest → Option Extraction) (r : Request) (e : Extraction)
    (he : store r.impl.compiledArtifact = some e) (n : RawNode) (hn : n ∈ e.content.nodes)
    (f : String × String) (hf : f ∈ n.declaredUnsupported) (hclo : n.name ∈ r.closureOrder) :
    verify (withArtifacts c h store) r ≠ true := by
  by_cases hc : Consistent e.content
  · have hgr : (withArtifacts c h store).graph r.impl.compiledArtifact =
        some (toGraph h e.content) := by
      show graphReader h store r.impl.compiledArtifact = _
      unfold graphReader
      rw [he, Option.bind_some, (normalize_ok_iff h e _).2 ⟨hc, rfl⟩]
      rfl
    refine unsupported_kind_rejected (withArtifacts c h store) _
      (fun r hr => verify_sound _ r hr) r _ hgr n.name hclo ?_
    refine declared_unsupported_kind _ n.name
      { name := n.name, kind := n.kind, aliases := n.aliases, declaredDeps := n.declaredDeps
        sqlRefs := n.sqlRefs, sqlDigest := h n.definition
        incrementalRefs := n.incrementalRefs, declaredUnsupported := n.declaredUnsupported }
      f ?_ hf
    unfold Graph.find? toGraph
    rw [List.find?_map]
    have := find_by_name e.content.nodes hc.unique n hn
    simp only [Function.comp_def]
    rw [this]
    rfl
  · exact rejected_artifact_blocks_verification c h store r fun e' he' hc' => by
      rw [he] at he'
      cases he'
      exact hc hc'

/-- **The framework the invocation names is compared with the framework of the artifact
that was read.** The run proceeds past the check of the combination only if the
extraction comes from the named framework; `--framework dbt` on a Dataform artifact ends
the run as unusable input (`Cli.framework_mismatch_rejected`). After this check nothing
reads the framework any more (`verification_framework_independent`).

変数:
* `inv` — コマンドの呼び出し。例: `--framework dbt --dialect googlesql --engine bigquery` を指定した「要件検証」の呼び出し
* `x` — コンパイル結果の読み取り結果。例: dbt のコンパイル結果から読み取ったもの
* `cfg` — コンパイル済み成果物から読み取った実行設定。例: 方言 `googlesql`、エンジン `bigquery` の設定
* `k` — 呼び出しが明示した組合せ。例: （`dbt`、`googlesql`、`bigquery`） -/
theorem declared_framework_checked (inv : Cli.Invocation) (x : Extraction) (cfg : ExecConfig)
    (h : Cli.combinationOutcome inv x.framework cfg = none) (k : Cli.Combination)
    (hk : inv.combination = some k) :
    Cli.parseFramework k.framework = some x.framework :=
  (Cli.combination_checked inv _ cfg h k hk).2.1

end Flowtract.Adapter
