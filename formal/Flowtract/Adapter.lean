import Flowtract.Cli
import Flowtract.Rejections

/-!
# Flowtract.Adapter — from the compiled artifact of a framework to the common graph

Flowtract does not read Dataform or dbt project sources and does not run their compilers.
Its input is the **official compiled artifact** the framework's own CLI wrote. An adapter
— one per framework — reads that artifact and extracts an `Extraction`: the nodes with
their names, kinds, aliases, declared dependencies, the references found in the compiled
SQL, and the compiled SQL itself, plus the declared sources.

What is specified here is everything **after** the extraction:

* `normalize` checks the extraction and turns it into the framework-neutral
  `Dependency.Graph`. It rejects — never repairs — a node without compiled SQL, a node
  name used twice, a declared dependency that is neither a node nor a source, and a name
  that is both a node and a source (`normalize_ok_iff`).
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
  /-- The compiled definition as written in the artifact; `none` if the artifact has none
  for this node. For an incremental node it is everything that determines the update: both
  compiled queries (creation and incremental), the update method with its keys and the
  full-refresh setting. That an adapter delivers all of these for an incremental node is
  not checked by this model; it belongs to the inspection of the product implementation,
  which does not exist yet.

  意味: コンパイル結果に書かれている、このノードのコンパイル済みの定義。コンパイル結果に
  このノードの SQL がなければ「なし」。増分更新のノードでは、更新を決めるものすべて（作成の
  クエリと増分クエリ、更新方式とキー、全件更新の指定）を含むものとする。アダプターが実際に
  それらを渡すことは、この形式モデルでは確かめていない（製品の実装の検査に委ねる。実装は
  まだ無い）。 -/
  compiledSql : Option String
  /-- References found in the compiled incremental query; `none` if the artifact has no
  incremental query for this node.

  意味: 増分クエリの中の参照の一覧。コンパイル結果にこのノードの増分クエリがなければ「なし」。
  例: `stg.orders` と、自分自身 `mart.sales`。 -/
  incrementalRefs : Option (List String) := none
  deriving DecidableEq, Repr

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
ノードの重複、ノードでもソースでもない依存先、ノードでもありソースでもある名前、のいずれか。

例: ノード `mart.sales` が、どこにもない `stg.customers` に依存すると宣言している。 -/
inductive AdapterError where
  | missingCompiledSql (node : String)
  | duplicateNode (name : String)
  | danglingDependency (node dependency : String)
  | sourceIsNode (name : String)
  deriving DecidableEq, Repr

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
  (e.sources.filter e.names.contains).map .sourceIsNode

/-- A consistent extraction.

意味: 読み取った内容が整合していること。どのノードにもコンパイル済み SQL があり、ノード名に
重複がなく、宣言された依存先がすべてノードかソースであり、ノードでもソースでもある名前が
ないこと。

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

theorem problems_eq_nil_iff (e : Content) : problems e = [] ↔ Consistent e := by
  simp only [problems, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff,
    List.flatMap_eq_nil_iff, decide_eq_true_eq, Nat.not_lt, Bool.not_eq_true',
    Bool.not_eq_false, Bool.or_eq_true, List.contains_iff_mem, Bool.not_eq_true,
    Option.isNone_eq_false_iff]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨fun n hn => by simpa using h1 n hn, ?_, h3, fun s hs hm => ?_⟩
    · rw [List.nodup_iff_count]
      intro a
      by_cases ha : a ∈ e.names
      · exact h2 a ha
      · rw [List.count_eq_zero.2 ha]
        exact Nat.zero_le _
    · have := h4 s hs
      simp [hm] at this
  · intro hc
    refine ⟨⟨⟨fun n hn => by simpa using hc.compiled n hn, fun a _ => ?_⟩, hc.resolved⟩,
      fun s hs => ?_⟩
    · exact List.nodup_iff_count.1 hc.unique a
    · simpa using hc.disjoint s hs

/-- The common graph of an extraction. The digest of a node is the digest of its compiled
SQL (`h`).

意味: 読み取った内容を、フレームワークによらない共通の依存グラフに写したもの。ノードと
ソースはそのまま移し、各ノードにはコンパイル済み SQL の識別値（`h` で計算）を付ける。

例: ノード `mart.sales`、`stg.orders` とソース `raw.orders` の内容から作った、同じノードと
ソースを持つ依存グラフ。 -/
def toGraph (h : String → Digest) (e : Content) : Graph :=
  { nodes := e.nodes.map fun n =>
      ⟨n.name, n.kind, n.aliases, n.declaredDeps, n.sqlRefs, h (n.compiledSql.getD ""),
        n.incrementalRefs⟩
    sources := e.sources }

def normalizeContent (h : String → Digest) (e : Content) : Except AdapterError Graph :=
  match problems e with
  | [] => .ok (toGraph h e)
  | p :: _ => .error p

/-- From an extraction to the common graph, or the first defect.

意味: 読み取ったものを確かめて共通の依存グラフにする。内容に欠陥があれば、直さずに最初の
欠陥を理由として返す。フレームワークの種類は見ない。

例: 整合した内容なら依存グラフが得られ、SQL のないノードがあれば「コンパイル済み SQL が
ない」という理由が返る。 -/
def normalize (h : String → Digest) (e : Extraction) : Except AdapterError Graph :=
  normalizeContent h e.content

/-- **An extraction is accepted exactly if it is consistent**, and then the graph is the
graph of its content: nothing is added, dropped or repaired.

変数:
* `h` — SQL の文字列から識別値を計算する関数。例: SHA-256 による要約値の計算
* `e` — 公式のコンパイル結果から読み取ったもの。例: dbt のコンパイル結果から読み取ったノード 2 個とソース 1 個
* `g` — 受け付けた結果として得られる共通の依存グラフ。例: ノード `mart.sales`、`stg.orders` とソース `raw.orders` のグラフ -/
theorem normalize_ok_iff (h : String → Digest) (e : Extraction) (g : Graph) :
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
* `h` — SQL の文字列から識別値を計算する関数。例: SHA-256 による要約値の計算
* `e` — 公式のコンパイル結果から読み取ったもの。例: Dataform のコンパイル結果から読み取ったノード 2 個とソース 1 個
* `n` — 読み取ったノードのうち、コンパイル済み SQL のないもの。例: SQL が書かれていないノード `stg.orders`
* `g` — 任意の依存グラフ（読み取ったものがこれとして受け付けられることはない）。例: ノード `mart.sales`、`stg.orders` のグラフ -/
theorem missing_sql_rejected (h : String → Digest) (e : Extraction) (n : RawNode)
    (hn : n ∈ e.content.nodes) (hs : n.compiledSql = none) (g : Graph) :
    normalize h e ≠ .ok g := fun hg => by
  have := ((normalize_ok_iff h e g).1 hg).1.compiled n hn
  simp [hs] at this

/-- A declared dependency that is neither a node nor a source is rejected.

変数:
* `h` — SQL の文字列から識別値を計算する関数。例: SHA-256 による要約値の計算
* `e` — 公式のコンパイル結果から読み取ったもの。例: dbt のコンパイル結果から読み取ったノード 2 個とソース 1 個
* `n` — 読み取ったノードの一つ。例: ノード `mart.sales`
* `d` — そのノードが宣言している依存先で、ノードでもソースでもない名前。例: `stg.customers`
* `g` — 任意の依存グラフ（読み取ったものがこれとして受け付けられることはない）。例: ノード `mart.sales`、`stg.orders` のグラフ -/
theorem dangling_dependency_rejected (h : String → Digest) (e : Extraction) (n : RawNode)
    (hn : n ∈ e.content.nodes) (d : String) (hd : d ∈ n.declaredDeps)
    (h1 : d ∉ e.content.names) (h2 : d ∉ e.content.sources) (g : Graph) :
    normalize h e ≠ .ok g := fun hg => by
  rcases ((normalize_ok_iff h e g).1 hg).1.resolved n hn d hd with h' | h'
  · exact h1 h'
  · exact h2 h'

/-- In an accepted graph every node is a node of the extraction, with the digest of its
compiled definition and the references of its incremental query unchanged. -/
theorem normalize_nodes (h : String → Digest) (e : Extraction) (g : Graph)
    (hg : normalize h e = .ok g) (nd : Node) (hnd : nd ∈ g.nodes) :
    ∃ n ∈ e.content.nodes, ∃ sql, n.compiledSql = some sql ∧ nd.name = n.name ∧
      nd.declaredDeps = n.declaredDeps ∧ nd.sqlRefs = n.sqlRefs ∧ nd.sqlDigest = h sql ∧
      nd.incrementalRefs = n.incrementalRefs := by
  obtain ⟨hc, rfl⟩ := (normalize_ok_iff h e g).1 hg
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hnd
  have := hc.compiled n hn
  cases hs : n.compiledSql with
  | none => simp [hs] at this
  | some sql => exact ⟨n, hn, sql, hs, rfl, rfl, rfl, by simp, rfl⟩

/-- **`normalize` does not read the framework**: only the content of the extraction.

変数:
* `h` — SQL の文字列から識別値を計算する関数。例: SHA-256 による要約値の計算
* `e` — 一方の、コンパイル結果から読み取ったもの。例: Dataform のコンパイル結果から読み取ったもの
* `e'` — もう一方の、内容が `e` と同じ読み取り結果。例: 同じノードとソースを持つ、dbt のコンパイル結果から読み取ったもの -/
theorem normalize_neutral (h : String → Digest) (e e' : Extraction)
    (hc : e.content = e'.content) : normalize h e = normalize h e' := by
  unfold normalize
  rw [hc]

/-! ## The verifications see the common graph only -/

/-- The graph reader of the checkers, backed by adapters: the artifact with the given
digest, extracted and normalized. A missing or rejected artifact gives no graph. -/
def graphReader (h : String → Digest) (store : Digest → Option Extraction) :
    Digest → Option Graph :=
  fun d => (store d).bind fun e => (normalize h e).toOption

/-- 意味: 検査の一式 `c` の「依存グラフの読み取り」を、コンパイル結果の置き場 `store` から
読み取って共通の依存グラフにする方式に差し替えたもの。コンパイル結果がないか、受け付け
られない場合は、依存グラフは得られない。

例: 識別値からコンパイル結果の読み取り結果を引ける置き場を、製品の検査の一式に組み込む。 -/
def withArtifacts (c : Checkers) (h : String → Digest) (store : Digest → Option Extraction) :
    Checkers :=
  { c with graph := graphReader h store }

/-- **Verification after the conversion is independent of the framework**: two artifact
stores whose extractions have the same content — whatever framework and CLI version they
came from — give the same result for every requirement verification.

変数:
* `c` — 判定に使う検査の一式。例: 製品が実装する検査の一式
* `h` — SQL の文字列から識別値を計算する関数。例: SHA-256 による要約値の計算
* `store` — 一方の、コンパイル結果の置き場（識別値から読み取り結果を引く）。例: Dataform のコンパイル結果から読み取ったものを収めた置き場
* `store'` — もう一方の、どの識別値についても内容が `store` と同じ置き場。例: 同じ内容を、dbt のコンパイル結果から読み取ったものとして収めた置き場
* `d` — コンパイル結果の任意の識別値。例: ある版のコンパイル結果の要約値 -/
theorem verification_framework_independent (c : Checkers) (h : String → Digest)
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
* `h` — SQL の文字列から識別値を計算する関数。例: SHA-256 による要約値の計算
* `store` — コンパイル結果の置き場（識別値から読み取り結果を引く）。例: プロジェクトのコンパイル結果から読み取ったものを収めた置き場
* `r` — 検証の依頼（その実装のコンパイル結果が置き場にないか、整合していない）。例: 対象テーブル `sales_daily`、実装の版 v12 の検証の依頼
* `e` — 置き場にある、依頼が指すコンパイル結果の読み取り結果（あれば、整合していない）。例: SQL のないノードを含む読み取り結果 -/
theorem rejected_artifact_blocks_verification (c : Checkers) (h : String → Digest)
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
