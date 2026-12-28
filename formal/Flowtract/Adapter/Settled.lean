import Flowtract.Adapter.Read

/-!
# Flowtract.Adapter.Settled — what holds of the settings of a node that is not refused

The rules of the two frameworks give a node a reason for refusal wherever a setting is not what they accept (`Dbt.written_text_unsupported` and its neighbours).
This file reads them the other way round, once for every node of a reading: a node without a reason was read from an entry of the artifact that has none
(`settled_entries`). So each of these rules can be read as a fact about the entry; `settled_texts` does so for the texts that a tool writes into a statement.
-/

namespace Flowtract.Adapter

/-! ## The entry of a node -/

/-- 意味: ノード `n` が、`n0` と、名前、種別、SQL、宣言された更新で同じこと。送るジョブも同じであるか、呼ぶ関数を定義する、
プロジェクトのほかのノードの SQL を、先に送るジョブとして加えたものである（`Runs.behind`）。 -/
def RawNode.SameAs (n n0 : RawNode) : Prop :=
  n.name = n0.name ∧ n.kind = n0.kind ∧ n.compiledSql = n0.compiledSql ∧ n.incremental = n0.incremental ∧ ∃ library, n.runs = n0.runs.behind library

/-- 意味: 読み取ったノード `n` が、要素から作ったノード `n0` から来ていて、`n0` に、対応範囲外の理由が無いこと。`n` は、`n0` と同じものである（`RawNode.SameAs`）。ただし、`n0` がビューで、前後の文がほかのテーブルを
書くなら、`n` は、`n0` のジョブを 2 つに分けた一方でもよい（`RawNode.apart`）。ビューのほうは、テーブルを書くジョブの、作る文のほかを除いたもの（`viewJobs`）、もう一方は、そのビューの、テーブルを書くジョブだけを持つ
（`sentJobs`）。 -/
def RawNode.SettledBy (n n0 : RawNode) : Prop :=
  n0.unsupported = [] ∧ n.origin = n0.name ∧ ∃ m : RawNode, m.SameAs n0 ∧
    (n.SameAs m ∨
      (m.kind.computed = true ∧ n.sentFor = some m.name ∧ n.kind = .table ∧ n.runs = m.runs.each sentJobs) ∨
      (m.kind.computed = true ∧ n.name = m.name ∧ n.kind = m.kind ∧ n.compiledSql = m.compiledSql ∧ n.incremental = m.incremental ∧ n.runs = m.runs.each viewJobs))

theorem withReasons_nil {rs : List (String × String)} {n : RawNode} (h : (n.withReasons rs).unsupported = []) : n.unsupported = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun x hx => by
    have := (RawNode.withReasons_unsupported rs n x).2 (.inl hx)
    rw [h] at this; cases this

theorem withReasons_none {rs : List (String × String)} {n : RawNode} (h : (n.withReasons rs).unsupported = []) : rs = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun x hx => by
    have := (RawNode.withReasons_unsupported rs n x).2 (.inr hx)
    rw [h] at this; cases this

theorem behind_behind (r : Runs) (a b : List (List String)) : (r.behind a).behind b = r.behind (b ++ a) := by
  unfold Runs.behind
  cases a <;> cases b <;> simp

theorem RawNode.SameAs.self (n : RawNode) : n.SameAs n := ⟨rfl, rfl, rfl, rfl, [], rfl⟩

theorem RawNode.SameAs.trans {a b c : RawNode} (h : a.SameAs b) (h' : b.SameAs c) : a.SameAs c :=
  let ⟨x, hx⟩ := h.2.2.2.2
  let ⟨y, hy⟩ := h'.2.2.2.2
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.1.trans h'.2.2.2.1, x ++ y, by rw [hx, hy, behind_behind]⟩

theorem RawNode.origin_self {n : RawNode} (h : n.sentFor = none) : n.origin = n.name := by rw [RawNode.origin, h]; rfl

theorem RawNode.SettledBy.of_same {a b : RawNode} (hs : a.sentFor = none) (h : a.SameAs b) (hu : b.unsupported = []) : a.SettledBy b :=
  ⟨hu, (origin_self hs).trans h.1, a, h, .inl (.self a)⟩

theorem RawNode.SettledBy.trans {a b c : RawNode} (h : a.SettledBy b) (h' : b.SameAs c) (hu : c.unsupported = []) : a.SettledBy c :=
  let ⟨m, h1, h2⟩ := h.2.2
  ⟨hu, h.2.1.trans h'.1, m, h1.trans h', h2⟩

theorem linkFunctions_sentFor {nodes : List RawNode} (h : ∀ n ∈ nodes, n.sentFor = none) {n : RawNode} (hn : n ∈ linkFunctions nodes) : n.sentFor = none := by
  unfold linkFunctions at hn
  dsimp only at hn
  split at hn
  · exact h n hn
  · obtain ⟨n0, h0, rfl⟩ := List.mem_map.1 hn
    have := h n0 h0
    split <;> split <;> exact this

theorem linkFunctions_from {nodes : List RawNode} {n : RawNode} (hn : n ∈ linkFunctions nodes) (h : n.unsupported = []) :
    ∃ n0 ∈ nodes, n0.unsupported = [] ∧ n.SameAs n0 ∧ n.sentFor = n0.sentFor := by
  unfold linkFunctions at hn
  dsimp only at hn
  split at hn
  · exact ⟨n, hn, h, .self n, rfl⟩
  · obtain ⟨n0, h0, rfl⟩ := List.mem_map.1 hn
    refine ⟨n0, h0, ?_⟩
    revert h
    split <;> split <;> intro h
    · exact ⟨h, ⟨rfl, rfl, rfl, rfl, [], rfl⟩, rfl⟩
    · exact ⟨withReasons_nil (n := { n0 with relation := "" }) h, ⟨rfl, rfl, rfl, rfl, _, rfl⟩, rfl⟩
    · exact ⟨h, ⟨rfl, rfl, rfl, rfl, [], rfl⟩, rfl⟩
    · exact ⟨withReasons_nil (n := n0) h, ⟨rfl, rfl, rfl, rfl, _, rfl⟩, rfl⟩

theorem apart_unsupported {deps : List String} {m n : RawNode} (h : n ∈ m.apart deps) (hu : n.unsupported = []) : m.unsupported = [] := by
  unfold RawNode.apart at h
  split at h
  · cases List.mem_singleton.1 h; exact hu
  · rcases List.mem_cons.1 h with rfl | h
    · rename_i hc
      have hk : supportedNodeKind m.kind = true := by
        cases e : m.kind <;> simp [e, Dependency.NodeKind.computed] at hc <;> rfl
      simp only [RawNode.unsupported, List.append_eq_nil_iff] at hu ⊢
      exact ⟨⟨by rw [hk]; rfl, hu.1.2.1⟩, hu.1.2.2⟩
    · cases List.mem_singleton.1 h; exact hu

theorem besideNodes_from {files sources : List String} {writers : List Writer} {nodes : List RawNode} (hs : ∀ n ∈ nodes, n.sentFor = none) {n : RawNode}
    (hn : n ∈ besideNodes files sources writers nodes) (h : n.unsupported = []) : ∃ n0 ∈ nodes, n0.unsupported = [] ∧ n.SettledBy n0 := by
  unfold besideNodes at hn
  dsimp only at hn
  split at hn
  · exact ⟨n, hn, h, .of_same (hs n hn) (.self n) h⟩
  · obtain ⟨x, hx, hn⟩ := List.mem_flatMap.1 hn
    obtain ⟨n0, h0, rfl⟩ := List.mem_map.1 hx
    have hu := apart_unsupported hn h
    refine ⟨n0, h0, hu, hu, ?_, n0, .self n0, ?_⟩
    · rcases apart_cases hn with rfl | h1 | h1
      · exact RawNode.origin_self (hs n0 h0)
      · rw [RawNode.origin, h1.2.1]; rfl
      · rw [RawNode.origin, h1.2.1, h1.2.2.1]; exact RawNode.origin_self (n := n0) (hs n0 h0)
    · rcases apart_cases hn with rfl | h1 | h1
      · exact .inl ⟨rfl, rfl, rfl, rfl, [], rfl⟩
      · exact .inr (.inl ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1⟩)
      · exact .inr (.inr ⟨h1.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1⟩)

theorem implied_plain {sources : List String} {nodes : List RawNode} (hs : ∀ n ∈ nodes, n.sentFor = none) : ∀ n ∈ impliedNodes sources nodes, n.sentFor = none := by
  intro n hn
  obtain ⟨n0, h0, _, _, _, rfl⟩ := implied_from hn
  exact hs n0 h0

/-- 意味: ノード `n` を、成果物の要素からではなく、前までの実行が残した内容の、作者の宣言から作ってあること（`MadeFrom`）。 -/
def FromPast (declared : List Schema.Table) (n : RawNode) : Prop := ∃ t ∈ declared, ∃ m, MadeFrom t m ∧ n.SettledBy m

theorem past_plain {sources : List String} {writers : List Writer} {declared : List Schema.Table} {nodes : List RawNode} (hs : ∀ n ∈ nodes, n.beside = [] ∧ n.sentFor = none) :
    ∀ n ∈ pastNodes sources writers declared nodes, n.beside = [] ∧ n.sentFor = none := by
  intro n hn
  rcases pastNodes_from hn with ⟨n0, h0, rs, rfl⟩ | h | ⟨t, -, -, _, _, _, rfl⟩
  · exact hs n0 h0
  · exact hs n h
  · exact ⟨rfl, rfl⟩

theorem drawn_plain {sources : List String} {writers : List Writer} {declared : List Schema.Table} {nodes0 nodes : List RawNode} (hs : ∀ n ∈ nodes, n.beside = [] ∧ n.sentFor = none) :
    ∀ n ∈ drawnNodes sources writers declared nodes0 nodes, n.beside = [] ∧ n.sentFor = none := by
  intro n hn
  rcases drawnNodes_from hn with ⟨n0, h0, rs, rfl⟩ | h | ⟨t, -, -, ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, -, rfl⟩⟩
  · exact hs n0 h0
  · exact hs n h
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem withPast_nil {rs : List (String × Schema.Table × Option String)} {n : RawNode} (h : (n.withPast rs).unsupported = []) : n.unsupported = [] := by
  simp only [RawNode.unsupported, List.append_eq_nil_iff] at h ⊢
  exact ⟨⟨h.1.1, (List.append_eq_nil_iff.1 h.1.2).1⟩, h.2⟩

theorem implied_beside {sources : List String} {nodes : List RawNode} (hs : ∀ n ∈ nodes, n.beside = []) : ∀ n ∈ impliedNodes sources nodes, n.beside = [] := by
  intro n hn
  obtain ⟨n0, h0, _, _, _, rfl⟩ := implied_from hn
  exact hs n0 h0

/-- 意味: 読み取ったノードに、待ち合わせ、前までの内容、順序の決まらない読み取りについての段を通した後のノード。 -/
abbrev Reading.staged (r : Reading) (declared : List Schema.Table) : List RawNode :=
  drawnNodes r.extraction.content.sources (senders r.writers) declared (impliedNodes r.extraction.content.sources r.extraction.content.nodes)
    (pastNodes r.extraction.content.sources (senders r.writers) declared (impliedNodes r.extraction.content.sources r.extraction.content.nodes))

theorem linked_staged {r : Reading} {declared : List Schema.Table} (hs : ∀ n ∈ r.extraction.content.nodes, n.beside = [] ∧ n.sentFor = none) {n : RawNode}
    (hn : n ∈ (r.linked declared).extraction.content.nodes) (h : n.unsupported = []) :
    ∃ n' ∈ r.staged declared, n'.unsupported = [] ∧ n.SettledBy n' := by
  obtain ⟨n1, h1, rfl⟩ := List.mem_map.1 (show n ∈ r.linkedNodes declared from hn)
  have h2 := withReasons_nil h
  obtain ⟨n2, h3, h4, e'⟩ := besideNodes_from (fun _ hn => linkFunctions_sentFor (fun n hn => (drawn_plain (past_plain (fun n hn => ⟨implied_beside (fun n h => (hs n h).1) n hn, implied_plain (fun n h => (hs n h).2) n hn⟩)) n hn).2) hn) h1 h2
  obtain ⟨n', h', h5, e, -⟩ := linkFunctions_from h3 h4
  exact ⟨n', h', h5, RawNode.SettledBy.trans (a := n1) e' e h5⟩

theorem linked_from {r : Reading} {declared : List Schema.Table} (hs : ∀ n ∈ r.extraction.content.nodes, n.beside = [] ∧ n.sentFor = none) {n : RawNode}
    (hn : n ∈ (r.linked declared).extraction.content.nodes) (h : n.unsupported = []) :
    (∃ n0 ∈ r.extraction.content.nodes, n0.unsupported = [] ∧ n.SettledBy n0) ∨ FromPast declared n := by
  obtain ⟨n', h', h5, e⟩ := linked_staged hs hn h
  have key : ∀ m ∈ pastNodes r.extraction.content.sources (senders r.writers) declared (impliedNodes r.extraction.content.sources r.extraction.content.nodes), m.unsupported = [] → n.SettledBy m →
      (∃ n0 ∈ r.extraction.content.nodes, n0.unsupported = [] ∧ n.SettledBy n0) ∨ FromPast declared n := by
    intro m hm hu hs1
    rcases pastNodes_from hm with ⟨m', hm', rs, rfl⟩ | hm | ⟨t, ht, hp, b, may, mid, rfl⟩
    · obtain ⟨n0, h0, _, _, _, rfl⟩ := implied_from hm'
      have h5 := withPast_nil hu
      exact .inl ⟨n0, h0, h5, RawNode.SettledBy.trans (a := n) (c := n0) hs1 ⟨rfl, rfl, rfl, rfl, [], rfl⟩ h5⟩
    · obtain ⟨n0, h0, _, _, _, rfl⟩ := implied_from hm
      exact .inl ⟨n0, h0, hu, hs1⟩
    · exact .inr ⟨t, ht, _, ⟨hp, .inl ⟨b, may, mid, false, rfl⟩⟩, hs1⟩
  rcases drawnNodes_from h' with ⟨m, hm, rs, rfl⟩ | hm | ⟨t, ht, hp⟩
  · exact key m hm (withDrawn_nil h5) (RawNode.SettledBy.trans (a := n) (c := m) e ⟨rfl, rfl, rfl, rfl, [], rfl⟩ (withDrawn_nil h5))
  · exact key n' hm h5 e
  · exact .inr ⟨t, ht, n', hp, e⟩

theorem other_unsupported {n : RawNode} {s : String} (h : n.kind = .other s) : n.unsupported ≠ [] := by
  simp [RawNode.unsupported, h, supportedNodeKind]

/-- 意味: Dataform のコンパイル結果 `j` の `tables` か `operations` に、名前 `name` の要素があり、対応範囲外の理由が 1 つも無いか、要素から作ったノードについて `P` が成り立つこと。 -/
def Dataform.EntryOf (j : Json) (name : String) (P : RawNode → Prop) : Prop :=
  (∃ t ∈ Dataform.entries j "tables", Dataform.nameOf t = name ∧
    ((Dataform.isJitTable t = true ∧ Dataform.jitReasons t = []) ∨ (Dataform.isJitTable t = false ∧ P (Dataform.tableNode t)))) ∨
  ∃ a ∈ Dataform.entries j "operations", Dataform.nameOf a = name ∧ P (Dataform.operationNode a)

theorem Dataform.EntryOf.mono {j : Json} {name : String} {P Q : RawNode → Prop} (h : ∀ m, P m → Q m) : Dataform.EntryOf j name P → Dataform.EntryOf j name Q
  | .inl ⟨t, h1, h2, h3⟩ => .inl ⟨t, h1, h2, h3.imp id fun x => ⟨x.1, h _ x.2⟩⟩
  | .inr ⟨a, h1, h2, h3⟩ => .inr ⟨a, h1, h2, h _ h3⟩

/-- 意味: Dataform のコンパイル結果 `j` の `tables` か `operations` の要素から、ノード `n` を読み取ってあり、その要素に、対応範囲外の理由が 1 つも無いこと。理由とは、ノードを作る規則
（`tableNode`、`operationNode`、実行時に SQL を作るテーブルでは `jitReasons`）が挙げるものである。 -/
def Dataform.EntrySettled (j : Json) (n : RawNode) : Prop := Dataform.EntryOf j n.origin n.SettledBy

/-- 意味: dbt のマニフェスト `m` の `nodes` か `functions` に、名前 `name` の要素があり、対応範囲外の理由が 1 つも無いか、要素から作ったノードについて `P` が成り立つこと。 -/
def Dbt.EntryOf (m : Json) (inc fr r : Option Json) (name : String) (P : RawNode → Prop) : Prop :=
  (∃ kv ∈ Dbt.entries m "nodes", Dbt.nameOf "alias" kv.2 = name ∧
    ((Dbt.isProgramTable kv.2 = true ∧ Dbt.programReasons (Dbt.contextOf m r) inc fr kv.2 = []) ∨
      (Dbt.isProgramTable kv.2 = false ∧ P (Dbt.entryNode (Dbt.contextOf m r) inc fr kv.2)))) ∨
  ∃ kv ∈ Dbt.entries m "functions", Dbt.idOf kv.2 = name ∧ Dbt.functionProblems kv.2 = []

theorem Dbt.EntryOf.mono {j : Json} {inc fr r : Option Json} {name : String} {P Q : RawNode → Prop} (h : ∀ m, P m → Q m) : Dbt.EntryOf j inc fr r name P → Dbt.EntryOf j inc fr r name Q
  | .inl ⟨t, h1, h2, h3⟩ => .inl ⟨t, h1, h2, h3.imp id fun x => ⟨x.1, h _ x.2⟩⟩
  | .inr h => .inr h

/-- 意味: dbt のマニフェスト `m` の `nodes` か `functions` の要素から、ノード `n` を読み取ってあり、その要素に、対応範囲外の理由が 1 つも無いこと。`inc` と `fr` は、増分更新と全件更新のマニフェスト、`r` は、作成の状態の `run_results.json`。
理由とは、ノードを作る規則（`entryNode`、プログラムが作るテーブルでは `programReasons`、関数では `functionProblems`）が挙げるものである。 -/
def Dbt.EntrySettled (m : Json) (inc fr r : Option Json) (n : RawNode) : Prop := Dbt.EntryOf m inc fr r n.origin n.SettledBy

/-- 意味: `x` が、引数 `opt` で渡された dbt のコンパイル結果のマニフェストであること。`x` が「なし」なら、何も述べない。 -/
def GivenAs (i : ReadInput) (opt : String) (x : Option Json) : Prop :=
  ∀ m, x = some m → ∃ b ∈ i.artifacts, b.option = opt ∧ (compiledOf b).manifest = some m

/-- 意味: ノード `n` を、渡された成果物の要素から読み取ってあり、その要素に、対応範囲外の理由が 1 つも無いこと。要素からでないのは、前までの実行が残した内容を表すノードと、それを使って、順序の決まっていない読み取りが見る内容を表すノードだけで、作者の
宣言から作ってある（`FromPast`）。 -/
def EntrySettled (i : ReadInput) (n : RawNode) : Prop :=
  FromPast i.declared n ∨ ∃ a ∈ i.artifacts, a.option = "compiled" ∧
    ((∃ f ∈ a.files, ∃ j, f.json = some j ∧ Dataform.EntrySettled j n) ∨
      ∃ m inc fr, (compiledOf a).manifest = some m ∧ GivenAs i "compiled-incremental" inc ∧ GivenAs i "compiled-full-refresh" fr ∧ Dbt.EntrySettled m inc fr (compiledOf a).runResults n)

theorem Dataform.jit_settled {j t : Json} {n : RawNode} (hj : Dataform.isJitTable t = true) (hu : (Dataform.atRun j t n).unsupported = []) :
    Dataform.jitReasons t = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by
  have := Dataform.atRun_reasons j t n hj x hx
  rw [hu] at this; cases this

theorem Dataform.node_entry {j : Json} {n : RawNode} (hn : n ∈ Dataform.nodes j) (hu : n.unsupported = []) :
    Dataform.EntryOf j n.name fun m => m.unsupported = [] ∧ n.SameAs m := by
  unfold Dataform.nodes at hn
  dsimp only at hn
  rcases List.mem_append.1 hn with hn | hn
  · rcases List.mem_append.1 hn with hn | hn
    · rcases List.mem_append.1 hn with hn | hn
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hn
        cases hj : Dataform.isJitTable t with
        | true =>
          exact .inl ⟨t, (List.mem_filter.1 ht).1, rfl, .inl ⟨hj, Dataform.jit_settled hj hu⟩⟩
        | false =>
          rw [Dataform.atRun_other j t _ hj] at hu ⊢
          exact .inl ⟨t, (List.mem_filter.1 ht).1, rfl, .inr ⟨hj, withReasons_nil hu, rfl, rfl, rfl, rfl, [], rfl⟩⟩
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hn
        exact .inr ⟨a, (List.mem_filter.1 ha).1, rfl, withReasons_nil hu, rfl, rfl, rfl, rfl, [], rfl⟩
    · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hn
      exact absurd hu (other_unsupported rfl)
  · obtain ⟨s, -, hn⟩ := List.mem_flatMap.1 hn
    obtain ⟨a, -, hn⟩ := List.mem_flatMap.1 hn
    obtain ⟨n0, h0, rfl⟩ := List.mem_map.1 hn
    obtain ⟨name, -, rfl⟩ := List.mem_map.1 h0
    exact absurd hu (other_unsupported rfl)

theorem Dbt.node_entry {m : Json} {inc fr r : Option Json} {n : RawNode} (hn : n ∈ Dbt.nodes m inc fr r) (hu : n.unsupported = []) :
    Dbt.EntryOf m inc fr r n.name fun m => m.unsupported = [] ∧ n.SameAs m := by
  unfold Dbt.nodes at hn
  dsimp only at hn
  rcases List.mem_append.1 hn with hn | hn
  · obtain ⟨kv, hkv, rfl⟩ := List.mem_map.1 hn
    refine .inl ⟨kv, (List.mem_filter.1 hkv).1, ?_, ?_⟩
    · show _ = (Dbt.entryNode _ _ _ _).name
      unfold Dbt.entryNode Dbt.snapshotNode
      split
      · split <;> rfl
      · rfl
    cases hp : Dbt.isProgramTable kv.2 with
    | true =>
      refine .inl ⟨rfl, List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_⟩
      have := Dbt.programAt_reasons (Dbt.contextOf m r) inc fr kv.2 (Dbt.entryNode (Dbt.contextOf m r) inc fr kv.2) hp x hx
      rw [hu] at this; cases this
    | false =>
      rw [Dbt.programAt_other _ _ _ _ _ hp] at hu ⊢
      exact .inr ⟨rfl, hu, .self _⟩
  · obtain ⟨sec, -, hn⟩ := List.mem_flatMap.1 hn
    obtain ⟨kv, hkv, rfl⟩ := List.mem_map.1 hn
    by_cases hs : sec = "functions"
    · subst hs
      refine .inr ⟨kv, hkv, rfl, ?_⟩
      cases hf : Dbt.functionProblems kv.2 with
      | nil => rfl
      | cons x xs => exact absurd hu (other_unsupported (s := "functions") (by simp [Dbt.auxNode, hf]))
    · exact absurd hu (other_unsupported (s := sec) (by simp [Dbt.auxNode, hs]))

theorem Dataform.nodes_plain {j : Json} {n : RawNode} (hn : n ∈ Dataform.nodes j) : n.beside = [] ∧ n.sentFor = none := by
  unfold Dataform.nodes at hn
  dsimp only at hn
  rcases List.mem_append.1 hn with hn | hn
  · rcases List.mem_append.1 hn with hn | hn
    · rcases List.mem_append.1 hn with hn | hn <;> (obtain ⟨t, -, rfl⟩ := List.mem_map.1 hn; exact ⟨rfl, rfl⟩)
    · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hn; exact ⟨rfl, rfl⟩
  · obtain ⟨s, -, hn⟩ := List.mem_flatMap.1 hn
    obtain ⟨a, -, hn⟩ := List.mem_flatMap.1 hn
    obtain ⟨n0, h0, rfl⟩ := List.mem_map.1 hn
    obtain ⟨name, -, rfl⟩ := List.mem_map.1 h0
    exact ⟨rfl, rfl⟩

theorem Dbt.nodes_plain {m : Json} {inc fr r : Option Json} {n : RawNode} (hn : n ∈ Dbt.nodes m inc fr r) : n.beside = [] ∧ n.sentFor = none := by
  unfold Dbt.nodes at hn
  dsimp only at hn
  rcases List.mem_append.1 hn with hn | hn
  · obtain ⟨kv, -, rfl⟩ := List.mem_map.1 hn
    show (Dbt.entryNode _ _ _ _).beside = [] ∧ (Dbt.entryNode _ _ _ _).sentFor = none
    unfold Dbt.entryNode Dbt.snapshotNode
    split
    · split <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · obtain ⟨sec, -, hn⟩ := List.mem_flatMap.1 hn
    obtain ⟨kv, -, rfl⟩ := List.mem_map.1 hn
    unfold Dbt.auxNode
    dsimp only
    split <;> exact ⟨rfl, rfl⟩

private theorem given_as {i : ReadInput} {want : Bool} {opt e1 : String} {e2 : ArtifactIn → String} {r : Option Dbt.Compiled}
    (h : (if want then
        match i.artifacts.find? (·.option == opt) with
        | none => .error e1
        | some b => if b.kind == "directory" then .ok (some (compiledOf b)) else .error (e2 b)
      else .ok none : Except String (Option Dbt.Compiled)) = .ok r) : GivenAs i opt (r.bind (·.manifest)) := by
  intro m hm
  split at h
  · split at h
    · cases h
    · rename_i b hb
      split at h
      · cases h; exact ⟨b, List.mem_of_find?_eq_some hb, by simpa using List.find?_some hb, hm⟩
      · cases h
  · cases h; cases hm

theorem recognise_linked {i : ReadInput} {wi wf : Bool} {r : Reading} (h : recognise i wi wf = .ok r) : ∃ r0 : Reading, r = r0.linked i.declared := by
  unfold recognise at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (cases h; exact ⟨_, rfl⟩)
    | cases h

/-- 意味: ノード `n` の名前と、依存すると宣言されたテーブルの名前のどれも、逆引用符で囲めば、1 つの名前として読まれ、その名前自身を表すこと。 -/
def NamesDenoted (n : RawNode) : Prop := ∀ s ∈ n.name :: n.declaredDeps, (GoogleSql.Lex.lex (backquoted s).toList).map (·.denotes?) = [some s]

theorem settled_names {i : ReadInput} {wi wf : Bool} {r : Reading} (h : recognise i wi wf = .ok r) {n : RawNode} (hn : n ∈ r.extraction.content.nodes)
    (hu : n.unsupported = []) : NamesDenoted n := by
  obtain ⟨r0, rfl⟩ := recognise_linked h
  obtain ⟨n0, -, rfl⟩ := List.mem_map.1 hn
  have h0 := withReasons_nil hu
  have h1 := (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (withReasons_none hu)).2).2
  exact fun s hs => quoted_denotes (quotedReasons_nil h0 h1 s hs)

theorem settled_entries {i : ReadInput} {wi wf : Bool} {r : Reading} (h : recognise i wi wf = .ok r) {n : RawNode} (hn : n ∈ r.extraction.content.nodes)
    (hu : n.unsupported = []) : EntrySettled i n := by
  unfold recognise at h
  dsimp only at h
  split at h
  · cases h
  rename_i a hf
  have ha := List.mem_of_find?_eq_some hf
  have ho : a.option = "compiled" := by simpa using List.find?_some hf
  have side : ∀ {P : Prop}, P → a ∈ i.artifacts ∧ a.option = "compiled" ∧ P := fun h => ⟨ha, ho, h⟩
  split at h
  · split at h
    · rename_i f hf
      split at h
      · cases h
      · rename_i j hj
        split at h
        · cases h
          rcases linked_from (fun _ hn => Dataform.nodes_plain hn) hn hu with ⟨n0, h0, e0, e⟩ | e
          case inr => exact .inl e
          refine .inr ⟨a, side ?_⟩
          exact .inl ⟨f, by rw [hf]; exact List.mem_singleton.2 rfl, j, hj, by unfold Dataform.EntrySettled; rw [e.2.1]; exact (Dataform.node_entry (j := j) h0 e0).mono fun m h => e.trans h.2 h.1⟩
        · cases h
    · cases h
  · split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h
        · rename_i inc fr hi hr
          cases h
          rcases linked_from (fun _ hn => Dbt.nodes_plain hn) hn hu with ⟨n0, h0, e0, e⟩ | e
          case inr => exact .inl e
          refine .inr ⟨a, side ?_⟩
          have h1 := Dbt.node_entry (m := (compiledOf a).manifest.getD (.obj [])) h0 e0
          cases hm : (compiledOf a).manifest with
          | some m =>
            rw [hm] at h1
            exact .inr ⟨m, _, _, rfl, given_as hi, given_as hr, by unfold Dbt.EntrySettled; rw [e.2.1]; exact h1.mono fun m h => e.trans h.2 h.1⟩
          | none =>
            rw [hm] at h1
            rcases h1 with ⟨_, h, -⟩ | ⟨_, h, -⟩ <;> cases h
    · cases h

/-! ## Dataform -/

-- Every partition dbt writes into a creating statement is one of `GoogleSql.partitionForms`, for a column of the declared type; only a DATE column by the hour is none, and is refused (`Never.dateByHour`).
#guard ["date", "timestamp", "datetime"].all fun t => ["hour", "day", "month", "year"].all fun u =>
  let text := ({ field := "c", dataType := t, granularity := u } : PartitionSpec).rendered ""
  ((Dataform.partitionBy? text).any fun p => p.1 == "c" && p.2 == Schema.PartitionUnit.ofName? u) == !(t == "date" && u == "hour") &&
    Dataform.partitionTypes text == [t.toUpper]
#guard Dataform.partitionBy? "range_bucket(c, generate_array(0, 100, 10))" == some ("c", none)

/-- 意味: Dataform の `tables` の要素 `t` に書かれた設定のうち、ツールが文にそのまま書き入れる文字列が、どれも、書き入れる場所を終わらせないこと。更新の宣言の文字列、分割の式、
クラスタ化の列、`additionalOptions` の値について言う。分割とクラスタ化では、決まった形で読めることである。 -/
def Dataform.TextsAlone (t : Json) : Prop :=
  (∀ x ∈ Dataform.writtenTexts t, GoogleSql.Lex.standsAlone x.2 = true) ∧
    (∀ s, (Dataform.bigqueryOf t).getStr? "partitionBy" = some s → s ≠ "" → (Dataform.partitionColumn s).isSome = true) ∧
    (∀ s ∈ Dataform.textsOf (Dataform.bigqueryOf t) "clusterBy", (clauseColumns s).isSome = true) ∧
    ∀ o, (Dataform.bigqueryOf t).get? "additionalOptions" = some o → ∀ k s, (k, Json.str s) ∈ o.fields → GoogleSql.Lex.standsAlone s = true

theorem Dataform.texts_alone {t : Json} (h : Dataform.valueProblems t = [])
    (ho : ∀ o, (Dataform.bigqueryOf t).get? "additionalOptions" = some o → Dataform.optionProblems o = []) : Dataform.TextsAlone t := by
  simp only [Dataform.valueProblems, Dataform.clauseProblems, clusterProblems, placedProblems, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨hp, hc, -⟩, -⟩, -⟩, -⟩, -⟩, -, hw⟩ := h
  refine ⟨fun x hx => by simpa using hw x hx, fun s hs hne => ?_, fun s hs => ?_, fun o h1 k s hk => ?_⟩
  · have := hp s (by simp [hs])
    cases hq : Dataform.partitionColumn s with
    | some _ => rfl
    | none => simp [hne, hq] at this
  · have := hc.1 s hs
    cases hq : clauseColumns s with
    | some _ => rfl
    | none => simp [hq] at this
  · have := List.filterMap_eq_nil_iff.1 (ho o h1) _ hk
    cases hv : optionFits k s with
    | true => exact option_fits_alone hv
    | false =>
      simp only [Json.str?, hv, Bool.false_eq_true, ite_false] at this
      split at this <;> cases this

theorem Dataform.option_reason {o : Json} {x : String × String} (hx : x ∈ Dataform.optionProblems o) : x.1 ≠ "actionDescriptor.compilationMode" := by
  have typed : ∀ a b : String, "not " ++ a ++ " (Dataform writes the text into OPTIONS as it is; this value is refused by BigQuery, or its form is not read here): bigquery.additionalOptions." ++ b ≠
      "actionDescriptor.compilationMode" := fun a b e => by
    have := congrArg (fun s => s.toList.head?) e; simp [String.toList_append] at this
  have apart : ∀ k : String, "not a plain value: bigquery.additionalOptions." ++ k ≠ "actionDescriptor.compilationMode" ∧
      "not a text: bigquery.additionalOptions." ++ k ≠ "actionDescriptor.compilationMode" := fun k =>
    ⟨fun e => by have := congrArg (fun s => s.toList.head?) e; simp [String.toList_append] at this,
      fun e => by have := congrArg (fun s => s.toList.head?) e; simp [String.toList_append] at this⟩
  obtain ⟨kv, -, hx⟩ := List.mem_filterMap.1 hx
  split at hx
  · split at hx
    · split at hx
      · simp only [Option.some.injEq] at hx; subst hx
        exact fun e => by have := congrArg (fun s => s.toList.head?) e; simp [String.toList_append] at this
      · cases hx
    · split at hx <;> simp only [Option.some.injEq] at hx <;> subst hx
      · exact typed _ _
      · exact (apart _).1
  · cases hx; exact (apart _).2

theorem Dataform.nested_options {t : Json} (h : ∀ x ∈ Dataform.nestedUnsupported t, x.1 = "actionDescriptor.compilationMode") {o : Json}
    (ho : (Dataform.bigqueryOf t).get? "additionalOptions" = some o) : ∀ x ∈ Dataform.optionProblems o, x.1 = "actionDescriptor.compilationMode" := by
  intro x hx
  refine h x ?_
  unfold Dataform.nestedUnsupported
  refine List.mem_append_right _ ?_
  rw [ho]; exact hx

theorem Dataform.entry_texts {j : Json} {n : RawNode} (h : Dataform.EntrySettled j n) :
    (∃ t ∈ Dataform.entries j "tables", Dataform.nameOf t = n.origin ∧ Dataform.TextsAlone t) ∨ ∃ a ∈ Dataform.entries j "operations", Dataform.nameOf a = n.origin := by
  rcases h with ⟨t, ht, hn, h⟩ | ⟨a, ha, hn, -⟩
  · refine .inl ⟨t, ht, hn, ?_⟩
    rcases h with ⟨-, hr⟩ | ⟨-, hu, -⟩
    · simp only [Dataform.jitReasons, List.append_eq_nil_iff] at hr
      refine Dataform.texts_alone (by simp only [hr]) fun o ho => List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_
      have h1 := Dataform.nested_options (t := t) (fun x hx => by
        have := hr.1.1.2
        simpa using List.filter_eq_nil_iff.1 this x hx) ho x hx
      exact absurd h1 (Dataform.option_reason hx)
    · refine Dataform.texts_alone (Classical.byContradiction fun h => Dataform.table_value_unsupported t h hu) fun o ho => ?_
      have h0 : Dataform.nestedUnsupported t = [] := Classical.byContradiction fun h => Dataform.table_nested_unsupported t h hu
      unfold Dataform.nestedUnsupported at h0
      have h1 := (List.append_eq_nil_iff.1 h0).2
      rwa [ho] at h1
  · exact .inr ⟨a, ha, hn⟩

/-! ## dbt -/

/-- 意味: dbt の `nodes` の要素 `e` に書かれた設定のうち、dbt が文にそのまま書き入れるものが、どれも、書き入れる場所を終わらせないこと。更新の宣言の文字列、強制する契約の列の名前と型、
その種類のものが送る `OPTIONS` の設定（`optionShapes`）について言う。`OPTIONS` では、決まった形であることである。 -/
def Dbt.TextsAlone (e : Json) : Prop :=
  (∀ x ∈ Dbt.writtenTexts e, GoogleSql.Lex.standsAlone x.2 = true) ∧
    (∀ c ∈ Dbt.contractOf e, GoogleSql.Lex.standsAlone c.name = true ∧ GoogleSql.Lex.standsAlone c.dataType = true) ∧
    ∀ x ∈ Dbt.optionShapes e, ∀ v, (Dbt.configOf e).get? x.1 = some v → v ≠ .null → x.2.1 v = true

theorem Dbt.options_shaped {e : Json} (h : Dbt.optionProblems e = []) :
    ∀ x ∈ Dbt.optionShapes e, ∀ v, (Dbt.configOf e).get? x.1 = some v → v ≠ .null → x.2.1 v = true := by
  intro x hx v hv hn
  have h2 := List.filterMap_eq_nil_iff.1 h x hx
  rw [hv] at h2
  cases hs : x.2.1 v with
  | true => rfl
  | false => cases v with
    | null => exact absurd rfl hn
    | _ => simp [hs] at h2

theorem Dbt.texts_alone {ctx : Dbt.Context} {e : Json} (h : Dbt.settingProblems ctx e = []) : Dbt.TextsAlone e := by
  unfold Dbt.settingProblems at h
  obtain ⟨h, hc⟩ := List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 h).2
  obtain ⟨h, hw⟩ := List.append_eq_nil_iff.1 h
  obtain ⟨-, ho⟩ := List.append_eq_nil_iff.1 h
  unfold Dbt.contractTextProblems at hc
  obtain ⟨h2, h3⟩ := List.append_eq_nil_iff.1 hc
  unfold placedProblems at hw
  refine ⟨fun x hx => by simpa using List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1 hw) x hx, fun c hc => ⟨?_, ?_⟩, Dbt.options_shaped ho⟩
  · exact accepted_texts_alone (.inr (.inr (.inl (by simpa using List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1 h2) c hc))))
  · exact accepted_texts_alone (.inr (.inl (by simpa using List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1 h3) c hc)))

/-- 意味: dbt の `functions` の要素 `e` の、引数の名前と型、結果の型、本体が、どれも、dbt が書き入れる場所を終わらせないこと。SQL の関数の本体は、dbt が後に書く改行と合わせて、括弧の中で閉じている。
ほかの言語の関数の本体は、前後の引用符と合わせて、ちょうど 1 つの文字列になる。 -/
def Dbt.FunctionTextsAlone (e : Json) : Prop :=
  (∀ a ∈ Dbt.functionArguments e, GoogleSql.Lex.standsAlone ((a.getStr? "name").getD "") = true ∧ GoogleSql.Lex.standsAlone ((a.getStr? "data_type").getD "") = true) ∧
    GoogleSql.Lex.standsAlone (((e.get? "returns").bind (·.getStr? "data_type")).getD "") = true ∧
    if e.getStr? "language" = some "sql" then GoogleSql.Lex.standsAlone ((e.getStr? "compiled_code").getD "" ++ "\n") = true
    else ∃ p, GoogleSql.Lex.lex ("r'''\n" ++ (e.getStr? "compiled_code").getD "" ++ "\n    '''").toList = [p] ∧ p.kind = .text

theorem Dbt.entry_texts {m : Json} {inc fr r : Option Json} {n : RawNode} (h : Dbt.EntrySettled m inc fr r n) :
    (∃ kv ∈ Dbt.entries m "nodes", Dbt.nameOf "alias" kv.2 = n.origin ∧ Dbt.TextsAlone kv.2) ∨
      ∃ kv ∈ Dbt.entries m "functions", Dbt.idOf kv.2 = n.origin ∧ Dbt.FunctionTextsAlone kv.2 := by
  rcases h with ⟨kv, hkv, hn, h⟩ | ⟨kv, hkv, hn, hf⟩
  · refine .inl ⟨kv, hkv, hn, ?_⟩
    rcases h with ⟨hp, hr⟩ | ⟨-, hu, -⟩
    · simp only [Dbt.programReasons, List.append_eq_nil_iff] at hr
      obtain ⟨s, hk⟩ := Dbt.program_kind kv.2 hp
      have he : Dbt.enforced kv.2 = false := by
        cases h : Dbt.enforced kv.2 with
        | false => rfl
        | true => simp [h] at hr
      refine ⟨fun x hx => ?_, fun c hc => ?_, Dbt.options_shaped (by simp only [hr])⟩
      · simp [Dbt.writtenTexts, hk] at hx
      · simp [Dbt.contractOf, he] at hc
    · refine Dbt.texts_alone (ctx := Dbt.contextOf m r) ?_
      unfold Dbt.entryNode at hu
      split at hu
      · unfold Dbt.snapshotNode at hu
        split at hu
        · simp only [RawNode.unsupported, List.append_eq_nil_iff] at hu
          have := hu.1.2
          simp only [Dbt.snapshotUnsupported, List.append_eq_nil_iff] at this
          simp only [this]
        · exact absurd hu (other_unsupported rfl)
      · exact Classical.byContradiction fun h => Dbt.unwritable_setting_unsupported _ inc fr kv.2 (.inl h) hu
  · exact .inr ⟨kv, hkv, hn, Dbt.function_texts_alone kv.2 hf⟩

/-! ## The reading -/

/-- 意味: ノード `n` を読み取った、成果物の要素が `i` の中にあり、その設定のうちツールが文にそのまま書き入れる文字列が、どれも、書き入れる場所を終わらせないこと。Dataform の操作は、書かれた SQL のほかに何も
送らないので、要素があることだけを言う。作者の宣言から作ったノード（`FromPast`）には要素が無く、書き入れる設定も無い。 -/
def TextsSettled (i : ReadInput) (n : RawNode) : Prop :=
  FromPast i.declared n ∨
  (∃ a ∈ i.artifacts, ∃ f ∈ a.files, ∃ j, f.json = some j ∧
    ((∃ t ∈ Dataform.entries j "tables", Dataform.nameOf t = n.origin ∧ Dataform.TextsAlone t) ∨ ∃ o ∈ Dataform.entries j "operations", Dataform.nameOf o = n.origin)) ∨
  ∃ a ∈ i.artifacts, ∃ m, (compiledOf a).manifest = some m ∧
    ((∃ kv ∈ Dbt.entries m "nodes", Dbt.nameOf "alias" kv.2 = n.origin ∧ Dbt.TextsAlone kv.2) ∨
      ∃ kv ∈ Dbt.entries m "functions", Dbt.idOf kv.2 = n.origin ∧ Dbt.FunctionTextsAlone kv.2)

theorem settled_texts {i : ReadInput} {n : RawNode} (h : EntrySettled i n) : TextsSettled i n := by
  obtain h | ⟨a, ha, -, ⟨f, hf, j, hj, h⟩ | ⟨m, inc, fr, hm, -, -, h⟩⟩ := h
  · exact .inl h
  · exact .inr (.inl ⟨a, ha, f, hf, j, hj, Dataform.entry_texts h⟩)
  · exact .inr (.inr ⟨a, ha, m, hm, Dbt.entry_texts h⟩)

/-! ## Who else writes a table beside a node -/

theorem linkFunctions_beside {nodes : List RawNode} (h : ∀ n ∈ nodes, n.beside = []) {n : RawNode} (hn : n ∈ linkFunctions nodes) : n.beside = [] := by
  unfold linkFunctions at hn
  dsimp only at hn
  split at hn
  · exact h n hn
  · obtain ⟨n0, h0, rfl⟩ := List.mem_map.1 hn
    have := h n0 h0
    split <;> split <;> exact this

/-- 意味: `n` が書くテーブルのうち、宣言されたキーがあって `rewritten` に無いものの名前は、`n` を読み取った要素（`RawNode.origin`）のほかの、どの要素の SQL の文字列 `writers` でも、読まれるだけの所にしか無く（`Writer.writes`）、どの要素の作る手続きの本体（`Writer.called`）でも、そうであること。`n` を読み取った要素の作る手続きも、ほかの要素が呼びうる。 -/
def RawNode.Watched (writers : List Writer) (n : RawNode) : Prop :=
  ∀ w k, (w, k) ∈ n.known → (w = n.name ∨ w ∈ n.beside) → w ∉ n.rewritten → (∀ x ∈ writers, x.name ≠ n.origin → x.writes w = false) ∧ ∀ x ∈ writers, x.called.writes w = false

theorem linked_watched (r : Reading) (declared : List Schema.Table) {n : RawNode} (hn : n ∈ (r.linked declared).extraction.content.nodes) : n.Watched (r.linked declared).writers := by
  obtain ⟨n1, -, rfl⟩ := List.mem_map.1 (show n ∈ r.linkedNodes declared from hn)
  intro w k hk hw hs
  refine ⟨fun x hx hne => ?_, fun x hx => ?_⟩
  all_goals refine Bool.eq_false_iff.2 fun hc => hs (List.mem_filter.2 ⟨List.mem_eraseDups.2 (List.mem_filter.2 ⟨List.mem_map.2 ⟨_, hk, rfl⟩, ?_⟩), ?_⟩)
  · rcases hw with rfl | hw
    · rw [Bool.or_eq_true]; exact .inl (beq_self_eq_true _)
    · rw [Bool.or_eq_true]; exact .inr (List.contains_iff_mem.2 hw)
  · exact Bool.or_eq_true_iff.2 (.inl (List.any_eq_true.2 ⟨x.split, List.mem_map.2 ⟨x, hx, rfl⟩, Bool.and_eq_true_iff.2 ⟨bne_iff_ne.2 hne, (split_writes x w).trans hc⟩⟩))
  · rcases hw with rfl | hw
    · rw [Bool.or_eq_true]; exact .inl (beq_self_eq_true _)
    · rw [Bool.or_eq_true]; exact .inr (List.contains_iff_mem.2 hw)
  · exact Bool.or_eq_true_iff.2 (.inr (List.any_eq_true.2 ⟨_, List.mem_map.2 ⟨x, hx, rfl⟩, (split_writes _ w).trans hc⟩))

/-- 題名: 読み取ったどのノードでも、キーのある書くテーブルを、プロジェクトのほかの要素も書くかどうかは、成果物のすべての要素の SQL の文字列を調べたとおりである

述べていないこと: 知っているキーが、プロジェクトの宣言するキーのすべてであること（`declaredKeys`）。文字列から見つけられない書き込みが無いこと。

変数:
* `i` — シェルが渡した成果物
* `wi`、`wf` — 増分更新と全件更新のコンパイル結果を求めるかどうか
* `r` — 読み取り
* `n` — そのノード -/
theorem watched_entries {i : ReadInput} {wi wf : Bool} {r : Reading} (h : recognise i wi wf = .ok r) {n : RawNode} (hn : n ∈ r.extraction.content.nodes) : n.Watched r.writers := by
  unfold recognise at h
  dsimp only at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; exact linked_watched _ _ hn)

theorem reached_leads {es : List (String × String)} {a : String} : ∀ (fuel : Nat) (front : List String) (seen : Std.HashSet String), (∀ y ∈ front, y = a ∨ Relation.TransGen (fun x y => (x, y) ∈ es) a y) →
    (∀ y ∈ seen, Relation.TransGen (fun x y => (x, y) ∈ es) a y) → ∀ y ∈ reached (edges es) fuel front seen, Relation.TransGen (fun x y => (x, y) ∈ es) a y
  | 0, _, _, _, hs, y, hy => hs y hy
  | fuel + 1, front, seen, hf, hs, y, hy => by
    unfold reached at hy
    dsimp only at hy
    have inner : ∀ (ds : List String) (acc : List String × Std.HashSet String), (∀ y ∈ ds, Relation.TransGen (fun x y => (x, y) ∈ es) a y) →
        ((∀ y ∈ acc.1, Relation.TransGen (fun x y => (x, y) ∈ es) a y) ∧ ∀ y ∈ acc.2, Relation.TransGen (fun x y => (x, y) ∈ es) a y) →
        (∀ y ∈ (ds.foldl (fun acc y => if acc.2.contains y then acc else (y :: acc.1, acc.2.insert y)) acc).1, Relation.TransGen (fun x y => (x, y) ∈ es) a y) ∧
          ∀ y ∈ (ds.foldl (fun acc y => if acc.2.contains y then acc else (y :: acc.1, acc.2.insert y)) acc).2, Relation.TransGen (fun x y => (x, y) ∈ es) a y := by
      intro ds
      induction ds with
      | nil => exact fun _ _ h => h
      | cons d ds ih =>
        intro acc hd h
        rw [List.foldl_cons]
        refine ih _ (fun y hy => hd y (List.mem_cons_of_mem _ hy)) ?_
        split
        · exact h
        · refine ⟨fun y hy => ?_, fun y hy => ?_⟩
          · rcases List.mem_cons.1 hy with rfl | hy
            · exact hd _ List.mem_cons_self
            · exact h.1 y hy
          · rcases Std.HashSet.mem_insert.1 hy with e | hy
            · rw [← eq_of_beq e]; exact hd _ List.mem_cons_self
            · exact h.2 y hy
    have outer : ∀ (fs : List String) (acc : List String × Std.HashSet String), (∀ y ∈ fs, y = a ∨ Relation.TransGen (fun x y => (x, y) ∈ es) a y) →
        ((∀ y ∈ acc.1, Relation.TransGen (fun x y => (x, y) ∈ es) a y) ∧ ∀ y ∈ acc.2, Relation.TransGen (fun x y => (x, y) ∈ es) a y) →
        (∀ y ∈ (fs.foldl (fun acc x => ((edges es).getD x []).foldl (fun acc y => if acc.2.contains y then acc else (y :: acc.1, acc.2.insert y)) acc) acc).1, Relation.TransGen (fun x y => (x, y) ∈ es) a y) ∧
          ∀ y ∈ (fs.foldl (fun acc x => ((edges es).getD x []).foldl (fun acc y => if acc.2.contains y then acc else (y :: acc.1, acc.2.insert y)) acc) acc).2, Relation.TransGen (fun x y => (x, y) ∈ es) a y := by
      intro fs
      induction fs with
      | nil => exact fun _ _ h => h
      | cons f fs ih =>
        intro acc hf h
        rw [List.foldl_cons]
        refine ih _ (fun y hy => hf y (List.mem_cons_of_mem _ hy)) (inner _ _ (fun y hy => ?_) h)
        have he := (mem_edges f y es).1 hy
        rcases hf f List.mem_cons_self with rfl | h1
        · exact .single he
        · exact .tail h1 he
    have h1 := outer front ([], seen) hf ⟨fun _ h => (List.not_mem_nil h).elim, hs⟩
    split at hy
    · exact hs y hy
    · exact reached_leads fuel _ _ (fun y hy => .inr (h1.1 y hy)) h1.2 y hy

/-- 意味: 成果物の述べることから、要素 `a` が、別の要素 `b` より先に動くこと。`order` の述べる待ち合わせをたどって `a` から `b` に着くか、`a` だけがすべてのモデルより先に動く要素であるか、`b` だけがすべてのモデルより後に動く要素である。 -/
def Precedes (writers : List Writer) (order : List (String × String)) (a b : String) : Prop :=
  a ≠ b ∧ (Relation.TransGen (fun x y => (x, y) ∈ order) a b ∨ (everyNamed writers (·.first) a = true ∧ everyNamed writers (·.first) b = false) ∨
    (everyNamed writers (·.last) b = true ∧ everyNamed writers (·.last) a = false))

/-- 意味: ノード `n` の始まりにもう無いと扱うどの外部キー（`RawNode.gone`）も、指すテーブルは `n` の依存先で、`nodes` のどれかがどの実行でも作り直し、同じキーを宣言するほかのどの要素も、その作り直しより先に動くか、`n` より後に動くこと（`Precedes`）。 -/
def RawNode.EndsBefore (nodes : List RawNode) (writers : List Writer) (order : List (String × String)) (n : RawNode) : Prop :=
  ∀ k ∈ n.gone, ∃ r, k.refers = some r ∧ r.1 ∈ n.declaredDeps ∧ (∃ m ∈ nodes, m.name = r.1 ∧ m.remakes = true) ∧
    ∀ x ∈ n.keyedBy, x.2 = (n.name, k) → x.1 = n.origin ∨ Precedes writers order x.1 r.1 ∨ Precedes writers order n.origin x.1

theorem named_iff {writers : List Writer} {p : Writer → Bool} {a : String} : (Std.HashSet.ofList ((writers.map (·.name)).filter (everyNamed writers p))).contains a = everyNamed writers p a := by
  rw [Bool.eq_iff_iff, Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_filter, and_iff_right_iff_imp]
  intro h
  obtain ⟨x, hx, e⟩ := List.any_eq_true.1 (Bool.and_eq_true_iff.1 h).1
  exact List.mem_map.2 ⟨x, hx, beq_iff_eq.1 e⟩

theorem filled {f : String → Std.HashSet String} {a : String} : ∀ {l : List String} {m : Std.HashMap String (Std.HashSet String)},
    (l.foldl (fun m a => m.insert a (f a)) m)[a]? = if a ∈ l then some (f a) else m[a]?
  | [], _ => by simp
  | b :: l, m => by
    rw [List.foldl_cons, filled, Std.HashMap.getElem?_insert]
    by_cases h : a ∈ l
    · simp [h]
    · by_cases e : b = a
      · subst e; simp [h]
      · simp [h, e, Ne.symm e]

/-- **The table answers what the walk answers**, for every entry it was made for; for any other it says less. -/
theorem turns_same {writers : List Writer} {down : Std.HashMap String (List String)} {starts : List String} {a b : String} (h : a ∈ starts) :
    (turnsOf writers down starts).before a b = knownBefore writers down a b := by
  simp only [Turns.before, turnsOf, named_iff, knownBefore, filled, ite_eq_left (List.mem_eraseDups.2 h), Option.any_some]

theorem before_ok {writers : List Writer} {order : List (String × String)} {starts : List String} {a b : String} (h : (turnsOf writers (edges order) starts).before a b = true) : Precedes writers order a b := by
  simp only [Turns.before, turnsOf, named_iff, filled, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true'] at h
  refine ⟨h.1, ?_⟩
  rcases h.2 with (h | h) | h
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  · split at h
    · exact .inl (reached_leads _ _ _ (fun y hy => .inl (List.mem_singleton.1 hy)) (fun y hy => absurd hy Std.HashSet.not_mem_empty) b (Std.HashSet.mem_iff_contains.2 (by simpa using h)))
    · simp at h

theorem linked_gone (r : Reading) (declared : List Schema.Table) {n : RawNode} (hn : n ∈ (r.linked declared).extraction.content.nodes) : n.EndsBefore (r.linked declared).extraction.content.nodes (r.linked declared).writers (r.linked declared).order := by
  obtain ⟨n1, -, rfl⟩ := List.mem_map.1 (show n ∈ r.linkedNodes declared from hn)
  intro k hk
  obtain ⟨q, hq, h⟩ := Option.any_eq_true _ _ |>.1 (List.mem_filter.1 hk).2
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨q, hq, List.mem_eraseDups.2 (List.mem_append_left _ (List.contains_iff_mem.1 h1)), ?_, fun x hx e => ?_⟩
  · obtain ⟨m, hm, e⟩ := List.mem_map.1 (List.contains_iff_mem.1 h2)
    obtain ⟨hm, hr⟩ := List.mem_filter.1 hm
    exact ⟨_, show _ ∈ r.linkedNodes declared from List.mem_map.2 ⟨m, hm, rfl⟩, e, hr⟩
  · have := List.all_eq_true.1 h3 x hx
    simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at this
    rcases this with ((h | h) | h) | h
    · exact absurd e h
    · exact .inl h
    · exact .inr (.inl (before_ok h))
    · exact .inr (.inr (before_ok h))

/-- **A key counts as ended at the beginning of a node only where nothing can have declared it again in between.**

題名: どのノードの始まりにも、外部キーをもう無いと扱うのは、指すテーブルがこの実行で先に作り直され、同じキーの宣言が文字列にあるほかの要素はどれも、その作り直しより先か、そのノードより後に動くと、成果物の述べる順序から分かるときだけである

ほかの要素には、依存閉包の外のものも含む。順序が分からない要素が同じキーを宣言するなら、もう無いとは扱わず、最初の文の前に行を確かめる。手続きの本体の宣言は、手続きを作る要素のほかに、呼ぶもの（`callerOf`）の宣言としても数える。どの要素が呼ぶかは調べず、順序の分からないものとするので、ノードが自分で作る手続きの宣言でも、もう無いとは扱わない。

述べていないこと: 作り直すと外部キーが無くなること（`GoogleSql.endedText` の前提）。実行が、成果物の述べる順序で進むこと。文字列から見つけられない宣言が無いこと。指すテーブルを作るノード自身の文は、作り直した後の宣言でありうるので、順序が分からないものと同じに扱う。

変数:
* `i` — シェルが渡した成果物
* `wi`、`wf` — 増分更新と全件更新のコンパイル結果を求めるかどうか
* `r` — 読み取り
* `n` — そのノード -/
theorem ended_entries {i : ReadInput} {wi wf : Bool} {r : Reading} (h : recognise i wi wf = .ok r) {n : RawNode} (hn : n ∈ r.extraction.content.nodes) : n.EndsBefore r.extraction.content.nodes r.writers r.order := by
  unfold recognise at h
  dsimp only at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; exact linked_gone _ _ hn)

/-- 意味: `keyedBy` のどのキーについても、宣言する要素が、`n` を読み取った要素であるか、`n` より先に動くか、後に動くか（`Precedes`）、または、キーが `anytime` にあること。手続きの本体の宣言には、呼ぶもの（`callerOf`）も、要素として数える。 -/
def RawNode.Meanwhile (writers : List Writer) (order : List (String × String)) (n : RawNode) : Prop :=
  ∀ x ∈ n.keyedBy, x.1 = n.origin ∨ Precedes writers order x.1 n.origin ∨ Precedes writers order n.origin x.1 ∨ x.2 ∈ n.anytime

theorem linked_anytime (r : Reading) (declared : List Schema.Table) {n : RawNode} (hn : n ∈ (r.linked declared).extraction.content.nodes) : n.Meanwhile (r.linked declared).writers (r.linked declared).order := by
  obtain ⟨n1, -, rfl⟩ := List.mem_map.1 (show n ∈ r.linkedNodes declared from hn)
  intro x hx
  refine Classical.byContradiction fun hc => ?_
  simp only [not_or] at hc
  refine hc.2.2.2 (List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, ?_⟩, rfl⟩)
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
  exact ⟨⟨hc.1, Bool.eq_false_iff.2 fun h => hc.2.1 (before_ok h)⟩, Bool.eq_false_iff.2 fun h => hc.2.2.1 (before_ok h)⟩

theorem linked_known (r : Reading) (declared : List Schema.Table) {n : RawNode} (hn : n ∈ (r.linked declared).extraction.content.nodes) : ∀ x ∈ n.anytime, x ∈ n.known := by
  obtain ⟨n1, -, rfl⟩ := List.mem_map.1 (show n ∈ r.linkedNodes declared from hn)
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact List.mem_eraseDups.2 (List.mem_map.2 ⟨y, (List.mem_filter.1 hy).1, rfl⟩)

theorem linked_read (r : Reading) (declared : List Schema.Table) {n : RawNode} (hn : n ∈ (r.linked declared).extraction.content.nodes) (hv : n.kind.computed = true) : n.readKeys = [] := by
  obtain ⟨n1, -, rfl⟩ := List.mem_map.1 (show n ∈ r.linkedNodes declared from hn)
  exact ite_eq_left (by rw [show n1.kind.computed = true from hv, Bool.true_or])

/-- 題名: 読み取ったどのノードでも、キーを宣言するほかのどの要素も、成果物の述べる順序から、そのノードより先か後に動くと分かるか、そのキーが、ノードの文のどの間にも現れうるものに数えられている

数えたキーを、どの文の前でも行が守っていることは、`Translate.step_keys_hold` が述べる。

述べていないこと: 実行が、成果物の述べる順序で進むこと。文字列から見つけられない宣言が無いこと。

変数:
* `i` — シェルが渡した成果物
* `wi`、`wf` — 増分更新と全件更新のコンパイル結果を求めるかどうか
* `r` — 読み取り
* `n` — そのノード -/
theorem anytime_entries {i : ReadInput} {wi wf : Bool} {r : Reading} (h : recognise i wi wf = .ok r) {n : RawNode} (hn : n ∈ r.extraction.content.nodes) : n.Meanwhile r.writers r.order := by
  unfold recognise at h
  dsimp only at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; exact linked_anytime _ _ hn)

/-- A view sends no statement that could ask a key, and none is noted for it. -/
theorem read_entries {i : ReadInput} {wi wf : Bool} {r : Reading} (h : recognise i wi wf = .ok r) {n : RawNode} (hn : n ∈ r.extraction.content.nodes) : n.kind.computed = true → n.readKeys = [] := by
  unfold recognise at h
  dsimp only at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; exact linked_read _ _ hn)

/-- A key that can turn up between any two statements is one of the keys known. -/
theorem known_entries {i : ReadInput} {wi wf : Bool} {r : Reading} (h : recognise i wi wf = .ok r) {n : RawNode} (hn : n ∈ r.extraction.content.nodes) : ∀ x ∈ n.anytime, x ∈ n.known := by
  unfold recognise at h
  dsimp only at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; exact linked_known _ _ hn)

/-- 題名: 読み取ったどのノードでも、前後の文が書くほかのテーブルを、プロジェクトのほかにだれが書くかは、成果物のすべての要素の SQL の文字列を調べたとおりに書かれている

ノードとして読まない要素、対応範囲の外にある要素、プログラムが作るテーブルの前後の文も調べる。

述べていないこと: 文字列から見つけられない書き込み（定数だけからできていない EXECUTE IMMEDIATE、手続きの中の文）が無いこと。`Reading.writers` が、実行で送る SQL のすべてであること。

変数:
* `i` — シェルが渡した成果物
* `wi`、`wf` — 増分更新と全件更新のコンパイル結果を求めるかどうか
* `r` — 読み取り
* `n` — そのノード -/
theorem looked_entries {i : ReadInput} {wi wf : Bool} {r : Reading} (h : recognise i wi wf = .ok r) {n : RawNode} (hn : n ∈ r.extraction.content.nodes) : n.Looked r.writers := by
  have key : ∀ r0 : Reading, (∀ n ∈ r0.extraction.content.nodes, n.beside = [] ∧ n.sentFor = none) → ∀ n ∈ (r0.linked i.declared).extraction.content.nodes,
      n.Looked (r0.linked i.declared).writers := by
    intro r0 h0 n hn
    obtain ⟨n1, h1, rfl⟩ := List.mem_map.1 (show n ∈ r0.linkedNodes i.declared from hn)
    have h1' := past_plain (sources := r0.extraction.content.sources) (writers := senders r0.writers) (declared := i.declared) (nodes := impliedNodes r0.extraction.content.sources r0.extraction.content.nodes) (by
      intro n hn
      obtain ⟨n', h', _, _, _, rfl⟩ := implied_from hn
      exact h0 n' h')
    exact fun w hw => besideNodes_looked (fun _ hn => ⟨linkFunctions_beside (fun n h => (drawn_plain h1' n h).1) hn, linkFunctions_sentFor (fun n h => (drawn_plain h1' n h).2) hn⟩) h1 w hw
  unfold recognise at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · split at h
    · split at h
      · cases h
      · split at h
        · cases h; exact key _ (fun _ => Dataform.nodes_plain) n hn
        · cases h
    · cases h
  · split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h
        · cases h; exact key _ (fun _ => Dbt.nodes_plain) n hn
    · cases h

end Flowtract.Adapter
