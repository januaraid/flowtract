import Flowtract.Assess.Attempt

/-!
# Flowtract.Assess.Certificate — that the conversion delivers, without converting anew

A target is within the range if the conversion of `translate` delivers for it. That conversion
starts anew for every target and converts every node of its closure: in a chain of n tables, n²/2
conversions of the same statements. `keep` converts every node once; `certified` checks, for one
target, what is left: that the nodes fit together, and the checks on the closure as a whole, which
are those of the product (`Translate.static`, `Translate.deliver`), run as they are.

**`certified_attempt`: where the check says yes, the conversion delivers.** Where it does not, the
diagnosis runs the conversion itself (`Flowtract.Assess.judgeOne`), so that no reason is lost.
-/

namespace Flowtract.Assess

open Flowtract.Adapter (Content RawNode)
open Flowtract.Translate

/-- 意味: 解析器の答え。要求の識別名で引く。 -/
abbrev Pool := Std.HashMap String Reply

/-- 意味: 閉包 `C` のノードについての要求への答えを、`pool` から集めたもの。 -/
def answersFor (pool : Pool) (C : List String) : List Response :=
  C.flatMap fun n => [namesId n, analyzeId n].filterMap fun id => (pool[id]?).map fun reply => ⟨id, reply⟩

/-- 意味: 参照が指すノードか入力。`Dependency.Graph.resolve` を、読み取った内容の上で行うもの。 -/
def resolveIn (e : Content) (ref : String) : Option String :=
  match e.candidates ref with
  | [x] => some x
  | _ => none

/-- 意味: SQL の挙げるテーブルが、宣言された依存先と過不足なく対応するか（`Dependency.nodeOk` のうち、
並びの順によらない部分）。 -/
def refsAgree (resolve : String → Option String) (n : RawNode) (names : List String) : Bool :=
  names.all (fun r => match resolve r with
    | some x => x != n.name && n.declaredDeps.contains x
    | none => false) &&
  n.declaredDeps.all fun d => names.any fun r => resolve r == some d

/-- 意味: 1 回だけ変換したノード。要求と答え、変換の結果、解析器とのやりとりの識別値。 -/
structure Kept where
  asked : Mentioned
  out : NodeOut
  exchanges : List Exchange

/-- 意味: 要求への答えを、`translate` と同じ規則で読む。答えが無いか、使えなければ「なし」。 -/
def replyOf (ds : Proto.Descriptors) (pool : Pool) (node : String) (r : Translate.Request) : Option (Proto.Msg × ByteArray) :=
  match pool[r.id]? with
  | none => none
  | some reply =>
    match answerOf ds [⟨r.id, reply⟩] node r with
    | .ok (some x) => some x
    | _ => none

/-- 意味: ノード 1 つを、テーブル `tables` に対して変換する。`translate` がノードごとに行うことと同じ計算で、
できなければ「なし」。 -/
def keep (sha : ByteArray → String) (ds : Proto.Descriptors) (pool : Pool) (e : Content) (n : RawNode)
    (tables : List Schema.Table) : Option Kept :=
  match n.compiledSql with
  | none => none
  | some sql =>
    match encodeRequest ds (namesId n.name) .extractTableNames
        (GoogleSql.Analyzer.extractRequest GoogleSql.Analyzer.settings sql) with
    | .error _ => none
    | .ok a =>
      match replyOf ds pool n.name a with
      | none => none
      | some (ma, pa) =>
        match GoogleSql.Analyzer.tableNames? ma with
        | none => none
        | some names =>
          match analyzeRequestOf ds tables n.name sql with
          | .error _ => none
          | .ok b =>
            match replyOf ds pool n.name b with
            | none => none
            | some (mb, pb) =>
              match translateNode tables n.name (names.filterMap (resolveIn e)) mb with
              | .error _ => none
              | .ok (r, q, cols, reads) =>
                if n.kind != .incremental && n.incremental.isNone && refsAgree (resolveIn e) n names then
                  some
                    { asked := ⟨n, sql, a, names, pa⟩
                      out := { name := n.name
                               definitionDigest := sha n.definition.canonical.toUTF8
                               kind := Adapter.kindName n.kind
                               view := n.kind == .view
                               query := q, columns := cols, reads := reads, stmt := r, tables := tables }
                      exchanges := [⟨a.id, a.entry.name, sha a.payload, sha pa⟩,
                        ⟨b.id, b.entry.name, sha b.payload, sha pb⟩] }
                else none

/-- 意味: ノードを解析するときに渡すテーブル（`Translate.nodeTables`）を、変換したノードの表から求める。 -/
def tablesOf (source : String → Option Schema.Table) (kept : Std.HashMap String Kept) (deps : List String) :
    Option (List Schema.Table) :=
  deps.mapM fun d =>
    match source d with
    | some t => some t
    | none => (kept[d]?).map fun k => internalTable k.out.name k.out.columns

/-- 意味: 内容の全体について、変換が確かめること: ノードの名前に重複が無く、入力の名前と重ならないこと。
プロジェクトに 1 回だけ確かめる。 -/
def namesApart (e : Content) : Bool :=
  let names := Lookup.setOf e.names
  Lookup.distinct e.names && e.sources.all fun s => !names.contains s

/-- **The check for one target.** `apart` is `namesApart` of the content, computed once.

意味: 対象 1 つについて、変換が渡されることの確認。閉包のノードがどれも変換できていて、それぞれが解析
されたテーブルが、この閉包で `translate` が渡すものと同じであり、閉包の全体についての `translate` の確認が
通ること。 -/
def certified (s : Shared) (kept : Std.HashMap String Kept) (apart : Bool) (wantInc wantFr : Bool)
    (i : StepInput) (C : List String) : Bool :=
  apart && sameWants (readInputOf i) wantInc wantFr &&
  match static s i with
  | .error _ => false
  | .ok st =>
    st.tr.closure == C && Lookup.closureOk (depsOf s.nodes) s.nodes.isNode s.nodes.external st.tr.name C &&
    match C.mapM (kept[·]?) with
    | none => false
    | some ks =>
      let source := Lookup.byName (fun t : Schema.Table => t.table) st.sources
      decide (st.sqls = ks.map fun k => (k.asked.node, k.asked.sql)) &&
      ks.all (fun k => tablesOf (source[·]?) kept k.asked.node.declaredDeps == some k.out.tables) &&
      match finish i st ⟨ks.map (·.out), [], ks.flatMap (·.exchanges)⟩ with
      | .ok _ => true
      | .error _ => false

/-! ## It says yes only where the conversion delivers -/

/-- 意味: 表のどの項目も、その名前のノードを変換したもの（`keep`）であること。 -/
def Faithful (sha : ByteArray → String) (ds : Proto.Descriptors) (pool : Pool) (e : Content)
    (kept : Std.HashMap String Kept) : Prop :=
  ∀ x k, kept[x]? = some k → k.asked.node.name = x ∧ e.nodes.find? (·.name == x) = some k.asked.node ∧
    keep sha ds pool e k.asked.node k.out.tables = some k

theorem encodeRequest_id {ds : Proto.Descriptors} {id : String} {entry : GoogleSql.Analyzer.Entry}
    {m : Proto.Msg} {r : Translate.Request} (h : encodeRequest ds id entry m = .ok r) : r.id = id := by
  unfold encodeRequest at h
  split at h <;> cases h
  rfl

theorem analyzeRequestOf_id {ds : Proto.Descriptors} {tables : List Schema.Table} {node sql : String}
    {r : Translate.Request} (h : analyzeRequestOf ds tables node sql = .ok r) : r.id = analyzeId node := by
  unfold analyzeRequestOf at h
  split at h
  · exact encodeRequest_id h
  · cases h
  · cases h

theorem mapM_ok_map {α β γ ε : Type} (f : β → Except ε γ) (g : α → β) (h : α → γ) :
    ∀ l : List α, (∀ a ∈ l, f (g a) = .ok (h a)) → (l.map g).mapM f = .ok (l.map h)
  | [], _ => rfl
  | a :: l, H => by
    rw [List.map_cons, List.mapM_cons, H a List.mem_cons_self,
      mapM_ok_map f g h l fun b hb => H b (List.mem_cons_of_mem _ hb)]
    rfl

/-- What `keep` gives, in the words of `Translate.roundBStep`. -/
structure KeepFacts (sha : ByteArray → String) (ds : Proto.Descriptors) (pool : Pool) (e : Content) (k : Kept) : Prop where
  name : k.out.name = k.asked.node.name
  request : encodeRequest ds (namesId k.asked.node.name) .extractTableNames
    (GoogleSql.Analyzer.extractRequest GoogleSql.Analyzer.settings k.asked.sql) = .ok k.asked.request
  listed : ∃ m, replyOf ds pool k.asked.node.name k.asked.request = some (m, k.asked.payload) ∧
    GoogleSql.Analyzer.tableNames? m = some k.asked.names
  second : ∃ b m p, analyzeRequestOf ds k.out.tables k.asked.node.name k.asked.sql = .ok b ∧
    replyOf ds pool k.asked.node.name b = some (m, p) ∧
    translateNode k.out.tables k.asked.node.name (k.asked.names.filterMap (resolveIn e)) m =
      .ok (k.out.stmt, k.out.query, k.out.columns, k.out.reads) ∧
    k.exchanges = [⟨k.asked.request.id, k.asked.request.entry.name, sha k.asked.request.payload, sha k.asked.payload⟩,
      ⟨b.id, b.entry.name, sha b.payload, sha p⟩]
  out : k.out = { name := k.asked.node.name
                  definitionDigest := sha k.asked.node.definition.canonical.toUTF8
                  kind := Adapter.kindName k.asked.node.kind
                  view := k.asked.node.kind == .view
                  query := k.out.query, columns := k.out.columns, reads := k.out.reads
                  stmt := k.out.stmt, tables := k.out.tables }
  compiled : k.asked.node.compiledSql = some k.asked.sql
  kind : k.asked.node.kind ≠ .incremental
  plain : k.asked.node.incremental = none
  refs : refsAgree (resolveIn e) k.asked.node k.asked.names = true

theorem keep_facts {sha : ByteArray → String} {ds : Proto.Descriptors} {pool : Pool} {e : Content}
    {n : RawNode} {tables : List Schema.Table} {k : Kept} (h : keep sha ds pool e n tables = some k) :
    KeepFacts sha ds pool e k ∧ k.asked.node = n ∧ k.out.tables = tables := by
  unfold keep at h
  split at h; · cases h
  rename_i sql hsql
  split at h; · cases h
  rename_i a ha
  split at h; · cases h
  rename_i ma pa hma
  split at h; · cases h
  rename_i names hn
  split at h; · cases h
  rename_i b hb
  split at h; · cases h
  rename_i mb pb hmb
  split at h; · cases h
  rename_i r q cols reads ht
  split at h
  · rename_i hg
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none] at hg
    cases h
    exact ⟨⟨rfl, ha, ⟨ma, hma, hn⟩, ⟨b, mb, pb, hb, hmb, ht, rfl⟩, rfl, hsql, hg.1.1, hg.1.2, hg.2⟩, rfl, rfl⟩
  · cases h

theorem answersFor_find (pool : Pool) (C : List String) (n id : String) (hn : n ∈ C)
    (hid : id ∈ [namesId n, analyzeId n]) (reply : Reply) (hp : pool[id]? = some reply) :
    (answersFor pool C).find? (·.id == id) = some ⟨id, reply⟩ := by
  have hmem : (⟨id, reply⟩ : Response) ∈ answersFor pool C :=
    List.mem_flatMap.2 ⟨n, hn, List.mem_filterMap.2 ⟨id, hid, by rw [hp]; rfl⟩⟩
  cases hf : (answersFor pool C).find? (·.id == id) with
  | none =>
    have := List.find?_eq_none.1 hf _ hmem
    simp at this
  | some x =>
    have hx : x.id = id := by simpa using List.find?_some hf
    obtain ⟨m, _, hx'⟩ := List.mem_flatMap.1 (List.mem_of_find?_eq_some hf)
    obtain ⟨id', _, he⟩ := List.mem_filterMap.1 hx'
    cases hq : pool[id']? with
    | none => rw [hq] at he; cases he
    | some reply' =>
      rw [hq] at he
      cases he
      dsimp only at hx
      subst hx
      rw [hp] at hq
      cases hq
      rfl

theorem answerOf_pool {ds : Proto.Descriptors} {pool : Pool} {C : List String} {n : String} {r : Translate.Request}
    {x : Proto.Msg × ByteArray} (hn : n ∈ C) (hid : r.id ∈ [namesId n, analyzeId n])
    (h : replyOf ds pool n r = some x) : answerOf ds (answersFor pool C) n r = .ok (some x) := by
  unfold replyOf at h
  split at h
  · cases h
  · rename_i reply hp
    split at h
    · rename_i y hy
      cases h
      rw [← hy]
      unfold answerOf
      rw [answersFor_find pool C n r.id hn hid reply hp]
      simp
    · cases h

theorem ids_apart (a b : String) : namesId a ≠ analyzeId b := by
  unfold namesId analyzeId
  intro h
  have := congrArg String.toList h
  simp at this

theorem namesId_inj {a b : String} (h : namesId a = namesId b) : a = b := by
  have := congrArg String.toList h
  simpa [namesId, String.toList_inj] using this

theorem analyzeId_inj {a b : String} (h : analyzeId a = analyzeId b) : a = b := by
  have := congrArg String.toList h
  simpa [analyzeId, String.toList_inj] using this

theorem answersFor_ids (pool : Pool) (C : List String) :
    ((answersFor pool C).map (·.id)).Sublist (C.flatMap fun n => [namesId n, analyzeId n]) := by
  unfold answersFor
  induction C with
  | nil => exact List.Sublist.slnil
  | cons n rest ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.map_append]
    refine List.Sublist.append ?_ ih
    generalize [namesId n, analyzeId n] = ids
    induction ids with
    | nil => exact List.Sublist.slnil
    | cons id ids ih' =>
      rw [List.filterMap_cons]
      cases pool[id]? with
      | none => exact ih'.cons _
      | some r => exact ih'.cons_cons _

theorem ids_nodup : ∀ C : List String, C.Nodup → (C.flatMap fun n => [namesId n, analyzeId n]).Nodup
  | [], _ => List.nodup_nil
  | n :: rest, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨by simp [ids_apart], ids_nodup rest h2, ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨m, hm, hb⟩ := List.mem_flatMap.1 hb
    have hne : n ≠ m := fun e => h1 (e ▸ hm)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with hb | hb
    · exact hne (namesId_inj hb)
    · exact ids_apart _ _ hb
    · exact ids_apart _ _ hb.symm
    · exact hne (analyzeId_inj hb)

theorem checkResponses_ok (pool : Pool) (nodes : List RawNode) (hn : (nodes.map (·.name)).Nodup) :
    checkResponses nodes (answersFor pool (nodes.map (·.name))) = .ok () := by
  have hsub := answersFor_ids pool (nodes.map (·.name))
  have hknown : (nodes.map (·.name)).flatMap (fun n => [namesId n, analyzeId n]) =
      nodes.flatMap fun n => [namesId n.name, analyzeId n.name] := by
    rw [List.flatMap_map]
  unfold checkResponses
  have h1 : (answersFor pool (nodes.map (·.name))).find? (fun r =>
      !(nodes.flatMap fun n => [namesId n.name, analyzeId n.name]).contains r.id) = none := by
    rw [List.find?_eq_none]
    intro r hr
    have := hsub.subset (List.mem_map_of_mem hr)
    rw [hknown] at this
    simp only [List.contains_iff_mem.2 this, Bool.not_true, Bool.false_eq_true, not_false_eq_true]
  have h2 : ((answersFor pool (nodes.map (·.name))).map (·.id)).Nodup :=
    hsub.nodup (ids_nodup _ hn)
  simp only [h1, h2]
  rfl

/-! ### Round A and the dependency check -/

theorem roundA_ok {sha : ByteArray → String} {ds : Proto.Descriptors} {pool : Pool} {e : Content}
    (ks : List Kept) (hf : ∀ k ∈ ks, KeepFacts sha ds pool e k) (C : List String)
    (hC : ∀ k ∈ ks, k.asked.node.name ∈ C) :
    namesRequests ds (ks.map fun k => (k.asked.node, k.asked.sql)) = .ok (ks.map (·.asked.request)) ∧
      roundA ds (answersFor pool C) (ks.map fun k => (k.asked.node, k.asked.sql)) (ks.map (·.asked.request)) =
        .ok (ks.map (·.asked)) := by
  constructor
  · exact mapM_ok_map _ _ _ ks fun k hk => (hf k hk).request
  · unfold roundA
    have hzip : (ks.map fun k => (k.asked.node, k.asked.sql)).zip (ks.map (·.asked.request)) =
        ks.map fun k => ((k.asked.node, k.asked.sql), k.asked.request) := by
      rw [List.zip_map']
    rw [hzip, mapM_ok_map _ _ (fun k : Kept =>
      (k.asked.node, k.asked.sql, k.asked.request, some (k.asked.names, k.asked.payload))) ks]
    · have h1 : (ks.map (fun k : Kept =>
          (k.asked.node, k.asked.sql, k.asked.request, some (k.asked.names, k.asked.payload)))).filterMap
            (fun x => if x.2.2.2.isNone then some x.2.2.1 else none) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro x hx
        obtain ⟨k, _, rfl⟩ := List.mem_map.1 hx
        rfl
      have h2 : (ks.map (fun k : Kept =>
          (k.asked.node, k.asked.sql, k.asked.request, some (k.asked.names, k.asked.payload)))).filterMap
            (fun x => x.2.2.2.map fun y => (⟨x.1, x.2.1, x.2.2.1, y.1, y.2⟩ : Mentioned)) = ks.map (·.asked) := by
        rw [List.filterMap_map]
        exact List.filterMap_eq_map' ▸ rfl
      simp only [bind, Except.bind, pure, Except.pure]
      rw [h1, h2]
      rfl
    · intro k hk
      obtain ⟨m, hm, hn⟩ := (hf k hk).listed
      have hid := encodeRequest_id (hf k hk).request
      have := answerOf_pool (hC k hk) (by rw [hid]; simp) hm
      simp only [bind, Except.bind, this, hn]
      rfl

theorem graph_resolve (sha : ByteArray → String) (e : Content) (mentioned : List Mentioned) (r : String) :
    (Translate.graphOf sha e mentioned).resolve r = resolveIn e r := by
  have h : (Translate.graphOf sha e mentioned).candidates r = e.candidates r := by
    unfold Translate.graphOf
    simp only [Dependency.Graph.candidates, Content.candidates, List.filter_map, List.map_map]
    rfl
  unfold Dependency.Graph.resolve resolveIn
  rw [h]
  rfl

theorem graph_find (sha : ByteArray → String) (e : Content) (mentioned : List Mentioned) (x : String) :
    (Translate.graphOf sha e mentioned).find? x = (e.nodes.find? (·.name == x)).map fun n =>
      Adapter.RawNode.toNode (fun _ => ((mentioned.find? fun y => y.node.name == n.name).map (·.names)).getD [])
        (fun d => sha d.canonical.toUTF8) n := by
  unfold Dependency.Graph.find? Translate.graphOf
  dsimp only
  rw [List.find?_map]
  rfl

theorem find_unique {α : Type} (name : α → String) :
    ∀ (l : List α), (l.map name).Nodup → ∀ a ∈ l, l.find? (fun x => name x == name a) = some a
  | [], _, a, h => by cases h
  | b :: l, hn, a, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.find?_cons]
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have : (name b == name a) = false := by
        rw [beq_eq_false_iff_ne]
        exact fun e => hn.1 (e ▸ List.mem_map_of_mem h)
      rw [this]
      exact find_unique name l hn.2 a h

/-- The parts of the check on the closure. -/
structure ClosureFacts (e : Content) (target : String) (C : List String) : Prop where
  nodup : C.Nodup
  root : target ∈ C
  before : ∀ n ∈ C, ∀ d ∈ e.depsOf n, (d ∈ C ∧ C.idxOf d < C.idxOf n) ∨ (d ∈ e.sources ∧ d ∉ e.names)
  needed : ∀ n ∈ C, n = target ∨ ∃ m ∈ C, n ∈ e.depsOf m

theorem closure_facts {e : Content} {target : String} {C : List String}
    (h : Lookup.closureOk (depsOf (Nodes.of e)) (Nodes.of e).isNode (Nodes.of e).external target C = true) :
    ClosureFacts e target C := by
  rw [Lookup.closureOk_eq, depsOf_eq, Nodes.of_isNode, Nodes.of_external] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, List.any_eq_true, Content.external, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, fun n hn d hd => ?_, h4⟩
  rcases (h3 n hn).2 d hd with h | h
  · exact Or.inl h
  · refine Or.inr ⟨h.1, fun hm => ?_⟩
    rw [List.contains_iff_mem.2 hm] at h
    exact absurd h.2 (by simp)

theorem apart_facts {e : Content} (h : namesApart e = true) :
    e.names.Nodup ∧ ∀ s ∈ e.sources, s ∉ e.names := by
  unfold namesApart at h
  simp only [Bool.and_eq_true, Lookup.distinct_eq, decide_eq_true_eq, List.all_eq_true,
    Lookup.setOf_contains, Bool.not_eq_true'] at h
  refine ⟨h.1, fun s hs hm => ?_⟩
  have := h.2 s hs
  rw [List.contains_iff_mem.2 hm] at this
  cases this

theorem checkClosure_ok {sha : ByteArray → String} {ds : Proto.Descriptors} {pool : Pool} {e : Content}
    {target : String} (ks : List Kept) (hf : ∀ k ∈ ks, KeepFacts sha ds pool e k)
    (hl : ∀ k ∈ ks, e.nodes.find? (·.name == k.asked.node.name) = some k.asked.node)
    (ha : namesApart e = true) (hc : ClosureFacts e target (ks.map (·.asked.node.name))) :
    Dependency.checkClosure (Translate.graphOf sha e (ks.map (·.asked))) target
      (ks.map (·.asked.node.name)) = true := by
  obtain ⟨hn, hd⟩ := apart_facts ha
  have hnames : (Translate.graphOf sha e (ks.map (·.asked))).nodes.map (·.name) = e.names := by
    unfold Translate.graphOf Content.names
    rw [List.map_map]; rfl
  have hfind : ∀ k ∈ ks, (Translate.graphOf sha e (ks.map (·.asked))).find? k.asked.node.name =
      some (Adapter.RawNode.toNode (fun _ => k.asked.names) (fun d => sha d.canonical.toUTF8) k.asked.node) := by
    intro k hk
    rw [graph_find, hl k hk, Option.map_some]
    have : (ks.map (·.asked)).find? (fun y => y.node.name == k.asked.node.name) = some k.asked := by
      refine find_unique (fun y : Mentioned => y.node.name) _ ?_ _ (List.mem_map_of_mem hk)
      rw [List.map_map]
      exact hc.nodup
    rw [this]
    rfl
  have hdeps : ∀ k ∈ ks, e.depsOf k.asked.node.name = k.asked.node.declaredDeps := by
    intro k hk
    unfold Content.depsOf
    rw [hl k hk]; rfl
  unfold Dependency.checkClosure
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨?_, hc.nodup⟩, List.contains_iff_mem.2 hc.root⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [hnames]; exact hn
  · intro s hs nd hnd
    have hs' : s ∈ e.sources := hs
    have hm : nd.name ∈ e.names := by rw [← hnames]; exact List.mem_map_of_mem hnd
    rw [bne_iff_ne]
    exact fun h => hd s hs' (h ▸ hm)
  · intro n hnC
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hnC
    have hr := (hf k hk).refs
    unfold refsAgree at hr
    unfold Dependency.nodeOk
    rw [hfind k hk]
    have hs : (Adapter.RawNode.toNode (fun _ => k.asked.names) (fun d => sha d.canonical.toUTF8)
        k.asked.node).sqlRefs = k.asked.names := by
      simp [Adapter.RawNode.toNode, (hf k hk).compiled, (hf k hk).plain]
    have hi : (Adapter.RawNode.toNode (fun _ => k.asked.names) (fun d => sha d.canonical.toUTF8)
        k.asked.node).incrementalRefs = none := by
      simp [Adapter.RawNode.toNode, (hf k hk).plain]
    simp only [Bool.and_eq_true, List.all_eq_true] at hr
    simp only [Dependency.Node.allRefs, hs, hi, graph_resolve, Option.getD_none, List.append_nil, Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨hr.1, ?_⟩, ?_⟩
    · exact bne_iff_ne.2 (hf k hk).kind
    · intro d hdm
      refine ⟨?_, hr.2 d hdm⟩
      rcases hc.before _ hnC d (by rw [hdeps k hk]; exact hdm) with h | h
      · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        exact Or.inr ⟨List.contains_iff_mem.2 h.1, h.2⟩
      · simp only [Bool.or_eq_true]
        exact Or.inl (List.contains_iff_mem.2 h.1)
  · intro n hnC
    unfold Dependency.neededIn
    rcases hc.needed n hnC with h | ⟨m, hm, h⟩
    · simp [h]
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hm
      rw [Bool.or_eq_true, List.any_eq_true]
      refine Or.inr ⟨_, hm, ?_⟩
      rw [hfind k hk]
      rw [hdeps k hk] at h
      exact List.contains_iff_mem.2 h

/-! ### Round B -/

theorem nodeTables_ok {st : List Schema.Table} {kept : Std.HashMap String Kept} {done : List NodeOut}
    (node : String) : ∀ (deps : List String) (tables : List Schema.Table),
      (∀ d ∈ deps, ∀ k, kept[d]? = some k → st.find? (·.table == d) = none →
        done.find? (·.name == d) = some k.out) →
      tablesOf (fun d => st.find? (·.table == d)) kept deps = some tables →
      nodeTables st done node deps = .ok tables
  | [], tables, _, h => by
    cases h; rfl
  | d :: deps, tables, hk, h => by
    unfold tablesOf at h
    rw [List.mapM_cons] at h
    unfold nodeTables
    rw [List.mapM_cons]
    have ih := nodeTables_ok (st := st) (kept := kept) (done := done) node deps
    unfold tablesOf nodeTables at ih
    cases hr : (deps.mapM fun d : String => match st.find? (·.table == d) with
        | some t => some t
        | none => (kept[d]?).map fun (k : Kept) => internalTable k.out.name k.out.columns) with
    | none =>
      rw [hr] at h
      exfalso
      revert h
      simp only [bind, Option.bind]
      split <;> simp
    | some ts =>
      rw [hr] at h
      rw [ih ts (fun d hd => hk d (List.mem_cons_of_mem _ hd)) hr]
      dsimp only at h
      cases hs : st.find? (·.table == d) with
      | some t =>
        rw [hs] at h
        cases h; rfl
      | none =>
        rw [hs] at h
        cases hkd : kept[d]? with
        | none => rw [hkd] at h; cases h
        | some k =>
          rw [hkd] at h
          rw [hk d List.mem_cons_self k hkd hs]
          cases h; rfl

theorem roundB_ok {sha : ByteArray → String} {ds : Proto.Descriptors} {pool : Pool} {e : Content}
    {kept : Std.HashMap String Kept} {st : List Schema.Table} {target : String} (ks : List Kept)
    (hf : ∀ k ∈ ks, KeepFacts sha ds pool e k)
    (hl : ∀ k ∈ ks, e.nodes.find? (·.name == k.asked.node.name) = some k.asked.node)
    (hk : ∀ k ∈ ks, kept[k.asked.node.name]? = some k)
    (ht : ∀ k ∈ ks, tablesOf (fun d => st.find? (·.table == d)) kept k.asked.node.declaredDeps = some k.out.tables)
    (hs : ∀ d k, kept[d]? = some k → d ∈ e.names)
    (hc : ClosureFacts e target (ks.map (·.asked.node.name))) (g : Dependency.Graph)
    (hg : ∀ r, g.resolve r = resolveIn e r) :
    (ks.map (·.asked)).foldlM (roundBStep sha ds (answersFor pool (ks.map (·.asked.node.name))) e.names st g)
      (⟨[], [], []⟩ : Translate.Progress) = .ok ⟨ks.map (·.out), [], ks.flatMap (·.exchanges)⟩ := by
  have go : ∀ (rest front : List Kept), front ++ rest = ks →
      (rest.map (·.asked)).foldlM (roundBStep sha ds (answersFor pool (ks.map (·.asked.node.name))) e.names st g)
        (⟨front.map (·.out), [], front.flatMap (·.exchanges)⟩ : Translate.Progress) =
          .ok ⟨ks.map (·.out), [], ks.flatMap (·.exchanges)⟩ := by
    intro rest
    induction rest with
    | nil => intro front h; rw [List.append_nil] at h; subst h; rfl
    | cons k rest ih =>
      intro front h
      have hm : k ∈ ks := by rw [← h]; simp
      have hin : k.asked.node.name ∈ ks.map (·.asked.node.name) := List.mem_map_of_mem hm
      have hfront : ∀ x ∈ front, x ∈ ks := fun x hx => by rw [← h]; exact List.mem_append_left _ hx
      have hidx : (ks.map (·.asked.node.name)).idxOf k.asked.node.name = front.length := by
        have hn := hc.nodup
        have hl : front.length < (ks.map (·.asked.node.name)).length := by rw [← h]; simp
        have := hn.idxOf_getElem front.length hl
        have he : (ks.map (·.asked.node.name))[front.length] = k.asked.node.name := by
          simp [← h]
        rwa [he] at this
      -- a dependency that is a node was converted before
      have hdep : ∀ d ∈ k.asked.node.declaredDeps, d ∈ e.names → ∃ x ∈ front, x.asked.node.name = d := by
        intro d hd hdn
        have hdeps : e.depsOf k.asked.node.name = k.asked.node.declaredDeps := by
          unfold Content.depsOf; rw [hl k hm]; rfl
        rcases hc.before _ hin d (by rw [hdeps]; exact hd) with hb | hb
        · rw [hidx] at hb
          have hlt := hb.2
          have hlen := List.idxOf_lt_length_iff.2 hb.1
          have he := List.getElem_idxOf hlen
          have hx : (ks.map (·.asked.node.name))[(ks.map (·.asked.node.name)).idxOf d] =
              (front[(ks.map (·.asked.node.name)).idxOf d]).asked.node.name := by
            rw [List.getElem_map]
            congr 2
            simp only [← h]
            rw [List.getElem_append_left]
          exact ⟨_, List.getElem_mem hlt, by rw [← hx]; exact he⟩
        · exact absurd hdn hb.2
      rw [List.map_cons, List.foldlM_cons]
      have hstep : roundBStep sha ds (answersFor pool (ks.map (·.asked.node.name))) e.names st g
          ⟨front.map (·.out), [], front.flatMap (·.exchanges)⟩ k.asked =
          .ok ⟨(front ++ [k]).map (·.out), [], (front ++ [k]).flatMap (·.exchanges)⟩ := by
        have F := hf k hm
        obtain ⟨b, m, p, hb, hans, htr, hex⟩ := F.second
        have hready : ((k.asked.node.declaredDeps.filter e.names.contains).all fun d =>
            (front.map (·.out)).any (·.name == d)) = true := by
          rw [List.all_eq_true]
          intro d hd
          rw [List.mem_filter, List.contains_iff_mem] at hd
          obtain ⟨x, hx, hxd⟩ := hdep d hd.1 hd.2
          rw [List.any_eq_true]
          exact ⟨x.out, List.mem_map_of_mem hx, by rw [(hf x (hfront x hx)).name, hxd]; simp⟩
        have htab : nodeTables st (front.map (·.out)) k.asked.node.name k.asked.node.declaredDeps = .ok k.out.tables := by
          refine nodeTables_ok _ _ _ ?_ (ht k hm)
          intro d hd kd hkd _
          by_cases hdn : d ∈ e.names
          · obtain ⟨x, hx, hxd⟩ := hdep d hd hdn
            cases hfd : (front.map (·.out)).find? (·.name == d) with
            | none =>
              have := List.find?_eq_none.1 hfd _ (List.mem_map_of_mem hx)
              rw [(hf x (hfront x hx)).name, hxd] at this
              simp at this
            | some o =>
              obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hfd)
              have hyn : y.out.name = d := by simpa using List.find?_some hfd
              rw [(hf y (hfront y hy)).name] at hyn
              have := hk y (hfront y hy)
              rw [hyn, hkd] at this
              cases this; rfl
          · exact absurd (hs d kd hkd) hdn
        have hresolve : k.asked.names.filterMap g.resolve = k.asked.names.filterMap (resolveIn e) :=
          congrArg (fun f => k.asked.names.filterMap f) (funext hg)
        unfold roundBStep
        simp only [hready, Bool.not_true, Bool.false_eq_true, ↓reduceIte, htab, hb,
          answerOf_pool hin (by rw [analyzeRequestOf_id hb]; simp) hans, hresolve, htr]
        congr 1
        simp only [List.map_append, List.map_cons, List.map_nil, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, hex]
        congr 2
        rw [← F.out]
      rw [hstep]
      exact ih (front ++ [k]) (by rw [← h]; simp)
  exact go ks [] rfl

/-! ### The check -/

theorem mapM_some {α β : Type} (f : α → Option β) : ∀ (l : List α) (r : List β), l.mapM f = some r →
    r.length = l.length ∧ ∀ b ∈ r, ∃ a ∈ l, f a = some b
  | [], r, h => by cases h; exact ⟨rfl, fun b hb => by cases hb⟩
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => rw [ha] at h; cases h
    | some b =>
      cases hl : l.mapM f with
      | none => rw [ha, hl] at h; cases h
      | some bs =>
        rw [ha, hl] at h
        cases h
        obtain ⟨h1, h2⟩ := mapM_some f l bs hl
        refine ⟨by simp [h1], fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨a, List.mem_cons_self, ha⟩
        · obtain ⟨y, hy, e⟩ := h2 x hx
          exact ⟨y, List.mem_cons_of_mem _ hy, e⟩

theorem kept_names {sha : ByteArray → String} {ds : Proto.Descriptors} {pool : Pool} {e : Content}
    {kept : Std.HashMap String Kept} (hF : Faithful sha ds pool e kept) :
    ∀ (C : List String) (ks : List Kept), C.mapM (kept[·]?) = some ks → ks.map (·.asked.node.name) = C
  | [], ks, h => by cases h; rfl
  | n :: C, ks, h => by
    rw [List.mapM_cons] at h
    cases ha : kept[n]? with
    | none => rw [ha] at h; cases h
    | some k =>
      cases hl : C.mapM (kept[·]?) with
      | none => rw [ha, hl] at h; cases h
      | some bs =>
        rw [ha, hl] at h
        cases h
        rw [List.map_cons, (hF n k ha).1, kept_names hF C bs hl]

theorem static_content {sha : ByteArray → String} {i j : StepInput} {reading : Except String Adapter.Reading}
    {st : Static} (h : static (Shared.build sha i reading) j = .ok st) : st.content = contentOf reading := by
  unfold static at h
  simp only [bind, Except.bind] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rename_i x hx
  have hrep : (readAnswer (Shared.build sha i reading) (readInputOf j)).report = some x.1 := by
    split at hx
    · rename_i rep _ hrep
      split at hx
      · cases hx; exact hrep
      · cases hx
    · cases hx
  have hst : st.report = x.1 := by
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; rfl)
  unfold Static.content
  rw [hst]
  generalize x.1 = rep at hrep
  unfold readAnswer at hrep
  repeat' split at hrep
  all_goals first
    | (cases hrep; done)
    | (rename_i r hr
       cases hrep
       have : reading = .ok r := hr
       rw [this]; rfl)

theorem prepare_ok {digests : List String} {ds : Proto.Descriptors} {responses : List Response} {st : Static}
    {sqls : List (RawNode × String)} {asked : List Translate.Request} {mentioned : List Mentioned}
    {g : Dependency.Graph}
    (h1 : checkResponses (st.sqls.map (·.1)) responses = .ok ()) (hs : st.sqls = sqls)
    (h2 : namesRequests ds sqls = .ok asked) (h3 : roundA ds responses sqls asked = .ok mentioned)
    (h4 : graphOf digests st.content mentioned = g)
    (h5 : Dependency.checkClosure g st.tr.name st.tr.closure = true) :
    prepare digests ds responses st = .ok (mentioned, g) := by
  subst hs h4
  unfold prepare
  simp only [h1, h2, h3, h5, bind, Except.bind]
  rfl

/-- 題名: 確認の通った対象では、`translate` の変換が渡される。やりとりは、ノードを変換したときのものである

**Where the check says yes, the conversion delivers.** `attempt` — which is `Translate.run`
(`attempt_eq`) — ends with a translation whose exchanges are those of the nodes that were converted
once.

変数:
* `sha` — バイト列の SHA-256 を求める関数
* `i`、`reading` — 共通の部分を計算した引き渡しと、成果物の読み取り
* `ds`、`pool` — 記述子集合と、解析器の答え
* `kept` — 1 回だけ変換したノードの表
* `j` — 対象 1 つについての引き渡し
* `C` — その依存閉包 -/
theorem certified_attempt {sha : ByteArray → String} {i : StepInput} {reading : Except String Adapter.Reading}
    {ds : Proto.Descriptors} {pool : Pool} {kept : Std.HashMap String Kept} {wantInc wantFr : Bool}
    {j : StepInput} {C : List String}
    (hd : (Shared.build sha i reading).descriptors = .ok ds)
    (hF : Faithful sha ds pool (contentOf reading) kept)
    (hr : j.responses = answersFor pool C)
    (h : certified (Shared.build sha i reading) kept (namesApart (contentOf reading)) wantInc wantFr j C = true) :
    ∃ r, attempt sha (Shared.build sha i reading) wantInc wantFr j = .ok r ∧
      ∀ x ∈ r.2.2.exchanges, ∃ (n : String) (k : Kept), kept[n]? = some k ∧ x ∈ k.exchanges := by
  unfold certified at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨ha, hw⟩, h⟩ := h
  split at h; · cases h
  rename_i st hst
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hC, hok⟩, h⟩ := h
  split at h; · cases h
  rename_i ks hks
  dsimp only at h
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hsql, htab⟩, hfin⟩ := h
  split at hfin
  · rename_i r hfinish
    have hC' : st.tr.closure = C := by simpa using hC
    have hn : ks.map (·.asked.node.name) = C := kept_names hF C ks hks
    have hkept : ∀ k ∈ ks, kept[k.asked.node.name]? = some k := by
      intro k hk
      obtain ⟨x, _, hx⟩ := (mapM_some _ C ks hks).2 k hk
      rw [(hF x k hx).1]; exact hx
    have hf : ∀ k ∈ ks, KeepFacts sha ds pool (contentOf reading) k := fun k hk =>
      (keep_facts (hF _ k (hkept k hk)).2.2).1
    have hl : ∀ k ∈ ks, (contentOf reading).nodes.find? (·.name == k.asked.node.name) = some k.asked.node :=
      fun k hk => (hF _ k (hkept k hk)).2.1
    have hc : ClosureFacts (contentOf reading) st.tr.name (ks.map (·.asked.node.name)) := by
      rw [hn]; exact closure_facts hok
    have hin : ∀ k ∈ ks, k.asked.node.name ∈ C := fun k hk => by rw [← hn]; exact List.mem_map_of_mem hk
    have hcontent := static_content hst
    have hnames : (ks.map fun k => k.asked.node).map (·.name) = C := by rw [List.map_map]; exact hn
    have hresp : checkResponses (st.sqls.map (·.1)) j.responses = .ok () := by
      have h1 : st.sqls.map (·.1) = ks.map fun k => k.asked.node := by rw [hsql, List.map_map]; rfl
      have h2 := checkResponses_ok pool (ks.map fun k => k.asked.node)
        (by rw [hnames, ← hn]; exact hc.nodup)
      rw [hnames] at h2
      rw [h1, hr]; exact h2
    obtain ⟨hreq, hround⟩ := roundA_ok ks hf C hin
    have hgraph : graphOf (Shared.build sha i reading).digests st.content (ks.map (·.asked)) =
        Translate.graphOf sha (contentOf reading) (ks.map (·.asked)) := by
      rw [hcontent]; exact graphOf_eq sha _ _
    have hcheck := checkClosure_ok (sha := sha) ks hf hl ha hc
    rw [hn] at hcheck
    have hprep := prepare_ok (digests := (Shared.build sha i reading).digests) hresp hsql hreq
      (by rw [hr]; exact hround) hgraph (by rw [hC']; exact hcheck)
    have hgr : ∀ r, (Translate.graphOf sha (contentOf reading) (ks.map (·.asked))).resolve r =
        resolveIn (contentOf reading) r := by
      intro ref
      rw [graph_resolve]
    generalize Translate.graphOf sha (contentOf reading) (ks.map (·.asked)) = g at hgr hprep
    have htab' : ∀ k ∈ ks, tablesOf (fun d => st.sources.find? (·.table == d)) kept k.asked.node.declaredDeps =
        some k.out.tables := fun k hk => by
        have h1 := htab k hk
        rw [beq_iff_eq] at h1
        rw [← h1]
        congr 1
        funext d
        exact (Lookup.byName_get (fun t : Schema.Table => t.table) st.sources d).symm
    have hnode : ∀ d k, kept[d]? = some k → d ∈ (contentOf reading).names := fun d k hk => by
        have h1 := hF d k hk
        rw [← h1.1]
        exact List.mem_map_of_mem (List.mem_of_find?_eq_some h1.2.1)
    have hfold := roundB_ok (st := st.sources) (kept := kept) ks hf hl hkept htab' hnode hc g hgr
    rw [hn] at hfold
    refine ⟨r, ?_, ?_⟩
    · unfold attempt
      rw [ite_eq_left hw, hst]
      rw [← hcontent, ← hr] at hfold
      simp only [hd, hprep, hfold, hfinish]
    · intro x hx
      have he : r.2.2.exchanges = ks.flatMap (·.exchanges) := by
        unfold finish at hfinish
        split at hfinish
        · cases hfinish
        · split at hfinish
          · cases hfinish
          · rw [(deliver_ok (T := r.2.2) hfinish).1]
            rfl
      rw [he] at hx
      obtain ⟨k, hk, hx⟩ := List.mem_flatMap.1 hx
      exact ⟨_, k, hkept k hk, hx⟩
  · cases hfin

end Flowtract.Assess
