import Flowtract.Translate.Before
import Flowtract.GoogleSql.Tree.Outputs

/-!
# Flowtract.Translate.StepSound — what a delivered translation satisfies

About `step`, the function the executable runs, for one call that ends with a translation.

| fact | theorem |
|---|---|
| the result passes the checks the goals need | `step_checked` |
| target and closure are those of the reading of the artifacts; every declared dependency is taken into account | `step_closure_exact` |
| every tree is the answer to the request built from the compiled SQL of its node | `step_origin` |
| the closure is the conversion of the pipeline of these trees | `step_converts` |
| what holds of the closure holds of every run the trees permit, on tables with all their columns | `step_preserved` |

Not proved here: that the answer of the analyzer is the resolution of the SQL against the catalog
of the request, and that the meaning of the trees (`Tree.Pipeline.Ev`) is the meaning of GoogleSQL.
-/

namespace Flowtract.Translate

open Flowtract.Adapter (RawNode Content ReadReport TargetReport toGraph)
open Flowtract.Dependency (Graph Reach Path checkClosure)
open Flowtract.Proto (Descriptors)
open Flowtract.GoogleSql.Core (Closure Database Row Value RunWorld)

variable {sha : ByteArray → String} {i : StepInput}

/-! ## The phases -/

theorem listed_tables {ts : List Schema.Table} : ∀ (l : List String), (∀ d ∈ l, (ts.any (·.table = d)) = true) →
    (l.filterMap fun d => ts.find? (·.table = d)).map (·.table) = l
  | [], _ => rfl
  | a :: l, h => by
    obtain ⟨t, ht, he⟩ := List.any_eq_true.1 (h a List.mem_cons_self)
    obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := fun t => decide (t.table = a)) |>.2 ⟨t, ht, he⟩)
    simp only [List.filterMap_cons, ht', List.map_cons]
    rw [listed_tables l fun d hd => h d (List.mem_cons_of_mem _ hd)]
    congr 1; simpa using List.find?_some ht'

/-- The declared versions: each once, none under the name of a table of the closure or of an input, none a wildcard table. -/
theorem versionsOf_spec (declared : List Schema.Table) (sources closure : List String) :
    ((versionsOf declared sources closure).map (·.table)).Nodup ∧ ∀ t ∈ versionsOf declared sources closure,
      GoogleSql.Tree.current t.table ≠ t.table ∧ t.table ∉ sources ∧ t.table ∉ closure ∧ t.wildcard = false ∧ Schema.metadataName t.table = false := by
  have hn : (versionsOf declared sources closure).map (·.table) = ((declared.map (·.table)).filter (isVersionOf sources closure)).eraseDups :=
    listed_tables _ fun n hn => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_filter.1 (List.mem_eraseDups.1 hn)).1
      exact List.any_eq_true.2 ⟨t, ht, by simp⟩
  refine ⟨by rw [hn]; exact GoogleSql.Core.nodup_eraseDups _ _ (Nat.le_refl _), fun t ht => ?_⟩
  have h : t.table ∈ (versionsOf declared sources closure).map (·.table) := List.mem_map_of_mem ht
  rw [hn] at h
  have h := (List.mem_filter.1 (List.mem_eraseDups.1 h)).2
  simp only [isVersionOf, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem, List.mem_append, not_or] at h
  obtain ⟨⟨⟨⟨h1, -⟩, h2, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, by simpa [Schema.Table.wildcard] using h4, by simpa using h5⟩

/-- 意味: 解析器の答えを見る前の段階が終わったときに、成果物について成り立っていること。 -/
structure FixedFacts (sha : ByteArray → String) (i : StepInput) (f : Fixed) : Prop where
  made : fixed sha i = .ok f
  delivered : i.reading.outcome = .delivered
  report : i.reading.report = some f.static.report
  target : f.static.report.target = some f.static.tr
  contracts : contractsOf sha i = .ok f.contracts
  /-- The declared tables that lose rows by age; none of them is the table of a node, or a wildcard table such a table belongs to. -/
  ages : f.ages = i.ages ∧ ∀ a ∈ i.ages, ∀ n ∈ f.static.content.names, a.table ≠ n ∧ a.covers n = false ∧
    Schema.Table.covers { table := n, columns := [] } a.table = false
  external : ∀ n ∈ f.external, n ∈ f.static.tr.sources ∧ isExternal f.contracts n = true
  /-- The inputs: those the reading found, then the declared versions of tables at an earlier point in time. -/
  sources : ∃ vs : List String, f.static.sources.map (·.table) = f.static.tr.sources.filter (¬ f.external.contains ·) ++ vs ∧ vs.Nodup ∧
    ∀ v ∈ vs, GoogleSql.Tree.current v ≠ v ∧ v ∉ f.static.tr.sources ∧ v ∉ f.static.tr.closure
  names : f.static.sqls.map (·.1.name) = f.static.tr.closure
  /-- The SQL is the compiled SQL of the node; for a table that a program makes it is the query written from its contract (`queryOf`). -/
  nodes : ∀ x ∈ f.static.sqls, x.1 ∈ f.static.content.nodes ∧ queryOf f.contracts x.1 = .ok x.2 ∧ (x.1.kind.computed = true → plainView x.1 = true)
  /-- A function that stays is defined by one node of the closure at most. -/
  functions : (f.static.sqls.map (·.1)).Pairwise fun n m => ∀ f ∈ n.defines, ∀ g ∈ m.defines, GoogleSql.mayName f g = false
  /-- No table of the closure is one of the tables a wildcard table of the closure stands for. -/
  apart : ∀ t ∈ f.static.sources, ∀ n ∈ f.static.tr.closure, t.covers n = false
  /-- The declaration of a seed says nothing the artifact contradicts. -/
  seeds : ∀ x ∈ f.static.report.reading.fileTables, ∀ t ∈ f.static.sources, t.table = x.name → seedFault? x t = none
  /-- A source that the project declares is no external processing, and it stands with the declaration of the project, with the expiration that
  other declarations state for the same rows (`aged`). -/
  declared : ∃ declared digest, declaredSchemas sha i f.static.content = .ok (declared, digest) ∧
    (∀ t, declared.find? (·.table == t.table) = some t → t.table ∈ f.static.tr.sources → aged i.ages t ∈ f.static.sources) ∧
    ∀ t ∈ f.static.sources, ∃ b, declared.find? (·.table == t.table) = some b ∧ t = aged i.ages b

theorem mapM_ok_of_mem {α β ε : Type} (f : α → Except ε β) :
    ∀ (l : List α) (r : List β), l.mapM f = .ok r → ∀ a ∈ l, ∃ b ∈ r, f a = .ok b
  | a :: l, r, h, x, hx => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := bind_ok h
    obtain ⟨bs, hbs, h⟩ := bind_ok h
    cases h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨b, List.mem_cons_self, hb⟩
    · obtain ⟨y, hy, he⟩ := mapM_ok_of_mem f l bs hbs x hx
      exact ⟨y, List.mem_cons_of_mem _ hy, he⟩

/-- 題名: 変換を始めたときの記述子では、構文木の種類と、名前や値を持ちうる項目が、`pinnedKinds` のとおりである -/
theorem fixed_kinds {f : Fixed} (h : fixed sha i = .ok f) {ds : Proto.Descriptors} (hd : Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds) :
    ds.syntaxKinds = GoogleSql.Analyzer.pinnedKinds := by
  unfold fixed at h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨⟨⟩, hb, -⟩ := bind_ok h
  obtain ⟨ds', h1, h2⟩ := checkBundle_kinds hb
  rw [hd] at h1; cases h1; exact h2

theorem fixed_facts {f : Fixed} (h : fixed sha i = .ok f) : FixedFacts sha i f := by
  have h0 := h
  unfold fixed at h
  obtain ⟨inv, -, h⟩ := bind_ok h
  obtain ⟨-, -, h⟩ := bind_ok h
  obtain ⟨⟨rep, tr⟩, hread, h⟩ := bind_ok h
  obtain ⟨-, -, h⟩ := bind_ok h
  obtain ⟨⟨declared, digest⟩, hdecl, h⟩ := bind_ok h
  obtain ⟨cs, hcs, h⟩ := bind_ok h
  obtain ⟨sources, hsrc, h⟩ := bind_ok h
  obtain ⟨⟨⟩, hwild, h⟩ := bind_ok h
  obtain ⟨nodes, hnodes, h⟩ := bind_ok h
  obtain ⟨⟨⟩, hkinds, h⟩ := bind_ok h
  obtain ⟨sqls, hsqls, h⟩ := bind_ok h
  obtain ⟨⟨⟩, hseeds, h⟩ := bind_ok h
  cases h
  obtain ⟨h1, h2, h3⟩ := targetReading_ok hread
  have hfst : sqls.map (·.1) = nodes := by
    have := mapM_map_eq _ (fun n : RawNode => n) (fun x : RawNode × String => x.1)
      (fun x y hxy => by split at hxy <;> cases hxy; rfl) nodes sqls hsqls
    simpa using this
  have hvs := versionsOf_spec declared tr.sources tr.closure
  obtain ⟨hages, hapart⟩ := declaredSchemas_ages hdecl
  have back : ∀ t ∈ (sources ++ versionsOf declared tr.sources tr.closure).map (aged (agesOf declared)), ∃ u ∈ sources ++ versionsOf declared tr.sources tr.closure,
      t.table = u.table := fun t ht => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact ⟨u, hu, (aged_same _ u).1⟩
  refine ⟨h0, h1, h2, h3, hcs, ⟨hages.symm, hapart⟩, fun n hn => ?_, ?_, ?_, ?_, hfst ▸ checkKinds_functions hkinds, fun t ht n hn => ?_,
    checkSeeds_ok hseeds, declared, digest, hdecl, fun t ht hin => hages ▸ List.mem_map_of_mem (List.mem_append_left _ ?_), fun t ht => ?_⟩
  · obtain ⟨h1, h2⟩ := List.mem_filter.1 hn
    simp only [Bool.and_eq_true] at h2
    exact ⟨h1, h2.1⟩
  · have := mapM_map_eq _ (fun s : String => s) (fun t : Schema.Table => t.table)
      (fun x y hxy => by
        split at hxy
        · rename_i t ht
          cases hxy
          simpa using List.find?_some ht
        · cases hxy) _ sources hsrc
    refine ⟨(versionsOf declared tr.sources tr.closure).map (·.table), ?_, hvs.1, fun v hv => ?_⟩
    · show ((sources ++ versionsOf declared tr.sources tr.closure).map (aged (agesOf declared))).map (·.table) = _
      rw [List.map_map, show ((·.table) ∘ aged (agesOf declared)) = (·.table) from funext fun u => (aged_same _ u).1, List.map_append]
      exact congrArg (· ++ _) (by simpa using this)
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hv
      obtain ⟨a, b, c, -⟩ := hvs.2 t ht
      exact ⟨a, b, c⟩
  · have := mapM_map_eq _ (fun s : String => s) (fun n : RawNode => n.name)
      (fun x y hxy => by
        split at hxy
        · rename_i t ht
          cases hxy
          simpa using List.find?_some ht
        · cases hxy) tr.closure nodes hnodes
    show sqls.map (fun x => x.1.name) = tr.closure
    rw [show sqls.map (fun x => x.1.name) = (sqls.map (·.1)).map (·.name) by simp, hfst, this]
    simp
  · intro x hx
    obtain ⟨n, hn, hx'⟩ := mapM_ok_mem _ nodes sqls hsqls x hx
    obtain ⟨name, -, hname⟩ := mapM_ok_mem _ tr.closure nodes hnodes n hn
    split at hx' <;> cases hx'
    rename_i sql hsql
    split at hname <;> cases hname
    rename_i hfind
    exact ⟨List.mem_of_find?_eq_some hfind, hsql, checkKinds_ok hkinds n hn⟩
  · obtain ⟨u, hu, e⟩ := back t ht
    simp only [Schema.Table.covers, Schema.Table.wildcard, e]
    rcases List.mem_append.1 hu with hu | hu
    · simpa only [Schema.Table.covers, Schema.Table.wildcard] using checkWildcards_ok hwild u hu n hn
    · have := (hvs.2 u hu).2.2.2.1
      simp only [Schema.Table.wildcard] at this
      simp [this]
  · have hany : declared.any (·.table = t.table) = true := List.any_eq_true.2 ⟨t, List.mem_of_find?_eq_some ht, by simp⟩
    obtain ⟨y, hy, he⟩ := mapM_ok_of_mem _ _ sources hsrc t.table (List.mem_filter.2 ⟨hin, by simp [hany]⟩)
    simp only [ht] at he
    cases he
    exact hy
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    refine ⟨u, ?_, by rw [hages]⟩
    rw [(aged_same _ u).1]
    rcases List.mem_append.1 hu with hu | hu
    · obtain ⟨s, -, hs⟩ := mapM_ok_mem _ _ sources hsrc u hu
      split at hs <;> cases hs
      rename_i hf
      rw [show u.table = s by simpa using List.find?_some hf]; exact hf
    · obtain ⟨s, -, hs⟩ := List.mem_filterMap.1 hu
      rw [show u.table = s by simpa using List.find?_some hs, ← hs]
      exact congrArg (declared.find? ·) (funext fun _ => by rw [Bool.eq_iff_iff]; simp)

/-- The names of the inputs differ. -/
theorem FixedFacts.unique {f : Fixed} (h : FixedFacts sha i f) : (f.static.sources.map (·.table)).Nodup := by
  obtain ⟨vs, hvs, hn, hd⟩ := h.sources
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hsrc⟩ := Adapter.delivered_target _ _ _ h.delivered h.report h.target
  rw [hvs]
  refine List.nodup_append.2 ⟨List.Nodup.sublist List.filter_sublist ?_, hn, fun a ha b hb e => (hd b hb).2.1 (e ▸ (List.mem_filter.1 ha).1)⟩
  rw [show f.static.tr.sources = Adapter.closureSources f.static.content f.static.tr.closure from hsrc]
  exact GoogleSql.Core.nodup_eraseDups _ _ (Nat.le_refl _)

theorem FixedFacts.find {f : Fixed} (h : FixedFacts sha i f) {t : Schema.Table} (ht : t ∈ f.static.sources) :
    f.static.sources.find? (·.table = t.table) = some t := by
  have hu := h.unique
  generalize f.static.sources = l at ht hu
  induction l with
  | nil => cases ht
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at hu
    rcases List.mem_cons.1 ht with rfl | ht
    · simp
    · have : a.table ≠ t.table := fun e => hu.1 (e ▸ List.mem_map_of_mem ht)
      rw [List.find?_cons_of_neg (by simpa using this)]
      exact ih ht hu.2

/-- The content whose dependency graph is checked. -/
def checkedContent (f : Fixed) : Content := { f.static.content with nodes := f.static.content.nodes.map (tablesOnly f.external) }

theorem prepared_ok {ds : Descriptors} {rs : List Response} {f : Fixed} {mg : List Mentioned × Graph} (h : prepared sha ds rs f = .ok mg) :
    mg.1.map (fun m => (m.node, m.sql)) = f.static.sqls ∧ mg.2 = graphOf sha (checkedContent f) mg.1 ∧
      checkClosure mg.2 f.static.tr.name f.static.tr.closure = true := by
  unfold prepared at h
  obtain ⟨-, -, h⟩ := bind_ok h
  obtain ⟨asked, hasked, h⟩ := bind_ok h
  obtain ⟨mentioned, hm, h⟩ := bind_ok h
  have hmap := roundA_ok (GoogleSql.Tree.mapM_length _ _ _ hasked) hm
  dsimp only at h
  split at h
  · cases h
  · rename_i hc
    cases h
    exact ⟨hmap, rfl, by simpa using hc⟩

/-! ## Where a tree comes from -/

/-- 意味: 解析木 `stmt` の出どころ。渡された答えの中に、ノードの SQL と、`tables` と、プロジェクトの契約とから作った要求への答えが
あり、それを復号して読んだものが `stmt` である。`blind` は、読む前に、値の意味を持たない列として型を書き直した列である（`Tree.blinded`）。
どの列を書き直したかは、この命題は述べない。変換が使うのは、宣言から決まる列（`Decls.blind`）である（`understood_ok`）。答えの中のどのテーブルの名前も、SQL に書かれたとおりである。 -/
def Answers (ds : Descriptors) (rs : List Response) (cs : List ContractDecl) (env : GoogleSql.Tree.Env) (tables : List Schema.Table)
    (node sql : String) (stmt : GoogleSql.Tree.Stmt) : Prop :=
  ∃ r resp payload m blind, request ds tables cs node sql = .ok r ∧ rs.find? (·.id == r.id) = some resp ∧ resp.reply = .answer 0 payload ∧
    GoogleSql.Analyzer.Entry.analyze.decode ds payload = .ok m ∧ GoogleSql.Tree.read env sql (GoogleSql.Tree.stated blind sql false (GoogleSql.Tree.createdQuery m)) = .ok stmt ∧
    ∀ c ∈ GoogleSql.Tree.tablesOf m, GoogleSql.Tree.TableNamed sql m c

/-- The name of the working table of a recursion is not the name of a table: it has no parts. -/
theorem workName_places : GoogleSql.Analyzer.placesOf? GoogleSql.Core.workName = none := by
  have h : GoogleSql.Core.workName.splitOn "." = ["$recursive"] := by
    unfold GoogleSql.Core.workName String.splitOn
    rw [ite_eq_right (by decide +kernel)]
    iterate 10
      rw [String.splitOnAux, ite_eq_right (by decide +kernel), ite_eq_right (by decide +kernel)]
    rw [String.splitOnAux, ite_eq_left (by decide +kernel)]
    decide +kernel
  unfold GoogleSql.Analyzer.placesOf? GoogleSql.Analyzer.nameParts?
  rw [h]

theorem mapM_each_ok {α β ε : Type} {f : α → Except ε β} : ∀ {l : List α} {r : List β}, l.mapM f = .ok r → ∀ a ∈ l, ∃ b, f a = .ok b
  | [], _, _, _, h => by cases h
  | x :: l, _, h, a, ha => by
    rw [List.mapM_cons] at h
    obtain ⟨b, h1, h⟩ := bind_ok h
    obtain ⟨_, h2, -⟩ := bind_ok h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨b, h1⟩
    · exact mapM_each_ok h2 a ha

/-- 題名: 解析を求めたどのテーブルも、再帰の作業テーブルの名前を持たない

変数:
* `tables` — 要求に載せたテーブル。`h`: 要求を作れた -/
theorem request_named {ds : Descriptors} {tables : List Schema.Table} {cs : List ContractDecl} {node sql : String} {r : Request}
    (h : request ds tables cs node sql = .ok r) : ∀ t ∈ tables, t.table ≠ GoogleSql.Core.workName := by
  unfold request at h
  split at h
  · rename_i m h1
    unfold ask at h1
    obtain ⟨ts, h2, -⟩ := bind_ok h1
    obtain ⟨ts, h2, -⟩ : ∃ ts, tableEntries tables = .ok ts ∧ True := by
      cases h3 : tableEntries tables with
      | error => rw [h3] at h2; cases h2
      | ok ts => exact ⟨ts, rfl, trivial⟩
    unfold tableEntries at h2
    obtain ⟨ls, h3, -⟩ := bind_ok h2
    intro t ht e
    obtain ⟨x, h4⟩ := mapM_each_ok h3 t ht
    simp only [e, show Adapter.pastTable GoogleSql.Core.workName = GoogleSql.Core.workName by decide +kernel, workName_places] at h4
    cases h4
  · exact absurd h stopAsk_ne

theorem request_entry {ds : Descriptors} {tables : List Schema.Table} {cs : List ContractDecl} {node sql : String} {r : Request}
    (h : request ds tables cs node sql = .ok r) : r.id = analyzeId node ∧ r.entry = .analyze := by
  unfold request at h
  split at h
  · exact ⟨(encodeAnalysis_ok h).1, (encodeAnalysis_ok h).2.1⟩
  · exact absurd h stopAsk_ne

theorem understood_ok {D : GoogleSql.Tree.Decls} {node sql : String} {m : Proto.Msg} {s : GoogleSql.Tree.Stmt}
    {cols : List (String × GoogleSql.Core.SqlType)} {q : GoogleSql.Core.Rel} (h : understood D node sql m = .ok (s, cols, q)) :
    GoogleSql.Tree.read D.env sql (GoogleSql.Tree.stated D.blind sql false (GoogleSql.Tree.createdQuery m)) = .ok s ∧ s.conv D = .ok (cols, q) ∧ columnFault? cols = none ∧
      ∀ c ∈ GoogleSql.Tree.tablesOf m, GoogleSql.Tree.TableNamed sql m c := by
  unfold understood at h
  dsimp only at h
  split at h
  · exact absurd h stopReasons_ne
  · rename_i s' h1
    split at h
    · exact absurd h stopReasons_ne
    · rename_i cols' q' h2
      split at h
      · cases h
      · rename_i h3
        split at h
        · rename_i h4
          cases h
          exact ⟨h1, h2, h3, fun c hc => (GoogleSql.Tree.dbtReasons_tables h4 hc).elim (fun hc => (GoogleSql.Tree.stated_tables (GoogleSql.Tree.read_tables h1) c hc).moved (GoogleSql.Tree.createdQuery_syntax m)) id⟩
        · exact absurd h stopReasons_ne

/-- What a list of names without a fault is. -/
theorem nameFault_none : ∀ {l : List String}, nameFault? l = none → (∀ n ∈ l, n ≠ "" ∧ Schema.columnName n = true) ∧ (l.map fold).Nodup ∧
    (l.map LetterCase.letterKey).Nodup
  | [], _ => ⟨nofun, List.nodup_nil, List.nodup_nil⟩
  | n :: ns, h => by
    unfold nameFault? at h
    split at h; · cases h
    rename_i h1
    split at h; · cases h
    rename_i h2
    split at h; · cases h
    split at h; · cases h
    rename_i h4
    split at h; · cases h
    rename_i h5
    obtain ⟨i1, i2, i3⟩ := nameFault_none h
    refine ⟨?_, ?_, ?_⟩
    · intro m hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact ⟨fun e => h1 (.inl e), by simpa using h2⟩
      · exact i1 m hm
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => h4 ?_, i2⟩
      obtain ⟨m, hm, e⟩ := List.mem_map.1 hm
      exact List.any_eq_true.2 ⟨m, hm, by simpa using e⟩
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, i3⟩
      obtain ⟨m, hm, e⟩ := List.mem_map.1 hm
      exact absurd (decide_eq_true e) (List.find?_eq_none.1 h5 m hm)

/-- **Of the statements around the query of a view nothing is left but the query.**

意味: ノード `n` のテーブルを作るときに送るジョブの文字列（契約の列は書かない）を、文に切り、文ごとの答えを読んで直した並びが、ただ 1 つの文 `stmt`
であること。書く文、問い合わせ、宣言、代入、検査は、どれも並びに文を加えるので、ほかにあるのは、行も列も変えない文（権限、説明）と、呼び出しを本体に
置き換えた一時関数と、作る前に消す文だけである。変換は、このうち一時関数を作る文のあるビューを断る（`viewStep`）。 -/
def OnlyQuery (desk : String → Desk) (tables : List Schema.Table) (moved : List String) (n : RawNode) (stmt : GoogleSql.Tree.Stmt) : Prop :=
  ∃ texts c, jobsOf { n with contract := [] } [] .create = .ok texts ∧
    (tableScript n (startOf n moved tables) texts).Gives desk [c] ∧ c.stmt = stmt

/-- 意味: 種別 `k` のノードの、1 つの問い合わせ `s` からなる処理が、モデルに載る形。`snap` なら、読んだ時点の結果を写し取ったテーブル。 -/
def stageOf (snap : Bool) (k : Dependency.NodeKind) (s : GoogleSql.Tree.Stmt) : GoogleSql.Tree.Stage :=
  if snap then .single false (match k with | .view => s.read | .materializedView => s.answered | _ => s) else queryStage k s

theorem stageOf_isView (snap : Bool) (k : Dependency.NodeKind) (s : GoogleSql.Tree.Stmt) : (stageOf snap k s).isView = (!snap && k == .view) := by
  cases snap <;> cases k <;> simp [stageOf, queryStage, GoogleSql.Tree.Stage.isView]

theorem stageOf_isRead (snap : Bool) (k : Dependency.NodeKind) (s : GoogleSql.Tree.Stmt) : (stageOf snap k s).isRead = (!snap && k.computed) := by
  cases snap <;> cases k <;> simp [stageOf, queryStage, GoogleSql.Tree.Stage.isRead, Dependency.NodeKind.computed]

theorem stageOf_forms (snap : Bool) (k : Dependency.NodeKind) (s : GoogleSql.Tree.Stmt) :
    stageOf snap k s = .single (!snap && k == .view) s ∨ stageOf snap k s = .single false s.read ∨
      stageOf snap k s = .single false s.answered ∨ stageOf snap k s = .cached s.answered := by
  cases snap <;> cases k <;> first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr (.inl rfl)) | exact .inr (.inr (.inr rfl)) | exact .inl (by simp [stageOf, queryStage])

theorem not_view {k : Dependency.NodeKind} (h : k.computed = false) : (k == .view) = false := by
  cases k <;> simp_all [Dependency.NodeKind.computed]

/-- **What a statement does to a stored table**, said of the statement alone. Nothing the conversion decides with is used here.

意味: 文が、テンポラリでないテーブル `t` を作るか、行を変えるか、消すこと。条件の付いた文では、条件が成り立つときにすることで言う。 -/
inductive Touches (t : String) : GoogleSql.Tree.Command → Prop
  | change {w d} : w.name = t → Touches t (.dml w d)
  | make {m q} : Touches t (.create t m false q)
  | makeEmpty {m cs} : Touches t (.empty t m false cs)
  | drop {quiet} : Touches t (.drop t quiet)
  | under {f c} : Touches t c → Touches t (.gated f c)

/-- 意味: 文が、テンポラリでないテーブル `t` を作る `CREATE TABLE IF NOT EXISTS` であること。`t` が在れば、何もしない。 -/
inductive MakesIfAbsent (t : String) : GoogleSql.Tree.Command → Prop
  | query {q} : MakesIfAbsent t (.create t .keep false q)
  | empty {cs} : MakesIfAbsent t (.empty t .keep false cs)

/-- **When a run may find the rows of the last one**, in the words of the statements: the first statement that does anything to the stored table is CREATE TABLE IF NOT EXISTS. Whether a later statement reads the table is not asked:
the case is there also where none does.

意味: 文の並び `cs` のうち、テーブル `t` を作るか、行を変えるか、消す最初の文が、`CREATE TABLE IF NOT EXISTS` であること。`t` が前に在れば、その後の文は、前の実行の残した行を読みうる。

例: `CREATE TABLE IF NOT EXISTS t …` の後に `INSERT INTO t …` を実行する並びは、そうである。`DROP TABLE IF EXISTS t` で始まる並びは、そうではない。 -/
def FindsOld (t : String) (cs : List GoogleSql.Tree.Command) : Prop :=
  ∃ a c b, cs = a ++ c :: b ∧ MakesIfAbsent t c ∧ ∀ x ∈ a, ¬ Touches t x

/-- 意味: ノード `n` の文の並び `cs` の実行が、`n` のテーブルに前の実行の残した行を見つけうること（`FindsOld`）。ビューには、残る行が無い。操作では、テーブルを出力として宣言しているときに限る。 -/
def MeetsOld (n : RawNode) (cs : List GoogleSql.Tree.Command) : Prop :=
  n.kind.computed = false ∧ (n.kind = .operation → n.relation ≠ "") ∧ FindsOld n.name cs

theorem touches_iff {t : String} {c : GoogleSql.Tree.Command} : t ∈ c.outside [] ↔ Touches t c := by
  induction c with
  | gated f c ih => exact ih.trans ⟨.under, fun | .under h => h⟩
  | dml w d => simp only [GoogleSql.Tree.Command.outside]; exact ⟨fun h => .change (by simp at h; exact h.symm), fun | .change h => by simp [h]⟩
  | create n m p q => cases p <;> simp only [GoogleSql.Tree.Command.outside] <;> constructor <;> intro h
                      · simp at h; subst h; exact .make
                      · cases h; simp
                      · simp at h
                      · cases h
  | empty n m p q => cases p <;> simp only [GoogleSql.Tree.Command.outside] <;> constructor <;> intro h
                     · simp at h; subst h; exact .makeEmpty
                     · cases h; simp
                     · simp at h
                     · cases h
  | drop n q => simp only [GoogleSql.Tree.Command.outside]; constructor <;> intro h
                · simp at h; subst h; exact .drop
                · cases h; simp
  | set | assert | query => exact ⟨fun h => by simp [GoogleSql.Tree.Command.outside] at h, fun h => by cases h⟩

theorem makesIfAbsent_iff {t : String} {c : GoogleSql.Tree.Command} : MakesIfAbsent t c ↔ Touches t c ∧ c.creates.any (·.2.1 == .keep) = true := by
  constructor
  · rintro (_ | _)
    · exact ⟨.make, rfl⟩
    · exact ⟨.makeEmpty, rfl⟩
  · rintro ⟨h, k⟩
    cases h with
    | change | drop | under => simp [GoogleSql.Tree.Command.creates] at k
    | @make m => cases m <;> first | exact .query | simp [GoogleSql.Tree.Command.creates] at k
    | @makeEmpty m => cases m <;> first | exact .empty | simp [GoogleSql.Tree.Command.creates] at k

theorem keepsFirst_iff {n : RawNode} {cs : List GoogleSql.Tree.Command} : keepsFirst n cs = true ↔ FindsOld n.name cs := by
  have one (c : GoogleSql.Tree.Command) : (GoogleSql.Tree.Script.outside [] [c]).contains n.name = true ↔ Touches n.name c := by
    rw [← touches_iff]; simp [GoogleSql.Tree.Script.outside]
  unfold keepsFirst FindsOld
  constructor
  · intro h
    cases e : cs.find? fun c => (GoogleSql.Tree.Script.outside [] [c]).contains n.name with
    | none => rw [e] at h; cases h
    | some c =>
      rw [e] at h
      obtain ⟨h1, a, b, rfl, h2⟩ := List.find?_eq_some_iff_append.1 e
      exact ⟨a, c, b, rfl, makesIfAbsent_iff.2 ⟨(one c).1 h1, h⟩, fun x hx ht => by have := h2 x hx; rw [(one x).2 ht] at this; cases this⟩
  · rintro ⟨a, c, b, rfl, h1, h2⟩
    have h1 := makesIfAbsent_iff.1 h1
    have e : (a ++ c :: b).find? (fun c => (GoogleSql.Tree.Script.outside [] [c]).contains n.name) = some c :=
      List.find?_eq_some_iff_append.2 ⟨(one c).2 h1.1, a, b, rfl, fun x hx => by
        have := mt (one x).1 (h2 x hx)
        simpa using this⟩
    rw [e]; exact h1.2

/-- 題名: 変換が、テーブルが在るときを分けて読むのは、文の並びの実行が前の実行の行を見つけうるとき、かつそのときに限る

**The plan has the case exactly where the statements call for it.** The left side is what the conversion decides with, the right side says it of the statements.

変数:
* `n` — ノード
* `cs` — ノードの送る文の並び -/
theorem parted_iff {n : RawNode} {cs : List GoogleSql.Tree.Command} : parted n cs = true ↔ MeetsOld n cs := by
  unfold parted MeetsOld
  split
  · rename_i h
    simp [keepsOwn, ownName?, keepsFirst_iff, h, Dependency.NodeKind.computed]
  · rename_i h
    simp [keepsFirst_iff, h]

theorem not_meetsOld {n : RawNode} {cs : List GoogleSql.Tree.Command} : parted n cs = false ↔ ¬ MeetsOld n cs := by
  rw [← parted_iff]; simp

/-- 意味: ノード `n` の作成の文字列 `texts` を、テーブルが無いところから読んだ文の並びの実行が、前の実行の残した行を見つけうること（`MeetsOld`）。 -/
def KeepsOwn (desk : String → Desk) (tables : List Schema.Table) (n : RawNode) (texts : List String) : Prop :=
  ∃ cs s, Jobs (desk "create") 0 (.start n.name none (aroundTables n tables)) texts cs s ∧ MeetsOld n cs

/-- 意味: 増分更新のノード `n` の全件更新の文字列 `ts` を、テーブルが無いところから読んだ文の並びの実行が、前の実行の残した行を見つけうること（`FindsOld`）。 -/
def MakesFirst (desk : String → Desk) (there : GoogleSql.Tree.Surroundings) (n : RawNode) (creation ts : List String) : Prop :=
  ∃ cs s, Jobs (desk (if ts = creation then "create" else "refresh")) 0 (.start n.name none there) ts cs s ∧ FindsOld n.name cs

/-- 意味: 全件更新の文の並びが、同じ文字列 `ts` を読んだものであること。`rebuild` が無ければ、`r` は、テーブルが前に在るかどうかを知らずに読んだもので、どちらの場合にも実行する。`rebuild` が `w` なら、`r` は
テーブルが無いと分かっているものとして、`w` はテーブル `own` が在ると分かっているものとして読んだもの。`rebuild` があるのは、文の並びの実行が前の実行の行を見つけうるとき（`MakesFirst`）、かつそのときに限る。 -/
def Renews (desk : String → Desk) (n : RawNode) (start : Start) (own : GoogleSql.Tree.ScopeTable) (creation ts : List String) (r : List GoogleSql.Tree.Node) :
    Option (List GoogleSql.Tree.Node) → Prop
  | none => (refreshScript n start own creation ts).Gives desk r ∧ ¬ MakesFirst desk start.there n creation ts
  | some w => (freshScript n start own creation ts).Gives desk r ∧ (rebuildScript n start own ts).Gives desk w ∧ MakesFirst desk start.there n creation ts

/-- **Where the trees of a node come from.**

意味: ノード `n` の処理の木 `source` の出どころ。`tables` は、解析のときに宣言した、依存先のテーブル。`moved` は、名前を
その後の内容へ替えたノード。`snap` は、論理ビューかマテリアライズドビューを、読んだ時点の結果を写し取ったテーブルとしてモデルに載せること（`settled`）。更新するノードを替え残すことも、更新しないノードを替えることも、変換が通らない（`Tree.stagesConv`）。

* `query` — 1 つの問い合わせのノード。木は、コンパイル済み SQL から作った要求への答えを読んだもの。期限で行が消えるテーブルを、ノードが読むか作る
  ときは、消えうる行が欠けていてもよいことを書き加える（`losing`。無ければ答えのまま、`losing_same`）。更新されるテーブルを読む名前は、
  その後の内容の名前に替わる（`reading`）。出力の列は、どれも走査の結果の列である。
* `view` — ほかの文も実行する論理ビューかマテリアライズドビュー。文の並びに残るのは、ビューの問い合わせだけである（`OnlyQuery`）。
* `script` — ほかの文も実行するテーブル。文の並びは、作成のときに送るジョブの文字列から来る。期限で行が消えることは、ここでも書き加える（`Script.commands`）。後のノードが読めるのは、ノードのテーブルだけ。
* `only` — ほかの文も実行するテーブルのうち、文の並びに残るのが、テーブルを作る問い合わせ 1 つだけのもの。文の並びは `script` と同じところから来る。形だけが、
  1 つの問い合わせのノードと同じになる（`tableStage`）。
* `update` — 更新するテーブル。3 つの実行の種類のそれぞれの文の並びが、そのときに送るジョブの文字列から来る。全件更新は、宣言が許すときに限り
  在る。`own` は、作成のスクリプトが残すテーブル。更新も全件更新も、その列の制限を変えない（`Script.Ends`）。
* `operation` — 操作。文の並びは、操作の SQL から来る。後に残るのは、宣言した自分のテーブルと、`ws` のうちで、文が書いた最後の版が残って
  いるものである（`GoogleSql.Tree.Names.kept`）。期限で行が消えることは、ここでも書き加え（`operationCommands`）、それで足りている（`operationPlaced`）。
  ほかの要素が、そのテーブルに宣言するキーの確認が、終わりに続く。分岐のために書いた文は、検査を通っている（`Desk.follows`）。
  文が、テンポラリでないテーブルとして作るか、変えるか、消すテーブルは、宣言した自分のテーブルか、`ws` のものである。
* `keeps` — 自分のテーブルの前の内容を持ち越す操作か、クエリの前の文が、自分のテーブルをまず `CREATE TABLE IF NOT EXISTS` で作る、毎回作り直すテーブル（`parted`）。テーブルが無いときの文の並びも、在るときの文の並びも、同じ SQL から来る。`own` は、
  テーブルが無いときの文が残すテーブルで、在るときの文は、そのテーブルが在るものとして読む。全件更新は無い。`fading` は、文が分割の期限を設定したテーブルを
  すべて含み、自分のテーブルがそこにあれば、どの行も消えうるものとする（`fadingNode`）。同じ SQL を、期限を知らずに一度読んで求める。操作でなければ、空。 -/
inductive OriginWith (snap : Bool) (desk : String → Desk) (ages tables : List Schema.Table) (moved : List String) (n : RawNode) (sql : String) : List String → GoogleSql.Tree.Stage → Prop
  | query {stmt q} : queryOnly n = true →
      Answers (desk "").ds (desk "").responses (desk "").contracts (desk "").env tables n.name (n.wholeText sql) stmt →
      handsOver (desk "").contracts n tables (now moved) (loses n tables) stmt (reading moved q (losing n tables stmt)) = true →
      (∀ c ∈ stmt.output, c.2.id ∈ stmt.scan.head.ids) → OriginWith snap desk ages tables moved n sql [] (stageOf snap n.kind (reading moved q (losing n tables stmt)))
  | view {stmt} : queryOnly n = false → n.kind.computed = true → n.incremental = none → OnlyQuery desk tables moved n stmt →
      OriginWith snap desk ages tables moved n sql [] (stageOf snap n.kind stmt)
  | script {texts ns} : queryOnly n = false → n.kind.computed = false → n.incremental = none → jobsOf n [] .create = .ok texts →
      (tableScript n (startOf n moved tables) texts).Gives desk ns → n.kind ≠ .operation → ¬ KeepsOwn desk tables n texts →
        OriginWith snap desk ages tables moved n sql [] (.script ns [(n.name, n.name)])
  | only {texts stmt} : queryOnly n = false → n.kind.computed = false → n.incremental = none → jobsOf n [] .create = .ok texts →
      (tableScript n (startOf n moved tables) texts).Gives desk [⟨n.name, false, stmt, none⟩] → n.kind ≠ .operation → ¬ KeepsOwn desk tables n texts →
        OriginWith snap desk ages tables moved n sql [] (.single false stmt)
  | update {inc creation c s own columns texts u refresh rebuild} : n.incremental = some inc → jobsOf n [] .create = .ok creation →
      (createScript n (startOf n moved tables) creation).Ends desk c s → s.table? n.name = some own → madeAs n.name own c = true → jobsOf n columns .incremental = .ok texts →
      (updateScript n (startOf n moved tables) own texts).Gives desk u → columns = own.cols.map (·.1) →
      (∀ r, refresh = some r → inc.fullRefresh = .allowed ∧ ∃ ts, jobsOf n columns .refresh = .ok ts ∧
        Renews desk n (startOf n moved tables) own creation ts r rebuild) →
      (inc.fullRefresh = .allowed → refresh.isSome) → (rebuild.isSome → refresh.isSome) → OriginWith snap desk ages tables moved n sql [] (.update c u refresh rebuild)
  | operation {texts cs s ws ns ms t} : queryOnly n = false → n.kind = .operation → n.incremental = none → jobsOf n [] .create = .ok texts →
      Jobs (desk "create") 0 (.start n.name none (aroundTables n tables)) texts cs s →
      GoogleSql.Tree.Script.tables (ws.map fun w => (w, GoogleSql.Core.after w)) (startOf n moved tables).names n.name (operationCommands ages n tables s.fading (operationAll n (startOf n moved tables) ws s cs)) = .ok (ns, ms, t) →
      operationPlaced ages n tables s.fading ((startOf n moved tables).names.has.lookup ·) (operationAll n (startOf n moved tables) ws s cs) = true →
      (t.kept (operationOuts n ws)).lookup n.name = ownName? n → (desk "create").follows (.start n.name none (aroundTables n tables)) texts = true →
      (∀ w ∈ GoogleSql.Tree.Script.outside [] cs, some w = ownName? n ∨ w ∈ ws) → ¬ MeetsOld n cs → OriginWith snap desk ages tables moved n sql s.fading (.script ns (t.kept (operationOuts n ws)))
  | keeps {texts fading c s own u s'} : queryOnly n = false → n.kind.computed = false → (n.kind = .operation ∧ (∃ cs s0, Jobs (desk "create") 0 (.start n.name none (startOf n moved tables).there) texts cs s0 ∧ fading = s0.fading) ∨ fading = []) → n.incremental = none → jobsOf n [] .create = .ok texts →
      (createScript (fadingNode fading n) (startOf n moved tables) texts).Ends desk c s → s.table? n.name = some own → madeAs n.name own c = true →
      (updateScript (fadingNode fading n) (startOf n moved tables) own texts).Ends desk u s' → (∀ t ∈ s.fading ++ s'.fading, t ∈ fading) → KeepsOwn desk tables n texts →
      OriginWith snap desk ages tables moved n sql fading (.update c u none none)

/-- 意味: 渡される木 `source` が、ノード `n` の送る文字列への答えと、Flowtract の作った表と変数とから作られていること（`OriginWith`）。文が分割の期限を設定したテーブルの並びは、どれでもよい。 -/
def Origin (snap : Bool) (desk : String → Desk) (ages tables : List Schema.Table) (moved : List String) (n : RawNode) (sql : String) (source : GoogleSql.Tree.Stage) : Prop :=
  ∃ fades, OriginWith snap desk ages tables moved n sql fades source

/-- **What the plan is that is kept beside a node** (`Done.plain`).

意味: ノード `n` の処理の木 `source` とともに記録した、書き加える前の計画 `plain` が何であるか。`desk`、`tables`、`moved`、`sql`、`snap` は `Origin` のもの。`D` は、ノードの文から見える宣言。

* `query` — 1 つの問い合わせのノード。木のもとになった、解析器の答えを読んだ文を `D` で変換した計画が `q` であり、変換が文に書き加えるなら（`rewrites`）`q` を記録し、書き加えないなら何も記録しない。
* `view` — ほかの文も送る、論理ビューかマテリアライズドビュー。書き加えるなら、同じ文字列を、ノードにもどのテーブルにも期限が無いものとして読んで残る、ただ 1 つの問い合わせを、`D` で変換した計画を記録する。書き加えないなら何も記録しない。
* `other` — ほかのノード。何も記録しない。 -/
inductive PlainPlan (snap : Bool) (desk : String → Desk) (D : GoogleSql.Tree.Decls) (tables : List Schema.Table) (moved : List String) (n : RawNode) (sql : String) :
    GoogleSql.Tree.Stage → Option GoogleSql.Core.Rel → Prop
  | query {stmt cols q} : queryOnly n = true →
      Answers (desk "").ds (desk "").responses (desk "").contracts (desk "").env tables n.name (n.wholeText sql) stmt → stmt.conv D = .ok (cols, q) →
      PlainPlan snap desk D tables moved n sql (stageOf snap n.kind (reading moved q (losing n tables stmt))) (if rewrites n tables stmt then some q else none)
  | view {texts c plain} : queryOnly n = false → n.kind.computed = true → n.incremental = none → jobsOf { n with contract := [] } [] .create = .ok texts →
      (tableScript n (startOf n moved tables) texts).Gives desk [c] → (rewrites n tables c.stmt = false → plain = none) →
      (rewrites n tables c.stmt = true → ∃ c' cols q, (tableScript { n with expires := .never } (startOf n moved tables) texts).Gives
        (fun path => { desk path with tables := tables.map fun t => { t with expires := .never } }) [c'] ∧ c'.stmt.conv D = .ok (cols, q) ∧ plain = some q) →
      PlainPlan snap desk D tables moved n sql (stageOf snap n.kind c.stmt) plain
  | other {source} : queryOnly n = false → (n.kind.computed = true → n.incremental.isSome = true) → PlainPlan snap desk D tables moved n sql source none

/-- What is converted stays so when more is declared. -/
theorem PlainPlan.within {snap : Bool} {desk : String → Desk} {D D' : GoogleSql.Tree.Decls} (hD : D.Within D') {tables : List Schema.Table} {moved : List String} {n : RawNode} {sql : String}
    {source : GoogleSql.Tree.Stage} {plain : Option GoogleSql.Core.Rel} (h : PlainPlan snap desk D tables moved n sql source plain) : PlainPlan snap desk D' tables moved n sql source plain := by
  cases h with
  | query h1 h2 h3 => exact .query h1 h2 (GoogleSql.Tree.Stmt.conv_within hD _ _ h3)
  | view h1 h2 h3 h4 h5 h6 h7 =>
    exact .view h1 h2 h3 h4 h5 h6 fun hr => let ⟨c', cols, q, a, b, c⟩ := h7 hr; ⟨c', cols, q, a, GoogleSql.Tree.Stmt.conv_within hD _ _ b, c⟩
  | other h1 h2 => exact .other h1 h2

/-- 意味: 論理ビューかマテリアライズドビューのノード `n` の問い合わせの解析木が `s` であること。送るのがクエリだけなら、`sql` から作った要求への答えを読んだもので、
消えうる行が欠けていてもよいことを書き加え（`losing`）、更新されるテーブルを読む名前を替えてある（`reading`）。ほかの文も送るなら、送る文を読んで残った、ただ 1 つの文である（`OnlyQuery`）。 -/
def ViewQuery (desk : String → Desk) (tables : List Schema.Table) (moved : List String) (n : RawNode) (sql : String) (s : GoogleSql.Tree.Stmt) : Prop :=
  (queryOnly n = true ∧ ∃ stmt q, Answers (desk "").ds (desk "").responses (desk "").contracts (desk "").env tables n.name (n.wholeText sql) stmt ∧
    s = reading moved q (losing n tables stmt)) ∨ queryOnly n = false ∧ OnlyQuery desk tables moved n s

/-- A view or a materialized view is delivered in the form of its query. -/
theorem Origin.viewQuery {snap : Bool} {desk : String → Desk} {ages tables : List Schema.Table} {moved : List String} {n : RawNode} {sql : String} {source : GoogleSql.Tree.Stage}
    (h : Origin snap desk ages tables moved n sql source) (hk : n.kind.computed = true) (hv : plainView n = true) :
    ∃ s, ViewQuery desk tables moved n sql s ∧ source = stageOf snap n.kind s := by
  obtain ⟨_, h⟩ := h
  cases h with
  | query h1 h2 => exact ⟨_, .inl ⟨h1, _, _, h2, rfl⟩, rfl⟩
  | view h1 _ _ h2 => exact ⟨_, .inr ⟨h1, h2⟩, rfl⟩
  | script _ hk' | only _ hk' => rw [hk] at hk'; cases hk'
  | operation _ hk' | keeps _ hk' => rw [hk'] at hk; cases hk
  | update hi => simp [plainView, hi] at hv

/-- The tree says which node is a view. -/
theorem Origin.isView {snap : Bool} {desk : String → Desk} {ages tables : List Schema.Table} {moved : List String} {n : RawNode} {sql : String} {s : GoogleSql.Tree.Stage}
    (h : Origin snap desk ages tables moved n sql s) (hv : n.kind.computed = true → plainView n = true) : s.isView = (!snap && n.kind == .view) := by
  obtain ⟨_, h⟩ := h
  cases h with
  | query | view => exact stageOf_isView ..
  | script _ hk | only _ hk => simp [GoogleSql.Tree.Stage.isView, not_view hk]
  | operation _ hk => simp [GoogleSql.Tree.Stage.isView, hk]
  | keeps _ hk => simp [GoogleSql.Tree.Stage.isView, not_view hk]
  | update hi =>
    cases hk : n.kind.computed with
    | false => simp [GoogleSql.Tree.Stage.isView, not_view hk]
    | true => have := hv hk; simp [plainView, hi] at this

/-- The tree says which node a reader sees as the result of its query. -/
theorem Origin.isRead {snap : Bool} {desk : String → Desk} {ages tables : List Schema.Table} {moved : List String} {n : RawNode} {sql : String} {s : GoogleSql.Tree.Stage}
    (h : Origin snap desk ages tables moved n sql s) (hv : n.kind.computed = true → plainView n = true) : s.isRead = (!snap && n.kind.computed) := by
  obtain ⟨_, h⟩ := h
  cases h with
  | query | view => exact stageOf_isRead ..
  | script _ hk | only _ hk | keeps _ hk => simp [GoogleSql.Tree.Stage.isRead, hk]
  | operation _ hk => simp [GoogleSql.Tree.Stage.isRead, Dependency.NodeKind.computed, hk]
  | update hi =>
    cases hk : n.kind.computed with
    | false => simp [GoogleSql.Tree.Stage.isRead]
    | true => have := hv hk; simp [plainView, hi] at this

theorem stageOf_own (snap : Bool) (k : Dependency.NodeKind) (s : GoogleSql.Tree.Stmt) (n : String) :
    (stageOf snap k s).own? n = some (if (stageOf snap k s).isUpdate then GoogleSql.Core.after n else n) := by
  cases snap <;> cases k <;> rfl

/-- What a node leaves under its own name is its last content. Only an operation without a declared output leaves nothing there. -/
theorem Origin.own {snap : Bool} {desk : String → Desk} {ages tables : List Schema.Table} {moved : List String} {n : RawNode} {sql : String} {s : GoogleSql.Tree.Stage}
    (h : Origin snap desk ages tables moved n sql s) {v : String} (hv : s.own? n.name = some v) :
    v = if s.isUpdate then GoogleSql.Core.after n.name else n.name := by
  obtain ⟨_, h⟩ := h
  cases h with
  | query | view => exact Option.some.inj (hv.symm.trans (stageOf_own ..))
  | script =>
    simp only [GoogleSql.Tree.Stage.own?, List.lookup_cons_self, Option.some.injEq] at hv
    exact hv.symm
  | operation _ _ _ _ _ _ _ hl _ =>
    change List.lookup n.name _ = some v at hv
    rw [hl] at hv
    unfold ownName? at hv
    split at hv
    · cases hv
    · cases hv; rfl
  | only | update | keeps => cases hv; rfl

/-- 意味: ノードの読み取りに渡すもの。 -/
def deskOf (ds : Descriptors) (rs : List Response) (cs : List ContractDecl) (env : GoogleSql.Tree.Env) (tables : List Schema.Table) (n : RawNode) : String → Desk :=
  fun path => ⟨ds, rs, tables, cs, env, n.name, path, jobPlaces n path, n.creations, authored n, n.ordering, n.kind.computed⟩

/-- 意味: 1 つのテーブルについての宣言が、`tables` の中に 2 通り無いこと。 -/
def Sole (tables : List Schema.Table) : Prop := ∀ t ∈ tables, ∀ u ∈ tables, t.table = u.table → t = u

/-- **The answer that a node of one query rests on, and what was noted about it.**

意味: 問い合わせだけを送るノード `raw` の、渡される木 `source` のもとになった答え。答えは、表 `tables` を知らせた要求へのもので、`blind` の列を値の意味を持たないものとして読んだ。答えが実行環境に求めること（`environmentNotes`）は、どれも `notes` にある。`moved` は、
読み替えた名前。`snap` は、テーブルを読む時点に置き換えたノードであること。そのときの木については、何も言わない。 -/
def Noted (snap : Bool) (ds : Descriptors) (rs : List Response) (cs : List ContractDecl) (env : GoogleSql.Tree.Env) (blind : String → List Nat) (tables : List Schema.Table) (moved : List String) (raw : RawNode) (sql : String)
    (source : GoogleSql.Tree.Stage) (notes : List String) : Prop :=
  ∃ r m s, request ds tables cs raw.name (raw.wholeText sql) = .ok r ∧ Answered ds rs r m ∧
    GoogleSql.Tree.read env (raw.wholeText sql) (GoogleSql.Tree.stated blind (raw.wholeText sql) false (GoogleSql.Tree.createdQuery m)) = .ok s ∧ GoogleSql.Tree.environmentNotes (raw.wholeText sql) (GoogleSql.Tree.createdQuery m) ⊆ notes ∧
    (snap = false → ∃ q, source = stageOf false raw.kind (reading moved q (losing raw tables s)))

/-- 意味: 読み終えたノード `d` と、そのもとになった、SQL の挙げるテーブル名つきの閉包のノード `x` の関係。`before` は、`d` より前に読み終えたノード。`d` の読み取りに使った宣言、表、読み替えた名前は、
どれも `before` から決まる。 -/
structure NodeFacts (snap : Bool) (ds : Descriptors) (rs : List Response) (f : Fixed) (env : GoogleSql.Tree.Env) (g : Graph) (before : List Done) (x : Mentioned) (d : Done) : Prop where
  raw : d.raw = x.node
  sql : d.sql = x.sql
  tables : ∀ t ∈ d.tables.map (·.table), t ∈ x.node.declaredDeps ∧ t ∉ f.external
  /-- The tables the analyzer was told of are those the inputs and the nodes before leave. -/
  shown : ∀ t ∈ d.tables, foundTable (tablesBefore f.static.sources before) t.table = some t
  /-- The tables to which the statements give an expiration of partitions are those that the answer looks at (`mayAdd`). -/
  began : OriginWith snap (deskOf ds rs f.contracts env d.tables d.raw) f.ages d.tables (movedBefore (treesOf before)) d.raw d.sql d.fading d.source
  plain : PlainPlan snap (deskOf ds rs f.contracts env d.tables d.raw) (declsBefore (treeDecls f.static.sources f.contracts) (treesOf before)) d.tables (movedBefore (treesOf before)) d.raw d.sql d.source d.plain
  reads : ∀ t ∈ d.reads, t ∈ d.tables.map (·.table)
  /-- The expiration of a declared input reaches every node that is given the table, also where an operation made it anew. -/
  ages : ∀ t ∈ f.static.sources, ∀ u ∈ d.tables, u.table = t.table → u.expires = t.expires ∨ u.expires = .anyRow
  sole : Sole d.tables
  /-- What the statement of a node of one query names is counted among its reads. -/
  named : snap = false → queryOnly d.raw = true → movedBefore (treesOf before) = [] → loses d.raw d.tables = false → ∀ s, d.source = .single false s →
    ∀ m ∈ s.scan.mentions, GoogleSql.Tree.current m ∈ d.reads ∧ (GoogleSql.Tree.current m ≠ m → m ∈ d.versions)
  /-- What the answer for a node of one query needs of the environment is noted. -/
  noted : queryOnly d.raw = true →
    Noted snap ds rs f.contracts env (declsBefore (treeDecls f.static.sources f.contracts) (treesOf before)).blind d.tables (movedBefore (treesOf before)) d.raw d.sql d.source d.notes

theorem NodeFacts.origin {snap : Bool} {ds : Descriptors} {rs : List Response} {f : Fixed} {env : GoogleSql.Tree.Env} {g : Graph} {before : List Done} {x : Mentioned} {d : Done}
    (h : NodeFacts snap ds rs f env g before x d) : Origin snap (deskOf ds rs f.contracts env d.tables d.raw) f.ages d.tables (movedBefore (treesOf before)) d.raw d.sql d.source := ⟨_, h.began⟩

theorem env_add (D : GoogleSql.Tree.Decls) (n : String) (ns : List String) (ts : List GoogleSql.Core.SqlType) : (D.add n ns ts).env = D.env := rfl

theorem wrote_env (s : GoogleSql.Tree.Stage) : ∀ (l : List (String × String)) (D : GoogleSql.Tree.Decls), (l.foldl (wrote s) D).env = D.env
  | [], _ => rfl
  | _ :: l, D => by rw [List.foldl_cons, wrote_env s l]; rfl

theorem found_tables {ts : List Schema.Table} {l : List String} {t : String} (h : t ∈ (l.filterMap (foundTable ts)).map (·.table)) : t ∈ l := by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h
  obtain ⟨d, hd, he⟩ := List.mem_filterMap.1 hu
  unfold foundTable at he
  split at he
  · rename_i t' hf
    split at he
    · cases he
    · cases he
      have h1 : u.table = d := by simpa using List.find?_some hf
      rw [h1]
      exact hd
  · cases he

theorem queryStep_done {ds : Descriptors} {rs : List Response} {f : Fixed} {D : GoogleSql.Tree.Decls} {moved : List String} {tables : List Schema.Table}
    {x : Mentioned} {d : Done} {cols ex} (hq : queryOnly x.node = true) (h : queryStep sha ds rs f D moved tables x = .ok (.done d cols ex)) :
    d.raw = x.node ∧ d.sql = x.sql ∧ d.tables = tables ∧
      OriginWith false (deskOf ds rs f.contracts D.env tables x.node) f.ages tables moved x.node x.sql d.fading d.source ∧ (∀ t ∈ d.reads, t ∈ tables.map (·.table)) ∧
      cols = ownColumns x.node.name d.source ∧ PlainPlan false (deskOf ds rs f.contracts D.env tables x.node) D tables moved x.node x.sql d.source d.plain := by
  unfold queryStep at h
  split at h
  · cases h
  split at h
  · cases h
  · rename_i r hr
    split at h
    · cases h
    · cases h
    · rename_i m payload hans
      split at h
      · cases h
      · rename_i s cols q hu
        obtain ⟨h1, hc, -, h2⟩ := understood_ok hu
        dsimp only at h
        split at h
        · cases h
        rename_i hreads
        split at h
        · cases h
        · rename_i hhands
          cases h
          obtain ⟨-, he⟩ := request_entry hr
          obtain ⟨resp, hf, hrep, hd⟩ := answerOf_some hans
          have ha : Answers ds rs f.contracts D.env tables x.node.name (x.node.wholeText x.sql) s := ⟨r, resp, payload, m, _, hr, hf, hrep, he ▸ hd, h1, h2⟩
          refine ⟨rfl, rfl, rfl, .query hq ha (Bool.of_not_eq_false hhands) (GoogleSql.Tree.Stmt.conv_outputs hc), fun t ht => ?_, ?_, .query hq ha hc⟩
          rotate_left
          · dsimp only
            rw [ownColumns_stage, outColumns_reading, outColumns_losing]; exact outColumns_conv hc
          simp only [Bool.not_eq_true, Bool.not_eq_false', List.all_eq_true] at hreads
          simpa using hreads t ht

theorem queryStep_environment {ds : Descriptors} {rs : List Response} {f : Fixed} {D : GoogleSql.Tree.Decls} {moved : List String} {tables : List Schema.Table}
    {x : Mentioned} {d : Done} {cols ex} (h : queryStep sha ds rs f D moved tables x = .ok (.done d cols ex)) :
    Noted false ds rs f.contracts D.env D.blind tables moved x.node x.sql d.source d.notes := by
  unfold queryStep at h
  split at h
  · cases h
  split at h
  · cases h
  · rename_i r hr
    split at h
    · cases h
    · cases h
    · rename_i m payload hans
      split at h
      · cases h
      · rename_i s cols q hu
        obtain ⟨h1, -, -, -⟩ := understood_ok hu
        dsimp only at h
        split at h
        · cases h
        split at h
        · cases h
        · cases h
          obtain ⟨resp, hf, hrep, hd⟩ := answerOf_some hans
          exact ⟨r, m, s, hr, ⟨resp, payload, hf, hrep, hd⟩, h1, fun _ ht => List.mem_append_left _ (List.mem_append_left _ ht), fun _ => ⟨q, rfl⟩⟩

theorem reading_nil (q : GoogleSql.Core.Rel) (s : GoogleSql.Tree.Stmt) : reading [] q s = s := by
  have h : now [] = (id : String → String) := by funext n; simp [now]
  unfold reading
  rw [h]
  split
  · exact GoogleSql.Tree.Readers.stmt_rename_id s
  · rfl

/-- What the statement of a node of one query names is counted among its reads. -/
theorem queryStep_named {ds : Descriptors} {rs : List Response} {f : Fixed} {D : GoogleSql.Tree.Decls} {tables : List Schema.Table}
    {x : Mentioned} {d : Done} {cols ex} (h : queryStep sha ds rs f D [] tables x = .ok (.done d cols ex)) (hl : loses x.node tables = false) {s : GoogleSql.Tree.Stmt}
    (hs : d.source = .single false s) : ∀ m ∈ s.scan.mentions, GoogleSql.Tree.current m ∈ d.reads ∧ (GoogleSql.Tree.current m ≠ m → m ∈ d.versions) := by
  unfold queryStep at h
  split at h
  · cases h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
    · split at h
      · cases h
      · rename_i s' cols' q _
        dsimp only at h
        split at h
        · cases h
        split at h
        · cases h
        · cases h
          dsimp only at hs ⊢
          rw [reading_nil, losing_same hl] at hs
          have e : s' = s := by
            generalize x.node.kind = k at hs
            cases k <;> cases hs <;> rfl
          subst e
          exact fun m hm => ⟨List.mem_eraseDups.2 (List.mem_map_of_mem (List.mem_append_right _ hm)),
            fun hv => List.mem_eraseDups.2 (List.mem_filter.2 ⟨List.mem_append_right _ hm, by simpa using hv⟩)⟩

/-- 補助定理: プログラムが作るテーブルを読み終えたとき、外部で確認する文のすべてが、そのノードの前提に載っている。 -/
theorem external_noted {ds : Descriptors} {rs : List Response} {f : Fixed} {D : GoogleSql.Tree.Decls} {moved : List String} {tables : List Schema.Table}
    {x : Mentioned} {d : Done} {cols ex} (h : queryStep sha ds rs f D moved tables x = .ok (.done d cols ex)) (he : x.node.external.isSome = true) :
    ∀ t ∈ externalTexts, t ∈ d.notes := by
  intro t ht
  rw [← externalNotes_of he] at ht
  unfold queryStep at h
  split at h
  · cases h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
    · split at h
      · cases h
      · dsimp only at h
        split at h
        · cases h
        split at h
        · cases h
        · cases h
          exact List.mem_append_right _ ht

/-- No text about a program is one of those that are reported once for the whole pipeline. -/
theorem externalTexts_apart : ∀ t ∈ externalTexts, t ∉ GoogleSql.Tree.environmentPremises := by decide +kernel

/-- 補助定理: 初めの文字が `r` でない文は、`underZone` の記録ではない。長い文の全体を計算しないために、初めの文字だけで決める。 -/
theorem isUnderZone_first {c : Char} {l : List Char} (h : c ≠ 'r') : GoogleSql.Tree.isUnderZone (String.ofList (c :: l)) = false := by
  have hm : GoogleSql.Tree.underZoneMark.toList = 'r' :: GoogleSql.Tree.underZoneMark.toList.tail := by decide +kernel
  rw [GoogleSql.Tree.isUnderZone, hm, String.toList_ofList]
  simp [List.isPrefixOf, Ne.symm h]

set_option maxRecDepth 20000 in
/-- 補助定理: プログラムが作るテーブルについて外部で確認する文は、どれも `underZone` の記録ではない。 -/
theorem externalTexts_shown : ∀ t ∈ externalTexts, GoogleSql.Tree.isUnderZone t = false := by
  have hA : 'A' ≠ 'r' := by decide
  have hT : 'T' ≠ 'r' := by decide
  have hW : 'W' ≠ 'r' := by decide
  intro t ht
  simp only [externalTexts, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact isUnderZone_first hA
  · exact isUnderZone_first hT
  · exact isUnderZone_first hT
  · exact isUnderZone_first hW
  · exact isUnderZone_first hT

theorem Script.read_ends {w : Script} {desk : String → Desk} {ns s ex} (h : w.read desk sha = .ok (.inr (ns, s, ex))) : w.Ends desk ns s := by
  unfold Script.read at h
  obtain ⟨a, h1, h⟩ := bind_ok h
  split at h
  · cases h
  · split at h
    · cases h
    rename_i hf
    split at h
    · cases h
    rename_i hr
    split at h
    · cases h
    rename_i hy
    split at h
    · cases h
    · rename_i hl
      split at h
      · cases h
      · rename_i hc
        split at h
        · cases h
        · rename_i hk
          split at h
          · cases h
          · rename_i hu
            split at h
            · cases h
            rename_i hw
            split at h
            · cases h
            rename_i ha
            split at h
            · exact absurd h stopReasons_ne
            · rename_i h2
              split at h
              · cases h
              rename_i hq
              split at h
              · cases h
              rename_i hz
              cases h
              exact ⟨_, _, Desk.jobs_ok h1, h2, Bool.eq_false_iff.2 hl, by simpa using hc, by simpa using hk, hu, by simpa using hr, by simpa using hy, by simpa using hf, by simpa using hw, by simpa using ha, by simpa using hz, by simpa using hq⟩

theorem Script.read_gives {w : Script} {desk : String → Desk} {ns s ex} (h : w.read desk sha = .ok (.inr (ns, s, ex))) : w.Gives desk ns :=
  ⟨s, Script.read_ends h⟩

/-- 意味: 作成の後のテーブル `own` を渡して読んだスクリプトは、対象のテーブルを、同じ列に同じ制限と、同じ既定の丸め方がある形で残す。 -/
theorem Script.Ends.limits {w : Script} {desk : String → Desk} {ns s own} (h : w.Ends desk ns s) (ho : w.own = some own) :
    ∃ t, s.table? w.before.target = some t ∧ t.limited = own.limited ∧ t.even = own.even := by
  obtain ⟨cs, ms, -, -, -, -, hk, -⟩ := h
  unfold Script.keepsLimits at hk
  rw [ho] at hk
  cases ht : s.table? w.before.target with
  | none => rw [ht] at hk; simp at hk
  | some t =>
    rw [ht] at hk
    exact ⟨t, rfl, by simpa using hk⟩

/-- 題名: 対象のテーブルを作るどの文も、分割とクラスタ化の句が挙げる列を、句の受け付ける型で作る

後の文が列を加えたり、型を変えたりする前の、作られたときの列について述べる。

変数:
* `w` — スクリプト
* `desk` — 実行の種類ごとの、読み取りの材料
* `ns` — スクリプトを直した、パイプラインの文の並び
* `s` — 最後の文の後に見えるもの
* `cs` — スクリプトを読んだ文の並び
* `c` — その 1 つ。例: `CREATE OR REPLACE TABLE p.mart.daily …`
* `cols` — その文が作る列
* `l` — 句が挙げる列。例: `made_on`、DATE
* `x` — 作られる列の、名前と型
* `t` — その、値のモデルでの型 -/
theorem Script.Ends.laid {w : Script} {desk : String → Desk} {ns s} (h : w.Ends desk ns s) :
    ∃ cs, Jobs (desk w.path) 0 w.before w.texts cs s ∧ ∀ c ∈ cs, ∀ cols, c.makes? = some (w.before.target, cols) →
      ∀ l ∈ w.layout, ∃ x ∈ cols, ∃ t, x.2.sql? = some t ∧ carries l (x.1, t) = true := by
  obtain ⟨cs, ms, hj, -, -, -, -, hu, -⟩ := h
  refine ⟨cs, hj, fun c hc cols hm l hl => ?_⟩
  have h1 := List.find?_eq_none.1 hu l hl
  refine Classical.byContradiction fun hn => h1 (List.any_eq_true.2 ⟨c, hc, ?_⟩)
  rw [hm]
  simp only [Option.any_some, beq_self_eq_true, Bool.true_and, Bool.not_eq_true']
  refine Bool.eq_false_iff.2 fun ha => hn ?_
  obtain ⟨x, hx, ht⟩ := List.any_eq_true.1 ha
  cases e : x.2.sql? with
  | none => rw [e] at ht; cases ht
  | some t => rw [e] at ht; exact ⟨x, hx, t, e, ht⟩

/-- 意味: ツールが列を比べるスクリプトには、途中のテーブル `t` を作る文が在り、途中のテーブルか対象を作る文は、どれも、作成の後のテーブル `own` と
同じ列を作る。 -/
theorem Script.Ends.columns {w : Script} {desk : String → Desk} {ns s own t types} (h : w.Ends desk ns s) (ho : w.own = some own) (hs : w.staged = some (t, types)) :
    ∃ cs, Jobs (desk w.path) 0 w.before w.texts cs s ∧ (∃ c ∈ cs, ∃ cols, c.makes? = some (t, cols)) ∧
      ∀ c ∈ cs, ∀ m, c.makes? = some m → m.1 = t ∨ m.1 = w.before.target → GoogleSql.Tree.sameColumns types own.cols m.2 = true := by
  obtain ⟨cs, ms, hj, -, -, hk, -⟩ := h
  simp only [Script.keepsColumns, ho, hs, Bool.and_eq_true, List.any_eq_true, List.all_eq_true] at hk
  obtain ⟨⟨c, hc, h1⟩, h2⟩ := hk
  refine ⟨cs, hj, ⟨c, hc, ?_⟩, fun c hc m hm hn => ?_⟩
  · cases hm : c.makes? with
    | none => rw [hm] at h1; simp at h1
    | some m =>
      obtain ⟨a, b⟩ := m
      rw [hm] at h1
      have e : a = t := by simpa using h1
      exact ⟨b, by rw [e]⟩
  · have h3 := h2 c hc
    rw [hm] at h3
    have h4 : (!(m.1 == t || m.1 == w.before.target) || GoogleSql.Tree.sameColumns types own.cols m.2) = true := h3
    have h5 : (m.1 == t || m.1 == w.before.target) = true := by simpa using hn
    rw [h5] at h4
    simpa using h4

/-- 意味: ツールが対象の列を途中で読んで文を書くスクリプトでは、そこまでのジョブ（`k` 個）の後に、対象のテーブルが在り、文を書くのに使った列 `own.cols` と、同じ名前の列を持つ。 -/
theorem Script.Ends.read {w : Script} {desk : String → Desk} {ns s own k} (h : w.Ends desk ns s) (hk : w.asked = some k)
    (ho : w.own.or (s.table? w.before.target) = some own) :
    ∃ cs m t, Jobs (desk w.path) 0 w.before (w.texts.take k) cs m ∧ m.table? w.before.target = some t ∧ GoogleSql.Tree.sameColumns false own.cols t.cols = true := by
  obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := h
  simp only [Script.readsSame, hk, ho, Option.all_some] at h
  split at h
  · rename_i cs m ex hj
    cases ht : m.table? w.before.target with
    | none => rw [ht] at h; cases h
    | some t => rw [ht] at h; exact ⟨cs, m, t, Desk.jobs_ok hj, ht, h⟩
  · cases h

/-- 意味: 分割を複製のジョブで置き換えるスクリプトでは、中間テーブルを作るジョブまで（`k + 1` 個）の後に、対象のテーブル `t` と、複製の元の中間テーブル `f` が在り、同じ列を、同じ型と制限で、同じ順に持つ。対象の分割とクラスタ化は、作成の後のテーブル `own` と同じである。 -/
theorem Script.Ends.copied {w : Script} {desk : String → Desk} {ns s k source own} (h : w.Ends desk ns s) (hk : w.asked = some k) (hs : w.source = some source) (ho : w.own = some own) :
    ∃ cs m t f, Jobs (desk w.path) 0 w.before (w.texts.take (k + 1)) cs m ∧ m.table? w.before.target = some t ∧ m.table? source = some f ∧
      t.cols = f.cols ∧ t.limited = f.limited ∧ t.form = own.form := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := h
  have h := (Bool.and_eq_true_iff.1 h).1
  simp only [Script.copiesColumns, hk, hs, ho, Option.all_some, Option.getD_some] at h
  split at h
  · rename_i cs m ex hj
    obtain ⟨t, ht, h⟩ := (Option.any_eq_true _ _).1 h
    obtain ⟨h, h2⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨f, hf, h⟩ := (Option.any_eq_true _ _).1 h
    rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at h
    exact ⟨cs, m, t, f, Desk.jobs_ok hj, ht, hf, h.1, h.2, of_decide_eq_true h2⟩
  · cases h

/-- 意味: 分割を複製のジョブで置き換えるスクリプトでは、中間テーブルを作るジョブの次のジョブから読んだ文が、分割を置き換える文の決まった形であり、置き換える分割が、対象のテーブルの分割と同じこと。 -/
theorem Script.Ends.copyForm {w : Script} {desk : String → Desk} {ns s k source} (h : w.Ends desk ns s) (hk : w.asked = some k) (hs : w.source = some source) :
    ∃ cs m cs' m' key, Jobs (desk w.path) 0 w.before (w.texts.take (k + 1)) cs m ∧ Jobs (desk w.path) (k + 1) m ((w.texts.drop (k + 1)).take 1) cs' m' ∧
      GoogleSql.Tree.copyForm? (desk w.path).env w.before.target source cs' = some key ∧ ∃ x, m.table? w.before.target = some x ∧ key.divides x = true := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := h
  have h := (Bool.and_eq_true_iff.1 h).2
  simp only [Script.copiesForm, hk, hs, Option.all_some, Option.getD_some] at h
  split at h
  · rename_i hj
    split at h
    · rename_i hj'
      obtain ⟨key, h, h'⟩ := (Option.any_eq_true _ _).1 h
      obtain ⟨x, hx, h'⟩ := (Option.any_eq_true _ _).1 h'
      exact ⟨_, _, _, _, key, Desk.jobs_ok hj, Desk.jobs_ok hj', h, x, hx, h'⟩
    · cases h
  · cases h

theorem convertedAll_columns {node : String} : ∀ {ns : List GoogleSql.Tree.Node} {D : GoogleSql.Tree.Decls} {rs}, convertedAll node D ns = .ok rs →
    rs.length = ns.length ∧ ∀ p ∈ ns.zip rs, p.2.1 = outColumns p.1.stmt
  | [], _, _, h => by cases h; exact ⟨rfl, nofun⟩
  | y :: ns, D, rs, h => by
    unfold convertedAll at h
    split at h
    · exact absurd h stopReasons_ne
    · rename_i cols q hc
      split at h
      · cases h
      · rename_i rest hr
        cases h
        obtain ⟨h1, h2⟩ := convertedAll_columns hr
        refine ⟨congrArg (· + 1) h1, fun p hp => ?_⟩
        rw [List.zip_cons_cons] at hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact outColumns_conv hc
        · exact h2 p hp

theorem parts_columns {node : String} : ∀ {parts : List (GoogleSql.Tree.Decls × List GoogleSql.Tree.Node)} {conv},
    parts.mapM (fun part => convertedAll node part.1 part.2) = .ok conv →
    conv.flatten.length = (parts.flatMap (·.2)).length ∧ ∀ p ∈ (parts.flatMap (·.2)).zip conv.flatten, p.2.1 = outColumns p.1.stmt
  | [], _, h => by cases h; exact ⟨rfl, nofun⟩
  | a :: parts, conv, h => by
    rw [List.mapM_cons] at h
    obtain ⟨rs, h1, h⟩ := bind_ok h
    obtain ⟨rest, h2, h⟩ := bind_ok h
    cases h
    obtain ⟨a1, a2⟩ := convertedAll_columns h1
    obtain ⟨b1, b2⟩ := parts_columns h2
    refine ⟨by simp [a1, b1], fun p hp => ?_⟩
    rw [List.flatMap_cons, List.flatten_cons, List.zip_append a1.symm] at hp
    exact (List.mem_append.1 hp).elim (a2 p) (b2 p)

theorem zip_find {α β : Type} {f : α → Bool} : ∀ {l : List α} {m : List β} {a : α} {b : β}, (l.zip m).find? (f ·.1) = some (a, b) → m.length = l.length →
    l.find? f = some a ∧ (a, b) ∈ l.zip m
  | [], _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, h => by cases h
  | x :: l, y :: m, a, b, h, hl => by
    rw [List.zip_cons_cons, List.find?_cons] at h
    rw [List.find?_cons, List.zip_cons_cons]
    split at h
    · rename_i e
      cases h
      dsimp only at e
      exact ⟨by rw [e], List.mem_cons_self⟩
    · rename_i e
      dsimp only at e
      obtain ⟨h1, h2⟩ := zip_find h (Nat.succ.inj hl)
      exact ⟨by rw [e]; exact h1, List.mem_cons_of_mem _ h2⟩

theorem scripted_done {moved : List String} {tables : List Schema.Table} {x : Mentioned} {source parts notes ex plain fading scopes d cols ex'}
    (h : scripted sha moved tables x source parts notes ex plain fading scopes = .ok (.done d cols ex')) :
    d.raw = x.node ∧ d.sql = x.sql ∧ d.tables = tables ∧ (d.source = source ∧ d.fading = fading) ∧ (∀ t ∈ d.reads, t ∈ tables.map (·.table)) ∧ d.plain = plain ∧
      ∃ y, (parts.flatMap (·.2)).find? (·.name == if source.isUpdate then GoogleSql.Core.after x.node.name else x.node.name) = some y ∧ cols = outColumns y.stmt := by
  unfold scripted at h
  obtain ⟨a, ha, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · cases h
  · rename_i y _ _ hy
    cases h
    obtain ⟨h1, h2⟩ := parts_columns ha
    obtain ⟨h3, h4⟩ := zip_find (f := fun z : GoogleSql.Tree.Node => z.name == _) hy h1
    exact ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, fun t ht => (List.mem_filter.1 ht).1, rfl, y, h3, h2 _ h4⟩

theorem ownColumns_of {n : String} {source : GoogleSql.Tree.Stage} {cols} (h : ∃ y, (source.every n).find? (·.name == if source.isUpdate then GoogleSql.Core.after n else n) = some y ∧ cols = outColumns y.stmt) :
    cols = ownColumns n source := by
  obtain ⟨y, h1, rfl⟩ := h
  unfold ownColumns; rw [h1]; rfl

theorem map_ok {α β : Type} {m : M α} {f : α → β} {b : β} (h : m.map f = .ok b) : ∃ a, m = .ok a ∧ f a = b := by
  cases m with
  | error _ => cases h
  | ok a => cases h; exact ⟨a, rfl, rfl⟩

theorem bind_ok_iff {α β : Type} {m : M α} {f : α → M β} {b : β} : (m >>= f) = .ok b ↔ ∃ a, m = .ok a ∧ f a = .ok b :=
  ⟨bind_ok, fun ⟨_, h1, h2⟩ => by rw [h1]; exact h2⟩

/-- 意味: `refreshScripts` が返すもの。許されなければ空。許されれば、全件更新の文字列 `ts` を、1 度読むか、最初に自分のテーブルを `CREATE TABLE IF NOT EXISTS` で作るなら、テーブルが無いときと在るときに分けて読む。 -/
theorem refreshScripts_ok {desk : String → Desk} {n : RawNode} {start : Start} {own : GoogleSql.Tree.ScopeTable} {creation columns : List String} {inc : Adapter.RawIncremental}
    {l : List Script} (h : refreshScripts desk n start own creation columns inc = .ok l) :
    (inc.fullRefresh ≠ .allowed ∧ l = []) ∨ (inc.fullRefresh = .allowed ∧ ∃ ts split, jobsOf n columns .refresh = .ok ts ∧
      (desk (if ts = creation then "create" else "refresh")).parts n start.there ts = .ok split ∧
      l = if split then [freshScript n start own creation ts, rebuildScript n start own ts] else [refreshScript n start own creation ts]) := by
  unfold refreshScripts at h
  split at h
  · rename_i ha
    obtain ⟨ts, h1, h⟩ := bind_ok h
    obtain ⟨split, h2, h⟩ := bind_ok h
    refine .inr ⟨ha, ts, split, h1, h2, ?_⟩
    cases split <;> cases h <;> rfl
  · rename_i ha
    cases h; exact .inl ⟨ha, rfl⟩

theorem answered_unique {ds : Descriptors} {rs : List Response} {r : Request} {m m' : Proto.Msg} (h : Answered ds rs r m) (h' : Answered ds rs r m') : m = m' := by
  obtain ⟨a, b, h1, h2, h3⟩ := h
  obtain ⟨a', b', h1', h2', h3'⟩ := h'
  cases h1.symm.trans h1'
  cases h2.symm.trans h2'
  cases h3.symm.trans h3'
  rfl

theorem Items.unique {t : Desk} {j k : Nat} {s : GoogleSql.Tree.Scope} {its cs s'} (h : Items t j k s its cs s') : ∀ {cs2 s2}, Items t j k s its cs2 s2 → s' = s2 := by
  induction h with
  | nil => intro _ _ h; cases h; rfl
  | cons h1 h2 h3 _ ih =>
    intro _ _ h
    cases h with
    | cons a1 a2 a3 a4 =>
      cases h1.symm.trans a1
      cases answered_unique h2 a2
      cases h3.symm.trans a3
      exact ih a4

theorem Jobs.unique {t : Desk} {j : Nat} {s : GoogleSql.Tree.Scope} {texts cs s'} (h : Jobs t j s texts cs s') : ∀ {cs2 s2}, Jobs t j s texts cs2 s2 → cs = cs2 ∧ s' = s2 := by
  have items : ∀ {j k s its cs s'}, Items t j k s its cs s' → ∀ {cs2 s2}, Items t j k s its cs2 s2 → cs = cs2 := by
    intro j k s its cs s' h
    induction h with
    | nil => intro _ _ h; cases h; rfl
    | cons h1 h2 h3 _ ih =>
      intro _ _ h
      cases h with
      | cons a1 a2 a3 a4 =>
        cases h1.symm.trans a1
        cases answered_unique h2 a2
        cases h3.symm.trans a3
        rw [ih a4]
  induction h with
  | nil => intro _ _ h; cases h; exact ⟨rfl, rfl⟩
  | cons h1 h2 h3 h4 _ ih =>
    intro _ _ h
    cases h with
    | cons a1 a2 a3 a4 a5 =>
      cases h1.symm.trans a1
      cases answered_unique h2 a2
      cases h3.symm.trans a3
      cases h4.unique a4
      obtain ⟨e1, e2⟩ := ih a5
      exact ⟨by rw [items h4 a4, e1], e2⟩

theorem Script.read_same {w : Script} {desk : String → Desk} {ns s ex} (h : w.read desk sha = .ok (.inr (ns, s, ex))) :
    ∃ cs ex', (desk w.path).jobs 0 w.before w.texts = .ok (.read cs s ex') := by
  unfold Script.read at h
  obtain ⟨a, h1, h⟩ := bind_ok h
  cases a with
  | wait => cases h
  | read cs s1 ex1 =>
    refine ⟨cs, ex1, ?_⟩
    dsimp only at h
    repeat' split at h
    all_goals first | (cases h; exact h1) | exact absurd h stopReasons_ne | cases h

theorem Desk.parts_ok {t : Desk} {n : RawNode} {there : GoogleSql.Tree.Surroundings} {texts : List String} {b : Bool} {cs s ex}
    (h : t.parts n there texts = .ok b) (hj : t.jobs 0 (.start n.name none there) texts = .ok (.read cs s ex)) : b = true ↔ FindsOld n.name cs := by
  unfold Desk.parts at h
  rw [hj] at h
  cases h; exact keepsFirst_iff

theorem Desk.parts_true {t : Desk} {n : RawNode} {there : GoogleSql.Tree.Surroundings} {texts : List String}
    (h : t.parts n there texts = .ok true) : ∃ cs s, Jobs t 0 (.start n.name none there) texts cs s ∧ FindsOld n.name cs := by
  unfold Desk.parts at h
  obtain ⟨a, h1, h⟩ := bind_ok h
  split at h
  · cases h
  · exact ⟨_, _, Desk.jobs_ok h1, keepsFirst_iff.1 (Except.ok.inj h)⟩

/-- What was read of an update and of its full refresh, script by script. -/
theorem read_scripts {desk : String → Desk} {u : Script} {l : List Script} {read : List (List Request ⊕ List GoogleSql.Tree.Node × GoogleSql.Tree.Scope × List Exchange)}
    (h : (u :: l).mapM (·.read desk sha) = .ok read) : ∃ a b, read = a :: b ∧ u.read desk sha = .ok a ∧ l.mapM (·.read desk sha) = .ok b := by
  simp only [List.mapM_cons, bind_ok_iff] at h
  obtain ⟨a, h1, b, h2, h3⟩ := h
  cases h3
  exact ⟨a, b, rfl, h1, h2⟩

theorem updateStep_done {desk : String → Desk} {D : GoogleSql.Tree.Decls} {moved : List String} {ages : List Schema.Table} {x : Mentioned} {creation : List String}
    {inc : Adapter.RawIncremental} {tables : List Schema.Table} {d : Done} {cols ex} (ht : (desk "").tables = tables) (hi : x.node.incremental = some inc)
    (hc : jobsOf x.node [] .create = .ok creation)
    (h : updateStep sha desk D moved x (startOf x.node moved tables) creation inc = .ok (.done d cols ex)) :
    d.raw = x.node ∧ d.sql = x.sql ∧ d.tables = tables ∧ OriginWith false desk ages tables moved x.node x.sql d.fading d.source ∧ (∀ t ∈ d.reads, t ∈ tables.map (·.table)) ∧
      cols = ownColumns x.node.name d.source ∧ PlainPlan false desk D tables moved x.node x.sql d.source d.plain := by
  have hqo : queryOnly x.node = false := by simp [queryOnly, hi]
  unfold updateStep at h
  dsimp only at h
  rw [ht] at h
  obtain ⟨a, h1, h⟩ := bind_ok h
  split at h
  · cases h
  · rename_i c s ex0
    split at h
    · cases h
    · rename_i own ho
      split at h
      · obtain ⟨_, h, -⟩ := bind_ok h
        cases h
      rename_i hm
      replace hm : madeAs x.node.name own c = true := by simpa using hm
      obtain ⟨texts, h2, h⟩ := bind_ok h
      obtain ⟨refresh, h3, h⟩ := bind_ok h
      obtain ⟨read, h4, h⟩ := bind_ok h
      obtain ⟨_, -, h⟩ := bind_ok h
      obtain ⟨a1, b1, rfl, h5, h6⟩ := read_scripts h4
      have origin {u : List GoogleSql.Tree.Node} {r w : Option (List GoogleSql.Tree.Node)} (he : cols = ownColumns x.node.name d.source) (e6 : d.plain = none) (e4 : d.source = .update c u r w)
          (e8 : d.fading = []) (ho : OriginWith false desk ages tables moved x.node x.sql [] (.update c u r w)) : OriginWith false desk ages tables moved x.node x.sql d.fading d.source ∧
            cols = ownColumns x.node.name d.source ∧ PlainPlan false desk D tables moved x.node x.sql d.source d.plain :=
        ⟨e4 ▸ e8 ▸ ho, he, e6 ▸ .other hqo fun _ => by rw [hi]; rfl⟩
      split at h
      · cases h
      · split at h
        · -- no full refresh
          rename_i e
          obtain ⟨e1, e2, e3, ⟨e4, e8⟩, e5, e6, e7⟩ := scripted_done h
          obtain ⟨o1, o2, o3⟩ := origin (e4 ▸ ownColumns_of (by simpa [GoogleSql.Tree.Stage.every, GoogleSql.Tree.everyCase] using e7)) e6 e4 e8 (by
            cases e
            rcases refreshScripts_ok h3 with ⟨ha, rfl⟩ | ⟨ha, ts, split, h8, -, rfl⟩
            · exact .update hi hc (Script.read_ends h1) ho hm h2 (Script.read_gives h5) rfl nofun (fun h => absurd h ha) nofun
            · cases split
              · obtain ⟨_, _, e, -⟩ := read_scripts h6; cases e
              · obtain ⟨_, _, e, -⟩ := read_scripts h6; cases e)
          exact ⟨e1, e2, e3, o1, e5, o2, o3⟩
        · rename_i e
          obtain ⟨e1, e2, e3, ⟨e4, e8⟩, e5, e6, e7⟩ := scripted_done h
          obtain ⟨o1, o2, o3⟩ := origin (e4 ▸ ownColumns_of (by simpa [GoogleSql.Tree.Stage.every, GoogleSql.Tree.everyCase] using e7)) e6 e4 e8 (by
            cases e
            rcases refreshScripts_ok h3 with ⟨ha, rfl⟩ | ⟨ha, ts, split, h8, h11, rfl⟩
            · cases h6
            · cases split
              · obtain ⟨_, _, e, h9, -⟩ := read_scripts h6
                cases e
                obtain ⟨_, _, k1⟩ := Script.read_same h9
                exact .update hi hc (Script.read_ends h1) ho hm h2 (Script.read_gives h5) rfl (fun _ e => by
                  cases e
                  exact ⟨ha, ts, h8, Script.read_gives h9, fun ⟨_, _, k2, k3⟩ => nomatch (Desk.parts_ok h11 k1).2 ((k2.unique (Desk.jobs_ok k1)).1 ▸ k3)⟩) (fun _ => rfl) nofun
              · obtain ⟨_, _, e, -, h7⟩ := read_scripts h6
                cases e
                obtain ⟨_, _, e, -⟩ := read_scripts h7; cases e)
          exact ⟨e1, e2, e3, o1, e5, o2, o3⟩
        · rename_i e
          split at h
          · cases h
          obtain ⟨e1, e2, e3, ⟨e4, e8⟩, e5, e6, e7⟩ := scripted_done h
          obtain ⟨o1, o2, o3⟩ := origin (e4 ▸ ownColumns_of (by simpa [GoogleSql.Tree.Stage.every, GoogleSql.Tree.everyCase] using e7)) e6 e4 e8 (by
            cases e
            rcases refreshScripts_ok h3 with ⟨ha, rfl⟩ | ⟨ha, ts, split, h8, h11, rfl⟩
            · cases h6
            · cases split
              · obtain ⟨_, _, e, -, h7⟩ := read_scripts h6
                cases e; cases h7
              · obtain ⟨_, _, e, h9, h7⟩ := read_scripts h6
                cases e
                obtain ⟨_, _, e, h10, -⟩ := read_scripts h7
                cases e
                exact .update hi hc (Script.read_ends h1) ho hm h2 (Script.read_gives h5) rfl (fun _ e => by cases e; exact ⟨ha, ts, h8, Script.read_gives h9, Script.read_gives h10, Desk.parts_true h11⟩) (fun _ => rfl) (fun _ => rfl))
          exact ⟨e1, e2, e3, o1, e5, o2, o3⟩
        · cases h

theorem lastingPlan_ok {desk : String → Desk} {D : GoogleSql.Tree.Decls} {tables : List Schema.Table} {n : RawNode} {start : Start} {texts : List String} {q : GoogleSql.Core.Rel}
    (h : lastingPlan sha desk D tables n start texts = .ok (.inr q)) :
    ∃ c' cols q', (tableScript { n with expires := .never } start texts).Gives (fun path => { desk path with tables := tables.map fun t => { t with expires := .never } }) [c'] ∧
      c'.stmt.conv D = .ok (cols, q') ∧ some q = some q' := by
  unfold lastingPlan at h
  obtain ⟨a, h1, h⟩ := bind_ok h
  split at h
  · cases h
  · rename_i c _ _
    split at h
    · rename_i cols q' hc
      cases h
      exact ⟨c, cols, _, Script.read_gives h1, hc, rfl⟩
    · exact absurd h stopReasons_ne
  · cases h

theorem viewStep_done {desk : String → Desk} {D : GoogleSql.Tree.Decls} {moved : List String} {ages : List Schema.Table} {x : Mentioned} {tables : List Schema.Table} {d : Done} {cols ex}
    (hq : queryOnly x.node = false) (hv : x.node.kind.computed = true) (hi : x.node.incremental = none)
    (h : viewStep sha desk D moved tables x (startOf x.node moved tables) = .ok (.done d cols ex)) :
    d.raw = x.node ∧ d.sql = x.sql ∧ d.tables = tables ∧ OriginWith false desk ages tables moved x.node x.sql d.fading d.source ∧ (∀ t ∈ d.reads, t ∈ tables.map (·.table)) ∧
      cols = ownColumns x.node.name d.source ∧ PlainPlan false desk D tables moved x.node x.sql d.source d.plain := by
  unfold viewStep at h
  obtain ⟨texts, hc, h⟩ := bind_ok h
  obtain ⟨a, h1, h⟩ := bind_ok h
  split at h
  · cases h
  · rename_i s _
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · rename_i c
          obtain ⟨_, -, h⟩ := bind_ok h
          obtain ⟨n1, e1, plain, h, hp1, hp2⟩ : ∃ n1 e1 plain, scripted sha moved tables x (queryStage x.node.kind c.stmt) [(D, [c])] n1 e1 plain [] [s] = .ok (.done d cols ex) ∧
              (rewrites x.node tables c.stmt = false → plain = none) ∧
              (rewrites x.node tables c.stmt = true → ∃ c' cols q, (tableScript { x.node with expires := .never } (startOf x.node moved tables) texts).Gives
                (fun path => { desk path with tables := tables.map fun t => { t with expires := .never } }) [c'] ∧ c'.stmt.conv D = .ok (cols, q) ∧ plain = some q) := by
            split at h
            · rename_i hr
              obtain ⟨_, hl, h⟩ := bind_ok h
              split at h
              · cases h
              · exact ⟨_, _, _, h, fun e => absurd (hr.symm.trans e) nofun, fun _ => lastingPlan_ok hl⟩
            · rename_i hr
              exact ⟨_, _, _, h, fun _ => rfl, fun e => absurd e hr⟩
          obtain ⟨e1, e2, e3, ⟨e4, e8⟩, e5, e6, y, hy, e7⟩ := scripted_done h
          have hy : y = c := by
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.find?_cons, List.find?_nil] at hy
            split at hy
            · exact (Option.some.inj hy).symm
            · cases hy
          refine ⟨e1, e2, e3, ?_, e5, ?_, ?_⟩ <;> rw [e4]
          · rw [e8]; exact .view (snap := false) hq hv hi ⟨texts, c, hc, Script.read_gives h1, rfl⟩
          · rw [ownColumns_stage, e7, hy]
          · exact .view (snap := false) hq hv hi hc (Script.read_gives h1) (e6 ▸ hp1) (e6 ▸ hp2)
        · cases h

theorem operated_done {D : GoogleSql.Tree.Decls} {moved : List String} {tables : List Schema.Table} {x : Mentioned} {ns outs notes ex fading scopes d cols ex'}
    (h : operated sha D moved tables x ns outs notes ex fading scopes = .ok (.done d cols ex')) :
    d.raw = x.node ∧ d.sql = x.sql ∧ d.tables = tables ∧ (d.source = .script ns outs ∧ d.fading = fading) ∧ (∀ t ∈ d.reads, t ∈ tables.map (·.table)) ∧ d.plain = none ∧
      cols = ownColumns x.node.name (.script ns outs) := by
  unfold operated at h
  obtain ⟨a, -, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
      refine ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, fun t ht => (List.mem_filter.1 ht).1, rfl, ?_⟩
      unfold GoogleSql.Tree.Stage.columnsOf ownColumns GoogleSql.Tree.Stage.every
      simp only [GoogleSql.Tree.Stage.isUpdate, Bool.false_eq_true, ite_false]
      cases ns.find? (·.name == x.node.name) <;> rfl

theorem keptStep_done {desk : String → Desk} {D : GoogleSql.Tree.Decls} {moved : List String} {ages : List Schema.Table} {x : Mentioned} {tables : List Schema.Table}
    {texts fading : List String} {d : Done} {cols ex} (hq : queryOnly x.node = false) (hv : x.node.kind.computed = false) (hv' : x.node.kind = .operation ∧ (∃ cs s0, Jobs (desk "create") 0 (.start x.node.name none (startOf x.node moved tables).there) texts cs s0 ∧ fading = s0.fading) ∨ fading = []) (hi : x.node.incremental = none)
    (hc : jobsOf x.node [] .create = .ok texts) (hw : KeepsOwn desk tables x.node texts)
    (h : keptStep sha desk D moved tables x (startOf x.node moved tables) texts fading = .ok (.done d cols ex)) :
    d.raw = x.node ∧ d.sql = x.sql ∧ d.tables = tables ∧ OriginWith false desk ages tables moved x.node x.sql d.fading d.source ∧ (∀ t ∈ d.reads, t ∈ tables.map (·.table)) ∧
      cols = ownColumns x.node.name d.source ∧ PlainPlan false desk D tables moved x.node x.sql d.source d.plain := by
  unfold keptStep at h
  dsimp only at h
  obtain ⟨a, h1, h⟩ := bind_ok h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i own ho
      split at h
      · rename_i hm
        obtain ⟨b, h2, h⟩ := bind_ok h
        split at h
        · cases h
        · obtain ⟨_, -, h⟩ := bind_ok h
          split at h
          · cases h
          · rename_i hf
            split at h
            · cases h
            split at h
            · cases h
            · obtain ⟨e1, e2, e3, ⟨e4, e8⟩, e5, e6, e7⟩ := scripted_done h
              exact ⟨e1, e2, e3, e4 ▸ e8 ▸ .keeps hq hv hv' hi hc (Script.read_ends h1) ho hm (Script.read_ends h2) (by simpa [or_imp, forall_and] using hf) hw, e5,
                e4 ▸ ownColumns_of (by simpa [GoogleSql.Tree.Stage.every, GoogleSql.Tree.everyCase] using e7), e6 ▸ .other hq fun h => by rw [hv] at h; cases h⟩
      · cases h

theorem operationStep_done {desk : String → Desk} {D : GoogleSql.Tree.Decls} {moved : List String} {a : Around} {x : Mentioned} {tables : List Schema.Table}
    {texts : List String} {d : Done} {cols ex} (hq : queryOnly x.node = false) (hv : x.node.kind = .operation) (hi : x.node.incremental = none)
    (hc : jobsOf x.node [] .create = .ok texts)
    (h : operationStep sha desk D moved a tables x (startOf x.node moved tables) texts = .ok (.done d cols ex)) :
    d.raw = x.node ∧ d.sql = x.sql ∧ d.tables = tables ∧ OriginWith false desk a.ages tables moved x.node x.sql d.fading d.source ∧ (∀ t ∈ d.reads, t ∈ tables.map (·.table)) ∧
      cols = ownColumns x.node.name d.source ∧ PlainPlan false desk D tables moved x.node x.sql d.source d.plain := by
  unfold operationStep at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨a1, h1, h⟩ := bind_ok h
    split at h
    · cases h
    · split at h
      · cases h
      rename_i hb
      split at h
      · cases h
      · split at h
        · rename_i hw
          split at h
          · split at h
            · cases h
            · exact keptStep_done hq (by rw [hv]; rfl) (.inl ⟨hv, _, _, Desk.jobs_ok h1, rfl⟩) hi hc ⟨_, _, Desk.jobs_ok h1, parted_iff.1 (by unfold parted; rw [ite_eq_left hv]; exact hw)⟩ h
          · cases h
        · rename_i hw
          split at h
          · exact absurd h stopReasons_ne
          · rename_i h2
            split at h
            · cases h
            · rename_i h3
              split at h
              · cases h
              rename_i h4
              obtain ⟨_, -, h⟩ := bind_ok h
              obtain ⟨e1, e2, e3, ⟨e4, e8⟩, e5, e6, e7⟩ := operated_done h
              refine ⟨e1, e2, e3, ?_, e5, e4 ▸ e7, e6 ▸ .other hq fun h => by rw [hv] at h; cases h⟩
              rw [e4, e8]
              exact .operation hq hv hi hc (Desk.jobs_ok h1) h2 (by simpa using h4) (leftFault_none h3) (by simp only [Bool.not_eq_true', Bool.not_eq_false] at hb; exact hb) (fun w hw =>
                (Decidable.em (some w = ownName? x.node)).imp_right fun e => List.mem_filter.2 ⟨hw, by simpa using e⟩) (not_meetsOld.1 (by unfold parted; rw [ite_eq_left hv]; simpa using hw))

theorem tableStage_origin {snap : Bool} {desk : String → Desk} {ages tables : List Schema.Table} {moved : List String} {n : RawNode} {sql : String} {texts ns}
    (hq : queryOnly n = false) (hk : n.kind.computed = false) (hi : n.incremental = none) (hj : jobsOf n [] .create = .ok texts)
    (hg : (tableScript n (startOf n moved tables) texts).Gives desk ns) (ho : n.kind ≠ .operation) (hm : ¬ KeepsOwn desk tables n texts) :
    OriginWith snap desk ages tables moved n sql [] (tableStage n tables ns) := by
  rcases tableStage_cases n tables ns with e | ⟨s, rfl, e⟩ <;> rw [e]
  · exact .script hq hk hi hj hg ho hm
  · exact .only hq hk hi hj hg ho hm

theorem scriptStep_done {ds : Descriptors} {rs : List Response} {cs : List ContractDecl} {a : Around} {D : GoogleSql.Tree.Decls} {moved : List String} {tables : List Schema.Table}
    {x : Mentioned} {d : Done} {cols ex} (hq : queryOnly x.node = false) (h : scriptStep sha ds rs cs a D moved tables x = .ok (.done d cols ex)) :
    d.raw = x.node ∧ d.sql = x.sql ∧ d.tables = tables ∧
      OriginWith false (deskOf ds rs cs D.env tables x.node) a.ages tables moved x.node x.sql d.fading d.source ∧ (∀ t ∈ d.reads, t ∈ tables.map (·.table)) ∧
      cols = ownColumns x.node.name d.source ∧ PlainPlan false (deskOf ds rs cs D.env tables x.node) D tables moved x.node x.sql d.source d.plain := by
  unfold scriptStep at h
  dsimp only at h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨creation, hc, h⟩ := bind_ok h
  split at h
  · rename_i inc hi
    exact updateStep_done rfl hi hc h
  · rename_i hi
    split at h
    · rename_i hv
      exact operationStep_done hq (by simpa using hv) hi hc h
    · rename_i ho
      split at h
      · rename_i hv
        exact viewStep_done hq (by simpa using hv) hi h
      · rename_i hv
        obtain ⟨split, h0, h⟩ := bind_ok h
        split at h
        · rename_i hs
          subst hs
          obtain ⟨_, _, k2, k3⟩ := Desk.parts_true h0
          exact keptStep_done hq (by simpa using hv) (.inr rfl) hi hc ⟨_, _, k2, by simpa using hv, fun e => absurd e (by simpa using ho), k3⟩ h
        rename_i hs
        obtain ⟨a, h1, h⟩ := bind_ok h
        split at h
        · cases h
        · obtain ⟨_, -, h⟩ := bind_ok h
          obtain ⟨e1, e2, e3, ⟨e4, e8⟩, e5, e6, e7⟩ := scripted_done h
          refine ⟨e1, e2, e3, e4 ▸ e8 ▸ tableStage_origin hq (by simpa using hv) hi hc (Script.read_gives h1) (by simpa using ho) (fun ⟨_, _, k2, _, _, k3⟩ => by
            obtain ⟨_, _, k1⟩ := Script.read_same h1
            exact hs ((Desk.parts_ok h0 k1).2 ((k2.unique (Desk.jobs_ok k1)).1 ▸ k3))), e5, ?_, e6 ▸ .other hq fun h => absurd h (by simpa using hv)⟩
          rw [e4]
          refine ownColumns_of ?_
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at e7
          rename_i ns _ _ _ _
          rcases tableStage_cases x.node tables ns with e | ⟨s, rfl, e⟩ <;> rw [e] at e7 ⊢ <;> exact e7

theorem next_facts {p : Progress} {l : Looked} : (p.next l).decls.env = p.decls.env ∧
    ((p.next l).done = p.done ∨ ∃ d cols ex, l = .done d cols ex ∧ (p.next l).done = p.done ++ [d]) := by
  cases l with
  | wait rs => exact ⟨rfl, .inl rfl⟩
  | done d cols ex =>
    refine ⟨?_, .inr ⟨d, cols, ex, rfl, rfl⟩⟩
    simp only [Progress.next, seen]
    split
    · rw [env_add, env_add, wrote_env]
    · rw [env_add, wrote_env]

theorem next_keeps {p : Progress} {l : Looked} {t : Schema.Table} (h : Keeping p.tables t) : Keeping (p.next l).tables t := by
  cases l with
  | wait rs => exact h
  | done d cols ex => exact tablesAfter_keeps h d cols

theorem nodeStep_keeps {ds : Descriptors} {rs : List Response} {f : Fixed} {g : Graph} {p p' : Progress} {x : Mentioned}
    (h : nodeStep sha ds rs f g p x = .ok p') {t : Schema.Table} (hk : Keeping p.tables t) : Keeping p'.tables t := by
  unfold nodeStep at h
  dsimp only at h
  split at h
  · cases h; exact hk
  · obtain ⟨l, -, rfl⟩ := map_ok h
    exact next_keeps hk

theorem found_keeps {ts : List Schema.Table} {deps : List String} {t u : Schema.Table} (hk : Keeping ts t) (hu : u ∈ deps.filterMap (foundTable ts))
    (hn : u.table = t.table) : u.expires = t.expires ∨ u.expires = .anyRow := by
  obtain ⟨d, -, hd⟩ := List.mem_filterMap.1 hu
  unfold foundTable at hd
  split at hd
  · rename_i v hv
    split at hd <;> cases hd
    have e : u.table = d := by simpa using List.find?_some hv
    obtain ⟨w, hw, he⟩ := hk
    rw [← hn, e, hv] at hw
    cases hw; exact he
  · cases hd

theorem found_found {ts : List Schema.Table} {deps : List String} {t : Schema.Table} (h : t ∈ deps.filterMap (foundTable ts)) : foundTable ts t.table = some t := by
  obtain ⟨d, -, hd⟩ := List.mem_filterMap.1 h
  have hn : t.table = d := by
    unfold foundTable at hd
    split at hd
    · rename_i v hv
      split at hd <;> cases hd
      simpa using List.find?_some hv
    · cases hd
  rw [hn]; exact hd

theorem found_sole {ts : List Schema.Table} {deps : List String} : Sole (deps.filterMap (foundTable ts)) := by
  have key : ∀ u ∈ deps.filterMap (foundTable ts), ts.find? (·.table = u.table) = some u := fun u hu => by
    obtain ⟨d, -, hd⟩ := List.mem_filterMap.1 hu
    unfold foundTable at hd
    split at hd
    · rename_i v hv
      split at hd <;> cases hd
      have e : u.table = d := by simpa using List.find?_some hv
      rw [e]; exact hv
    · cases hd
  intro t ht u hu e
  have := key t ht
  rw [e, key u hu] at this
  exact (Option.some.inj this).symm

theorem nodeStep_facts {ds : Descriptors} {rs : List Response} {f : Fixed} {g : Graph} {p p' : Progress} {x : Mentioned}
    (hk : (∀ t ∈ f.static.sources, Keeping p.tables t) ∧ p.Tracks f) (h : nodeStep sha ds rs f g p x = .ok p') :
    p'.Tracks f ∧ p'.decls.env = p.decls.env ∧ (p'.done = p.done ∨ ∃ d, p'.done = p.done ++ [d] ∧ NodeFacts false ds rs f p.decls.env g p.done x d) := by
  obtain ⟨hk, hp⟩ := hk
  unfold nodeStep at h
  dsimp only at h
  generalize hdp : (if queryOnly x.node then _ else _ : List String) = deps at h
  split at h
  · cases h; exact ⟨hp, rfl, .inl rfl⟩
  · obtain ⟨l, hl, rfl⟩ := map_ok h
    obtain ⟨he, hd⟩ := next_facts (p := p) (l := l)
    refine ⟨hp.next fun d cols ex e => ?_, he, hd.imp id ?_⟩
    · subst e
      cases hq : queryOnly x.node with
      | true =>
        rw [hq, ite_eq_left rfl] at hl
        obtain ⟨e1, -, -, -, -, e6, -⟩ := queryStep_done hq hl
        rw [e1]; exact e6
      | false =>
        rw [hq, ite_eq_right (by decide), namingLate_ok] at hl
        obtain ⟨e1, -, -, -, -, e6, -⟩ := scriptStep_done hq hl
        rw [e1]; exact e6
    rintro ⟨d, cols, ex, rfl, hd⟩
    have hw : ∀ t ∈ deps.filterMap (foundTable p.tables), foundTable p.tables t.table = some t := fun t ht => found_found ht
    have ht : ∀ t ∈ (deps.filterMap (foundTable p.tables)).map (·.table), t ∈ x.node.declaredDeps ∧ t ∉ f.external := by
      intro t ht
      have := found_tables ht
      rw [← hdp] at this
      split at this
      · have := (List.mem_filter.1 (List.mem_filter.1 this).1); simpa using this
      · have := List.mem_filter.1 this; simpa using this
    have ha := fun t ht u hu => found_keeps (deps := deps) (u := u) (hk t ht) hu
    have hs : Sole (deps.filterMap (foundTable p.tables)) := found_sole
    generalize deps.filterMap (foundTable p.tables) = ts at hl ht ha hs hw
    have key : d.raw = x.node ∧ d.sql = x.sql ∧ d.tables = ts ∧ OriginWith false (deskOf ds rs f.contracts p.decls.env ts x.node) f.ages ts p.moved x.node x.sql d.fading d.source ∧
        (∀ t ∈ d.reads, t ∈ ts.map (·.table)) ∧ cols = ownColumns x.node.name d.source ∧
        PlainPlan false (deskOf ds rs f.contracts p.decls.env ts x.node) p.decls ts p.moved x.node x.sql d.source d.plain := by
      cases hq : queryOnly x.node with
      | true => rw [hq, ite_eq_left rfl] at hl; exact queryStep_done hq hl
      | false => rw [hq, ite_eq_right (by decide), namingLate_ok] at hl; exact scriptStep_done hq hl
    have hn : queryOnly x.node = true → p.moved = [] → loses x.node ts = false → ∀ s, d.source = .single false s →
        ∀ m ∈ s.scan.mentions, GoogleSql.Tree.current m ∈ d.reads ∧ (GoogleSql.Tree.current m ≠ m → m ∈ d.versions) := by
      intro hq hm hlo s hs
      rw [hq, ite_eq_left rfl, hm] at hl
      exact queryStep_named hl hlo hs
    have hno : queryOnly x.node = true → Noted false ds rs f.contracts p.decls.env p.decls.blind ts p.moved x.node x.sql d.source d.notes := fun hq => by
      rw [hq, ite_eq_left rfl] at hl; exact queryStep_environment hl
    obtain ⟨e1, e2, e3, e4, e5, -, e7⟩ := key
    exact ⟨d, hd, e1, e2, e3 ▸ ht, by rw [e3, ← hp.tables]; exact hw, by rw [e1, e2, e3, ← hp.moved]; exact e4, by rw [e1, e2, e3, ← hp.moved, ← hp.decls]; exact e7, e3 ▸ e5, e3 ▸ ha, e3 ▸ hs,
      fun _ => by rw [e1, e3, ← hp.moved]; exact hn, by rw [e1, e2, e3, ← hp.moved, ← hp.decls]; exact hno⟩

theorem nodeStep_round {ds : Descriptors} {rs : List Response} {f : Fixed} {g : Graph} {p p' : Progress} {x : Mentioned}
    (hk : (∀ t ∈ f.static.sources, Keeping p.tables t) ∧ p.Tracks f) (h : nodeStep sha ds rs f g p x = .ok p') :
    ((∀ t ∈ f.static.sources, Keeping p'.tables t) ∧ p'.Tracks f) ∧ p'.decls.env = p.decls.env ∧
      (p'.done = p.done ∨ ∃ d, p'.done = p.done ++ [d] ∧ d.raw = x.node ∧ NodeFacts false ds rs f p.decls.env g p.done x d) := by
  obtain ⟨h1, h2, h3⟩ := nodeStep_facts hk h
  exact ⟨⟨fun t ht => nodeStep_keeps h (hk.1 t ht), h1⟩, h2, h3.imp id fun ⟨d, h1, h2⟩ => ⟨d, h1, h2.raw, h2⟩⟩

theorem FixedFacts.started {f : Fixed} (h : FixedFacts sha i f) :
    (∀ t ∈ f.static.sources, Keeping (Progress.mk (treeDecls f.static.sources f.contracts) f.static.sources [] [] [] []).tables t) ∧
      (Progress.mk (treeDecls f.static.sources f.contracts) f.static.sources [] [] [] []).Tracks f :=
  ⟨fun t ht => ⟨t, h.find ht, .inl rfl⟩, .start f⟩

theorem rounds_of {F : Progress → Mentioned → M Progress} {P : GoogleSql.Tree.Env → List Done → Mentioned → Done → Prop} {I : Progress → Prop}
    (hF : ∀ {p p' x}, I p → F p x = .ok p' → I p' ∧ p'.decls.env = p.decls.env ∧
      (p'.done = p.done ∨ ∃ d, p'.done = p.done ++ [d] ∧ d.raw = x.node ∧ P p.decls.env p.done x d)) :
    ∀ (l : List Mentioned) (p r : Progress), I p → l.foldlM F p = .ok r →
    ∃ added, r.done = p.done ++ added ∧ (added.map (·.raw.name)).Sublist (l.map (·.node.name)) ∧
      ∀ k d, added[k]? = some d → ∃ x ∈ l, P p.decls.env (p.done ++ added.take k) x d
  | [], p, r, _, h => by
    cases h
    exact ⟨[], (List.append_nil _).symm, .slnil, fun _ _ h => by simp at h⟩
  | x :: l, p, r, hi, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨p', hp, h⟩ := bind_ok h
    obtain ⟨hi', he, hp⟩ := hF hi hp
    obtain ⟨added, hd, hs, hf⟩ := rounds_of hF l p' r hi' h
    rw [he] at hf
    have hf : ∀ k d, added[k]? = some d → ∃ y ∈ x :: l, P p.decls.env (p'.done ++ added.take k) y d := fun k d hd =>
      let ⟨y, hy, h⟩ := hf k d hd; ⟨y, List.mem_cons_of_mem _ hy, h⟩
    rcases hp with e | ⟨n, e, hn, hP⟩
    · exact ⟨added, by rw [hd, e], hs.cons _, by rw [e] at hf; exact hf⟩
    · refine ⟨n :: added, by rw [hd, e]; simp, ?_, fun k m hm => ?_⟩
      · simp only [List.map_cons, hn]
        exact hs.cons_cons _
      · cases k with
        | zero => cases hm; exact ⟨x, List.mem_cons_self, by simpa using hP⟩
        | succ k => simpa [e] using hf k m hm

theorem find_mentioned {me : List Mentioned} {x : Mentioned} (h : (me.map (·.node.name)).Nodup) (hx : x ∈ me) :
    me.find? (fun y => y.node.name == x.node.name) = some x := by
  induction me with
  | nil => cases hx
  | cons y ys ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hx with rfl | hx'
    · simp
    · have hne : (y.node.name == x.node.name) = false := by
        simpa using fun he : y.node.name = x.node.name => h.1 (he ▸ List.mem_map.2 ⟨x, hx', rfl⟩)
      rw [List.find?_cons, hne]
      exact ih h.2 hx'

/-! ## The result -/

/-- 意味: 場合 `p` に、文から見える宣言。入力テーブルに、実行の前に在る、状態のテーブルを加えたもの。 -/
def Delivered.caseDecls (d : Delivered) (cs : List ContractDecl) (p : String → GoogleSql.Core.Branch) : GoogleSql.Tree.Decls :=
  { Translate.treeDecls (d.inputs ++ d.present p) cs with contracts := d.contracts.map (·.contract) }

theorem Done.atReading_facts (d : Done) : d.atReading.raw = d.raw ∧ d.atReading.sql = d.sql ∧ d.atReading.tables = d.tables ∧
    d.atReading.calls = d.calls ∧ d.atReading.reads = d.reads := by
  unfold Done.atReading; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Of the finished nodes only the target can change, and only from a view (logical or materialized) to a table. -/
theorem settled_get (t : String) (ds : List Done) : (settled t ds).length = ds.length ∧ (settled t ds).map (·.raw.name) = ds.map (·.raw.name) ∧
    ∀ (k : Nat) (h : k < ds.length) (h' : k < (settled t ds).length), (settled t ds)[k] = ds[k] ∨
      ds[k].raw.name = t ∧ ds[k].source.isRead = true ∧ (settled t ds)[k] = ds[k].atReading := by
  unfold settled
  split
  · refine ⟨by simp, ?_, fun k h h' => ?_⟩
    · rw [List.map_map]
      refine List.map_congr_left fun d _ => ?_
      simp only [Function.comp_apply]
      split
      · rw [d.atReading_facts.1]
      · rfl
    · rw [List.getElem_map]
      split
      · rename_i hn
        cases hv : ds[k].source.isRead with
        | true => exact .inr ⟨hn, rfl, rfl⟩
        | false =>
          left
          unfold Done.atReading
          split
          · rename_i s hs; rw [hs] at hv; cases hv
          · rename_i s hs; rw [hs] at hv; cases hv
          · rfl
      · exact .inl rfl
  · exact ⟨rfl, rfl, fun _ _ _ => .inl rfl⟩

/-- What a view, logical or materialized, becomes when it is read once. -/
theorem Done.atReading_source {d : Done} {k : Dependency.NodeKind} {s : GoogleSql.Tree.Stmt} (h : d.source = stageOf false k s) (hk : k.computed = true) :
    d.atReading.source = stageOf true k s := by
  unfold Done.atReading
  rw [h]
  cases k <;> first | rfl | cases hk

theorem Done.atReading_fading (d : Done) : d.atReading.fading = d.fading := by
  unfold Done.atReading; repeat' split
  all_goals rfl

theorem NodeFacts.atReading {ds : Descriptors} {rs : List Response} {f : Fixed} {env : GoogleSql.Tree.Env} {g : Graph} {before : List Done} {x : Mentioned} {d : Done}
    (h : NodeFacts false ds rs f env g before x d) (hv : d.source.isRead = true) : NodeFacts true ds rs f env g before x d.atReading := by
  obtain ⟨e1, e2, e3, -, e5⟩ := d.atReading_facts
  have e6 : d.atReading.plain = d.plain := by unfold Done.atReading; split <;> rfl
  have ho := h.began
  have hp := h.plain
  refine ⟨e1.trans h.raw, e2.trans h.sql, e3 ▸ h.tables, e3 ▸ h.shown, ?_, ?_, by rw [e5, e3]; exact h.reads, e3 ▸ h.ages, e3 ▸ h.sole, nofun, by
    rw [e1, e2, e3, show d.atReading.notes = d.notes by unfold Done.atReading; split <;> rfl]
    exact fun hq => let ⟨r, m, s, h1, h2, h3, h4, _⟩ := h.noted hq; ⟨r, m, s, h1, h2, h3, h4, nofun⟩⟩
  · rw [e1, e2, e3, show d.atReading.fading = d.fading from d.atReading_fading]
    generalize hs : d.source = s at ho hv
    generalize d.fading = fs at ho
    cases ho with
    | query hq ha hh hc =>
      rw [Done.atReading_source hs (by simpa [stageOf_isRead] using hv)]
      exact .query (snap := true) hq ha hh hc
    | view hq hk hi ho' =>
      rw [Done.atReading_source hs hk]
      exact .view (snap := true) hq hk hi ho'
    | script | only | update | operation | keeps => cases hv
  · rw [e1, e2, e3, e6]
    generalize hs : d.source = s at hp hv
    generalize d.plain = plain at hp
    cases hp with
    | query hq ha hc =>
      rw [Done.atReading_source hs (by simpa [stageOf_isRead] using hv)]
      exact .query (snap := true) hq ha hc
    | view hq hk hi h4 h5 h6 h7 =>
      rw [Done.atReading_source hs hk]
      exact .view (snap := true) hq hk hi h4 h5 h6 h7
    | other hq hk => exact .other hq hk

/-- The target becoming a table changes nothing that a node was read with. -/
theorem NodeFacts.settled {snap : Bool} {ds : Descriptors} {rs : List Response} {f : Fixed} {env : GoogleSql.Tree.Env} {g : Graph} {done : List Done} {k : Nat} {x : Mentioned} {d : Done}
    (h : NodeFacts snap ds rs f env g (done.take k) x d) (t : String) : NodeFacts snap ds rs f env g ((Translate.settled t done).take k) x d := by
  obtain ⟨h1, h2, h3⟩ := settled_before t done k
  exact ⟨h.raw, h.sql, h.tables, by rw [h2]; exact h.shown, by rw [h3]; exact h.began, by rw [h1, h3]; exact h.plain, h.reads, h.ages, h.sole, by rw [h3]; exact h.named, by rw [h1, h3]; exact h.noted⟩

theorem declsBefore_within {D D' : GoogleSql.Tree.Decls} (h : D.Within D') : ∀ es : GoogleSql.Tree.Stages, (declsBefore D es).Within (declsBefore D' es) := by
  have hf : ∀ (s : GoogleSql.Tree.Stage) (l : List (String × String)) {D D' : GoogleSql.Tree.Decls}, D.Within D' → (l.foldl (wrote s) D).Within (l.foldl (wrote s) D') := by
    intro s l
    induction l with
    | nil => exact fun h => h
    | cons o l ih => exact fun h => ih ((h.add _ _ _).add _ _ _)
  intro es
  induction es generalizing D D' with
  | nil => exact h
  | cons x es ih =>
    refine ih ?_
    unfold leftDecls
    dsimp only
    split
    · exact ((hf _ _ h).add _ _ _).add _ _ _
    · exact (hf _ _ h).add _ _ _

/-- The inputs of a run are among the declarations handed over, with their columns. -/
theorem FixedFacts.source_declared {f : Fixed} (h : FixedFacts sha i f) {n : String} {t : Schema.Table} (ht : f.static.sources.find? (·.table = n) = some t) :
    ∃ u, i.declared.find? (·.table = n) = some u ∧ t = { u with expires := t.expires } := by
  obtain ⟨declared, digest, h1, -, h2⟩ := h.declared
  have hd : i.declared = declared := by unfold StepInput.declared; rw [(declaredSchemas_once h1).1]
  obtain ⟨b, hb, e⟩ := h2 t (List.mem_of_find?_eq_some ht)
  have hn : t.table = n := by simpa using List.find?_some ht
  refine ⟨b, by rw [hd, ← hn]; exact hb, ?_⟩
  obtain ⟨a1, a2, -⟩ := aged_same i.ages b
  rw [e, ← a1, ← a2, ← aged_external i.ages b]

theorem FixedFacts.within {f : Fixed} (h : FixedFacts sha i f) : (treeDecls f.static.sources f.contracts).Within (treeDecls i.declared f.contracts) where
  tables n l hl := by
    simp only [treeDecls, Option.map_eq_some_iff] at hl ⊢
    obtain ⟨t, ht, rfl⟩ := hl
    obtain ⟨u, hu, e⟩ := h.source_declared ht
    exact ⟨u, hu, by rw [e]; rfl⟩
  contracts _ _ h := h
  externs := rfl
  models := rfl
  inner := rfl

/-- An input of the run is no node of the closure, whatever is declared for the contents that earlier runs left. -/
theorem FixedFacts.source_apart {f : Fixed} (h : FixedFacts sha i f) {n : String} (hn : n ∈ f.static.tr.closure) : f.static.sources.find? (·.table = n) = none := by
  refine List.find?_eq_none.2 fun t ht e => ?_
  have e : t.table = n := of_decide_eq_true e
  obtain ⟨vs, hs, -, hv⟩ := h.sources
  rcases List.mem_append.1 (hs ▸ List.mem_map_of_mem ht : t.table ∈ _) with g | g
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, hcl, -, -, hsrc⟩ := Adapter.delivered_target _ _ _ h.delivered h.report h.target
    have g := (List.mem_filter.1 (List.mem_eraseDups.1 (hsrc ▸ (List.mem_filter.1 g).1))).2
    unfold Adapter.Content.external at g
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at g
    have hn' : n ∈ f.static.content.names := by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (h.names ▸ hn)
      exact List.mem_map_of_mem (h.nodes x hx).1
    exact absurd (List.contains_iff_mem.2 hn') (by rw [← e]; exact Bool.eq_false_iff.1 g.2)
  · exact (hv _ g).2.2 (e ▸ hn)

/-- What a node is told of is what the handed declarations and the nodes before it say. -/
theorem FixedFacts.shows {f : Fixed} (h : FixedFacts sha i f) : ∀ (done : List Done), (∀ e ∈ done, e.raw.name ∈ f.static.tr.closure) → ∀ (n : String) (t : Schema.Table),
    (tablesBefore f.static.sources done).find? (·.table = n) = some t →
      ∃ u, (shownBefore i.declared (treesOf done)).find? (·.table = n) = some u ∧ t = { u with expires := t.expires } := by
  suffices key : ∀ (names : List String) (done : List Done) (ts us : List Schema.Table), (∀ e ∈ done, e.raw.name ∈ names) →
      (∀ n t, ts.find? (·.table = n) = some t → ∃ u, us.find? (·.table = n) = some u ∧ t = { u with expires := t.expires }) →
      (∀ n ∈ names, ts.find? (·.table = n) = none → us.find? (·.table = n) = none) →
      ∀ n t, (tablesBefore ts done).find? (·.table = n) = some t → ∃ u, ((treesOf done).foldl (fun ts x => leftTables x.1 x.2 ++ ts ++ [outputTable x.1 (ownColumns x.1 x.2)]) us).find? (·.table = n) = some u ∧ t = { u with expires := t.expires } by
    intro done hn
    have hm (n : String) : ((treesOf done).map (·.1)).contains n = true ↔ ∃ e ∈ done, e.raw.name = n := by
      rw [List.contains_iff_mem]; simp [treesOf]
    refine key (done.map (·.raw.name)) done _ _ (fun e he => List.mem_map_of_mem he) (fun n t ht => ?_) fun n hc _ => ?_
    · obtain ⟨u, hu, e⟩ := h.source_declared ht
      refine ⟨u, ?_, e⟩
      rw [List.find?_filter]
      refine (congrArg (List.find? · _) (funext fun v => ?_)).trans hu
      by_cases g : v.table = n
      · have : ((treesOf done).map (·.1)).contains v.table = false := Bool.eq_false_iff.2 fun hc => by
          obtain ⟨e, he, e1⟩ := (hm _).1 hc
          have := h.source_apart (hn e he)
          rw [e1, g, ht] at this; cases this
        rw [this]; exact Bool.true_and _
      · rw [decide_eq_false g]; exact Bool.and_false _
    · obtain ⟨e, he, e1⟩ := List.mem_map.1 hc
      refine List.find?_eq_none.2 fun v hv g => ?_
      have g : v.table = n := of_decide_eq_true g
      have := (List.mem_filter.1 hv).2
      rw [(hm _).2 ⟨e, he, e1.trans g.symm⟩] at this
      cases this
  intro names done
  induction done with
  | nil => exact fun ts us _ h1 _ => h1
  | cons e done ih =>
    intro ts us hn h1 h2
    have hl : ∀ n, (((leftTables e.raw.name e.source).map (faded e.fading ∘ inherited ts)).find? (·.table = n)).map (fun t => { t with expires := .never }) =
        ((leftTables e.raw.name e.source).find? (·.table = n)).map fun t => { t with expires := .never } := fun n => by
      rw [List.find?_map, Option.map_map]; rfl
    refine ih (tablesAfter ts e (ownColumns e.raw.name e.source)) (leftTables e.raw.name e.source ++ us ++ [outputTable e.raw.name (ownColumns e.raw.name e.source)])
      (fun x hx => hn x (List.mem_cons_of_mem _ hx)) (fun n t ht => ?_) fun n hc ht => ?_
    · unfold tablesAfter at ht
      rw [List.find?_append, List.find?_append] at ht ⊢
      have hl := hl n
      cases ha : ((leftTables e.raw.name e.source).map (faded e.fading ∘ inherited ts)).find? (·.table = n) with
      | some v =>
        rw [ha] at ht hl
        cases ht
        obtain ⟨u, hu, e1⟩ := Option.map_eq_some_iff.1 hl.symm
        refine ⟨u, by rw [hu]; rfl, ?_⟩
        injection e1 with e2 e3 _ e4
        cases t; cases u; cases e2; cases e3; cases e4; rfl
      | none =>
        rw [ha] at ht hl
        rw [Option.map_eq_none_iff.1 hl.symm]
        cases hb : ts.find? (·.table = n) with
        | some v =>
          rw [hb] at ht; cases ht
          obtain ⟨u, hu, e1⟩ := h1 n _ hb
          exact ⟨u, by rw [hu]; rfl, e1⟩
        | none =>
          rw [hb] at ht
          simp only [Option.or_none, Option.none_or, List.find?_cons, List.find?_nil] at ht
          split at ht
          · rename_i e1
            cases ht
            have e1 : e.raw.name = n := of_decide_eq_true e1
            rw [h2 n (e1 ▸ hn e List.mem_cons_self) hb]
            refine ⟨outputTable e.raw.name (ownColumns e.raw.name e.source), ?_, rfl⟩
            simp [outputTable, e1]
          · cases ht
    · unfold tablesAfter at ht
      rw [List.find?_append, List.find?_append] at ht ⊢
      have hl := hl n
      obtain ⟨ht, h5⟩ := Option.or_eq_none_iff.1 ht
      obtain ⟨h3, h4⟩ := Option.or_eq_none_iff.1 ht
      rw [h3] at hl
      rw [Option.map_eq_none_iff.1 hl.symm, h2 n hc h4]
      revert h5
      simp only [Option.none_or, List.find?_cons, List.find?_nil]
      intro h5
      split at h5
      · cases h5
      · rename_i e1; split
        · rename_i e2; exact absurd (e1.symm.trans e2) nofun
        · rfl

/-- 意味: 閉包のノードの、読み取りに使った表、宣言、読み替えた名前が、渡されたスキーマの宣言と、それより前のノードの処理の並び `es` から決まること。`plain` は、書き加える前の計画としてノードとともに記録したもの（`Done.plain`）。 -/
structure ReadAfter (i : StepInput) (snap : Bool) (desk : String → Desk) (cs : List ContractDecl) (es : GoogleSql.Tree.Stages) (tables : List Schema.Table) (raw : RawNode) (sql : String)
    (source : GoogleSql.Tree.Stage) (plain : Option GoogleSql.Core.Rel) : Prop where
  shown : ShownTables i es tables
  origin : Origin snap desk i.ages tables (movedBefore es) raw sql source
  plain : PlainPlan snap desk (declsBefore (treeDecls i.declared cs) es) tables (movedBefore es) raw sql source plain

theorem NodeFacts.after {snap : Bool} {ds : Descriptors} {rs : List Response} {f : Fixed} {env : GoogleSql.Tree.Env} {g : Graph} {before : List Done} {x : Mentioned} {d : Done}
    (h : NodeFacts snap ds rs f env g before x d) (hf : FixedFacts sha i f) (hb : ∀ e ∈ before, e.raw.name ∈ f.static.tr.closure) :
    ReadAfter i snap (deskOf ds rs f.contracts env d.tables d.raw) f.contracts (treesOf before) d.tables d.raw d.sql d.source d.plain where
  shown t ht := by
    have h1 := h.shown t ht
    unfold foundTable at h1 ⊢
    split at h1
    · rename_i v hv
      split at h1
      · cases h1
      · rename_i hc
        cases h1
        obtain ⟨u, hu, e⟩ := hf.shows before hb _ _ hv
        refine ⟨u, ?_, e⟩
        rw [hu]
        have : u.columns = t.columns := by rw [e]
        simp only [this]; exact ite_eq_right hc
    · cases h1
  origin := ⟨_, hf.ages.1 ▸ h.began⟩
  plain := h.plain.within (declsBefore_within hf.within _)

theorem before_take {es : GoogleSql.Tree.Stages} (h : (es.map (·.1)).Nodup) {k : Nat} (hk : k < es.length) : es.before es[k].1 = es.take k := by
  unfold GoogleSql.Tree.Stages.before
  induction es generalizing k with
  | nil => cases hk
  | cons x es ih =>
    rw [List.map_cons, List.nodup_cons] at h
    cases k with
    | zero => simp
    | succ k =>
      have hk' : k < es.length := by simpa using hk
      have hne : (x.1 != es[k].1) = true := by
        simp only [bne_iff_ne, ne_eq]
        exact fun e => h.1 (e ▸ List.mem_map_of_mem (List.getElem_mem hk'))
      simp only [List.getElem_cons_succ, List.takeWhile_cons, hne, ite_true, List.take_succ_cons, ih h.2 hk']

/-- 題名: 読み終えたノードが実行環境について挙げた前提は、渡される変換の前提に必ず載る -/
theorem assembled_environment {f : Fixed} {p : Progress} {cs : List GoogleSql.Tree.Converted} {e : Done} {t : String} (he : e ∈ p.done)
    (ht : t ∈ GoogleSql.Tree.environmentPremises) (hn : t ∈ e.notes) : t ∈ (assembled sha i f p cs).readingPremises :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_filter.2 ⟨ht, List.any_eq_true.2 ⟨e, he, List.contains_iff_mem.2 hn⟩⟩))))

/-- 題名: 一部のノードについての前提は、当たるノードがあれば、そのノードの名前とともに、渡される変換の前提に必ず載る -/
theorem assembled_concerned {f : Fixed} {p : Progress} {cs : List GoogleSql.Tree.Converted} {e : Done} (he : e ∈ p.done)
    (q : String) (h2 : q ∈ Adapter.outsidePremises f.static.report.reading) (h1 : e.raw.concerned q = true) :
    q ∈ (assembled sha i f p cs).readingPremises ∧ e.raw.name ∈ (assembled sha i f p cs).concerning q := by
  obtain ⟨x, hx, hxq, hn⟩ := Adapter.concernedNodes_mem (List.mem_map_of_mem he) h2 h1
  refine ⟨?_, List.mem_flatMap.2 ⟨x, List.mem_filter.2 ⟨List.mem_append_left _ (List.mem_append_left _ hx), beq_iff_eq.2 hxq⟩, hn⟩⟩
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
  rcases Adapter.closurePremises_spec _ (p.done.map (·.raw)) (declaresExpiry f.ages (usedInputs f p.done) p.done) _ h2 with h | ⟨-, h, -⟩ | ⟨h, -⟩
  · exact h
  · rw [h _ (List.mem_map_of_mem he)] at h1; cases h1
  · subst h
    exact absurd (by
      simp only [Adapter.RawNode.concerned, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
      rcases h1 with ⟨-, ((((⟨e, -⟩ | ⟨e, -⟩) | ⟨e, -⟩) | ⟨e, -⟩) | ⟨e, -⟩) | ⟨e, -⟩⟩ <;> rw [e] <;> simp only [Adapter.nodePremises, List.mem_cons, true_or, or_true]) Adapter.expiration_general

/-- 題名: 閉包に分割の期限の宣言があれば、宣言に頼る事項を含む文が、渡される変換の前提に必ず載る -/
theorem assembled_expiration {f : Fixed} {p : Progress} {cs : List GoogleSql.Tree.Converted}
    (h : declaresExpiry f.ages (usedInputs f p.done) p.done = true) : Adapter.expirationPremise ∈ (assembled sha i f p cs).readingPremises := by
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
  rcases Adapter.closurePremises_spec _ (p.done.map (·.raw)) (declaresExpiry f.ages (usedInputs f p.done) p.done) _
    (Adapter.expiration_listed f.static.report.reading) with h' | ⟨h', -⟩ | ⟨-, h', -⟩
  · exact h'
  · exact absurd h' Adapter.expiration_general
  · rw [h] at h'; cases h'

/-- 題名: 対象のビューの値が既定のタイムゾーンによりうるなら、読む側の既定も UTC であるという前提が、渡される変換の前提に必ず載る -/
theorem assembled_reader {f : Fixed} {p : Progress} {cs : List GoogleSql.Tree.Converted} {e : Done} (he : e ∈ p.done)
    (hn : e.raw.name = f.static.tr.name) (hk : e.raw.kind = .view ∨ e.raw.kind = .materializedView)
    (hz : (∃ t ∈ GoogleSql.Tree.environmentPremises, t ∈ e.notes) ∨ ∃ v ∈ e.reads, v ∈ viewsNoting GoogleSql.Tree.environmentPremises p.done) :
    zoneReadingPremise ∈ (assembled sha i f p cs).readingPremises := by
  have h : readInZone f.static.tr.name p.done = true := by
    refine List.any_eq_true.2 ⟨e, he, ?_⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, List.any_eq_true]
    exact ⟨⟨hn, hk⟩, hz⟩
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ?_))))
  rw [h]
  exact List.mem_singleton.2 rfl

/-- 補助定理: プログラムが作るテーブルについて外部で確認する文は、渡される変換の前提に、ノードの名前とともに必ず載る。 -/
theorem assembled_external {f : Fixed} {p : Progress} {cs : List GoogleSql.Tree.Converted} {e : Done} {t : String} (he : e ∈ p.done)
    (ht : t ∈ externalTexts) (hn : t ∈ e.notes) : (e.raw.name, t) ∈ (assembled sha i f p cs).statementPremises :=
  List.mem_append_left _ <| List.mem_flatMap.2 ⟨e, he, List.mem_map.2 ⟨t, List.mem_filter.2 ⟨hn, by simp [GoogleSql.Tree.toConfirm, externalTexts_apart t ht, externalTexts_shown t ht]⟩, rfl⟩⟩

/-- 補助定理: 操作の文が分割の期限を設定したテーブルの名前は、渡される変換に必ず残る。 -/
theorem assembled_fading {f : Fixed} {p : Progress} {cs : List GoogleSql.Tree.Converted} {e : Done} {t : String} (he : e ∈ p.done) (hn : t ∈ e.fading) :
    t ∈ (assembled sha i f p cs).fading :=
  List.mem_flatMap.2 ⟨e, he, hn⟩

/-- 題名: 読み終えたノードについて記録した、文ごとの前提は、渡される変換の前提に、ノードの名前とともに必ず載る -/
theorem assembled_passed {f : Fixed} {p : Progress} {cs : List GoogleSql.Tree.Converted} {e : Done} {t : String} (he : e ∈ p.done)
    (ht : GoogleSql.Tree.toConfirm t = true) (hn : t ∈ e.notes) : (e.raw.name, t) ∈ (assembled sha i f p cs).statementPremises :=
  List.mem_append_left _ <| List.mem_flatMap.2 ⟨e, he, List.mem_map.2 ⟨t, List.mem_filter.2 ⟨hn, ht⟩, rfl⟩⟩

theorem assembled_nodes {f : Fixed} {p : Progress} {cs : List GoogleSql.Tree.Converted} (h : cs.map (·.name) = p.done.map (·.raw.name)) :
    (assembled sha i f p cs).nodes.map (fun n => (n.name, n.columns, n.stage)) = cs.map (fun x => (x.name, x.cols, x.stage)) ∧
      (assembled sha i f p cs).trees = p.done.map fun d => (d.raw.name, d.source) := by
  simp only [assembled, Delivered.trees]
  generalize p.done = l at h ⊢
  induction l generalizing cs with
  | nil => cases cs <;> simp_all
  | cons d l ih => cases cs with
    | nil => simp at h
    | cons x cs =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨h1, h⟩ := h
      obtain ⟨i1, i2⟩ := ih h
      simp only [List.zipWith_cons_cons, List.map_cons, i1, i2, coreNode, h1, and_self]

theorem mem_usedInputs {f : Fixed} {done : List Done} {t : Schema.Table} (ht : t ∈ f.static.sources) :
    t ∈ usedInputs f done ↔ (∃ e ∈ done, e.uses t.table = true) ∧ t.table ∉ (treesOf done).leaves := by
  simp [usedInputs, ht]

/-- The delivered nodes read what the finished ones read. -/
theorem assembled_reads {f : Fixed} {p : Progress} {cs : List GoogleSql.Tree.Converted} (h : cs.length = p.done.length) (t : String) :
    (∃ e ∈ p.done, e.uses t = true) ↔ ∃ n ∈ (assembled sha i f p cs).nodes, n.uses t = true := by
  have key : (assembled sha i f p cs).nodes.map (fun n => n.uses t) = p.done.map fun d => d.uses t := by
    simp only [assembled]
    generalize p.done = l at h ⊢
    induction l generalizing cs with
    | nil => cases cs <;> simp_all
    | cons d l ih => cases cs with
      | nil => simp at h
      | cons x cs => simpa [coreNode, CoreNode.uses, Done.uses] using ih (by simpa using h)
  constructor
  · rintro ⟨e, he, ht⟩
    obtain ⟨n, hn, e1⟩ := List.mem_map.1 (key ▸ List.mem_map_of_mem (f := fun d : Done => d.uses t) he)
    exact ⟨n, hn, e1.trans ht⟩
  · rintro ⟨n, hn, ht⟩
    obtain ⟨e, he, e1⟩ := List.mem_map.1 (key ▸ List.mem_map_of_mem (f := fun n : CoreNode => n.uses t) hn)
    exact ⟨e, he, e1.trans ht⟩

/-! ### The names of the readings -/

/-- 意味: 証明目標に置く変換 `d.goal` が、渡された変換 `d` のどの読み取りにも名前を付けたものであること。分けた名前が無ければ（`alone`）、`d` のままである。名前（`d.readers`）は、確かめたものである。名前を分けた
読み取りがあれば、`d.goal` は、書き直したパイプラインの変換 `L` を持つ。 -/
structure Delivered.Separate (d : Delivered) (cs : List ContractDecl) : Prop where
  good : d.readers.Good (varies d.steady (d.inputs.map (·.table))) (d.trees.withReader d.target)
  settled : d.trees.settled d.readers d.target = true
  goal : (d.readers.added = [] ∧ d.goal = d) ∨
    ((∃ L, (d.trees.splitFor d.readers d.target).conv (d.goal.treeDecls cs) d.target = .ok L ∧ d.goal.nodes.map (fun n => (n.name, n.columns, n.stage)) = L.map fun x => (x.name, x.cols, x.stage)) ∧
      d.goal.trees = d.trees.splitFor d.readers d.target ∧ d.goal.inputs = d.goalInputs d.readers ∧ d.goal.Fit ∧ ((d.goal.inputs ++ d.goal.states).map (·.table)).Nodup ∧ d.goal.states = d.states ∧
        ∀ a ∈ d.readers.added, a.2 ∉ (d.inputs ++ d.states).map (·.table) ∧
          (a.1 ∈ (d.inputs ++ d.states).map (·.table) → varies d.steady (d.inputs.map (·.table)) a.1 = true))
  named : d.named = true
  among : d.among = d.goalAmong d.readers
  noVariables : noVariables (d.inputs.map (·.table)) d.trees d.readers = true
  signs : d.trees.bothZeros = true
  alone : d.readers.added = [] → d.goal = d

theorem goalNodes_trees (d : Delivered) (rs : GoogleSql.Tree.Readers) : (d.nodes.flatMap fun n => (n.source.splitFor rs (d.trees.readerNames rs d.target) d.target n.name).map fun e => (n, e)).map (·.2) = d.trees.splitFor rs d.target := by
  unfold GoogleSql.Tree.Stages.splitFor
  generalize d.trees.readerNames rs d.target = σ
  unfold Delivered.trees
  generalize d.nodes = ns
  induction ns with
  | nil => rfl
  | cons n ns ih => simp only [List.flatMap_cons, List.map_append, List.map_map, Function.comp_def, List.map_id', List.map_cons, ih]

theorem goalAmong_nil (d : Delivered) {rs : GoogleSql.Tree.Readers} (h : rs.added = []) : d.goalAmong rs = [] := by
  simp [Delivered.goalAmong, h]

theorem besided_ok {done : List Done} {m : M Delivered} {d : Delivered} (h : besided done m = .ok d) :
    m = .ok d ∧ d.keepsBeside (done.map fun e => (e.raw.name, e.raw.beside)) = true := by
  unfold besided at h
  split at h
  · split at h
    · rename_i hs
      cases h
      exact ⟨rfl, hs⟩
    · cases h
  · cases h

theorem spanned_ok {done : List Done} {m : M Delivered} {d : Delivered} (h : spanned done m = .ok d) :
    m = .ok d ∧ ∀ e ∈ done, e.raw.spansIn (d.goal.nodes.map fun n => (n.name, n.stage)) = true := by
  unfold spanned at h
  split at h
  · split at h
    · rename_i hs
      cases h
      exact ⟨rfl, List.all_eq_true.1 hs⟩
    · cases h
  · cases h

/-- The last step adds warnings and nothing else. -/
theorem noticed_ok {ages : List Schema.Table} {done : List Done} {m : M Delivered} {d : Delivered} (h : noticed ages done m = .ok d) :
    ∃ d', m = .ok d' ∧ d = { d' with warnings := d'.warnings ++ d'.notices ages done } := by
  unfold noticed at h
  split at h
  · split at h
    · cases h
    · cases h; exact ⟨_, rfl, rfl⟩
  · cases h

theorem noticed_aged {ages : List Schema.Table} {done : List Done} {m : M Delivered} {d : Delivered} (h : noticed ages done m = .ok d) : agedBeside? ages done = none := by
  unfold noticed at h
  split at h
  · split at h
    · cases h
    · assumption
  · cases h

theorem goal_told (d : Delivered) (ws : List Adapter.Warning) : ({ d with warnings := ws } : Delivered).goal = { d.goal with warnings := ws } := by
  cases d
  simp only [Delivered.goal]
  split <;> rfl

theorem besideNames_told (d : Delivered) (ws : List Adapter.Warning) (w : String) : ({ d with warnings := ws } : Delivered).besideNames w = d.besideNames w := by
  unfold Delivered.besideNames; rw [goal_told]

theorem keepsBeside_told (d : Delivered) (ws : List Adapter.Warning) (b : List (String × List String)) : ({ d with warnings := ws } : Delivered).keepsBeside b = d.keepsBeside b := by
  unfold Delivered.keepsBeside; simp only [besideNames_told, goal_told]; rfl

theorem Delivered.Fit.told {d : Delivered} (h : d.Fit) (ws : List Adapter.Warning) : ({ d with warnings := ws } : Delivered).Fit := by
  cases h; constructor <;> assumption

theorem Delivered.Separate.told {d : Delivered} {cs : List ContractDecl} (h : d.Separate cs) (ws : List Adapter.Warning) : ({ d with warnings := ws } : Delivered).Separate cs := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨h1, h2, h3.imp (fun ⟨a, b⟩ => ⟨a, by rw [goal_told, b]⟩) (fun ⟨a, b, c, e, g⟩ => by rw [goal_told]; exact ⟨a, b, c, e.told ws, g⟩), ?_, h5, h6, h7, fun a => by rw [goal_told, h8 a]⟩
  unfold Delivered.named; rw [goal_told]; exact h4

/-- What `separated` adds to a checked translation. -/
theorem separated_facts {cs : List ContractDecl} {d d' : Delivered} (h : separated cs d = .ok d') :
    ∃ ns ap, d' = { d with readings := ns, apart := ap } ∧ ((d.apart = none) → d'.Separate cs) ∧ ns = namesOf d.around d.steady (d.inputs.map (·.table)) d.trees d.target := by
  unfold separated at h
  dsimp only at h
  split at h
  · cases h
  rename_i hz
  have hz : d.trees.bothZeros = true := by simpa using hz
  split at h
  · cases h
  · rename_i rs hrs
    obtain ⟨hg, hs, hv⟩ := readers?_good hrs
    have hd : ∀ (ns ap), ({ d with readings := ns, apart := ap } : Delivered).readers = rs := fun ns ap => by
      show (readers? d.steady (d.inputs.map (·.table)) d.trees d.target).getD [] = rs; rw [hrs]; rfl
    split at h
    · rename_i ha
      split at h
      case isFalse => cases h
      rename_i hm
      cases h
      have same : ∀ ns, d.apart = none → ({ d with readings := ns } : Delivered).goal = { d with readings := ns } := fun ns hn => by
        unfold Delivered.goal; rw [show ({ d with readings := ns } : Delivered).apart = none from hn]
      refine ⟨_, d.apart, rfl, fun hn => ⟨?_, ?_, .inl ⟨?_, same _ hn⟩, hm, ?_, ?_, hz, fun _ => same _ hn⟩, rfl⟩ <;> rw [hd]
      · exact hg
      · exact hs
      · exact List.isEmpty_iff.1 ha
      · rw [goalAmong_nil _ (List.isEmpty_iff.1 ha), Delivered.among, show ({ d with readings := _ } : Delivered).apart = none from hn]; rfl
      · exact hv
    · rename_i ha
      split at h
      · exact absurd h stopReasons_ne
      · rename_i L hL
        split at h
        · rename_i hf
          cases h
          refine ⟨_, _, rfl, fun _ => ⟨by rw [hd]; exact hg, by rw [hd]; exact hs, .inr ?_, hf.1, by rw [hd]; rfl, by rw [hd]; exact hv, hz, fun h => absurd (by rw [hd] at h; exact List.isEmpty_iff.2 h) ha⟩, rfl⟩
          rw [hd]
          obtain ⟨-, -, -, hsc⟩ := GoogleSql.Tree.Stages.conv_ok hL
          have hshape := GoogleSql.Tree.stagesConv_shape hsc
          have hlen := congrArg List.length hshape
          have hnm := congrArg (List.map (·.1)) hshape
          simp only [List.length_map] at hlen
          simp only [List.map_map, Function.comp_def] at hnm
          have key : ∀ (xs : List (CoreNode × String × GoogleSql.Tree.Stage)) (L : List GoogleSql.Tree.Converted), L.length = xs.length →
              L.map (·.name) = xs.map (·.2.1) →
              let ns := List.zipWith (fun (x : CoreNode × String × GoogleSql.Tree.Stage) (c : GoogleSql.Tree.Converted) =>
                { x.1 with name := x.2.1, source := x.2.2, stage := c.stage, columns := c.cols }) xs L
              ns.map (fun n => (n.name, n.columns, n.stage)) = L.map (fun x => (x.name, x.cols, x.stage)) ∧ ns.map (fun n => (n.name, n.source)) = xs.map (·.2) := by
            intro xs
            induction xs with
            | nil => intro L h _; cases L with | nil => exact ⟨rfl, rfl⟩ | cons => cases h
            | cons x xs ih =>
              intro L h1 h2
              cases L with
              | nil => cases h1
              | cons c L =>
                simp only [List.map_cons, List.cons.injEq] at h2
                obtain ⟨e1, e2⟩ := ih L (Nat.succ.inj h1) h2.2
                exact ⟨by simp only [List.zipWith_cons_cons, List.map_cons, e1, h2.1], by simp only [List.zipWith_cons_cons, List.map_cons, e2]⟩
          have ht := goalNodes_trees d rs
          have hlen2 : L.length = (d.nodes.flatMap fun n => (n.source.splitFor rs (d.trees.readerNames rs d.target) d.target n.name).map fun e => (n, e)).length := by
            rw [hlen, ← ht, List.length_map]
          obtain ⟨k1, k2⟩ := key _ L hlen2 (by rw [hnm, ← ht, List.map_map]; rfl)
          exact ⟨⟨L, hL, k1⟩, k2.trans ht, rfl, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2⟩
        · cases h

/-- The nodes a run finished are nodes the reading of the artifact found. -/
theorem folded_raws {f : Fixed} {ds : Descriptors} {mg : List Mentioned × Graph} {p : Progress} (hf : fixed sha i = .ok f)
    (hprep : prepared sha ds i.responses f = .ok mg)
    (hfold : mg.1.foldlM (nodeStep sha ds i.responses f mg.2) ⟨treeDecls f.static.sources f.contracts, f.static.sources, [], [], [], []⟩ = .ok p) :
    ∀ e ∈ (p.settled f.static.tr.name).done, e.raw ∈ f.static.content.nodes := by
  obtain ⟨hm, hg, -⟩ := prepared_ok hprep
  have hs := fixed_facts hf
  rw [hg] at hfold
  obtain ⟨added, hd, -, hN⟩ := rounds_of (P := fun env before x d => NodeFacts false ds i.responses f env (graphOf sha (checkedContent f) mg.1) before x d) nodeStep_round _ _ _ hs.started hfold
  have key : ∀ e ∈ p.done, e.raw ∈ f.static.content.nodes := fun e he => by
    obtain ⟨k, hk⟩ := List.getElem?_of_mem he
    obtain ⟨x, hx, h⟩ := hN k e (by simpa [hd] using hk)
    rw [h.raw]
    exact (hs.nodes (x.node, x.sql) (hm ▸ List.mem_map.2 ⟨x, hx, rfl⟩)).1
  intro e he
  unfold Progress.settled settled at he
  dsimp only at he
  split at he
  · obtain ⟨d, hd', rfl⟩ := List.mem_map.1 he
    split
    · rw [d.atReading_facts.1]; exact key d hd'
    · exact key d hd'
  · exact key e he

theorem find_keyed {α : Type} (f : α → String) {l : List α} (h : (l.map f).Nodup) {e : α} (he : e ∈ l) : l.find? (fun x => f x = f e) = some e := by
  induction l with
  | nil => cases he
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 he with rfl | he
    · simp
    · have : f a ≠ f e := fun e' => h.1 (e' ▸ List.mem_map_of_mem he)
      rw [List.find?_cons_of_neg (by simpa using this)]
      exact ih h.2 he

/-- **What the run told the analyzer about the text of a node.** It is determined by what was handed over (`Asked.unique`), because every phase is a function.

意味: 今回の実行が、ノード `n` の文について解析器に尋ねるとき、表 `tables` を知らせ、答えを読むとき、列 `blind` を値の意味を持たないものとしたこと。 -/
def Asked (sha : ByteArray → String) (i : StepInput) (n : String) (tables : List Schema.Table) (blind : String → List Nat) : Prop :=
  ∃ f ds mg p e, fixed sha i = .ok f ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ prepared sha ds i.responses f = .ok mg ∧
    mg.1.foldlM (nodeStep sha ds i.responses f mg.2) ⟨treeDecls f.static.sources f.contracts, f.static.sources, [], [], [], []⟩ = .ok p ∧
    p.done.find? (·.raw.name = n) = some e ∧ tables = e.tables ∧ blind = (declsBefore (treeDecls f.static.sources f.contracts) ((treesOf p.done).before n)).blind

theorem Asked.unique {n : String} {ts ts' : List Schema.Table} {b b' : String → List Nat} (h : Asked sha i n ts b) (h' : Asked sha i n ts' b') : ts = ts' ∧ b = b' := by
  obtain ⟨f, ds, mg, p, e, h1, h2, h3, h4, h5, rfl, rfl⟩ := h
  obtain ⟨f', ds', mg', p', e', g1, g2, g3, g4, g5, rfl, rfl⟩ := h'
  cases h1.symm.trans g1; cases h2.symm.trans g2; cases h3.symm.trans g3; cases h4.symm.trans g4; cases h5.symm.trans g5
  exact ⟨rfl, rfl⟩

/-- Everything a run says that ends with a translation. -/
theorem run_facts {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : run sha i = .ok (format, toFile, d)) :
    ∃ f ds mentioned, FixedFacts sha i f ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧
      mentioned.map (fun m : Mentioned => (m.node, m.sql)) = f.static.sqls ∧
      checkClosure (graphOf sha (checkedContent f) mentioned) f.static.tr.name f.static.tr.closure = true ∧
      d.target = f.static.tr.name ∧ (d.inputs.Sublist f.static.sources ∧ ∀ t ∈ f.static.sources, t ∈ d.inputs ↔ (∃ n ∈ d.nodes, n.uses t.table = true) ∧ t.table ∉ d.trees.leaves) ∧ d.nodes.map (·.name) = f.static.tr.closure ∧
      d.Checked ∧ (∃ cs, GoogleSql.Tree.Stages.conv (d.treeDecls f.contracts) d.trees d.target = .ok cs ∧
        d.nodes.map (fun n => (n.name, n.columns, n.stage)) = cs.map fun x => (x.name, x.cols, x.stage)) ∧
      ∀ n ∈ d.nodes, ∃ x ∈ mentioned, ∃ (e : Done) (snap : Bool), (snap = true → n.name = d.target ∧ e.raw.kind.computed = true ∧ targetPremise e.raw ∈ d.readingPremises) ∧ (∃ before, treesOf before = d.trees.before n.name ∧ (∀ b ∈ before, b.raw ∈ f.static.content.nodes) ∧ NodeFacts snap ds i.responses f (d.treeDecls f.contracts).env (graphOf sha (checkedContent f) mentioned) before x e) ∧
        n.name = e.raw.name ∧ n.view = (!snap && e.raw.kind == .view) ∧ n.kind = Adapter.kindName e.raw.kind ∧ n.source = e.source ∧ n.dependencies = e.raw.declaredDeps ∧ n.reads = e.reads ∧ n.calls = e.calls ∧ columnFault? n.columns = none ∧
        (∀ p ∈ Adapter.outsidePremises f.static.report.reading, e.raw.concerned p = true → p ∈ d.readingPremises ∧ e.raw.name ∈ d.concerning p) ∧
        (e.raw.expires.loses = true → Adapter.expirationPremise ∈ d.readingPremises) ∧
        (e.raw.kind = .operation → f.ages ≠ [] → Adapter.expirationPremise ∈ d.readingPremises) ∧
        (e.tables.any (·.expires.loses) = true → Adapter.expirationPremise ∈ d.readingPremises) ∧
        (∀ w ∈ e.raw.beside, w ∉ d.trees.names ∧ (relies n.name n.source w = true → w ∉ e.raw.shared) ∧ w ∉ e.raw.unlike ∧ ∀ m ∈ d.nodes, m.name ≠ n.name →
          ((∃ y ∈ mentioned, y.node.name = m.name ∧ w ∈ y.node.beside) ∧ ((versionsLeft n.name n.source w = [] ∧ versionsLeft m.name m.source w = []) ∨ n.leavesAlone w = true ∨ m.leavesAlone w = true)) ∨ m.uses w = false) ∧
        e.raw.spansIn (d.goal.nodes.map fun n => (n.name, n.stage)) = true ∧ (∀ w ∈ e.raw.shared, w ∉ d.steady) ∧
          (mayAdd f.ages e.raw e.tables e.fading = true → addedWarning e.raw.name ∈ d.warnings) ∧ n.versions = e.versions ∧
          (∃ blind, Asked sha i e.raw.name e.tables blind ∧ (queryOnly e.raw = true →
            Noted snap ds i.responses f.contracts (treeDecls f.static.sources f.contracts).env blind e.tables (movedBefore (d.trees.before n.name)) e.raw e.sql e.source e.notes)) ∧ ∀ t ∈ e.notes, (t ∈ GoogleSql.Tree.environmentPremises → t ∈ d.readingPremises) ∧ (GoogleSql.Tree.toConfirm t = true → (e.raw.name, t) ∈ d.statementPremises) := by
  unfold run at h
  split at h
  · cases h
  · rename_i f hf
    split at h
    · cases h
    · rename_i ds hds
      split at h
      · cases h
      · rename_i mg hprep
        split at h
        · cases h
        · rename_i p0 hfold
          split at h
          · cases h
          · rename_i d' hfin
            cases h
            generalize hp0 : p0.settled f.static.tr.name = p at hfin
            unfold finished at hfin
            split at hfin
            · exact absurd hfin stopNeed_ne
            · split at hfin
              · cases hfin
              · rename_i hlen
                split at hfin
                · cases hfin
                split at hfin
                · exact absurd hfin stopReasons_ne
                · rename_i cs hconv
                  split at hfin
                  · cases hfin
                  rename_i hfault
                  split at hfin
                  · cases hfin
                  rename_i hcross
                  have hbeside : besideFault? p.done = none := (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 hcross).2).1).1).2
                  dsimp only at hfin
                  split at hfin
                  · rename_i hck
                    obtain ⟨d0, hb, rfl⟩ := noticed_ok hfin
                    have spans := (spanned_ok (besided_ok hb).1).2
                    obtain ⟨ns, ap, rfl, -⟩ := separated_facts (spanned_ok (besided_ok hb).1).1
                    obtain ⟨hm, hg, hc⟩ := prepared_ok hprep
                    have hs := fixed_facts hf
                    rw [hg] at hc hfold
                    obtain ⟨added, hd, hsub, hN⟩ := rounds_of (P := fun env before x d => NodeFacts false ds i.responses f env (graphOf sha (checkedContent f) mg.1) before x d) nodeStep_round _ _ _ hs.started hfold
                    have hd : p0.done = added := by simpa using hd
                    simp only [List.nil_append, ← hd] at hN
                    obtain ⟨s1, s2, s3⟩ := settled_get f.static.tr.name p0.done
                    rw [show settled f.static.tr.name p0.done = p.done from hp0 ▸ rfl] at s1 s2 s3
                    have hnames : mg.1.map (·.node.name) = f.static.tr.closure := by rw [← hs.names, ← hm]; simp
                    have hsame : p.done.map (·.raw.name) = f.static.tr.closure := by
                      rw [s2, hd, ← hnames]
                      refine hsub.eq_of_length ?_
                      have : f.static.sqls.length = mg.1.length := by rw [← hm]; simp
                      simp only [List.length_map]
                      rw [← hd, ← this, ← s1]
                      simpa using hlen
                    obtain ⟨-, -, -, hconv'⟩ := GoogleSql.Tree.Stages.conv_ok hconv
                    have hshape := GoogleSql.Tree.stagesConv_shape hconv'
                    have hlen' : cs.length = p.done.length := by simpa [treesOf] using congrArg List.length hshape
                    obtain ⟨h1, h2⟩ := assembled_nodes (sha := sha) (i := i) (f := f) (p := p) (cs := cs) (by
                      simpa [treesOf, Function.comp_def] using congrArg (List.map (·.1)) hshape)
                    replace h2 : ({ assembled sha i f p cs with readings := ns, apart := ap } : Delivered).trees = treesOf p.done := h2
                    refine ⟨f, ds, mg.1, hs, hds, hm, hc, rfl, ⟨List.filter_sublist, fun t ht => (mem_usedInputs ht).trans (and_congr (assembled_reads (sha := sha) (i := i) (f := f) hlen' t.table) (iff_of_eq (congrArg (fun x : GoogleSql.Tree.Stages => ¬t.table ∈ x.leaves) h2.symm)))⟩, ?_, ⟨hck.typed, hck.target, hck.view, hck.distinct, hck.states, hck.ordered, hck.apart, hck.reads, hck.signed, hck.named, hck.drawn⟩, ⟨cs, ?_, h1⟩, ?_⟩
                    · rw [← hsame]
                      have := congrArg (List.map (·.1)) h2
                      simpa [Delivered.trees, treesOf, Function.comp_def] using this
                    · exact (congrArg (fun t => GoogleSql.Tree.Stages.conv _ t _) h2).trans hconv
                    · intro n hn
                      simp only [assembled] at hn
                      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hn
                      simp only [List.length_zipWith] at hk
                      have hk : k < p.done.length := by omega
                      have hk0 : k < p0.done.length := by omega
                      obtain ⟨x, hx, hN'⟩ := hN k p0.done[k] (List.getElem?_eq_getElem hk0)
                      have hxv := (hs.nodes (x.node, x.sql) (hm ▸ List.mem_map.2 ⟨x, hx, rfl⟩)).2.2
                      obtain ⟨snap, hsnap, hK⟩ : ∃ snap, (snap = true → p.done[k].raw.name = f.static.tr.name ∧ p.done[k].raw.kind.computed = true ∧ p.done[k].source.isRead = false) ∧
                          NodeFacts snap ds i.responses f (treeDecls f.static.sources f.contracts).env (graphOf sha (checkedContent f) mg.1) (p0.done.take k) x p.done[k] := by
                        rcases s3 k hk0 hk with e | ⟨e1, e2, e3⟩
                        · rw [e]; exact ⟨false, nofun, hN'⟩
                        · rw [e3]
                          refine ⟨true, fun _ => ⟨by rw [p0.done[k].atReading_facts.1]; exact e1, ?_, ?_⟩, hN'.atReading e2⟩
                          · have := hN'.origin.isRead (by rw [hN'.raw]; exact hxv)
                            rw [p0.done[k].atReading_facts.1]
                            rw [e2] at this; simpa using this.symm
                          · simpa using (hN'.atReading e2).origin.isRead (by rw [(hN'.atReading e2).raw]; exact hxv)
                      have hraws : ∀ b ∈ p.done, b.raw ∈ f.static.content.nodes := hp0 ▸ folded_raws hf hprep (hg ▸ hfold)
                      have hbefore : treesOf (p.done.take k) = (treesOf p.done).before p.done[k].raw.name := by
                        have hl : k < (treesOf p.done).length := by simpa [treesOf] using hk
                        have := before_take (es := treesOf p.done) (by
                          have : (treesOf p.done).map (·.1) = f.static.tr.closure := by rw [← hsame]; simp [treesOf, Function.comp_def]
                          rw [this]
                          obtain ⟨-, -, -, -, -, -, -, -, -, -, hcl, -⟩ := Adapter.delivered_target _ _ _ hs.delivered hs.report hs.target
                          exact (Adapter.targetClosure_sound _ _ _ hcl).1) hl
                        rw [show (treesOf p.done)[k].1 = p.done[k].raw.name by simp [treesOf]] at this
                        rw [this]; simp [treesOf, List.map_take]
                      refine ⟨x, hx, p.done[k], snap, fun hsn => ?_, ⟨p.done.take k, hbefore.trans (by rw [← h2, List.getElem_zipWith]; rfl), fun b hb => hraws b (List.mem_of_mem_take hb),
                        by
                          have := hK.settled f.static.tr.name
                          rw [show Translate.settled f.static.tr.name p0.done = p.done from congrArg (·.done) hp0] at this
                          exact this⟩, ?_⟩
                      · obtain ⟨a1, a2, a3⟩ := hsnap hsn
                        exact ⟨by rw [List.getElem_zipWith]; exact a1, a2, List.mem_append_left _ (List.mem_append_right _
                          (List.mem_map_of_mem (List.mem_filter.2 ⟨List.getElem_mem hk, by simp [a2, a3]⟩)))⟩
                      have hv : (cs[k].stage.isView) = (!snap && p.done[k].raw.kind == .view) := by
                        have := congrArg (fun l => (l[k]?).map (·.2.2)) hshape
                        have this : cs[k].stage.isView = p.done[k].source.isView := by simpa [treesOf, hk, hlen'] using this
                        rw [this, hK.origin.isView (by rw [hK.raw]; exact hxv)]
                      rw [List.getElem_zipWith]
                      refine ⟨rfl, hv, rfl, rfl, rfl, rfl, rfl, ?_, assembled_concerned (sha := sha) (i := i) (f := f) (cs := cs) (List.getElem_mem hk),
                        fun h1 => assembled_expiration (sha := sha) (i := i) (cs := cs) (Bool.or_eq_true_iff.2 (.inr (List.any_eq_true.2 ⟨_, List.getElem_mem hk, by simp [h1]⟩))),
                        fun h1 h2 => assembled_expiration (sha := sha) (i := i) (cs := cs) (Bool.or_eq_true_iff.2 (.inr (List.any_eq_true.2 ⟨_, List.getElem_mem hk, by simp [h1, h2]⟩))),
                        fun h1 => assembled_expiration (sha := sha) (i := i) (cs := cs) (Bool.or_eq_true_iff.2 (.inr (List.any_eq_true.2 ⟨_, List.getElem_mem hk, by simp only [h1, Bool.or_true, Bool.true_or]⟩))),
                        fun w hw => ⟨(congrArg (fun t : GoogleSql.Tree.Stages => w ∉ t.names) h2).mpr (besideFault_none hbeside (List.getElem_mem hk) hw).1,
                          (besideFault_alone hbeside (List.getElem_mem hk) hw).1, (besideFault_alone hbeside (List.getElem_mem hk) hw).2, fun m hm' hne => ?_⟩, by rw [goal_told]; exact spans _ (List.getElem_mem hk), fun w hw hs => by
                          obtain ⟨y, hy, hm⟩ := List.mem_flatMap.1 hs
                          obtain ⟨hb, hr⟩ := List.mem_filter.1 hm
                          simp [besideFault_loose hbeside (List.getElem_mem hk) hy hw hb] at hr,
                        fun ha => List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨List.getElem_mem hk, ha⟩, rfl⟩)), rfl, ?_,
                        fun t ht => ⟨fun hp => assembled_environment (sha := sha) (i := i) (f := f) (cs := cs) (List.getElem_mem hk) hp ht, fun hp => assembled_passed (sha := sha) (i := i) (f := f) (cs := cs) (List.getElem_mem hk) hp ht⟩⟩
                      rotate_left
                      · simp only [assembled] at hm'
                        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hm'
                        simp only [List.length_zipWith] at hj
                        have hj : j < p.done.length := by omega
                        have hj0 : j < p0.done.length := by omega
                        obtain ⟨y, hy, hY⟩ := hN j p0.done[j] (List.getElem?_eq_getElem hj0)
                        have hr : p.done[j].raw = y.node := by
                          rcases s3 j hj0 hj with e | ⟨-, -, e⟩
                          · rw [e]; exact hY.raw
                          · rw [e, p0.done[j].atReading_facts.1]; exact hY.raw
                        rw [List.getElem_zipWith] at hne ⊢
                        by_cases hb : w ∈ y.node.beside
                        · exact .inl ⟨⟨y, hy, by rw [← hr]; rfl, hb⟩, (besideFault_open hbeside (List.getElem_mem hk) (List.getElem_mem hj) hne hw (hr ▸ hb)).imp_left (·.imp List.isEmpty_iff.1 List.isEmpty_iff.1)⟩
                        · exact .inr ((besideFault_none hbeside (List.getElem_mem hk) hw).2 _ (List.getElem_mem hj) hne (hr ▸ hb)).1
                      · obtain ⟨m1, m2, m3⟩ := settled_before f.static.tr.name p0.done k
                        rw [show Translate.settled f.static.tr.name p0.done = p.done from congrArg (·.done) hp0] at m1 m2 m3
                        have hn0 : p0.done[k].raw.name = p.done[k].raw.name := by
                          rcases s3 k hk0 hk with e | ⟨-, -, e⟩
                          · rw [e]
                          · rw [e, p0.done[k].atReading_facts.1]
                        have ht0 : p.done[k].tables = p0.done[k].tables := by
                          rcases s3 k hk0 hk with e | ⟨-, -, e⟩
                          · rw [e]
                          · rw [e, p0.done[k].atReading_facts.2.2.1]
                        have hno : (p0.done.map (·.raw.name)).Nodup := by
                          rw [show p0.done.map (·.raw.name) = f.static.tr.closure by rw [← s2]; exact hsame]
                          obtain ⟨-, -, -, -, -, -, -, -, -, -, hcl, -⟩ := Adapter.delivered_target _ _ _ hs.delivered hs.report hs.target
                          exact (Adapter.targetClosure_sound _ _ _ hcl).1
                        have hb0 : treesOf (p0.done.take k) = (treesOf p0.done).before p.done[k].raw.name := by
                          have hl : k < (treesOf p0.done).length := by simpa [treesOf] using hk0
                          have := before_take (es := treesOf p0.done) (by simpa [treesOf, Function.comp_def] using hno) hl
                          rw [show (treesOf p0.done)[k].1 = p.done[k].raw.name by rw [← hn0]; simp [treesOf]] at this
                          rw [this]; simp [treesOf, List.map_take]
                        refine ⟨_, ⟨f, ds, mg, p0, p0.done[k], hf, hds, hprep, by rw [hg]; exact hfold, ?_, ht0, rfl⟩, fun hq => ?_⟩
                        · rw [← hn0]
                          exact find_keyed (·.raw.name) hno (List.getElem_mem hk0)
                        · have h := hK.noted hq
                          rw [show movedBefore (treesOf (p0.done.take k)) = movedBefore (treesOf (p.done.take k)) from m3.symm, hb0] at h
                          rw [hbefore, ← h2] at h
                          exact h
                      have hout : outputFault? f cs[k] = none := by
                        simpa using List.findSome?_eq_none_iff.1 (Option.or_eq_none_iff.1 hfault).1 cs[k] (List.getElem_mem _)
                      simpa [coreNode] using outputFault_none hout
                  · cases hfin

/-- What a run delivers is put together from its phases. -/
theorem run_assembled {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : run sha i = .ok (format, toFile, d)) :
    ∃ f p cs, fixed sha i = .ok f ∧ (∃ ns ap ws, d = { assembled sha i f p cs with readings := ns, apart := ap, warnings := (assembled sha i f p cs).warnings ++ ws }) ∧ cs.length = p.done.length ∧
      cs.map (·.name) = p.done.map (·.raw.name) ∧ (∀ x ∈ cs, outputFault? f x = none) ∧
      (cachedFault? (f.static.sources.map (·.table)) p.done cs = none ∧ declaredFault? f p.done = none) ∧
      pastFault? (d.inputs ++ p.done.flatMap fun e => leftTables e.raw.name e.source) (d.nodes.map fun n => (n.name, n.columns, n.stage)) = none ∧
      (∀ e ∈ p.done, e.raw ∈ f.static.content.nodes) ∧ d.readings = namesOf d.around d.steady (d.inputs.map (·.table)) d.trees d.target := by
  unfold run at h
  split at h
  · cases h
  · rename_i f hf
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i mg hprep
        split at h
        · cases h
        · rename_i p hfold
          split at h
          · cases h
          · rename_i d' hfin
            cases h
            unfold finished at hfin
            split at hfin
            · exact absurd hfin stopNeed_ne
            · split at hfin
              · cases hfin
              · split at hfin
                · cases hfin
                rename_i hdecl
                split at hfin
                · exact absurd hfin stopReasons_ne
                · rename_i cs hconv
                  split at hfin
                  · cases hfin
                  rename_i hfault
                  split at hfin
                  · cases hfin
                  rename_i hcached
                  dsimp only at hfin
                  split at hfin
                  case isFalse => cases hfin
                  obtain ⟨d0, hb, rfl⟩ := noticed_ok hfin
                  obtain ⟨ns, ap, rfl, -, hns⟩ := separated_facts (spanned_ok (besided_ok hb).1).1
                  have hshape := GoogleSql.Tree.stagesConv_shape (GoogleSql.Tree.Stages.conv_ok hconv).2.2.2
                  have hnames : cs.map (·.name) = (p.settled f.static.tr.name).done.map (·.raw.name) := by
                    simpa [treesOf, Function.comp_def] using congrArg (List.map (·.1)) hshape
                  refine ⟨f, p.settled f.static.tr.name, cs, hf, ⟨ns, ap, _, rfl⟩, by simpa [treesOf] using congrArg List.length hshape, hnames,
                    fun x hx => by simpa using List.findSome?_eq_none_iff.1 (Option.or_eq_none_iff.1 hfault).1 x hx, ⟨(Option.or_eq_none_iff.1 hcached).1, hdecl⟩, ?_, folded_raws hf hprep hfold, hns⟩
                  rw [(assembled_nodes (sha := sha) (i := i) hnames).1]
                  exact (Option.or_eq_none_iff.1 hfault).2

/-- The names of the readings of a delivered translation were checked, and the pipeline of the goals was converted with them. -/
theorem run_separate {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : run sha i = .ok (format, toFile, d)) :
    ∃ f, fixed sha i = .ok f ∧ d.Separate f.contracts := by
  unfold run at h
  split at h
  · cases h
  · rename_i f hf
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · rename_i d' hfin
            cases h
            unfold finished at hfin
            split at hfin
            · exact absurd hfin stopNeed_ne
            · split at hfin
              · cases hfin
              · split at hfin
                · cases hfin
                split at hfin
                · exact absurd hfin stopReasons_ne
                · split at hfin
                  · cases hfin
                  split at hfin
                  · cases hfin
                  dsimp only at hfin
                  split at hfin
                  case isFalse => cases hfin
                  obtain ⟨d0, hb, rfl⟩ := noticed_ok hfin
                  obtain ⟨ns, ap, -, hs, -⟩ := separated_facts (spanned_ok (besided_ok hb).1).1
                  exact ⟨f, hf, (hs rfl).told _⟩

theorem run_premises {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : run sha i = .ok (format, toFile, d)) :
    ∃ r nodes declared, ∀ p ∈ Adapter.closurePremises r nodes declared, p ∈ d.readingPremises := by
  obtain ⟨f, p, cl, -, ⟨_, _, _, rfl⟩, -⟩ := run_assembled h
  exact ⟨_, _, _, fun _ hp => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hp))⟩

theorem run_contracts {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : run sha i = .ok (format, toFile, d)) :
    ∃ cs, contractsOf sha i = .ok cs ∧ (∀ c, c ∈ cs ↔ c ∈ d.contracts ∨ c ∈ d.unusedContracts) ∧
      (∀ c ∈ d.contracts, ∃ n ∈ d.nodes, c.callee ∈ n.calls) ∧ ∀ c ∈ d.unusedContracts, ∀ n ∈ d.nodes, c.callee ∉ n.calls := by
  obtain ⟨f, p, cl, hf, ⟨_, _, _, rfl⟩, hlen, -⟩ := run_assembled h
  refine ⟨_, (fixed_facts hf).contracts, fun c => ?_, fun c hc => ?_, fun c hc n hn hx => ?_⟩
  · simp only [assembled, usedContracts, List.mem_filter]
    cases p.done.any (·.calls.contains c.callee) <;> simp
  · obtain ⟨e, he, hx⟩ := List.any_eq_true.1 (List.mem_filter.1 hc).2
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
    refine ⟨coreNode sha p.done[k] (cl[k]'(by omega)), List.mem_iff_getElem.2 ⟨k, by simp [assembled]; omega, by simp [assembled]⟩, ?_⟩
    simpa [coreNode] using hx
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hn
    simp only [assembled, List.length_zipWith] at hk
    have hd : p.done.any (·.calls.contains c.callee) = true := List.any_eq_true.2 ⟨p.done[k], List.getElem_mem _, by simpa [assembled, coreNode] using hx⟩
    have := (List.mem_filter.1 hc).2
    simp only [hd] at this; cases this

/-! ## The closure of the reading, as reachability -/

section
variable {e : Content} {refs : String → List String} {dg : Adapter.Definition → Digest}

theorem edge_deps {a b : String} : Dependency.Edge (toGraph refs dg e) a b ↔ b ∈ e.depsOf a := by
  have : ((toGraph refs dg e).find? a).map (·.declaredDeps) = (e.nodes.find? (·.name == a)).map (·.declaredDeps) := by
    simp only [Graph.find?, toGraph, List.find?_map, Option.map_map]; rfl
  constructor
  · rintro ⟨node, hf, hb⟩
    rw [hf] at this
    show b ∈ (Option.map _ _).getD []
    rw [← this]; exact hb
  · intro hb
    have hb : b ∈ ((e.nodes.find? (·.name == a)).map (·.declaredDeps)).getD [] := hb
    rw [← this] at hb
    cases hf : (toGraph refs dg e).find? a with
    | none => simp [hf] at hb
    | some node => exact ⟨node, hf, by simpa [hf] using hb⟩

theorem deps_name {a b : String} (h : b ∈ e.depsOf a) : a ∈ e.names := by
  have h : b ∈ ((e.nodes.find? (·.name == a)).map (·.declaredDeps)).getD [] := h
  cases hf : e.nodes.find? (·.name == a) with
  | none => simp [hf] at h
  | some n =>
    have := List.find?_some hf
    exact List.mem_map.2 ⟨n, List.mem_of_find?_eq_some hf, by simpa using this⟩

/-- The closure the reading delivers is what the declared dependencies reach, and nothing in it is circular. -/
theorem closure_exact {target : String} {C : List String} (h : Adapter.targetClosure e target = some C) :
    (∀ n, Reach (toGraph refs dg e) target n → n ∈ C ∨ (n ∈ e.sources ∧ n ∉ e.names)) ∧
    (∀ n ∈ C, Reach (toGraph refs dg e) target n) ∧
    ∀ n, Reach (toGraph refs dg e) target n → ¬ Path (toGraph refs dg e) n n := by
  obtain ⟨-, ht, h1, h2⟩ := Adapter.targetClosure_sound _ _ _ h
  have into : ∀ n, Reach (toGraph refs dg e) target n → n ∈ C ∨ (n ∈ e.sources ∧ n ∉ e.names) := by
    intro n hn
    induction hn with
    | refl => exact .inl ht
    | step _ he ih =>
      have he := edge_deps.1 he
      rcases ih with ih | ih
      · exact ((h1 _ ih).2 _ he).imp (·.1) id
      · exact absurd (deps_name he) ih.2
  refine ⟨into, ?_, fun n hn hp => ?_⟩
  · have key : ∀ k, ∀ n ∈ C, C.length - C.idxOf n ≤ k → Reach (toGraph refs dg e) target n := by
      intro k
      induction k with
      | zero => intro n hn hk; have := List.idxOf_lt_length_of_mem hn; omega
      | succ k ih =>
        intro n hn hk
        rcases h2 n hn with rfl | ⟨m, hm, hd⟩
        · exact .refl
        · refine .step (ih m hm ?_) (edge_deps.2 hd)
          rcases (h1 m hm).2 n hd with h | h
          · have := List.idxOf_lt_length_of_mem hm; omega
          · exact absurd (h1 n hn).1 h.2
    exact fun n hn => key _ n hn (Nat.le_refl _)
  · have down : ∀ {a b}, Path (toGraph refs dg e) a b → a ∈ C → (b ∈ C ∧ C.idxOf b < C.idxOf a) ∨ b ∉ e.names := by
      intro a b hp ha
      induction hp with
      | single he => exact ((h1 _ ha).2 _ (edge_deps.1 he)).imp id (·.2)
      | tail _ he ih =>
        have he := edge_deps.1 he
        rcases ih with ih | ih
        · rcases (h1 _ ih.1).2 _ he with h | h
          · exact .inl ⟨h.1, by omega⟩
          · exact .inr h.2
        · exact absurd (deps_name he) ih
    have start : ∀ {a b}, Path (toGraph refs dg e) a b → a ∈ e.names := by
      intro a b hp
      induction hp with
      | single he => exact deps_name (edge_deps.1 he)
      | tail _ _ ih => exact ih
    rcases into n hn with h | h
    · rcases down hp h with h' | h'
      · omega
      · exact h' (h1 n h).1
    · exact h.2 (start hp)

end

/-! ## The guarantees -/

section
variable {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d)
include h

/-- 題名: 変換が渡されたなら、その結果は、証明の対象が必要とする検査をすべて通っている

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_checked : d.Checked := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩ := run_facts (step_done h); exact h

omit h in
/-- The declared layout of a table with a state is the one its node was converted with. -/
theorem layout_output {n : String} {cols : List (String × GoogleSql.Core.SqlType)}
    (h : (modelColumns (outputTable n cols)).map (·.2) = cols.map (·.2)) : layout (outputTable n cols) = GoogleSql.Tree.layoutOf cols := by
  have key : ∀ (l : List Schema.Column) (k : Nat), (l.filterMap fun c => (columnType? c).map (c, ·)).length = l.length →
      placesFrom k l = (List.range' k l.length).map some := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons c l ih =>
      intro k hl
      cases hc : columnType? c with
      | none =>
        rw [List.filterMap_cons] at hl
        simp only [hc, Option.map_none, List.length_cons] at hl
        have := List.length_filterMap_le (fun c => (columnType? c).map (c, ·)) l
        omega
      | some t =>
        simp only [List.filterMap_cons, hc, Option.map_some, List.length_cons, Nat.add_right_cancel_iff] at hl
        simp [placesFrom, hc, ih (k + 1) hl, List.range'_succ]
  have hl := congrArg List.length h
  simp only [modelColumns, List.length_map] at hl
  rw [layout, h, key _ 0 (by simpa [outputTable] using hl), GoogleSql.Tree.layoutOf]
  simp [outputTable, List.range_eq_range', Function.comp_def]

omit h in
theorem find_present {p : String → GoogleSql.Core.Branch} {n : String} : ∀ (l : List GoogleSql.Tree.Converted),
    (∀ x ∈ l, x.hasState = true → layout (outputTable x.name x.cols) = GoogleSql.Tree.layoutOf x.cols) →
    ((((l.filter (·.hasState)).map fun x => outputTable x.name x.cols).filter fun t => (p t.table).present).find? (·.table = n)).map layout =
      match l.find? fun x => x.name = n ∧ x.hasState with
      | some x => if (p n).present then some (GoogleSql.Tree.layoutOf x.cols) else none
      | none => none
  | [], _ => rfl
  | x :: l, h => by
    have ih := find_present (p := p) (n := n) l fun y hy => h y (List.mem_cons_of_mem _ hy)
    have none' : (p n).present = false → ∀ m : List GoogleSql.Tree.Converted,
        (((m.filter (·.hasState)).map fun x => outputTable x.name x.cols).filter fun t => (p t.table).present).find? (·.table = n) = none := by
      intro hp m
      simp only [List.find?_eq_none, List.mem_filter, decide_eq_true_eq]
      rintro t ⟨-, ht⟩ rfl
      rw [hp] at ht; cases ht
    cases hs : x.hasState with
    | false => simpa [hs] using ih
    | true =>
      by_cases hn : x.name = n
      · cases hp : (p n).present with
        | false => rw [none' hp]; simp [hs, hn]
        | true =>
          have := h x List.mem_cons_self hs
          subst hn
          simp [hs, hp, outputTable] at this ⊢
          exact this
      · rw [List.find?_cons_of_neg (by simp [hn]), ← ih, List.filter_cons_of_pos hs, List.map_cons, List.filter_cons]
        split
        · rw [List.find?_cons_of_neg (by simp [outputTable, hn])]
        · rfl

omit h in
theorem states_types : ∀ {L : List GoogleSql.Tree.Converted}, (∀ x ∈ L, ∀ u, x.stage.state? = some u → u.cols = x.types) →
    (GoogleSql.Tree.stagesOf L).states.map (fun x => (x.1, x.2.cols)) = (L.filter (·.hasState)).map fun x => (x.name, x.types)
  | [], _ => rfl
  | x :: L, ht => by
    have ih := states_types (L := L) fun y hy => ht y (List.mem_cons_of_mem _ hy)
    have hx := ht x List.mem_cons_self
    simp only [GoogleSql.Tree.stagesOf, GoogleSql.Core.Stages.states, List.map_cons, List.filterMap_cons, List.filter_cons, GoogleSql.Tree.Converted.hasState] at ih ⊢
    cases hs : x.stage.state? with
    | none => simpa using ih
    | some u => simpa [hx u hs] using ih

omit h in
/-- What the conversion of the trees of a translation gives, in the words of the result. -/
theorem stages_agree {d : Delivered} {cs : List ContractDecl} {L : List GoogleSql.Tree.Converted}
    (hconv : GoogleSql.Tree.Stages.conv (d.treeDecls cs) d.trees d.target = .ok L)
    (hL : d.nodes.map (fun n => (n.name, n.columns, n.stage)) = L.map fun x => (x.name, x.cols, x.stage))
    (hst : d.states.map (fun t => (t.table, (modelColumns t).map (·.2))) = d.stages.states.map fun x => (x.1, x.2.cols)) :
    d.stages = GoogleSql.Tree.stagesOf L ∧ ∀ p, GoogleSql.Tree.caseDecls (d.treeDecls cs) L p = d.caseDecls cs p := by
  have hstages : d.stages = GoogleSql.Tree.stagesOf L := by
    have := congrArg (List.map fun x : String × List (String × GoogleSql.Core.SqlType) × GoogleSql.Core.Stage => (x.1, x.2.2)) hL
    simpa [Delivered.stages, GoogleSql.Tree.stagesOf, Function.comp_def] using this
  have hstates : d.states = (L.filter (·.hasState)).map fun x => outputTable x.name x.cols := by
    have := congrArg (fun l => (l.filter fun x : String × List (String × GoogleSql.Core.SqlType) × GoogleSql.Core.Stage => x.2.2.state?.isSome).map
      fun x => outputTable x.1 x.2.1) hL
    simpa [Delivered.states, CoreNode.hasState, GoogleSql.Tree.Converted.hasState, List.filter_map, Function.comp_def] using this
  obtain ⟨-, hin, -, hsc⟩ := GoogleSql.Tree.Stages.conv_ok hconv
  -- the declared schema of a state has the columns of its node
  have hlay : ∀ x ∈ L, x.hasState = true → layout (outputTable x.name x.cols) = GoogleSql.Tree.layoutOf x.cols := by
    have e := hst
    rw [hstates, hstages] at e
    have e2 := states_types (GoogleSql.Tree.stagesConv_types hsc)
    rw [e2, List.map_map] at e
    intro x hx hs
    have := List.map_inj_left.1 e x (List.mem_filter.2 ⟨hx, hs⟩)
    exact layout_output (Prod.mk.inj this).2
  refine ⟨hstages, fun p => ?_⟩
  have key : (GoogleSql.Tree.caseDecls (d.treeDecls cs) L p).tables = (d.caseDecls cs p).tables := by
    funext n
    have hp := find_present (p := p) (n := n) L hlay
    rw [← hstates] at hp
    simp only [GoogleSql.Tree.caseDecls, Delivered.caseDecls, treeDecls, List.find?_append, Delivered.present]
    cases hf : L.find? fun x => x.name = n ∧ x.hasState with
    | none =>
      rw [hf] at hp
      simp only [Option.map_eq_none_iff] at hp
      simp [Delivered.treeDecls, treeDecls, hp]
    | some x =>
      have hx := List.find?_some hf
      simp only [decide_eq_true_eq] at hx
      have hnm : n ∈ d.trees.names := by
        refine (GoogleSql.Tree.Stages.stateNames_sublist _).subset ?_
        rw [← GoogleSql.Tree.stagesConv_states hsc]
        exact hx.1 ▸ List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_of_find?_eq_some hf, hx.2⟩)
      have : d.inputs.find? (·.table = n) = none := by simpa [Delivered.treeDecls, treeDecls] using hin n hnm
      rw [hf] at hp
      rw [this, Option.none_or, hp]; rfl
  calc GoogleSql.Tree.caseDecls (d.treeDecls cs) L p
      = { d.treeDecls cs with tables := (GoogleSql.Tree.caseDecls (d.treeDecls cs) L p).tables } := rfl
    _ = d.caseDecls cs p := by rw [key]; rfl

/-- What the conversion of a delivered translation gives, in the words of the result. -/
theorem step_stages {cs : List ContractDecl} (hc : contractsOf sha i = .ok cs) :
    ∃ L, GoogleSql.Tree.Stages.conv (d.treeDecls cs) d.trees d.target = .ok L ∧ d.stages = GoogleSql.Tree.stagesOf L ∧
      ∀ p, GoogleSql.Tree.caseDecls (d.treeDecls cs) L p = d.caseDecls cs p := by
  obtain ⟨f, _, _, hf, _, _, _, _, _, _, hck, ⟨L, hconv, hL⟩, _⟩ := run_facts (step_done h)
  cases hf.contracts.symm.trans hc
  exact ⟨L, hconv, stages_agree hconv hL hck.states⟩

/-- 題名: 渡された変換の形式モデルは、どの場合でも、その場合に実行する文の解析木を順に並べたパイプラインを変換したものそのものである

場合とは、実行の前にどのテーブルが在り、どのテーブルに全件更新が求められたかである。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `cs` — 渡された契約の全体
* `p` — 場合。例: どのテーブルも既に在り、全件更新は求められていない -/
theorem step_converts {cs : List ContractDecl} (hc : contractsOf sha i = .ok cs) (p : String → GoogleSql.Core.Branch) :
    GoogleSql.Tree.Pipeline.conv (d.caseDecls cs p) (d.trees.nodes p) (d.trees.final d.target) = .ok (d.stages.closure p) := by
  obtain ⟨L, h1, h2, h3⟩ := step_stages h hc
  rw [← h3, h2]; exact GoogleSql.Tree.Stages.conv_case h1 p

/-- The target has the same name in the trees and in the model. -/
theorem step_final {cs : List ContractDecl} (hc : contractsOf sha i = .ok cs) (n : String) : d.stages.final n = d.trees.final n := by
  obtain ⟨L, h1, h2, -⟩ := step_stages h hc
  rw [h2]; exact GoogleSql.Tree.stagesOf_final h1 n

/-- 題名: 外部の入力テーブルと、実行の前の状態を持つテーブルの名前は、すべて異なる -/
theorem step_tables : ((d.inputs ++ d.states).map (·.table)).Nodup := by
  have h1 : (d.inputs.map (·.table)).Nodup := by
    obtain ⟨f, -, -, hf, -, -, -, -, h2, -⟩ := run_facts (step_done h)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hsrc⟩ := Adapter.delivered_target _ _ _ hf.delivered hf.report hf.target
    refine (h2.1.map _).nodup ?_
    obtain ⟨vs, hvs, hnd, hout⟩ := hf.sources
    rw [hvs]
    refine List.nodup_append.2 ⟨?_, hnd, ?_⟩
    · rw [show f.static.tr.sources = Adapter.closureSources f.static.content f.static.tr.closure from hsrc]
      exact (GoogleSql.Core.nodup_eraseDups _ _ (Nat.le_refl _)).filter _
    · rintro a ha b hb rfl
      exact (hout a hb).2.1 (List.mem_filter.1 ha).1
  obtain ⟨cs, hc, -⟩ := run_contracts (step_done h)
  obtain ⟨L, hconv, hL, -⟩ := step_stages h hc
  obtain ⟨hnd, hin, -, hsc⟩ := GoogleSql.Tree.Stages.conv_ok hconv
  have hst : d.states.map (·.table) = d.trees.stateNames := by
    rw [← GoogleSql.Tree.stagesConv_states hsc]
    have := (step_checked h).states
    have := congrArg (List.map (·.1)) this
    simp only [List.map_map, Function.comp_def] at this
    have e := congrArg (List.map (·.1)) (states_types (GoogleSql.Tree.stagesConv_types hsc))
    simp only [List.map_map, Function.comp_def] at e
    rw [this, hL, e]
  rw [List.map_append, hst]
  refine List.nodup_append.2 ⟨h1, (GoogleSql.Tree.Stages.stateNames_sublist _).nodup hnd, ?_⟩
  rintro a ha b hb rfl
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
  have := hin t.table ((GoogleSql.Tree.Stages.stateNames_sublist _).subset hb)
  simp only [Delivered.treeDecls, treeDecls, Option.map_eq_none_iff, List.find?_eq_none] at this
  exact this t ht (decide_eq_true rfl)

/-- 題名: 外部の入力テーブルは、どれも 1 回だけ宣言されている

Every external input table is declared once. -/
theorem step_inputs : (d.inputs.map (·.table)).Nodup :=
  (List.nodup_append.1 (List.map_append ▸ step_tables h)).1

omit h in
theorem filter_once {α β : Type} [DecidableEq β] {f : α → β} : ∀ {l : List α} {a : α}, (l.map f).Nodup → a ∈ l → l.filter (fun x => f x = f a) = [a]
  | b :: l, a, hn, ha => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hn
    rcases List.mem_cons.1 ha with rfl | ha
    · rw [List.filter_cons, ite_eq_left (by simp), List.filter_eq_nil_iff.2 fun x hx => ?_]
      simpa using fun e : f x = f a => h1 (e ▸ List.mem_map_of_mem hx)
    · rw [List.filter_cons, ite_eq_right (by simpa using fun e : f b = f a => h1 (e ▸ List.mem_map_of_mem ha)), filter_once h2 ha]

/-- 題名: 渡された変換の外部の入力テーブルは、どれも、プロジェクトのただ 1 つの宣言に、ほかの宣言が同じ行について述べる期限を加えたものである

**The inputs of a delivered translation are the declarations of the project**, each with the expiration that the other declarations state for the same rows
(`aged`).

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `declared` — プロジェクトが宣言したテーブル
* `t` — 入力テーブル。例: `p.raw.log_1` が期限つきで宣言されているときの `p.raw.log_*` -/
theorem step_inputs_declared : ∃ declared, Schema.ofJson i.schemas = .ok declared ∧
    ∀ t ∈ d.inputs, (declared.filter (·.table = t.table)).map (aged (agesOf declared)) = [t] := by
  obtain ⟨f, p, cs, hok, ⟨_, _, _, rfl⟩, -⟩ := run_assembled (step_done h)
  obtain ⟨declared, digest, h1, -, h2⟩ := (fixed_facts hok).declared
  obtain ⟨h3, h4⟩ := declaredSchemas_once h1
  refine ⟨declared, h3, fun t ht => ?_⟩
  obtain ⟨b, hb, e⟩ := h2 t (List.mem_filter.1 ht).1
  have hs : b.table = t.table := by simpa using List.find?_some hb
  have ha : i.ages = agesOf declared := by simp only [StepInput.ages, h3]
  rw [← hs, filter_once h4 (List.mem_of_find?_eq_some hb), List.map_singleton, ← ha, ← e]

/-- 題名: 渡された変換の対象は、自分の名前のテーブルかビューを必ず残す

テーブルを残さないことがあるのは、出力を宣言していない操作だけである。そのような操作は、後のノードを待たせることはできるが、検証の対象にはならない。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `n` — 対象のノード -/
theorem step_target_own : ∀ n ∈ d.nodes, n.name = d.target → n.source.own? n.name ≠ none := by
  obtain ⟨f, _, _, hf, -, -, -, -, -, h3, -, ⟨_, hconv, -⟩, -⟩ := run_facts (step_done h)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hcl, -, -, -⟩ := Adapter.delivered_target _ _ _ hf.delivered hf.report hf.target
  have hnd : (d.nodes.map (·.name)).Nodup := by rw [h3]; exact (Adapter.targetClosure_sound _ _ _ hcl).1
  obtain ⟨-, -, ⟨x, hx, h4, h5, -⟩, -⟩ := GoogleSql.Tree.Stages.conv_ok hconv
  intro n hn e h6
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
  have hmn : m = n := GoogleSql.Tree.unique_of_nodup hnd hm hn (h4.trans e.symm)
  change m.source.own? d.target = _ at h5
  rw [e] at h6
  rw [hmn, h6] at h5
  cases h5

/-- 題名: 渡された変換で、操作が自分の名前のほかに残すテーブルは、閉包のノードのものではなく、それを依存先に宣言するどのノードも、その操作が終わるのを待ち、残す操作は 1 つだけで、操作は前からあった行を読まず、宣言されていても外部の入力ではなく、閉包が読むワイルドカードテーブルの名前にも合わない

待つとは、宣言された依存をたどって、その操作に着くことである。外部の入力ではないので、証明の目標は、そのテーブルが実行の前に在ることも、宣言した列を
持つことも仮定しない。

述べていないこと: 操作が作って、終わりまでに消すテーブルのこと（どちらが先に終わるか決まっていない別の操作があれば、変換が断る。`leftFault?`）。宣言の無い名前や、ビューや外部テーブルを通して、書いたテーブルの行を読むノードが無いこと。閉包の外の処理が、そのテーブルを書かないこと。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `n` — 操作のノード
* `w` — 操作が自分の名前のほかに残すテーブル
* `m` — 閉包のノード
* `t` — 閉包が読む、宣言された入力テーブル -/
theorem step_operations : ∀ n ∈ d.nodes, ∀ w ∈ (n.source.others n.name).map (·.1),
    (∀ m ∈ d.nodes, m.name ≠ w) ∧
    (∀ m ∈ d.nodes, w ∈ m.dependencies → Waits (d.nodes.map fun m => (m.name, m.dependencies)) n.name m.name) ∧
    (∀ m ∈ d.nodes, w ∈ (m.source.others m.name).map (·.1) → m.name = n.name) ∧
    w ∉ n.reads ∧ ∀ t ∈ d.inputs, t.table ≠ w ∧ t.covers w = false := fun n hn w hw =>
  let ⟨h1, h2, h3, h4, h5⟩ := (step_checked h).ordered n hn w hw
  ⟨h1, fun m hm hd => waiters_waits _ (h2 m hm hd), h3, h4, h5⟩

/-- 題名: 渡された変換で、操作が作るテーブルをプロジェクトが宣言しているなら、宣言した列は、操作が作る列と、名前・型・順序のとおりに同じ

比べるのは、依存閉包が外部の依存先として挙げるテーブルである。違っていれば、変換は「入力が使えない」として断る。

述べていないこと: REQUIRED、長さ、桁の宣言が、操作の作る列と合うこと。それらは、操作が作るテーブルについては、前提にも使わない。閉包のどのノードも依存先に宣言していない
テーブルの宣言は、比べない。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep`、`tr` — 成果物の読み取りの報告と、対象の報告
* `declared`、`digest` — プロジェクトが宣言したテーブルと、その識別値
* `n` — 操作のノード
* `o` — 操作が自分の名前のほかに残すテーブルと、その最後の内容の名前
* `t` — そのテーブルの宣言 -/
theorem step_made_declared : ∃ rep tr declared digest, i.reading.report = some rep ∧ rep.target = some tr ∧
    declaredSchemas sha i rep.reading.extraction.content = .ok (declared, digest) ∧
    ∀ n ∈ d.nodes, ∀ o ∈ n.source.others n.name, o.1 ∈ tr.sources → ∀ t, declared.find? (·.table == o.1) = some t →
      declaredAs t (n.source.columnsOf o.2) = true := by
  obtain ⟨f, p, cs, hok, ⟨_, _, _, rfl⟩, -, hnames, -, hfault, -⟩ := run_assembled (step_done h)
  have hf := fixed_facts hok
  obtain ⟨declared, digest, h1, h2⟩ := hf.declared
  refine ⟨_, _, declared, digest, hf.report, hf.target, h1, fun n hn o ho hs t ht => ?_⟩
  have e : t.table = o.1 := by simpa using List.find?_some ht
  have hx : (n.name, n.source) ∈ treesOf p.done := by
    have := (assembled_nodes (sha := sha) (i := i) (f := f) (p := p) (cs := cs) hnames).2
    rw [treesOf, ← this]; exact List.mem_map.2 ⟨n, hn, rfl⟩
  have := declaredFault_none hfault.2 _ hx o ho _ (h2.1 t (e ▸ ht) (e ▸ hs)) ((aged_same _ t).1.trans e)
  simpa only [declaredAs, (aged_same _ t).2.1] using this

/-- Among the statements of a node that leaves a table of its own name there is the one that makes it, with the columns of the node. -/
theorem step_made : ∀ n ∈ d.nodes, n.source.own? n.name ≠ none → ∀ p : String → GoogleSql.Core.Branch, ∃ y ∈ n.source.nodes n.name (p n.name), y.name = d.trees.final n.name ∧
    d.trees.final n.name = (if n.source.isUpdate then GoogleSql.Core.after n.name else n.name) ∧ y.stmt.output.map (·.1) = n.columns.map (·.1) ∧
    y.stmt.output.mapM (fun c => GoogleSql.Tree.sqlType c.2.type) = .ok (n.columns.map (·.2)) := by
  obtain ⟨f, ds, me, -, -, -, -, -, -, -, -, ⟨L, hconv, hL⟩, hns⟩ := run_facts (step_done h)
  intro n hn hne p
  obtain ⟨_, _, e, _, _, ⟨_, -, -, hN⟩, e1, _, _, e4, _⟩ := hns n hn
  have ho := hN.origin
  have ho : n.source.own? n.name = some (if n.source.isUpdate then GoogleSql.Core.after n.name else n.name) := by
    cases hv : n.source.own? n.name with
    | none => exact absurd hv hne
    | some v =>
      rw [e1, e4] at hv ⊢
      exact congrArg some (ho.own hv)
  obtain ⟨hnd, -, -, hsc⟩ := GoogleSql.Tree.Stages.conv_ok hconv
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hn
  have hx : d.trees[k]? = some (n.name, n.source) := by simp [Delivered.trees, hk]
  have := congrArg (·[k]?) hL
  simp only [List.getElem?_map, hk, Option.map_some] at this
  cases hc : L[k]? with
  | none => simp [hc] at this
  | some c =>
    simp only [hc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
    obtain ⟨y, hy, h1, h2, h3⟩ := GoogleSql.Tree.stagesConv_output p hsc k _ c hx hc _ ho
    have hm := List.mem_of_getElem? hx
    have hf := GoogleSql.Tree.final_of_mem hnd hsc hm ho fun hu => by have hu : n.source.isUpdate = false := hu; simp [hu]
    exact ⟨y, hy, h1.trans hf.symm, hf, by rw [h2, this.2.1], by rw [h3, this.2.1]; rfl⟩

/-- 題名: 渡された変換のどのノードの列も、どの場合でも、そのノードのテーブルを作る文の解析木の、名前・型・順序のとおりの出力の列である

1 つの問い合わせのノードでは、その文は、その問い合わせである。自分の名前のテーブルを残さないノード（出力を宣言していない操作）については述べない。
検証の対象は、そのようなノードではない（`step_target_own`）。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `n` — 変換したノード
* `p` — 場合。例: テーブルはまだ無い -/
theorem step_outputs : ∀ n ∈ d.nodes, n.source.own? n.name ≠ none → ∀ p, ∃ y ∈ d.trees.nodes p, y.name = d.trees.final n.name ∧ y.stmt.output.map (·.1) = n.columns.map (·.1) ∧
    y.stmt.output.mapM (fun c => GoogleSql.Tree.sqlType c.2.type) = .ok (n.columns.map (·.2)) := by
  intro n hn hne p
  obtain ⟨y, hy, h1, -, h2⟩ := step_made h n hn hne p
  exact ⟨y, List.mem_flatMap.2 ⟨(n.name, n.source), List.mem_map_of_mem hn, hy⟩, h1, h2⟩

/-- 題名: 1 つの問い合わせのノードの列は、名前・型・順序のとおり、その問い合わせの解析木の出力の列である

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `n` — 変換したノード
* `v` — ビューか
* `s` — そのノードの問い合わせの解析木 -/
theorem step_columns : ∀ n ∈ d.nodes, ∀ v s, n.source = .single v s → n.columns.map (·.1) = s.output.map (·.1) ∧
    s.output.mapM (fun c => GoogleSql.Tree.sqlType c.2.type) = .ok (n.columns.map (·.2)) := by
  obtain ⟨f, ds, me, -, -, -, -, -, -, -, -, ⟨L, hconv, hL⟩, -⟩ := run_facts (step_done h)
  intro n hn v s hs
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hn
  obtain ⟨x, h1, h2, h3⟩ := GoogleSql.Tree.stagesConv_single (GoogleSql.Tree.Stages.conv_ok hconv).2.2.2 k n.name v s (by simp [Delivered.trees, hk, hs])
  have := congrArg (·[k]?) hL
  simp only [List.getElem?_map, hk, h1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
  rw [this.2.1]; exact ⟨h2, h3⟩

/-- 題名: 渡された変換のどのノードの出力の列にも、BigQuery の列の名前に使える文字だけの名前があり、大文字と小文字を区別しない重複は無い（ASCII の外の文字の大文字と小文字も区別しない）

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `n` — ノード
* `c` — ノードの出力の列の、名前と型 -/
theorem step_names : ∀ n ∈ d.nodes, (∀ c ∈ n.columns, c.1 ≠ "" ∧ Schema.columnName c.1 = true) ∧ (n.columns.map (fold ·.1)).Nodup ∧
    (n.columns.map (LetterCase.letterKey ·.1)).Nodup := by
  obtain ⟨f, ds, me, -, -, -, -, -, -, -, -, -, hn⟩ := run_facts (step_done h)
  intro n hn'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hf, -⟩ := hn n hn'
  have hf : nameFault? (n.columns.map (·.1)) = none := by
    unfold columnFault? at hf
    split at hf
    · cases hf
    · assumption
  obtain ⟨h1, h2, h3⟩ := nameFault_none hf
  exact ⟨fun c hc => h1 _ (List.mem_map_of_mem hc), by simpa [List.map_map, Function.comp_def] using h2,
    by simpa [List.map_map, Function.comp_def] using h3⟩

/-- 題名: 変換が渡されたとき、ジョブの後にも残る関数のそれぞれを、対象の依存閉包の中で定義するノードは、多くても 1 つである

関数の名前は、大文字と小文字を区別せずに比べる。定義は、ノードの送る文字列から見つける（`RawNode.defines`）。

述べていないこと: 見つけた定義に漏れが無いこと（スクリプトが定義した関数については `checkScopes_functions` が述べる）。閉包の外の処理が、同じ関数を定義しないこと。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `tr` — 対象と、その依存閉包
* `nodes` — 依存閉包のノード
* `n`、`m` — 違う場所にある 2 つのノード
* `f`、`g` — それぞれが定義する関数の名前。例: `p.d.f` -/
theorem step_functions : ∃ rep tr, i.reading.report = some rep ∧ rep.target = some tr ∧
    ∃ nodes : List RawNode, (∀ n ∈ nodes, n ∈ rep.reading.extraction.content.nodes) ∧ nodes.map (·.name) = tr.closure ∧
      nodes.Pairwise fun n m => ∀ f ∈ n.defines, ∀ g ∈ m.defines, GoogleSql.mayName f g = false := by
  obtain ⟨f, _, _, hf, -⟩ := run_facts (step_done h)
  refine ⟨_, _, hf.report, hf.target, f.static.sqls.map (·.1), fun n hn => ?_, by rw [List.map_map]; exact hf.names, hf.functions⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hn
  exact (hf.nodes x hx).1

/-- 題名: 渡された変換のどのノードの列にも、テーブルを作る文の分割とクラスタ化の句が挙げる列が、どれも、句の受け付ける型で在る

無い列や、受け付けない型の列を挙げる文は、BigQuery が断るので、作成は毎回失敗する。名前は、大文字と小文字を区別せずに比べる。

述べていないこと: 句が受け付ける型の一覧（公式文書から写したもの）が正しいこと。dbt の snapshot の句。既にあるテーブルの
分割とクラスタリングが、宣言と同じこと。後の文が列を変えるときの、作られたときの列は、`Script.Ends.laid` が述べる。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `n` — 変換したノード
* `raw` — 成果物から読み取った、同じ名前のノード
* `c` — 句が挙げる列の名前と、句の受け付ける型。例: `created_at`、`DATETIME` と `TIMESTAMP`
* `x` — ノードの出力の列の、名前と型 -/
theorem step_layout : ∃ rep, i.reading.report = some rep ∧ ∀ n ∈ d.nodes, ∀ raw ∈ rep.reading.extraction.content.nodes,
    raw.name = n.name → ∀ c ∈ raw.layout, ∃ x ∈ n.columns, carries c x = true := by
  obtain ⟨f, p, cl, hok, ⟨_, _, _, rfl⟩, -, hnames, hfault, -⟩ := run_assembled (step_done h)
  have hf := fixed_facts hok
  obtain ⟨-, -, -, -, -, -, -, -, hcons, -⟩ := Adapter.delivered_target _ _ _ hf.delivered hf.report hf.target
  refine ⟨_, hf.report, fun n hn raw hr hname c hc => ?_⟩
  have hfind := Adapter.find_by_name _ hcons.unique raw hr
  simp only [assembled] at hn
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hn
  simp only [List.length_zipWith] at hk
  have hp : k < p.done.length := by omega
  have hl : k < cl.length := by omega
  rw [List.getElem_zipWith] at hname ⊢
  have h1 := congrArg (·[k]?) hnames
  simp only [List.getElem?_map, List.getElem?_eq_getElem hp, List.getElem?_eq_getElem hl, Option.map_some, Option.some.injEq] at h1
  have hcn : cl[k].name = raw.name := h1.trans hname.symm
  exact outputFault_layout (hfault cl[k] (List.getElem_mem hl)) (by rw [hcn]; exact hfind) c hc

omit format toFile d h in
/-- The warnings of the reading about a node of the closure, on their way into the delivered translation. -/
theorem assembled_told {f : Fixed} {p : Progress} {cs : List GoogleSql.Tree.Converted} {w : Adapter.Warning} (hw : w ∈ f.static.report.reading.warnings)
    (hc : w.node ∈ f.static.tr.closure) (hd : w.code ≠ "disabled_table_is_input") :
    w ∈ (assembled sha i f p cs).warnings ∨ ∀ v, filterSettled p.done w = some v → v.placed f.static.tr.closure ∈ (assembled sha i f p cs).warnings := by
  have hc : f.static.tr.closure.contains w.node = true := List.contains_iff_mem.2 hc
  have hd : (w.code == "disabled_table_is_input") = false := by simpa using hd
  have mem : ∀ {x}, (if (usedInputs f p.done).any (·.table == w.node) then some w else (filterSettled p.done w).map (·.placed f.static.tr.closure)) = some x →
      x ∈ (assembled sha i f p cs).warnings := fun hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_filterMap.2 ⟨w, List.mem_filter.2 ⟨hw, by
        simp only [hd, hc, Bool.or_true, Bool.true_or, Bool.false_and, Bool.not_false, Bool.and_true]⟩, hx⟩))
  by_cases hin : (usedInputs f p.done).any (·.table == w.node) = true
  · exact .inl (mem (by rw [hin]; rfl))
  · exact .inr fun v hv => mem (by rw [ite_eq_right hin, hv]; rfl)

/-- 題名: 渡された変換のテーブルを作るノードの、どれかの文の結果に文字列の列があれば、データセットに既定の照合順序が無いことが、外部で確認する前提にある

データセットに既定の照合順序があると、そこに作るテーブルの文字列の列は、それを引き継ぎ、大文字と小文字を区別せずに比べられる。成果物には、書かれていない。
後で消すテーブルや、操作が作るほかのテーブルについても述べる。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `n` — 変換したノード
* `b` — 実行の場合。例: テーブルが無いとき
* `x` — その場合に実行する文の 1 つ
* `c` — 文の出力の列。例: `status`
* `t` — その型。例: STRING -/
theorem step_collation : ∀ n ∈ d.nodes, n.kind ≠ Adapter.kindName .view → ∀ b, ∀ x ∈ n.source.nodes n.name b, ∀ c ∈ x.stmt.output,
    ∀ t, c.2.type.sql? = some t → t.hasText = true → defaultCollationPremise ∈ d.readingPremises := by
  obtain ⟨f, p, cl, -, ⟨_, _, _, rfl⟩, -, -, -, -⟩ := run_assembled (step_done h)
  intro n hn hk b x hx c hc t ht hs
  simp only [assembled] at hn
  obtain ⟨k, hl, rfl⟩ := List.mem_iff_getElem.1 hn
  simp only [List.length_zipWith] at hl
  rw [List.getElem_zipWith] at hk hx
  have hv : ¬(p.done[k]'(by omega)).raw.kind = .view := fun e => hk (by simp only [coreNode, e])
  have ho : (p.done[k]'(by omega)).source.storesText = true :=
    storesText_nodes hx (List.any_eq_true.2 ⟨c, hc, by rw [ht]; exact hs⟩)
  refine List.mem_append_right _ (List.mem_append_left _ ?_)
  rw [ite_eq_left (List.any_eq_true.2 ⟨p.done[k]'(by omega), List.getElem_mem _, by simpa [hv] using ho⟩)]
  exact List.mem_singleton.2 rfl

/-- An external input, a node before the node `n`, or a table that an operation leaves: one before `n`, or `n` itself. -/
private def isPlaced (d : Delivered) (n t : String) : Prop :=
  t ∈ d.inputs.map (·.table) ∨ (t ∈ d.nodes.map (·.name) ∧ (d.nodes.map (·.name)).idxOf t < (d.nodes.map (·.name)).idxOf n) ∨
    ∃ m ∈ d.nodes, t ∈ (m.source.others m.name).map (·.1) ∧ (m.name = n ∨ (d.nodes.map (·.name)).idxOf m.name < (d.nodes.map (·.name)).idxOf n)

omit h in
/-- A node that waits for another one stands after it. -/
theorem waits_before {l : List (String × List String)} {names : List String} {n m : String} (hn : n ∈ names) (hl : ∀ x ∈ l, x.1 ∈ names)
    (ho : ∀ x ∈ l, ∀ a ∈ x.2, a ∈ names → names.idxOf a < names.idxOf x.1) (h : Waits l n m) : m ∈ names ∧ (n = m ∨ names.idxOf n < names.idxOf m) := by
  induction h with
  | self => exact ⟨hn, .inl rfl⟩
  | step hm ha _ ih =>
    have h1 := ho _ hm _ (Adapter.awaited_sub ha) ih.1
    refine ⟨hl _ hm, .inr ?_⟩
    rcases ih.2 with rfl | h2
    · exact h1
    · exact Nat.lt_trans h2 h1

/-- 意味: 渡されたスキーマの宣言のうち、行が期限で消えるものが、`tables` にも、その期限か、どの行も消えうるという期限を持って現れること。同じ名前のテーブルと、
ワイルドカードテーブルに名前で含まれるか、含むテーブルについて言う。 -/
def Aging (i : StepInput) (tables : List Schema.Table) : Prop :=
  ∀ a ∈ i.ages, ∀ u ∈ tables, a.table = u.table ∨ a.covers u.table = true ∨ u.covers a.table = true → u.expires = a.expires ∨ u.expires = .anyRow

/-- What is known of the node of the artifact a delivered node comes from. -/
theorem node_facts : ∃ rep ds cs, i.reading.outcome = .delivered ∧ i.reading.report = some rep ∧
    Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ contractsOf sha i = .ok cs ∧
    ∀ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, ∃ snap, (snap = true → n.name = d.target ∧ raw.kind.computed = true ∧ targetPremise raw ∈ d.readingPremises) ∧
      raw.name = n.name ∧ n.view = (!snap && raw.kind == .view) ∧ n.kind = Adapter.kindName raw.kind ∧ (raw.kind.computed = true → plainView raw = true) ∧ n.dependencies = raw.declaredDeps ∧ ∃ sql tables, queryOf cs raw = .ok sql ∧
        (ShownTables i (d.trees.before n.name) tables ∧ Origin snap (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables (movedBefore (d.trees.before n.name)) raw sql n.source) ∧
        (∀ t ∈ n.reads, t ∈ raw.declaredDeps ∧ isPlaced d n.name t) ∧ (∀ t ∈ tables.map (·.table), t ∈ raw.declaredDeps) ∧
          (∀ t ∈ raw.declaredDeps, t ≠ n.name ∧ (isPlaced d n.name t ∨ isExternal cs t = true ∨
            (t ∈ rep.reading.extraction.content.sources ∧ ∀ m ∈ d.nodes, t ∉ m.reads))) ∧
          (Aging i tables ∧ Sole tables) ∧
          (∀ p ∈ Adapter.outsidePremises rep.reading, raw.concerned p = true → p ∈ d.readingPremises ∧ raw.name ∈ d.concerning p) ∧
          (raw.expires.loses = true → Adapter.expirationPremise ∈ d.readingPremises) ∧
          (raw.kind = .operation → i.ages ≠ [] → Adapter.expirationPremise ∈ d.readingPremises) ∧
          (tables.any (·.expires.loses) = true → Adapter.expirationPremise ∈ d.readingPremises) ∧
          (∀ w ∈ raw.beside, w ∉ d.trees.names ∧ (relies n.name n.source w = true → w ∉ raw.shared) ∧ w ∉ raw.unlike ∧
            ∀ m ∈ d.nodes, m.name ≠ n.name → ((∃ raw' ∈ rep.reading.extraction.content.nodes, raw'.name = m.name ∧ w ∈ raw'.beside) ∧
              ((versionsLeft n.name n.source w = [] ∧ versionsLeft m.name m.source w = []) ∨ n.leavesAlone w = true ∨ m.leavesAlone w = true)) ∨ m.uses w = false) ∧ (∀ w ∈ raw.shared, w ∉ d.steady) ∧ (∀ t ∈ n.reads, t ∈ tables.map (·.table)) ∧
          (addedWarning n.name ∉ d.warnings → ∃ fades, OriginWith snap (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables (movedBefore (d.trees.before n.name)) raw sql fades n.source ∧
            mayAdd i.ages raw tables fades = false) ∧
          (snap = false → queryOnly raw = true → movedBefore (d.trees.before n.name) = [] → loses raw tables = false → ∀ s, n.source = .single false s →
            ∀ m ∈ s.scan.mentions, GoogleSql.Tree.current m ∈ n.reads ∧ (GoogleSql.Tree.current m ≠ m → m ∈ n.versions)) ∧
          (queryOnly raw = true → ∃ blind notes, Asked sha i n.name tables blind ∧ Noted snap ds i.responses cs (d.treeDecls cs).env blind tables (movedBefore (d.trees.before n.name)) raw sql n.source notes ∧
            ∀ t ∈ notes, (t ∈ GoogleSql.Tree.environmentPremises → t ∈ d.readingPremises) ∧ (GoogleSql.Tree.toConfirm t = true → (n.name, t) ∈ d.statementPremises)) := by
  obtain ⟨f, ds, me, hf, hds, hm, hc, h1, h2, h3, hck, -, hn⟩ := run_facts (step_done h)
  have deps : ∀ n ∈ d.nodes, f.static.content.depsOf n.name = n.dependencies := by
    intro n hn'
    obtain ⟨x, hx, e, _, -, ⟨_, -, -, hN⟩, e1, -, -, -, e8, -⟩ := hn n hn'
    obtain ⟨m1, -, -⟩ := hf.nodes (x.node, x.sql) (hm ▸ List.mem_map.2 ⟨x, hx, rfl⟩)
    obtain ⟨-, -, -, -, -, -, -, -, hcons, -⟩ := Adapter.delivered_target _ _ _ hf.delivered hf.report hf.target
    have hfind := Adapter.find_by_name _ hcons.unique x.node m1
    rw [e8, e1, hN.raw]
    show (Option.map _ (f.static.content.nodes.find? _)).getD [] = _
    rw [show f.static.content.nodes.find? (·.name == x.node.name) = some x.node from hfind]; rfl
  refine ⟨_, ds, _, hf.delivered, hf.report, hds, hf.contracts, fun n hn' => ?_⟩
  obtain ⟨x, hx, e, snap, hsnap, ⟨before, hbt, hbr, hN⟩, e1, e2, e3, e4, e8, e5, -, -, p1, p2, p3, p4, p5, -, p6, told, p7, ⟨blind, asked, noted⟩, p8⟩ := hn n hn'
  obtain ⟨hw, ho, -⟩ := hN.after hf fun b hb => by
    have : b.raw.name ∈ (d.trees.before n.name).map (·.1) := by rw [← hbt, treesOf, List.map_map]; exact List.mem_map_of_mem (f := fun d : Done => d.raw.name) hb
    obtain ⟨y, hy, ey⟩ := List.mem_map.1 this
    have hy := (List.takeWhile_sublist _).subset hy
    rw [← h3, ← ey, ← show d.trees.map (·.1) = d.nodes.map (·.name) from by simp [Delivered.trees]]; exact List.mem_map_of_mem hy
  have hbeg := hN.began
  rw [hbt] at hw ho hbeg
  obtain ⟨m1, m2, m3⟩ := hf.nodes (x.node, x.sql) (hm ▸ List.mem_map.2 ⟨x, hx, rfl⟩)
  dsimp only at m1 m2 m3
  obtain ⟨-, -, -, -, -, -, -, -, hcons, -, hcl, -, -, hsrc⟩ := Adapter.delivered_target _ _ _ hf.delivered hf.report hf.target
  obtain ⟨-, -, c3, -⟩ := Adapter.targetClosure_sound _ _ _ hcl
  have hname : n.name = x.node.name := by rw [e1, hN.raw]
  have hnC : x.node.name ∈ f.static.tr.closure := by rw [← hname, ← h3]; exact List.mem_map_of_mem hn'
  have hfind := Adapter.find_by_name _ hcons.unique x.node m1
  have hdeps : f.static.content.depsOf x.node.name = x.node.declaredDeps := by
    show (Option.map _ (f.static.content.nodes.find? _)).getD [] = _
    rw [show f.static.content.nodes.find? (·.name == x.node.name) = some x.node from hfind]; rfl
  -- a dependency is a node before this one, or a source that is no node
  have place : ∀ t ∈ x.node.declaredDeps, (t ∈ f.static.tr.closure ∧ f.static.tr.closure.idxOf t < f.static.tr.closure.idxOf x.node.name) ∨
      (t ∈ f.static.content.sources ∧ t ∉ f.static.content.names) := fun t ht => (c3 _ hnC).2 t (hdeps ▸ ht)
  have source : ∀ t ∈ x.node.declaredDeps, t ∈ f.static.content.sources ∧ t ∉ f.static.content.names → t ∈ f.static.tr.sources := by
    intro t ht hs
    rw [show f.static.tr.sources = Adapter.closureSources f.static.content f.static.tr.closure from hsrc]
    refine List.mem_eraseDups.2 (List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨_, hnC, hdeps ▸ ht⟩, ?_⟩)
    simp [Adapter.Content.external, hs.1, hs.2]
  have placed : ∀ t ∈ x.node.declaredDeps, t ∉ f.external → (∃ m ∈ d.nodes, t ∈ m.reads) ∨ t ∉ f.static.content.sources → isPlaced d n.name t := by
    intro t ht hx hr
    unfold isPlaced
    rcases place t ht with hp | hp
    · rw [h3, hname]; exact .inr (.inl hp)
    · by_cases hl : t ∈ d.trees.leaves
      · obtain ⟨y, hy, h4⟩ := List.mem_flatMap.1 hl
        obtain ⟨m, hm', rfl⟩ := List.mem_map.1 hy
        have hw := waiters_waits _ ((hck.ordered m hm' t h4).2.1 n hn' (by rw [e8, hN.raw]; exact ht))
        have := waits_before (names := d.nodes.map (·.name)) (List.mem_map_of_mem hm') (fun x hx => by
          obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx; exact List.mem_map_of_mem hk) (fun x hx a ha hin => by
          obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
          rw [h3] at hin ⊢
          have hkC : k.name ∈ f.static.tr.closure := h3 ▸ List.mem_map_of_mem hk
          rcases (c3 _ hkC).2 a (deps k hk ▸ ha) with hq | hq
          · exact hq.2
          · exact absurd (c3 _ hin).1 hq.2) hw
        exact .inr (.inr ⟨m, hm', h4, this.2⟩)
      · obtain ⟨vs, hvs, -, -⟩ := hf.sources
        have : t ∈ f.static.sources.map (·.table) :=
          hvs ▸ List.mem_append_left vs (List.mem_filter.2 ⟨source t ht hp, by simpa using hx⟩)
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 this
        exact .inl (List.mem_map_of_mem ((h2.2 u hu).2 ⟨(hr.resolve_right fun h => h hp.1).imp fun _ h => ⟨h.1, usesTable_reads h.2⟩, hl⟩))
  refine ⟨x.node, m1, snap, hN.raw ▸ hsnap, hname.symm, by rw [e2, hN.raw], by rw [e3, hN.raw], m3, by rw [e8, hN.raw], x.sql, e.tables, m2, ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ⟨fun he => ?_, ?_⟩, ⟨fun a ha u hu hau => ?_, hN.sole⟩,
    hN.raw ▸ p1, hN.raw ▸ p2, by rw [← hN.raw, ← hf.ages.1]; exact p3, p4, fun w hw => ⟨(p5 w (hN.raw ▸ hw)).1, hN.raw ▸ (p5 w (hN.raw ▸ hw)).2.1, hN.raw ▸ (p5 w (hN.raw ▸ hw)).2.2.1, fun m hm' hne => ((p5 w (hN.raw ▸ hw)).2.2.2 m hm' hne).imp_left fun ⟨⟨y, hy, h4, h5⟩, h6⟩ => ⟨⟨y.node, (hf.nodes (y.node, y.sql) (hm ▸ List.mem_map.2 ⟨y, hy, rfl⟩)).1, h4, h5⟩, h6⟩⟩, hN.raw ▸ p6, fun t ht => hN.reads t (e5 ▸ ht), fun quiet => ?_,
    fun hs hq hm hl s h1 => by rw [e5, p7]; exact hN.named hs (hN.raw ▸ hq) (hbt ▸ hm) (hN.raw ▸ hl) s (e4 ▸ h1),
    fun hq => ⟨blind, e.notes, e1 ▸ asked, by rw [← hN.raw, ← hN.sql, e4]; exact noted (hN.raw ▸ hq), fun t ht => e1 ▸ p8 t ht⟩⟩
  · rw [e4]; rw [hN.raw, hN.sql] at ho; exact ⟨hw, ho⟩
  · obtain ⟨h1, h2⟩ := hN.tables t (hN.reads t (e5 ▸ ht))
    exact ⟨h1, placed t h1 h2 (.inl ⟨n, hn', ht⟩)⟩
  · exact (hN.tables t ht).1
  · rcases place t ht with hp | hp
    · rw [he, hname] at hp; exact Nat.lt_irrefl _ hp.2
    · exact hp.2 (he ▸ hname ▸ (c3 _ hnC).1)
  · by_cases hx : t ∈ f.external
    · exact .inr (.inl (hf.external t hx).2)
    · by_cases hs : t ∈ f.static.content.sources ∧ ∀ m ∈ d.nodes, t ∉ m.reads
      · exact .inr (.inr hs)
      · refine .inl (placed t ht hx ?_)
        by_cases h1 : t ∈ f.static.content.sources
        · exact .inl (Classical.byContradiction fun h2 => hs ⟨h1, fun m hm h => h2 ⟨m, hm, h⟩⟩)
        · exact .inr h1
  · obtain ⟨h1, h2⟩ := hN.tables _ (List.mem_map_of_mem hu)
    rcases place _ h1 with hp | hp
    · -- no table of a node: those of the closure have no declaration, and no declared wildcard table concerns them
      obtain ⟨a1, a2, a3⟩ := hf.ages.2 a ha _ (c3 _ hp.1).1
      rcases hau with h3 | h3 | h3
      · exact absurd h3 a1
      · rw [a2] at h3; cases h3
      · exact absurd h3 (by simpa only [Schema.Table.covers, Schema.Table.wildcard, Bool.not_eq_true] using a3)
    · obtain ⟨vs, hvs, -, -⟩ := hf.sources
      have : u.table ∈ f.static.sources.map (·.table) := hvs ▸ List.mem_append_left vs (List.mem_filter.2 ⟨source _ h1 hp, by simpa using h2⟩)
      obtain ⟨t, ht, hte⟩ := List.mem_map.1 this
      have hexp := hN.ages t ht u hu hte.symm
      obtain ⟨declared, digest, hdecl, -, hback⟩ := hf.declared
      obtain ⟨b, hb, e⟩ := hback t ht
      have hbt : b.table = u.table := by rw [← hte]; simpa using List.find?_some hb
      have had : a ∈ declared ∧ a.expires.loses = true := by
        rw [(declaredSchemas_ages hdecl).1] at ha; exact List.mem_filter.1 ha
      by_cases hn : a.table = b.table
      · have : a = b := declaredSchemas_unique hdecl had.1 (List.mem_of_find?_eq_some hb) hn
        subst this
        rcases (aged_same i.ages a).2.2 with h3 | h3 <;> rw [e, h3] at hexp
        · exact hexp
        · exact .inr (hexp.elim id id)
      · have h3 : (aged i.ages b).expires = .anyRow := aged_any ha hn (by
          simp only [Schema.Table.covers, Schema.Table.wildcard, hbt] at hau ⊢
          exact hau.resolve_left (hbt ▸ hn))
        rw [e, h3] at hexp
        exact .inr (hexp.elim id id)
  · rw [e4]
    rw [hN.raw, hN.sql, hf.ages.1] at hbeg
    refine ⟨_, hbeg, ?_⟩
    rw [hf.ages.1, hN.raw] at told
    exact Bool.eq_false_iff.2 fun hc => quiet (hname ▸ told hc)

/-- **What a node writes beside its own table reaches no other node.**

題名: 渡された変換では、前後の文が書くほかのテーブルは、どの処理の名前でもない。ほかのノードは、それを使わないか、それを書くか作る。書くか作るなら、どちらのノードも、テーブルの新しい内容をどの文にも渡さないか、どちらかが、それを変えも読みもしない。書いた後の内容を後の文が読むノードがあれば、そのテーブルは、プロジェクトのほかの要素も書くもの（`shared`）には入っていない

だから、書いた後の内容は、書いたノード自身の後の文のほかには、モデルの中のどこにも渡らない。`shared` が何を言うかは `step_alone` が述べる。対象の行がそのテーブルの前の内容によらないことは、
書いたノードの後の文も読まないときに、`step_aside` が述べる（`Translate/Aside.lean`）。

述べていないこと: パイプラインの外で、そのテーブルをだれが読むか。成果物の文字列から、読み取りが見つけなかった書き込み（閉包の中なら、変換が断る。外なら、書いたノードが後で読むときに、
外部で確認する前提になる。`aloneText`）。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_beside : ∃ rep, i.reading.report = some rep ∧ ∀ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧
    ∀ w ∈ raw.beside, w ∉ d.trees.names ∧ (relies n.name n.source w = true → w ∉ raw.shared) ∧ w ∉ raw.unlike ∧
      ∀ m ∈ d.nodes, m.name ≠ n.name → ((∃ raw' ∈ rep.reading.extraction.content.nodes, raw'.name = m.name ∧ w ∈ raw'.beside) ∧
        ((versionsLeft n.name n.source w = [] ∧ versionsLeft m.name m.source w = []) ∨ n.leavesAlone w = true ∨ m.leavesAlone w = true)) ∨ m.uses w = false := by
  obtain ⟨rep, ds, cs, -, h2, -, -, hn⟩ := node_facts h
  refine ⟨rep, h2, fun n hn' => ?_⟩
  obtain ⟨raw, a1, snap, -, a2, -, -, -, -, sql, tables, -, -, -, -, -, -, -, -, -, -, a6, -⟩ := hn n hn'
  exact ⟨raw, a1, a2, a6⟩

/-- **Every tree is the reading of the answer to the request made of the compiled SQL of this run.**

題名: 渡された変換のどのノードの解析木も、成果物にあるそのノードの SQL から作った要求への答えを読んだものである

SQL は、1 つの問い合わせのノードではコンパイル済み SQL、前後に文を実行するノードと更新するノードでは、実行の種類ごとに、枠組みが送るジョブの
文字列（`Adapter.RawNode.jobs`）である。前後に文を実行する論理ビューでは、読んだ文のうち、ビューの問い合わせのほかには何も残らない
（`step_view_statements`）。要求は、その SQL と、宣言された依存先の表と、プロジェクトの契約と、スクリプトの中では、それより前の文が
作った表と変数とから作る（`Origin`）。

古い分割の行が期限で消えるテーブルを、ノードが読むか作るときだけ、読んだ木に、消えうる行が欠けていてもよいことを書き加える（`losing`、`Script.commands`）。

論理ビューは、モデルでも論理ビューである。マテリアライズドビューは、作成と更新の計算と、読む文に見えるビューとの 2 つになる
（`Tree.Stage.cached`）。例外は、テーブルの上の論理ビューか、マテリアライズドビューが対象のときの、その対象だけである（`snap`）。モデルでは、テーブルが
できた後に読んだ時点の結果を写し取った、最後のテーブルになり、そのことの前提（`targetPremise`）が、外部で確認する前提に載る。

述べていないこと: 解析器の答えが、その SQL を正しく解決したものであること。枠組みが、実際にその文字列を送ること。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `ds` — 記述子
* `cs` — 渡された契約の全体
* `n` — 変換したノード
* `raw` — 成果物から読み取った、同じ名前のノード
* `sql` — 解析した SQL。成果物にあるコンパイル済み SQL。プログラムが作るテーブルでは、契約と依存先から書いた問い合わせ（`queryOf_sql`、`queryOf_contract`）
* `tables` — 解析のときに宣言した表
* `snap` — ノードが、読んだ時点の結果を写し取ったテーブルとしてモデルに載る論理ビューかマテリアライズドビューかどうか -/
theorem step_origin : ∃ rep ds cs, i.reading.report = some rep ∧
    Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ contractsOf sha i = .ok cs ∧
    ∀ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧
      ∃ snap, (snap = true → n.name = d.target ∧ raw.kind.computed = true ∧ targetPremise raw ∈ d.readingPremises) ∧ n.view = (!snap && raw.kind == .view) ∧ ∃ sql tables, queryOf cs raw = .ok sql ∧ (∀ t ∈ tables, t.table ∈ raw.declaredDeps) ∧ ShownTables i (d.trees.before n.name) tables ∧
        Origin snap (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables (movedBefore (d.trees.before n.name)) raw sql n.source := by
  obtain ⟨rep, ds, cs, -, h2, h3, h4, hn⟩ := node_facts h
  refine ⟨rep, ds, cs, h2, h3, h4, fun n hn' => ?_⟩
  obtain ⟨raw, a1, snap, a0, a2, a3, -, -, -, sql, tables, a4, ⟨aw, a5⟩, -, a6, -⟩ := hn n hn'
  exact ⟨raw, a1, a2, snap, a0, a3, sql, tables, a4, fun t ht => a6 _ (List.mem_map_of_mem ht), aw, a5⟩

/-- **Wherever a run may meet the rows of the last one, that run is verified.** Whether it may is said of the statements alone (`FindsOld`), and not with what the conversion decides by.

題名: 文の並びの実行が、前の実行の残した行を見つけうるノードでは、渡された変換が、テーブルが在るときの処理を別に持つ

前の実行の残した行を見つけうるのは、ノードのテーブルを作るか、行を変えるか、消す最初の文が、`CREATE TABLE IF NOT EXISTS` のときである（`FindsOld`、`MeetsOld`）。毎回同じ文を送るノードでは、更新の処理が、全件更新の許された増分更新のノードでは、
テーブルが在るときの全件更新の処理が、それにあたる。逆に、別に持つのは、そのときに限る。1 つの問い合わせだけを送るノードには、前の文が無いので、述べることは無い。

述べていないこと: ほかの文で始まる並びが、前の実行の行を読まないこと。それは、テーブルが在るかどうかを知らずに読む文が、自分のテーブルの前の内容を読めないこと（`step_there`）による。

要るかどうかを言う文の並びは、変換がそのノードを読むときに宣言した依存先のテーブル（`ShownTables`）のもとで、ノードの送る文字列を実際に読んだものである。読めない並びについて、要らないと述べることは無い。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `ds` — 記述子
* `cs` — 渡された契約の全体
* `n` — 変換したノード
* `raw` — 成果物から読み取った、同じ名前のノード
* `tables` — 解析のときに宣言した、依存先のテーブル
* `c`、`u`、`refresh`、`rebuild` — 作成、更新、全件更新、テーブルが在るときの別の全件更新の、文の並び
* `creation`、`again` — 作成と、全件更新で送るジョブの文字列
* `xs`、`s` — 作成で送る文の並びと、その最後の文の後に見えるもの
* `ys`、`t` — 全件更新で送る文の並びと、その最後の文の後に見えるもの
* `own` — 作成の後のテーブル -/
theorem step_meets_old : ∃ rep ds cs, i.reading.report = some rep ∧
    Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ contractsOf sha i = .ok cs ∧
    ∀ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ (queryOnly raw = false → ∃ tables,
      (∀ t ∈ tables, t.table ∈ raw.declaredDeps) ∧ ShownTables i (d.trees.before n.name) tables ∧
      (raw.kind.computed = false → raw.incremental = none → ∃ creation xs s, jobsOf raw [] .create = .ok creation ∧
        Jobs (deskOf ds i.responses cs (d.treeDecls cs).env tables raw "create") 0 (.start raw.name none (aroundTables raw tables)) creation xs s ∧
        (MeetsOld raw xs ↔ ∃ c u, n.source = .update c u none none)) ∧
      ∀ inc, raw.incremental = some inc → ∃ c u refresh rebuild creation xs s own, n.source = .update c u refresh rebuild ∧ jobsOf raw [] .create = .ok creation ∧
        Jobs (deskOf ds i.responses cs (d.treeDecls cs).env tables raw "create") 0 (.start raw.name none (aroundTables raw tables)) creation xs s ∧ s.table? raw.name = some own ∧
        (inc.fullRefresh = .allowed → ∃ again ys t, jobsOf raw (own.cols.map (·.1)) .refresh = .ok again ∧
          Jobs (deskOf ds i.responses cs (d.treeDecls cs).env tables raw (if again = creation then "create" else "refresh")) 0 (.start raw.name none (aroundTables raw tables)) again ys t ∧
          (FindsOld raw.name ys ↔ rebuild.isSome = true))) := by
  obtain ⟨rep, ds, cs, -, h2, h3, h4, hn⟩ := node_facts h
  refine ⟨rep, ds, cs, h2, h3, h4, fun n hn' => ?_⟩
  obtain ⟨raw, a1, snap, -, a2, -, -, -, -, sql, tables, -, ⟨aw, a5⟩, -, a6, -⟩ := hn n hn'
  refine ⟨raw, a1, a2, fun hq => ⟨tables, fun t ht => a6 _ (List.mem_map_of_mem ht), aw, fun hk hi => ?_, fun inc hi => ?_⟩⟩ <;>
    generalize n.source = s at a5 ⊢ <;> obtain ⟨_, a5⟩ := a5
  · cases a5 with
    | query hq' => exact nomatch hq.symm.trans hq'
    | view _ hv => exact nomatch hk.symm.trans hv
    | script _ _ _ hc hg _ hm | only _ _ _ hc hg _ hm =>
      obtain ⟨_, _, _, hj, -⟩ := hg
      exact ⟨_, _, _, hc, hj, fun k => absurd ⟨_, _, hj, k⟩ hm, fun ⟨_, _, e⟩ => nomatch e⟩
    | operation _ _ _ hc hj _ _ _ _ _ hm => exact ⟨_, _, _, hc, hj, fun k => absurd k hm, fun ⟨_, _, e⟩ => nomatch e⟩
    | update hi' => exact nomatch hi.symm.trans hi'
    | keeps _ _ _ _ hc _ _ _ _ _ hw =>
      obtain ⟨_, _, hj, k⟩ := hw
      exact ⟨_, _, _, hc, hj, fun _ => ⟨_, _, rfl⟩, fun _ => k⟩
  · cases a5 with
    | query hq' => exact nomatch hq.symm.trans hq'
    | view _ _ hi' | script _ _ hi' | only _ _ hi' | operation _ _ hi' | keeps _ _ _ hi' => exact nomatch hi.symm.trans hi'
    | @update _ _ _ _ _ _ _ _ refresh rebuild hi' hj hends ho _ _ _ hcols hr hall _ =>
      cases hi.symm.trans hi'
      subst hcols
      obtain ⟨_, _, hends, -⟩ := hends
      refine ⟨_, _, _, _, _, _, _, _, rfl, hj, hends, ho, fun ha => ?_⟩
      obtain ⟨r, hr'⟩ := Option.isSome_iff_exists.1 (hall ha)
      obtain ⟨-, ts, h8, hg⟩ := hr r hr'
      cases rebuild with
      | none =>
        obtain ⟨⟨_, _, _, hj', -⟩, hm⟩ := hg
        exact ⟨ts, _, _, h8, hj', fun k => absurd ⟨_, _, hj', k⟩ hm, nofun⟩
      | some w =>
        obtain ⟨-, -, _, _, hj', k⟩ := hg
        exact ⟨ts, _, _, h8, hj', fun _ => rfl, fun _ => k⟩

/-- **No declared expiration is lost.**

題名: 行が期限で消えると宣言されたテーブルを読むか作る文には、どのノードでも、その期限か、どの行も消えうるという期限が書き加えられている

ノードの文を読むときに宣言した表（`tables`）は、宣言された期限を持つ（`Aging`）。そのテーブルを、前の操作が作り直していても同じである。操作の中で作るテーブルには、作った後の文にも、
その期限を書き加える（`operationCommands` に渡す `i.ages` と `declaredExpiry`）。ノードのテーブルには、期限つきの宣言が当たることが無い（`declaredSchemas_ages`）。ワイルドカードテーブルと、
それに含まれるテーブルの両方が宣言されていれば、片方の期限が、もう片方にも及ぶ（`aged`）。

述べていないこと: 宣言された期限が、実際の設定と同じこと。宣言に無い期限が無いこと。どちらも、外部で確認する前提である。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `ds` — 記述子
* `cs` — 渡された契約の全体
* `n` — 変換したノード
* `raw` — 成果物から読み取った、同じ名前のノード
* `sql` — 解析した SQL
* `tables` — 解析のときに宣言した表
* `snap` — ノードが、読んだ時点の結果を写し取ったテーブルとしてモデルに載るかどうか -/
theorem step_ages : ∃ rep ds cs, i.reading.report = some rep ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ contractsOf sha i = .ok cs ∧
    ∀ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ ∃ snap sql tables, queryOf cs raw = .ok sql ∧
      (∀ t ∈ tables, t.table ∈ raw.declaredDeps) ∧ ShownTables i (d.trees.before n.name) tables ∧ Aging i tables ∧
        Origin snap (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables (movedBefore (d.trees.before n.name)) raw sql n.source := by
  obtain ⟨rep, ds, cs, -, h2, h3, h4, hn⟩ := node_facts h
  refine ⟨rep, ds, cs, h2, h3, h4, fun n hn' => ?_⟩
  obtain ⟨raw, a1, snap, -, a2, -, -, -, -, sql, tables, a4, ⟨aw, a5⟩, -, a6, -, a7, -⟩ := hn n hn'
  exact ⟨raw, a1, a2, snap, sql, tables, a4, fun t ht => a6 _ (List.mem_map_of_mem ht), aw, a7.1, a5⟩

/-- 題名: 渡された変換にある、前後に文を実行する論理ビューやマテリアライズドビューの木は、送る文を読んで残ったただ 1 つの問い合わせである

残らないのは、行も列も変えない文（権限、説明）と、呼び出しを本体に置き換えた一時関数と、ビューを作る前に消す文である。テーブルに書く文、変数、検査などが
あれば、変換は渡されない。

述べていないこと: 残らなかった文が成功すること。これは、外部で確認する前提に挙げる。そのような文があるときに断る終了コード。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `ds` — 記述子
* `cs` — 渡された契約の全体
* `n` — 変換したノード
* `raw` — 成果物から読み取った、同じ名前のノード
* `tables` — 解析のときに宣言した表
* `v` — 論理ビューのまま載るか。対象として、読む問い合わせに見える値のまま写し取るときは、2 つ目の形になる
* `stmt` — 残った問い合わせの解析木 -/
theorem step_view_statements : ∃ rep ds cs, i.reading.report = some rep ∧
    Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ contractsOf sha i = .ok cs ∧
    ∀ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ (raw.kind.computed = true → queryOnly raw = false →
      ∃ tables v stmt, ShownTables i (d.trees.before n.name) tables ∧ OnlyQuery (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) tables (movedBefore (d.trees.before n.name)) raw stmt ∧
        (n.source = .single v stmt ∨ n.source = .single false stmt.read ∨ n.source = .single false stmt.answered ∨
          n.source = .cached stmt.answered)) := by
  obtain ⟨rep, ds, cs, -, h2, h3, h4, hn⟩ := node_facts h
  refine ⟨rep, ds, cs, h2, h3, h4, fun n hn' => ?_⟩
  obtain ⟨raw, a1, snap, -, a2, -, -, hp, -, sql, tables, -, ⟨aw, a5⟩, -⟩ := hn n hn'
  refine ⟨raw, a1, a2, fun hk hq => ?_⟩
  generalize n.source = s at a5
  obtain ⟨_, a5⟩ := a5
  cases a5 with
  | query hq' => rw [hq] at hq'; cases hq'
  | view _ _ _ hs => exact ⟨tables, !snap && raw.kind == .view, _, aw, hs, stageOf_forms ..⟩
  | script _ hk' | only _ hk' => rw [hk] at hk'; cases hk'
  | operation _ hk' | keeps _ hk' => rw [hk'] at hk; cases hk
  | update hi => have := hp hk; simp [plainView, hi] at this

/-- 題名: 渡された変換では、マテリアライズドビューは、対象のほかはどれも、作成と更新の計算と読む文に見えるビューとの組として載り、対象なら、読んだ時点の結果を写し取ったテーブルとして、前提の文とともに載る

黙って通常のテーブルや論理ビューとして扱うことは無い。どちらでも、問い合わせは、保存した値でも計算した値でも読まれうるもの（`Tree.Stmt.answered`）になる。

述べていないこと: BigQuery が、マテリアライズドビューの問い合わせに、問い合わせの結果の行で答えること（信頼境界）。前提の文の内容が成り立つこと。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `ds` — 記述子
* `cs` — 渡された契約の全体
* `n` — 変換したノード
* `raw` — 成果物から読み取った、同じ名前のノード
* `sql` — 解析した SQL
* `tables` — 解析のときに宣言した表
* `s` — ノードの問い合わせの解析木 -/
theorem step_materialized : ∃ rep ds cs, i.reading.report = some rep ∧
    Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ contractsOf sha i = .ok cs ∧
    ∀ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ (raw.kind = .materializedView →
      ∃ sql tables s, queryOf cs raw = .ok sql ∧ (∀ t ∈ tables, t.table ∈ raw.declaredDeps) ∧ ShownTables i (d.trees.before n.name) tables ∧
        ViewQuery (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) tables (movedBefore (d.trees.before n.name)) raw sql s ∧
        (n.name ≠ d.target → n.source = .cached s.answered) ∧
        (n.name = d.target → n.source = .single false s.answered ∧ targetPremise raw ∈ d.readingPremises)) := by
  obtain ⟨rep, ds, cs, -, h2, hds, hcs, hn⟩ := node_facts h
  obtain ⟨f, _, _, hf, -, -, -, -, -, h3, -, ⟨L, hconv, -⟩, -⟩ := run_facts (step_done h)
  obtain ⟨-, -, ⟨x, hx, hxn, -, hxc, -⟩, -⟩ := GoogleSql.Tree.Stages.conv_ok hconv
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hcl, -⟩ := Adapter.delivered_target _ _ _ hf.delivered hf.report hf.target
  have hnd : (d.nodes.map (·.name)).Nodup := h3 ▸ (Adapter.targetClosure_sound _ _ _ hcl).1
  refine ⟨rep, ds, cs, h2, hds, hcs, fun n hn' => ?_⟩
  obtain ⟨raw, a1, snap, a0, a2, -, -, hp, -, sql, tables, a4, ⟨aw, a5⟩, -, a6, -⟩ := hn n hn'
  refine ⟨raw, a1, a2, fun hk => ?_⟩
  have hkc : raw.kind.computed = true := by rw [hk]; rfl
  obtain ⟨s, hq, hs⟩ := a5.viewQuery hkc (hp hkc)
  rw [hk] at hs
  refine ⟨sql, tables, s, a4, fun t ht => a6 _ (List.mem_map_of_mem ht), aw, hq, fun hne => ?_, fun he => ?_⟩
  · cases snap with
    | true => exact absurd (a0 rfl).1 hne
    | false => exact hs
  · cases snap with
    | true => exact ⟨hs, (a0 rfl).2.2⟩
    | false =>
      -- the conversion refuses a target that is still a materialized view
      obtain ⟨m, hm, hmx⟩ := List.mem_map.1 (show x ∈ d.nodes.map fun n => (n.name, n.source) from hx)
      have e1 : m.name = x.1 := by rw [← hmx]
      have e2 : x.2 = m.source := by rw [← hmx]
      have e3 : m = n := GoogleSql.Tree.unique_of_nodup hnd hm hn' (e1.trans (hxn.trans he.symm))
      rw [e2, e3, hs] at hxc
      cases hxc

/-- 題名: 渡された変換にある、対象でないマテリアライズドビューの列は、どれも、保存した値と計算した値の違いをモデルに書ける型である

STRUCT や配列の中に配列か FLOAT64 の値がある列を持つマテリアライズドビューは、断られる。ほかの断る理由は `cachedFault?_sound` が述べる。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `n` — 変換したノード
* `q`、`cols` — マテリアライズドビューの問い合わせの計画と、列の型 -/
theorem step_cached : ∀ n ∈ d.nodes, ∀ q cols, n.stage = .cached q cols → cols.all GoogleSql.Tree.answerable = true := by
  obtain ⟨f, p, cs, -, ⟨_, _, _, rfl⟩, hlen, -, -, hc, -⟩ := run_assembled (step_done h)
  intro n hn q cols hs
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hn
  have hk' : k < p.done.length := by simp only [assembled, List.length_zipWith] at hk; omega
  simp only [assembled, List.getElem_zipWith, coreNode] at hs
  exact (cachedFault?_sound hc.1 (List.getElem?_eq_getElem hk') (List.getElem?_eq_getElem (by omega)) hs).1

/-- 題名: 渡された変換で対象になる論理ビューは、論理ビューのまま載るか、行の値を変えずに写し取る問い合わせとして載る

保存するときの変換（NULL の配列を空の配列に、-0.0 を 0.0 に）は、対象の論理ビューの行には行われない。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `ds` — 記述子
* `cs` — 渡された契約の全体
* `n` — 変換したノード
* `raw` — 成果物から読み取った、同じ名前のノード
* `sql` — 解析した SQL
* `tables` — 解析のときに宣言した表
* `s` — ノードの問い合わせの解析木。写し取るのは、対象のビューだけである -/
theorem step_view_rows : ∃ rep ds cs, i.reading.report = some rep ∧
    Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ contractsOf sha i = .ok cs ∧
    ∀ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ (raw.kind = .view →
      ∃ sql tables s, queryOf cs raw = .ok sql ∧ (∀ t ∈ tables, t.table ∈ raw.declaredDeps) ∧ ShownTables i (d.trees.before n.name) tables ∧
        ViewQuery (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) tables (movedBefore (d.trees.before n.name)) raw sql s ∧
        (n.source = .single true s ∨ n.name = d.target ∧ n.source = .single false s.read)) := by
  obtain ⟨rep, ds, cs, -, h2, h3, h4, hn⟩ := node_facts h
  refine ⟨rep, ds, cs, h2, h3, h4, fun n hn' => ?_⟩
  obtain ⟨raw, a1, snap, a0, a2, -, -, hp, -, sql, tables, a4, ⟨aw, a5⟩, -, a6, -⟩ := hn n hn'
  refine ⟨raw, a1, a2, fun hk => ?_⟩
  have hkc : raw.kind.computed = true := by rw [hk]; rfl
  obtain ⟨s, hq, hs⟩ := a5.viewQuery hkc (hp hkc)
  rw [hk] at hs
  refine ⟨sql, tables, s, a4, fun t ht => a6 _ (List.mem_map_of_mem ht), aw, hq, ?_⟩
  cases snap with
  | true => exact .inr ⟨(a0 rfl).1, hs⟩
  | false => exact .inl hs

/-- **The shape a run leaves is the shape the next run finds.**

題名: 渡された変換にある、前の内容を持ち越すノード（増分更新のノードと、自分のテーブルを `CREATE TABLE IF NOT EXISTS` で作ってから書くノード）では、更新も全件更新も、テーブルの NOT NULL と長さの制限と、既定の丸め方を、作成の後と同じままにし、ツールが列を比べる設定では、増分クエリの列が作成の後のテーブルの列と同じである

更新の文は、作成の後のテーブルを、実行の前のテーブルとして読む。更新が制限を変えれば、次の実行の前のテーブルは、もうそれではない。列を比べる設定は、
`onSchemaChange` の `IGNORE` 以外と、`on_schema_change` の `ignore` 以外である。違いがあれば、ツールは実行のたびに失敗するか、テーブルの列を
変えるので、変換は渡されない。同じ列とは、同じ名前（大文字と小文字を区別する）の列が互いに在ることで、dbt では型も同じことである
（`Tree.sameColumns`、`Tree.columnsWithin_iff`）。

操作と、増分更新でないテーブルには、全件更新が無く、更新で送るジョブの文字列は、作成と同じものである。増分更新のノードで、クエリの前の文が自分のテーブルを `CREATE TABLE IF NOT EXISTS` で作るときは、全件更新の同じ文字列を、テーブルが前に無いもの（`r`）と、在るもの（`w`）の 2 通りに読む。

述べていないこと: 実際に在るテーブルが、その列と制限を持つこと。ツールが、列に違いが無いときにテーブルを変えないこと。列の名前と型と順序が更新の後も
同じことは、変換の別の確認が述べる（`step_outputs`）。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `ds` — 記述子
* `cs` — 渡された契約の全体
* `n` — 変換したノード
* `raw` — 成果物から読み取った、同じ名前のノード
* `c`、`u`、`refresh`、`rebuild` — 作成、更新、全件更新、テーブルが在るときの別の全件更新の文の並び
* `fading` — 操作の文が、分割の期限を設定するテーブル。操作の SQL を、期限を知らずに一度読んで求める（`x0`、`s0`）。操作のほかでは空
* `tables` — 解析のときに宣言した表
* `start` — スクリプトの前に分かっている名前
* `own` — 作成の後のテーブル
* `creation`、`texts`、`again` — 作成、更新、全件更新で送るジョブの文字列
* `r`、`w` — 全件更新と、テーブルが在るときの別の全件更新が在るときの、その文の並び
* `s1`、`s2`、`s3`、`s4` — 作成、更新、全件更新、テーブルが在るときの別の全件更新の、最後の文の後に見えるもの
* `after`、`rebuilt` — 更新の後と、全件更新の後のテーブル
* `t`、`types` — ツールが列を比べる途中のテーブルと、型も比べるかどうか
* `commands` — 更新で送る文を読んだもの。`x` は、その 1 つ
* `cols` — 途中のテーブルの列
* `m` — 文が作るテーブルの名前と列 -/
theorem step_update_shape : ∃ rep ds cs, i.reading.report = some rep ∧
    Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ contractsOf sha i = .ok cs ∧
    ∀ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ ∀ c u refresh rebuild, n.source = .update c u refresh rebuild →
      ∃ fading tables start own creation texts s1 s2,
        (fading = [] ∨ raw.kind = .operation ∧ ∃ x0 s0, Jobs (deskOf ds i.responses cs (d.treeDecls cs).env tables raw "create") 0 (.start raw.name none start.there) creation x0 s0 ∧ fading = s0.fading) ∧
        jobsOf raw [] .create = .ok creation ∧ (jobsOf raw (own.cols.map (·.1)) .incremental = .ok texts ∨ raw.incremental = none ∧ texts = creation) ∧
        (createScript (fadingNode fading raw) start creation).Ends (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) c s1 ∧ s1.table? raw.name = some own ∧
        (updateScript (fadingNode fading raw) start own texts).Ends (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) u s2 ∧
        (∃ after, s2.table? raw.name = some after ∧ after.limited = own.limited ∧ after.even = own.even) ∧
        (∀ r, refresh = some r → ∃ again s3, jobsOf raw (own.cols.map (·.1)) .refresh = .ok again ∧
          (if rebuild.isSome then freshScript raw start own creation again else refreshScript raw start own creation again).Ends (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) r s3 ∧
          (∃ rebuilt, s3.table? raw.name = some rebuilt ∧ rebuilt.limited = own.limited ∧ rebuilt.even = own.even) ∧
          ∀ w, rebuild = some w → ∃ s4, (rebuildScript raw start own again).Ends (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) w s4 ∧
            ∃ rebuilt, s4.table? raw.name = some rebuilt ∧ rebuilt.limited = own.limited ∧ rebuilt.even = own.even) ∧
        ∀ t types, raw.staging? = some (t, types) → ∃ commands,
          Jobs (deskOf ds i.responses cs (d.treeDecls cs).env tables raw "incremental") 0 (updateScript raw start own texts).before texts commands s2 ∧
          (∃ x ∈ commands, ∃ cols, x.makes? = some (t, cols)) ∧
          ∀ x ∈ commands, ∀ m, x.makes? = some m → m.1 = t ∨ m.1 = raw.name → GoogleSql.Tree.sameColumns types own.cols m.2 = true := by
  obtain ⟨rep, ds, cs, -, h2, h3, h4, hn⟩ := node_facts h
  refine ⟨rep, ds, cs, h2, h3, h4, fun n hn' => ?_⟩
  obtain ⟨raw, a1, snap, -, a2, -, -, -, -, sql, tables, -, ⟨-, a5⟩, -⟩ := hn n hn'
  refine ⟨raw, a1, a2, fun c u refresh rebuild hs => ?_⟩
  generalize n.source = s at hs a5
  obtain ⟨_, a5⟩ := a5
  cases a5 with
  | query | view =>
    rcases stageOf_forms snap raw.kind _ with e | e | e | e <;> rw [e] at hs <;> cases hs
  | script | only | operation => cases hs
  | update _ hj hc ho _ ht hu hcols hr _ _ =>
    cases hs
    subst hcols
    obtain ⟨s2, hu⟩ := hu
    have hl := hu.limits rfl
    refine ⟨[], tables, _, _, _, _, _, s2, .inl rfl, hj, .inl ht, hc, ho, hu, hl, fun r e => ?_, fun t types hs => ?_⟩
    · obtain ⟨-, ts, h8, hg⟩ := hr r e
      cases rebuild with
      | none =>
        obtain ⟨⟨s3, hg⟩, -⟩ := hg
        have hl := hg.limits rfl
        exact ⟨ts, s3, h8, hg, hl, nofun⟩
      | some w =>
        obtain ⟨⟨s3, hg⟩, ⟨s4, hw⟩, -⟩ := hg
        have hl := hg.limits rfl
        have hl' := hw.limits rfl
        exact ⟨ts, s3, h8, hg, hl, fun _ e => by cases e; exact ⟨s4, hw, hl'⟩⟩
    · have hc := hu.columns rfl hs
      exact hc
  | keeps _ _ hk hi hj hc ho _ hu =>
    cases hs
    have hl := hu.limits rfl
    exact ⟨_, tables, _, _, _, _, _, _, hk.symm, hj, .inr ⟨hi, rfl⟩, hc, ho, hu, hl, nofun, fun t types hs => by simp [RawNode.staging?, hi] at hs⟩

/-- **The statement that is verified is written with the columns that dbt reads.**

題名: 渡された変換で、dbt の増分モデルと snapshot の更新の文は、pre-hook の後に対象のテーブルが持つ列の名前で書いたもので、copy_partitions の複製の元は、対象と同じ列を持つ。そのときの対象は、作成の後と同じ分割とクラスタ化を持つ

dbt は、pre-hook を送った後に、対象のテーブルの列を読み、その名前で `MERGE` などの文を書く。更新のスクリプトでは、本体より前の `k` 個のジョブの後に対象のテーブルが在り、文を書くのに使った、作成の後の
テーブル `own` と同じ名前の列を持つ。`snapshot` では、テーブルを作るジョブの直後にも、同じ名前の列を持つ。違えば、変換は断る。

`copy_partitions` では、分割を複製のジョブで置き換える。複製は値を変換せず、元のテーブルの列を使うので、次のジョブの後に、対象のテーブルと、複製の元の中間テーブルが、同じ列を、同じ型と制限で、同じ順に持つことも確かめる。

述べていないこと: dbt が列を読むのが、本体より前のジョブの後であること。`j` 個のジョブの最後が、テーブルを作るジョブであることと、`k` 個の次のジョブが、中間テーブルを作るジョブであること。`copy_partitions` のほかで、列の型と順序が同じこと。実際に在るテーブルが `own` の列を持つこと。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `ds` — 記述子
* `cs` — 渡された契約の全体
* `n` — 変換したノード
* `raw` — 成果物から読み取った、同じ名前のノード
* `c`、`u`、`refresh`、`rebuild` — 作成、更新、全件更新、テーブルが在るときの別の全件更新の文の並び
* `k` — 更新で、本体より前に送るジョブの数。例: `pre-hook` が 1 つなら 1
* `tables` — 解析のときに宣言した表
* `own` — 作成の後のテーブル
* `creation`、`texts` — 作成と更新で送るジョブの文字列
* `before`、`seen`、`t` — 列を読むまでの文、その後に見えるもの、そのときの対象のテーブル
* `source`、`f` — 複製の元の中間テーブルの名前と、そのテーブル
* `j` — `snapshot` の作成で、テーブルを作るジョブまでの数 -/
theorem step_columns_read : ∃ rep ds cs, i.reading.report = some rep ∧
    Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ contractsOf sha i = .ok cs ∧
    ∀ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ ∀ c u refresh rebuild k, n.source = .update c u refresh rebuild → raw.asked .incremental = some k →
      ∃ tables own creation texts, jobsOf raw [] .create = .ok creation ∧ jobsOf raw (own.cols.map (·.1)) .incremental = .ok texts ∧
        (∃ before seen t, Jobs (deskOf ds i.responses cs (d.treeDecls cs).env tables raw "incremental") 0 (.start raw.name (some own) (aroundTables raw tables)) (texts.take k) before seen ∧
          seen.table? raw.name = some t ∧ GoogleSql.Tree.sameColumns false own.cols t.cols = true) ∧
        (∀ source, raw.copySource = some source → ∃ before seen t f,
          Jobs (deskOf ds i.responses cs (d.treeDecls cs).env tables raw "incremental") 0 (.start raw.name (some own) (aroundTables raw tables)) (texts.take (k + 1)) before seen ∧
          seen.table? raw.name = some t ∧ seen.table? source = some f ∧ t.cols = f.cols ∧ t.limited = f.limited ∧ t.form = own.form) ∧
        ∀ j, raw.asked .create = some j → ∃ before seen t,
          Jobs (deskOf ds i.responses cs (d.treeDecls cs).env tables raw "create") 0 (.start raw.name none (aroundTables raw tables)) (creation.take j) before seen ∧
          seen.table? raw.name = some t ∧ GoogleSql.Tree.sameColumns false own.cols t.cols = true := by
  obtain ⟨rep, ds, cs, -, h2, h3, h4, hn⟩ := node_facts h
  refine ⟨rep, ds, cs, h2, h3, h4, fun n hn' => ?_⟩
  obtain ⟨raw, a1, snap, -, a2, -, -, -, -, sql, tables, -, ⟨-, a5⟩, -⟩ := hn n hn'
  refine ⟨raw, a1, a2, fun c u refresh rebuild k hs hk => ?_⟩
  generalize n.source = s at hs a5
  obtain ⟨_, a5⟩ := a5
  cases a5 with
  | query | view =>
    rcases stageOf_forms snap raw.kind _ with e | e | e | e <;> rw [e] at hs <;> cases hs
  | script | only | operation => cases hs
  | update _ hj hc ho _ ht hu hcols _ _ _ =>
    cases hs
    subst hcols
    obtain ⟨s2, hu⟩ := hu
    exact ⟨tables, _, _, _, hj, ht, hu.read hk rfl, fun source hs => hu.copied hk hs rfl, fun j hj => hc.read hj ho⟩
  | keeps _ _ _ hi => simp [Adapter.RawNode.asked, hi] at hk

/-- 題名: 渡された変換が読む過去の版は、どれも、もとのテーブルと同じ列を持つと宣言されていて、1 回の実行の中でただ 1 つの時点を指し、パイプラインの論理ビューの版でも、マテリアライズドビューの版でもない

もとのテーブルは、入力テーブルか、閉包のノードか、操作が自分の名前のほかに残すテーブルである。したがって、版を 1 つの入力テーブルとすることで、違う時点の行が同じものとされることも、ビューの問い合わせの失敗が見落とされることも無い。

述べていないこと: 宣言した列が、その時点のテーブルの列と同じであること。時点が計算でき、タイムトラベルの期間の中にあること。どちらも、外部で確認する前提（`versionPremise`）である。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `n` — 変換したノード
* `v` — ノードの問い合わせが読む、過去の版の名前。例: `p.raw.orders@past` -/
theorem step_versions : ∀ n ∈ d.nodes, ∀ v ∈ pastReads n.stage,
    versionColumns (d.inputs ++ (d.nodes.flatMap fun m => leftTables m.name m.source) ++ d.nodes.map fun m => outputTable m.name m.columns) v = true ∧ oneMoment d.stages v = true ∧
      versionOfView d.stages v = false := by
  obtain ⟨f, p, cs, -, ⟨_, _, _, rfl⟩, -, hnames, -, -, hp, -⟩ := run_assembled (step_done h)
  intro n hn v hv
  have e : (p.done.flatMap fun e => leftTables e.raw.name e.source) = (assembled sha i f p cs).nodes.flatMap fun m => leftTables m.name m.source := by
    have := congrArg (List.flatMap fun x : String × GoogleSql.Tree.Stage => leftTables x.1 x.2) (assembled_nodes (sha := sha) (i := i) (f := f) hnames).2
    simpa [Delivered.trees, List.flatMap_map] using this.symm
  rw [e] at hp
  simpa [Delivered.stages, Function.comp_def] using (pastFault?_none hp).2 (n.name, n.columns, n.stage) (List.mem_map.2 ⟨n, hn, rfl⟩) v hv

omit h in
theorem named_concerned {l : List (String × List String)} {p n : String} {ns : List String} (h : (p, ns) ∈ l) (hn : n ∈ ns) :
    n ∈ (l.filter (·.1 == p)).flatMap (·.2) :=
  List.mem_flatMap.2 ⟨(p, ns), List.mem_filter.2 ⟨h, beq_self_eq_true p⟩, hn⟩

/-- 題名: 集約関数か窓関数か外部の表関数に渡らない行での失敗が考えられる問い合わせがあれば、それを数えていないという前提が、そのノードの名前とともに、渡される変換の前提に載る

実行のどの場合の、どのノードのどの問い合わせについても、読むビューの問い合わせを開いて見る。考えられること（`Rel.Uncounted`）は、問い合わせの意味を定める計画と、関数が失敗しないための条件で述べ、報告がどう探すかによらない。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `p` — 実行の場合（どのテーブルが先に在るか、どれを全件更新するか）
* `c₁`、`c₂` — その場合に実行するもののうち、この問い合わせの前と後
* `m`、`y` — この問い合わせの結果のテーブルの名前と、そのノード
* `q` — その問い合わせ。例: 結合の上の `SUM(amount)` -/
theorem step_dropped : ∀ p c₁ m y c₂, GoogleSql.Core.Stages.closure d.stages p = c₁ ++ (m, y) :: c₂ → ∀ q, ((∃ ts, y = .result q ts) ∨ ∃ ts, y = .view q ts) → ((GoogleSql.Core.Closure.views [] c₁).plan q).Uncounted →
    droppedPremise ∈ d.readingPremises ∧ ∃ x ∈ d.stages, (m, y) ∈ x.2.closure x.1 (p x.1) ∧ x.1 ∈ d.concerning droppedPremise := by
  obtain ⟨f, u, cs, -, ⟨_, _, _, rfl⟩, -, hnames, -, -, -⟩ := run_assembled (step_done h)
  intro p c₁ m y c₂ e q hy hq
  have es : (assembled sha i f u cs).stages = cs.map fun x => (x.name, x.stage) := by
    have := congrArg (List.map fun x : String × List (String × GoogleSql.Core.SqlType) × GoogleSql.Core.Stage => (x.1, x.2.2)) (assembled_nodes (sha := sha) (i := i) (f := f) hnames).1
    simpa [Delivered.stages, List.map_map, Function.comp_def] using this
  obtain ⟨x, hx, hc, hm⟩ := droppedNodes_mem (vs := []) (ms := []) (fun _ => rfl) e hy hq
  replace hm : x.1 ∈ droppingNodes f.contracts (treesOf u.done) (cs.map fun x => (x.name, x.stage)) := withForms_mem (.inl (Eq.mp (congrArg (x.1 ∈ droppedNodes [] ·) es) hm))
  constructor
  · refine List.mem_append_right _ (List.mem_append_right _ ?_)
    rw [ite_eq_right (by simp only [List.isEmpty_iff]; exact List.ne_nil_of_mem hm)]
    exact List.mem_singleton.2 rfl
  · refine ⟨x, hx, hc, named_concerned (List.mem_append_right _ ?_) hm⟩
    split
    · rename_i hn; rw [hn] at hm; cases hm
    · exact List.mem_singleton.2 rfl

/-- 題名: 渡された変換では、1 つの文が、ビューを通して、同じテーブルを 2 つ以上の時点で読むことが無い

ビューの定義を開いて文が読むテーブルのうちに、過去の版と、同じテーブルの別の版か、いまの内容とがあれば、その 2 つは、どちらも、その文自身に書かれている。文自身に
両方を書くことは、公式の説明（query syntax の FOR SYSTEM_TIME AS OF）が、できないと述べている。その SQL を BigQuery が受け付けることは、外部で確認する前提である。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `pre`、`post` — ノードの前と後の処理の並び
* `n`、`x` — ノードの名前と処理
* `q` — そのノードの文の問い合わせ
* `a` — 文がビューを開いて読む、過去の版の名前。例: `p.raw.orders@past`
* `b` — 文がビューを開いて読む、同じテーブルの内容の名前。例: `p.raw.orders` -/
theorem step_moments : ∀ pre n x post, d.stages = pre ++ (n, x) :: post → ∀ q ∈ (runsOf x).flatten,
    ∀ a ∈ ((viewsAfter [] pre).plan q).tables, ∀ b ∈ ((viewsAfter [] pre).plan q).tables, GoogleSql.Tree.current a ≠ a →
      heldBy (d.inputs.map (·.table) ++ (d.nodes.flatMap fun m => (m.source.others m.name).map (·.1)) ++ d.nodes.map (·.name)) b = GoogleSql.Tree.current a →
        b = a ∨ b ∈ q.tables ∧ a ∈ q.tables := by
  obtain ⟨f, p, cs, -, ⟨_, _, _, rfl⟩, -, hnames, -, -, hp, -⟩ := run_assembled (step_done h)
  intro pre n x post he q hq a ha b hb hv hh
  have e : (p.done.flatMap fun e => leftTables e.raw.name e.source) = (assembled sha i f p cs).nodes.flatMap fun m => leftTables m.name m.source := by
    have := congrArg (List.flatMap fun x : String × GoogleSql.Tree.Stage => leftTables x.1 x.2) (assembled_nodes (sha := sha) (i := i) (f := f) hnames).2
    simpa [Delivered.trees, List.flatMap_map] using this.symm
  rw [e] at hp
  have h1 := (pastFault?_none hp).1
  have h2 : (((assembled sha i f p cs).nodes.map fun n => (n.name, n.columns, n.stage)).map fun y => (y.1, y.2.2)) = pre ++ (n, x) :: post := by
    rw [← he]; simp [Delivered.stages, Function.comp_def]
  rw [h2] at h1
  refine momentsOf_none (momentsIn_none h1 q hq) ha hb hv ?_
  rw [← hh]
  simp [List.map_flatMap, leftTables, outputTable, Function.comp_def]

/-- 題名: 渡された変換のどのノードも、成果物が依存先と宣言した表だけを読み、宣言された依存先は、読まないものも含めて変換に載り、ノード自身ではなく、並びでより前にあるか、閉包の操作が残すテーブルか、外部の入力か、契約が名前を挙げる外部の処理か、どのノードも読まないソースである

読む表は、どれも宣言されていて、外部の入力か、並びでより前にあるノードか、並びでより前にある操作が自分の名前のほかに残すテーブルである。読むとは、文が名前で挙げることで、参照されない WITH の中の表も含む。
宣言された依存先は、外部の入力か、並びでより前にあるノードか、閉包の操作が残すテーブルか、契約が名前を挙げる外部の処理（モデルやルーチンのように表でないもの）か、閉包のどのノードも
読まないソースである。操作が残すテーブルを、読まずに依存先に宣言するのは、その操作より後にあるノードか、残す操作自身である。読まないソースは、外部の入力に入らず、それについての前提は無い（`step_inputs_read`）。読まない依存先も変換の結果に載る（`Delivered.unread`）。どのノードも、自分自身を依存先に持たず、自分自身を
読まない。過去の時点の内容を読むこと（`FOR SYSTEM_TIME AS OF`）は、もとのテーブルを読むこととして数える。自分の書くテーブルを、過去の時点の内容で読むことだけは、ここに入らない。

述べていないこと: SQL の中の、解析器が答えに載せない参照。問い合わせが、宣言された依存先を実際に読むか呼ぶこと。成果物の宣言が、実際のプロジェクトの依存を正しく表していること。順序だけの依存は、
`ordering` に別に載る。更新するノードが読む、更新の前の自分の表は、依存先に含めない。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `cs` — 渡された契約の全体
* `n` — 変換したノード
* `raw` — 成果物から読み取った、同じ名前のノード
* `t` — 名前
* `m` — `t` を残す操作 -/
theorem step_reads_declared : ∃ rep cs, i.reading.report = some rep ∧ contractsOf sha i = .ok cs ∧
    ∀ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ n.dependencies = raw.declaredDeps ∧
      (∀ t ∈ n.reads, t ∈ raw.declaredDeps ∧ (t ∈ d.inputs.map (·.table) ∨
        (t ∈ d.nodes.map (·.name) ∧ (d.nodes.map (·.name)).idxOf t < (d.nodes.map (·.name)).idxOf n.name) ∨
        ∃ m ∈ d.nodes, t ∈ (m.source.others m.name).map (·.1) ∧ (d.nodes.map (·.name)).idxOf m.name < (d.nodes.map (·.name)).idxOf n.name)) ∧
      ∀ t ∈ raw.declaredDeps, t ≠ n.name ∧ (t ∈ d.inputs.map (·.table) ∨
        (t ∈ d.nodes.map (·.name) ∧ (d.nodes.map (·.name)).idxOf t < (d.nodes.map (·.name)).idxOf n.name) ∨
        (∃ m ∈ d.nodes, t ∈ (m.source.others m.name).map (·.1) ∧
          (m.name = n.name ∨ (d.nodes.map (·.name)).idxOf m.name < (d.nodes.map (·.name)).idxOf n.name)) ∨
        isExternal cs t = true ∨ (t ∈ rep.reading.extraction.content.sources ∧ ∀ m ∈ d.nodes, t ∉ m.reads)) := by
  obtain ⟨rep, ds, cs, -, h2, -, h4, hn⟩ := node_facts h
  refine ⟨rep, cs, h2, h4, fun n hn' => ?_⟩
  obtain ⟨raw, a1, -, -, a2, -, -, -, a7, sql, tables, -, -, a5, a6, a8, -⟩ := hn n hn'
  refine ⟨raw, a1, a2, a7, fun t ht => ⟨(a5 t ht).1, ?_⟩, fun t ht => ⟨(a8 t ht).1, ?_⟩⟩
  · rcases (a5 t ht).2 with h5 | h5 | ⟨m, hm, h6, h7⟩
    · exact .inl h5
    · exact .inr (.inl h5)
    · refine .inr (.inr ⟨m, hm, h6, h7.resolve_left fun e => ?_⟩)
      -- an operation does not read what it leaves
      obtain ⟨f, -, -, hf, -, -, -, -, -, h3, -⟩ := run_facts (step_done h)
      obtain ⟨-, -, -, -, -, -, -, -, -, -, hcl, -, -, -⟩ := Adapter.delivered_target _ _ _ hf.delivered hf.report hf.target
      have hnd : (d.nodes.map (·.name)).Nodup := by rw [h3]; exact (Adapter.targetClosure_sound _ _ _ hcl).1
      have : m = n := GoogleSql.Tree.unique_of_nodup hnd hm hn' e
      subst this
      exact (step_operations h m hm t h6).2.2.2.1 ht
  · rcases (a8 t ht).2 with (h5 | h5 | h5) | h5 | h5
    · exact .inl h5
    · exact .inr (.inl h5)
    · exact .inr (.inr (.inl h5))
    · exact .inr (.inr (.inr (.inl h5)))
    · exact .inr (.inr (.inr (.inr h5)))

/-- 意味: ノード `n` に、実行の種類 `path` が在ること。作成は、どのノードにも在る。増分更新は、更新の宣言が在るとき、全件更新は、その宣言が許すときである。 -/
def Has (n : RawNode) : Adapter.RunPath → Prop
  | .create => True
  | .incremental => n.incremental.isSome
  | .refresh => ∃ inc, n.incremental = some inc ∧ inc.fullRefresh = .allowed

/-- **Every table is written as it is named, on every path.**

題名: 渡された変換のどのノードでも、作成、増分更新、全件更新のどの文に書かれたテーブルの名前も、解析器がそこで見つけたテーブルの名前と、大文字と小文字まで同じである

1 つの問い合わせだけのノードでは、そのノードの問い合わせ（`queryOf`。コンパイル済みの SQL か、テーブルを作るプログラムの契約から書いたもの）を、ツールの書くとおりにテーブルを作る文にしたもの（`RawNode.wholeText`）について、そのほかのノードでは、実行の種類ごとに送るジョブの文字列のすべての文について述べる。
更新の宣言の無いノードで、自分のテーブルの前の内容を持ち越す操作は、テーブルが無いときと在るときの 2 度読む。そのどちらについても述べる。
前後に実行する文、書く先のテーブル、ツールの送る文、`EXECUTE IMMEDIATE` の文、手続きの本体、繰り返しの中の文も含む。解析器は、名前の大文字と小文字を
区別せずにテーブルを探すので、BigQuery では別のテーブルを読む文が、これが無ければ宣言されたテーブルを読む文として通る。解析器が見つけられるのは、要求に
載せた、宣言された依存先と、スクリプトが前の文で作ったテーブルだけである。答えの挙げるテーブルが、読み取った文から失われないことは、`Tree.read_written` と
`Tree.raw_written` が述べる。

述べていないこと: 解析器が答えに載せない参照。解析器の述べる場所が正しいこと。CREATE、DROP、ALTER、GRANT の対象の名前は、答えに書かれたままに載るので、ここには
含まれない。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `ds` — 記述子
* `cs` — 渡された契約の全体
* `n` — 変換したノード
* `raw` — 成果物から読み取った、同じ名前のノード
* `sql` — そのノードについて解析する SQL
* `tables` — 解析のときに宣言した表
* `columns` — 作成の後のテーブルの列
* `r`、`m` — 解析器への要求と、その答え
* `path` — 実行の種類。例: 増分更新
* `texts` — そのときに送るジョブの文字列
* `key` — 要求の名前に入る、実行の種類の名前 -/
theorem step_names_written : ∃ rep ds cs, i.reading.report = some rep ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ contractsOf sha i = .ok cs ∧
    ∀ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ ∃ sql tables columns, queryOf cs raw = .ok sql ∧
      (queryOnly raw = true → ∃ r m, request ds tables cs raw.name (raw.wholeText sql) = .ok r ∧ Answered ds i.responses r m ∧ AsWritten (raw.wholeText sql) m) ∧
      (queryOnly raw = false → ∀ path, Has raw path → ∃ texts key,
        jobsOf (if raw.kind.computed then { raw with contract := [] } else raw) (if path = .create then [] else columns) path = .ok texts ∧
        (deskOf ds i.responses cs (d.treeDecls cs).env tables raw key).AsWritten texts) ∧
      (raw.incremental = none → ∀ c u r w, n.source = .update c u r w → ∃ texts, jobsOf raw [] .create = .ok texts ∧
        (deskOf ds i.responses cs (d.treeDecls cs).env tables raw "incremental").AsWritten texts) := by
  obtain ⟨rep, ds, cs, -, h2, h3, h4, hn⟩ := node_facts h
  refine ⟨rep, ds, cs, h2, h3, h4, fun n hn' => ?_⟩
  obtain ⟨raw, a1, snap, -, a2, -, -, hpv, -, sql, tables, hsql, ⟨aw, a5⟩, -⟩ := hn n hn'
  generalize n.source = source at a5 ⊢
  obtain ⟨_, a5⟩ := a5
  cases a5 with
  | query hq ha hh =>
    obtain ⟨r, resp, payload, m, _, b1, b2, b3, b4, -, b5⟩ := ha
    refine ⟨raw, a1, a2, sql, tables, [], hsql, fun _ => ⟨r, m, b1, ⟨resp, payload, b2, b3, ?_⟩, b5⟩, fun e => absurd (hq.symm.trans e) (by decide),
      fun _ c u r w e => by rcases stageOf_forms snap raw.kind _ with e' | e' | e' | e' <;> rw [e'] at e <;> cases e⟩
    rw [(request_entry b1).2]; exact b4
  | view hq hk hi ho =>
    obtain ⟨texts, c, b1, ⟨s, _, _, hj, -⟩, -⟩ := ho
    refine ⟨raw, a1, a2, sql, tables, [], hsql, fun e => absurd (hq.symm.trans e) (by decide), fun _ path hp => ?_, fun _ c u r w e => by rcases stageOf_forms snap raw.kind _ with e' | e' | e' | e' <;> rw [e'] at e <;> cases e⟩
    cases path with
    | create => exact ⟨texts, _, by simpa only [hk, ↓reduceIte] using b1, hj.asWritten⟩
    | incremental => simp [Has, hi] at hp
    | refresh => simp [Has, hi] at hp
  | @script texts ns hq hk hi hj hg =>
    obtain ⟨s, _, _, hg, -⟩ := hg
    refine ⟨raw, a1, a2, sql, tables, [], hsql, fun e => absurd (hq.symm.trans e) (by decide), fun _ path hp => ?_, fun _ c u r w e => by cases e⟩
    cases path with
    | create => exact ⟨texts, _, by simpa only [hk, Bool.false_eq_true, ↓reduceIte] using hj, hg.asWritten⟩
    | incremental => simp [Has, hi] at hp
    | refresh => simp [Has, hi] at hp
  | @only texts stmt hq hk hi hj hg =>
    obtain ⟨s, _, _, hg, -⟩ := hg
    refine ⟨raw, a1, a2, sql, tables, [], hsql, fun e => absurd (hq.symm.trans e) (by decide), fun _ path hp => ?_, fun _ c u r w e => by cases e⟩
    cases path with
    | create => exact ⟨texts, _, by simpa only [hk, Bool.false_eq_true, ↓reduceIte] using hj, hg.asWritten⟩
    | incremental => simp [Has, hi] at hp
    | refresh => simp [Has, hi] at hp
  | @operation texts cs' s ws ns ms t hq hk hi hj hg =>
    refine ⟨raw, a1, a2, sql, tables, [], hsql, fun e => absurd (hq.symm.trans e) (by decide), fun _ path hp => ?_, fun _ c u r w e => by cases e⟩
    cases path with
    | create => exact ⟨texts, _, by simpa only [hk, Dependency.NodeKind.computed, Bool.false_eq_true, ↓reduceIte] using hj, hg.asWritten⟩
    | incremental => simp [Has, hi] at hp
    | refresh => simp [Has, hi] at hp
  | @keeps texts fading c s own u s' hq hk _ hi hj hc ho hm hu hf =>
    obtain ⟨_, _, hu, -⟩ := hu
    refine ⟨raw, a1, a2, sql, tables, [], hsql, fun e => absurd (hq.symm.trans e) (by decide), fun _ path hp => ?_, fun _ _ _ _ _ _ => ⟨texts, hj, hu.asWritten⟩⟩
    obtain ⟨_, _, hc, -⟩ := hc
    cases path with
    | create => exact ⟨texts, _, by simpa only [hk, Bool.false_eq_true, ↓reduceIte] using hj, hc.asWritten⟩
    | incremental => simp [Has, hi] at hp
    | refresh => simp [Has, hi] at hp
  | @update inc creation c s own columns texts u refresh rebuild hi hj hc ho hm ht hu hcols hr hall _ =>
    have hk : raw.kind.computed = false := Bool.eq_false_iff.2 fun e => by have := hpv e; simp [plainView, hi] at this
    refine ⟨raw, a1, a2, sql, tables, columns, hsql, fun e => by simp [queryOnly, hi] at e, fun _ path hp => ?_, fun e => by simp [hi] at e⟩
    simp only [hk, Bool.false_eq_true, ↓reduceIte]
    cases path with
    | create =>
      obtain ⟨_, _, hc, -⟩ := hc
      exact ⟨creation, _, by simpa only [↓reduceIte] using hj, hc.asWritten⟩
    | incremental =>
      obtain ⟨_, _, _, hu, -⟩ := hu
      exact ⟨texts, _, by simpa only [reduceCtorEq, ↓reduceIte] using ht, hu.asWritten⟩
    | refresh =>
      obtain ⟨inc', e, ha⟩ := hp
      cases hi.symm.trans e
      obtain ⟨r, hr'⟩ := Option.isSome_iff_exists.1 (hall ha)
      obtain ⟨-, ts, h8, hg⟩ := hr r hr'
      cases rebuild with
      | none =>
        obtain ⟨⟨_, _, _, hg, -⟩, -⟩ := hg
        exact ⟨ts, _, by simpa only [reduceCtorEq, ↓reduceIte] using h8, hg.asWritten⟩
      | some w =>
        obtain ⟨⟨_, _, _, hg, -⟩, -⟩ := hg
        exact ⟨ts, _, by simpa only [reduceCtorEq, ↓reduceIte] using h8, hg.asWritten⟩

/-- 題名: 渡された変換の外部の入力テーブルは、どれも、閉包のどれかのノードが、宣言された依存先として読むか、そのように読む表か、ノード自身の表か、ノードの操作がほかに残す表の、過去の版で、ノードの文が名前で挙げる

過去の版は、もとのテーブルの、過去の時点の内容である（例: `raw.orders@past`）。文の読まない版は、宣言してあっても入力に入らない。
実行の順序のためだけに宣言されたテーブルは、外部の入力に入らない。だから、証明目標が、SQL の読まないテーブルについての前提を置くことは無い。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `t` — 外部の入力テーブル。例: `raw.orders`
* `n` — ノード -/
theorem step_inputs_read : ∀ t ∈ d.inputs, ∃ n ∈ d.nodes, (t.table ∈ n.reads ∧ t.table ∈ n.dependencies) ∨
    (t.table ∈ n.versions ∧ (GoogleSql.Tree.current t.table ∈ n.reads ∧ GoogleSql.Tree.current t.table ∈ n.dependencies ∨
      GoogleSql.Tree.current t.table = n.name ∨ GoogleSql.Tree.current t.table ∈ (n.source.others n.name).map (·.1))) := by
  obtain ⟨f, -, -, -, -, -, -, -, h2, -⟩ := run_facts (step_done h)
  obtain ⟨rep, cs, -, -, hn⟩ := step_reads_declared h
  intro t ht
  obtain ⟨n, hn', hr⟩ := ((h2.2 t (h2.1.subset ht)).1 ht).1
  obtain ⟨raw, -, -, e, hd, -⟩ := hn n hn'
  simp only [CoreNode.uses, usesTable, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem, List.mem_cons] at hr
  exact ⟨n, hn', hr.imp (fun h => ⟨h, e ▸ (hd _ h).1⟩) fun h => ⟨h.1, h.2.imp_left fun h => ⟨h, e ▸ (hd _ h).1⟩⟩⟩

/-- 題名: 渡された変換のノードの名前は、すべて異なり、外部の入力テーブルの名前とも異なる -/
theorem step_apart : (d.nodes.map (·.name)).Nodup ∧ ∀ t ∈ d.inputs, t.table ∉ d.nodes.map (·.name) := by
  obtain ⟨f, -, -, hf, -, -, -, -, h2, h3, -⟩ := run_facts (step_done h)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hcl, -, -, hsrc⟩ := Adapter.delivered_target _ _ _ hf.delivered hf.report hf.target
  obtain ⟨c1, -, c3, -⟩ := Adapter.targetClosure_sound _ _ _ hcl
  rw [h3]
  refine ⟨c1, fun t ht hn => ?_⟩
  obtain ⟨vs, hvs, -, hout⟩ := hf.sources
  have h4 : t.table ∈ f.static.tr.sources := by
    rcases List.mem_append.1 (hvs ▸ List.mem_map_of_mem (f := Schema.Table.table) (h2.1.subset ht)) with h | h
    · exact (List.mem_filter.1 h).1
    · exact absurd hn (hout _ h).2.2
  rw [show f.static.tr.sources = Adapter.closureSources f.static.content f.static.tr.closure from hsrc] at h4
  have h5 := (List.mem_filter.1 (List.mem_eraseDups.1 h4)).2
  simp only [Adapter.Content.external, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq, decide_eq_false_iff_not] at h5
  exact h5.2 (c3 _ hn).1

/-- 題名: 変換が渡されたなら、読むシードの宣言は、成果物に書かれたことと食い違わない

NULL を許さない列や、ファイルが持てない形の列は無く、`column_types` に同じ名前で書かれた列の型は、宣言の型と同じである。

述べていないこと: ファイルの列や行。`column_types` に書かれていない列の型（dbt が推測する）。これらは、シードの読み込みについての警告が確認を求める
（`Adapter.Dbt.seed_read`、`step_input_warned`）。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `x` — ファイルから読み込まれるテーブル。例: `raw.country_names`
* `t` — 変換が使う、入力テーブルの宣言 -/
theorem step_seed_declared : ∃ rep, i.reading.report = some rep ∧
    ∀ x ∈ rep.reading.fileTables, ∀ t ∈ d.inputs, t.table = x.name → seedFault? x t = none := by
  obtain ⟨f, ds, me, hf, -, -, -, -, h2, -⟩ := run_facts (step_done h)
  exact ⟨_, hf.report, fun x hx t ht he => hf.seeds x hx t (h2.1.subset ht) he⟩

/-- 題名: SQL が全件更新の指定に依存しうることについての警告は、渡された変換のノードについてのものなら、必ず変換に載る

載らないのは、依存閉包に無いモデルについてのものだけである。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `w` — 読み取りの警告。例: `mart.valid_orders` のモデルについての `flag_dependence_not_checked`
* `x` — 渡された変換の警告 -/
theorem step_flag_warned : ∃ rep, i.reading.report = some rep ∧
    ∀ w ∈ rep.reading.warnings, w.node = "" → w.code ∈ Adapter.flagCodes → w.subject ∈ d.nodes.map (·.name) →
      ∃ x ∈ d.warnings, x.code = w.code ∧ x.subject = w.subject ∧ (x.confirm = w.confirm ∨ w.confirm = Adapter.filterPremise) := by
  obtain ⟨f', -, -, hf', -, -, -, -, -, hcl, -⟩ := run_facts (step_done h)
  obtain ⟨f, p, cl, hok, ⟨_, _, _, rfl⟩, hlen, -⟩ := run_assembled (step_done h)
  have hf := fixed_facts hok
  have er := Option.some.inj (hf'.report.symm.trans hf.report)
  have et := Option.some.inj (hf'.target.symm.trans (er ▸ hf.target))
  refine ⟨_, hf.report, fun w hw hn hc hs => ?_⟩
  have hs' : f.static.tr.closure.contains w.subject = true := by rw [List.contains_eq_mem, decide_eq_true_eq, ← et, ← hcl]; exact hs
  have hd : (w.code == "disabled_table_is_input") = false := by
    simp only [Adapter.flagCodes, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with e | e <;> rw [e] <;> decide +kernel
  have mem : ∀ {x}, (if (usedInputs f p.done).any (·.table == w.node) then some w else (filterSettled p.done w).map (·.placed f.static.tr.closure)) = some x →
      x ∈ (assembled sha i f p cl).warnings := fun hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_filterMap.2 ⟨w, List.mem_filter.2 ⟨hw, by
        rw [hs', hd, hn]; simp⟩, hx⟩))
  by_cases hin : (usedInputs f p.done).any (·.table == w.node) = true
  · exact ⟨w, List.mem_append_left _ (mem (by rw [hin]; rfl)), rfl, rfl, .inl rfl⟩
  · have placed : ∀ v : Adapter.Warning, (v.placed f.static.tr.closure).code = v.code ∧ (v.placed f.static.tr.closure).subject = v.subject ∧
        (v.placed f.static.tr.closure).confirm = v.confirm := fun v => by unfold Adapter.Warning.placed; split <;> exact ⟨rfl, rfl, rfl⟩
    cases hv : filterSettled p.done w with
    | none =>
      obtain ⟨y, -, -, ew, -⟩ := filterSettled_none hv
      have : w.code = "setting_premise" := by rw [ew]; rfl
      rw [this] at hc
      simp [Adapter.flagCodes] at hc
    | some v =>
      have e : v.code = w.code ∧ v.subject = w.subject ∧ (v.confirm = w.confirm ∨ w.confirm = Adapter.filterPremise) := by
        unfold filterSettled at hv
        split at hv
        · cases hv; exact ⟨rfl, rfl, .inl rfl⟩
        · rename_i y hy
          have hp := List.find?_some hy
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hp
          have : w.code = "setting_premise" := hp.2.elim (fun e => by rw [e]; rfl) (·.1.2)
          rw [this] at hc
          simp [Adapter.flagCodes] at hc
      obtain ⟨p1, p2, p3⟩ := placed v
      exact ⟨_, List.mem_append_left _ (mem (by rw [ite_eq_right hin, hv]; rfl)), p1.trans e.1, p2.trans e.2.1, by rw [p3]; exact e.2.2⟩

/-- 題名: 読み取りの警告のうち、渡された変換の入力テーブルについてのものは、すべて変換に載る

シードの読み込みについて外で確認する事実も、ここに含まれるので、シードを読む変換から落ちることは無い。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `w` — 読み取りの警告。例: シード `raw.country_names` の読み込みについてのもの -/
theorem step_input_warned : ∃ rep, i.reading.report = some rep ∧
    ∀ w ∈ rep.reading.warnings, w.node ∈ d.inputs.map (·.table) → w ∈ d.warnings := by
  obtain ⟨f, p, cl, hfix, ⟨_, _, _, rfl⟩, -⟩ := run_assembled (step_done h)
  have hf := fixed_facts hfix
  refine ⟨_, hf.report, fun w hw hn => ?_⟩
  have hn' : w.node ∈ f.static.sources.map (·.table) := (List.filter_sublist.map _).subset hn
  have hl : w.node ∉ (treesOf p.done).leaves := by
    obtain ⟨t, ht, e⟩ := List.mem_map.1 hn
    have := (List.mem_filter.1 ht).2
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
    exact e ▸ this.2
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_filterMap.2 ⟨w, List.mem_filter.2 ⟨hw, ?_⟩, ?_⟩)))
  · have e : (f.static.tr.sources ++ f.static.sources.map (·.table)).contains w.node = true := List.contains_iff_mem.2 (List.mem_append_right _ hn')
    rw [e]
    simp [hl]
  · obtain ⟨t, ht, e⟩ := List.mem_map.1 hn
    have h1 : (usedInputs f p.done).any (·.table == w.node) = true := List.any_eq_true.2 ⟨t, ht, by rw [e]; exact beq_self_eq_true _⟩
    simp only [h1, ite_true]

/-- 題名: 渡された変換が読むワイルドカードテーブルに名前の合うシードと無効なテーブルは、名前で読まないものも、すべて警告に挙がる

ワイルドカードテーブルの行には、名前の合うテーブルの行も含まれるので、それを書き込む時期と行を、外で確認する。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `x` — 入力として読むシードか無効なテーブルの名前。例: `raw.events_old`
* `t` — 変換が使う、入力テーブルの宣言。例: `raw.events_*`
* `w` — その警告。例: 種類 `wildcard_covers_input` の警告 -/
theorem step_covered_input_warned : ∃ rep, i.reading.report = some rep ∧
    ∀ x ∈ rep.reading.projectInputs, x ∉ d.inputs.map (·.table) → ∀ t ∈ d.inputs, t.covers x = true →
      ∃ w ∈ d.warnings, w.code = "wildcard_covers_input" ∧ w.node = x := by
  obtain ⟨f, p, cl, hfix, ⟨_, _, _, rfl⟩, -⟩ := run_assembled (step_done h)
  have hf := fixed_facts hfix
  refine ⟨_, hf.report, fun x hx hn t ht hc => ?_⟩
  have hn' : x ∉ (usedInputs f p.done).map (·.table) := hn
  have ht' : t ∈ (usedInputs f p.done) := ht
  have h1 : (usedInputs f p.done).any (fun s => s.table == x) = false := by
    cases hb : (usedInputs f p.done).any (fun s => s.table == x) with
    | false => rfl
    | true =>
      obtain ⟨s, hs, e⟩ := List.any_eq_true.1 hb
      exact absurd (List.mem_map.2 ⟨s, hs, eq_of_beq e⟩) hn'
  have h2 : (usedInputs f p.done).any (fun s => s.covers x) = true := List.any_eq_true.2 ⟨t, ht', hc⟩
  refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, ?_⟩, rfl⟩))), rfl, rfl⟩
  simp [h1, h2]

/-- 題名: 渡された変換の対象とノードは、成果物の読み取りが決めた対象とその依存閉包で、依存先が先に並び、どれも対応範囲の中にある

依存閉包に、必要なコンパイル結果の不足も、読み取りの時点で分かる対応範囲外の理由も無く、論理ビューとマテリアライズドビューに、更新の宣言も、NULL を許さない列の宣言も無い。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `raw` — 読み取ったノードのうち、依存閉包にあるもの -/
theorem step_closure : i.reading.outcome = .delivered ∧ ∃ rep, i.reading.report = some rep ∧
    Adapter.targetClosure rep.reading.extraction.content d.target = some (d.nodes.map (·.name)) ∧
    Adapter.closureMissing rep.reading.extraction.content (d.nodes.map (·.name)) = [] ∧
    ∀ raw ∈ rep.reading.extraction.content.nodes, raw.name ∈ d.nodes.map (·.name) → raw.unsupported = [] ∧ (raw.kind.computed = true → plainView raw = true) := by
  obtain ⟨f, ds, me, hf, -, -, -, h1, -, h3, -⟩ := run_facts (step_done h)
  obtain ⟨-, -, -, -, -, -, -, -, hcons, -, hcl, hmiss, huns, -⟩ := Adapter.delivered_target _ _ _ hf.delivered hf.report hf.target
  refine ⟨hf.delivered, _, hf.report, by rw [h1, h3]; exact hcl, by rw [h3]; exact hmiss, fun raw hraw hC => ?_⟩
  rw [h3] at hC
  constructor
  · cases hu : raw.unsupported with
    | nil => rfl
    | cons a as =>
      have := Adapter.closureUnsupported_complete _ hcons.unique _ raw hraw hC a (by simp [hu])
      rw [huns] at this; cases this
  · rw [← hf.names] at hC
    obtain ⟨x, hx, hxn⟩ := List.mem_map.1 hC
    obtain ⟨hmem, -, hinc⟩ := hf.nodes x hx
    have a1 := Adapter.find_by_name _ hcons.unique raw hraw
    have a2 := Adapter.find_by_name _ hcons.unique x.1 hmem
    rw [hxn] at a2
    have : raw = x.1 := Option.some.inj (a1.symm.trans a2)
    rw [this]; exact hinc

/-- 題名: 渡された変換のノードは、成果物の宣言された依存をたどって対象から届くノードとちょうど一致し、循環は無い

比べる相手は、変換の結果ではなく、成果物から読み取った内容（`rep.reading.extraction.content`）の依存グラフである。届くもののうち
並びに無いものは、成果物が宣言するソースである。グラフのうち、SQL が挙げるテーブルとノードの識別値（`refs`、`dg`）は、どう与えても
結論は変わらない。順序だけの依存は、グラフに入らない。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体。例: `mart.valid_orders` を対象とする最後の段の入力
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換。例: `mart.valid_orders` 1 ノードの変換
* `refs`、`dg` — SQL が挙げるテーブルの求め方と、ノードの識別値の求め方。例: 任意
* `rep` — 成果物の読み取りの報告。例: ノード 31 個の読み取りの報告
* `n` — 名前。例: `stg.orders` -/
theorem step_closure_exact (refs : String → List String) (dg : Adapter.Definition → Digest) : ∃ rep, i.reading.report = some rep ∧
    (∀ n, Reach (toGraph refs dg rep.reading.extraction.content) d.target n →
      n ∈ d.nodes.map (·.name) ∨ n ∈ rep.reading.extraction.content.sources) ∧
    (∀ n ∈ d.nodes.map (·.name), Reach (toGraph refs dg rep.reading.extraction.content) d.target n) ∧
    ∀ n, Reach (toGraph refs dg rep.reading.extraction.content) d.target n → ¬ Path (toGraph refs dg rep.reading.extraction.content) n n := by
  obtain ⟨-, rep, hr, hc, -⟩ := step_closure h
  obtain ⟨h1, h2, h3⟩ := closure_exact (refs := refs) (dg := dg) hc
  exact ⟨rep, hr, fun n hn => (h1 n hn).imp id (·.1), h2, h3⟩

/-- 題名: 変換が渡されたなら、コマンドラインの示す枠組み・方言・エンジンは対応している組合せで、成果物に書かれたものと一致する

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体。例: `mart.valid_orders` を対象とする最後の段の入力
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換。例: `mart.valid_orders` 1 ノードの変換
* `rep` — 成果物の読み取りの報告。例: ノード 31 個の読み取りの報告
* `inv` — 同じコマンドラインから作った、成果物の読み取りの呼び出し。例: 枠組み `dbt`
* `k` — 明示された組合せ。例: dbt・googlesql・bigquery -/
theorem step_combination_checked : ∃ rep inv k, i.reading.report = some rep ∧
    Cli.parse ⟨Cli.Operation.read.name, readOptions i.read.options⟩ = .ok inv ∧ inv.combination = some k ∧ k.supported = true ∧
    Cli.parseFramework k.framework = some rep.reading.extraction.framework ∧
    rep.reading.config.dialect = k.dialect ∧ rep.reading.config.engine = k.engine := by
  obtain ⟨f, ds, me, hf, -⟩ := run_facts (step_done h)
  obtain ⟨inv, k, t, hp, hk, ⟨h1, h2, h3, h4⟩, -⟩ := Adapter.delivered_target _ _ _ hf.delivered hf.report hf.target
  exact ⟨_, inv, k, hf.report, hp, hk, h1, h2, h3, h4⟩

/-- 題名: 渡された変換は、依存閉包の外からの干渉が無いことを、外部で確認する前提として持つ

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体。例: `mart.valid_orders` を対象とする最後の段の入力
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換。例: `mart.valid_orders` 1 ノードの変換 -/
theorem step_noInterference_listed : Adapter.noInterferencePremise ∈ d.readingPremises := by
  obtain ⟨r, nodes, declared, hr⟩ := run_premises (step_done h)
  exact hr _ (Adapter.noInterference_kept r nodes declared)

/-- 題名: 渡された変換の前提から外れる読み取りの前提は、閉包の何にも当たらないものだけである

**What the reading asks to confirm reaches the translation, except where nothing in the closure is concerned.** A premise about some
nodes only is there, with the name of the node, as soon as one node of the closure is concerned (`Adapter.RawNode.concerned`): that a stopped job is not
sent again, of a node that sends more than one statement; that a compile result has the state its option names, of an incremental node; that the SQL
does not depend on a full refresh, of a table, a view or a model that is never rebuilt. The
part about declared partition expirations is there as soon as one of these holds: a node declares an expiration; an input table does; a
statement of an operation sets one; a table that was given for the analysis of a node has one; the closure has an operation and any table
of the project is declared with one.

一部のノードについての文（送り直し、コンパイル結果の状態、全件更新の指定）は、当たるノードが閉包に 1 つでもあれば、その名前とともに載る。コンパイル結果の状態についての文は、当たるノードが無ければ、SQL が変わらないことだけの文に替わる。期限についての文は、宣言に頼る事項を除いた文に替わることがある。次のどれかが
あれば、替わらない。期限を設定に持つノード。期限を宣言した入力の表。操作の文が分割の期限を設定したテーブル。ノードの文の解析に渡した、期限のある表。操作のノードと、
期限を宣言したプロジェクトの表（操作が読まない表でもよい）。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `p` — 読み取りが挙げる前提の文
* `ds` — 記述子
* `cs` — 渡された契約の全体
* `n` — 変換したノード
* `raw` — 成果物から読み取った、同じ名前のノード
* `sql` — 解析した SQL
* `tables` — 解析のときに宣言した表
* `snap` — ノードが、読んだ時点の結果を写し取ったテーブルとしてモデルに載るかどうか
* `t` — 閉包が読む外部の入力テーブル -/
theorem step_premises_kept : ∃ rep ds cs, i.reading.report = some rep ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ contractsOf sha i = .ok cs ∧
    (∀ p ∈ Adapter.outsidePremises rep.reading, p ∈ d.readingPremises ∨
      (p ∈ Adapter.nodePremises ∧ (p = Adapter.compileStatePremise → Adapter.compileSamePremise ∈ d.readingPremises)) ∨
      (p = Adapter.expirationPremise ∧ Adapter.undeclaredExpirationPremise ∈ d.readingPremises)) ∧
    (∀ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧
      (∀ p ∈ Adapter.outsidePremises rep.reading, raw.concerned p = true → p ∈ d.readingPremises ∧ raw.name ∈ d.concerning p) ∧
      (raw.expires.loses = true → Adapter.expirationPremise ∈ d.readingPremises) ∧
      (raw.kind = .operation → i.ages ≠ [] → Adapter.expirationPremise ∈ d.readingPremises) ∧
      ∃ snap sql tables, queryOf cs raw = .ok sql ∧ ShownTables i (d.trees.before n.name) tables ∧
        Origin snap (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables (movedBefore (d.trees.before n.name)) raw sql n.source ∧
        (tables.any (·.expires.loses) = true → Adapter.expirationPremise ∈ d.readingPremises)) ∧
    (∀ t ∈ d.inputs, t.expires.loses = true → Adapter.expirationPremise ∈ d.readingPremises) ∧
    (d.fading ≠ [] → Adapter.expirationPremise ∈ d.readingPremises) := by
  obtain ⟨rep, ds, cs, -, h2, h3, h4, hn⟩ := node_facts h
  obtain ⟨f, p, cl, hok, ⟨_, _, _, rfl⟩, -⟩ := run_assembled (step_done h)
  have hf := fixed_facts hok
  have er := Option.some.inj (h2.symm.trans hf.report)
  refine ⟨rep, ds, cs, h2, h3, h4, fun q hq => ?_, fun n hn' => ?_,
    fun t ht hl => assembled_expiration (sha := sha) (i := i) (cs := cl) (Bool.or_eq_true_iff.2 (.inl (List.any_eq_true.2 ⟨t, ht, hl⟩))), fun hne => ?_⟩
  · have up : ∀ {x}, x ∈ Adapter.closurePremises f.static.report.reading (p.done.map (·.raw)) (declaresExpiry f.ages (usedInputs f p.done) p.done) →
        x ∈ (assembled sha i f p cl).readingPremises := fun hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))
    rcases Adapter.closurePremises_spec _ _ _ q (er ▸ hq) with h1 | ⟨h1, -, h2⟩ | ⟨h1, -, h2⟩
    · exact .inl (up h1)
    · exact .inr (.inl ⟨h1, fun e => up (h2 e)⟩)
    · exact .inr (.inr ⟨h1, up h2⟩)
  · obtain ⟨raw, a1, snap, -, a2, -, -, -, -, sql, tables, a4, ⟨aw, a5⟩, -, -, -, -, p1, p2, p3, p4, -⟩ := hn n hn'
    exact ⟨raw, a1, a2, p1, p2, p3, snap, sql, tables, a4, aw, a5, p4⟩
  · obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨e, he, hte⟩ := List.mem_flatMap.1 ht
    exact assembled_expiration (sha := sha) (i := i) (Bool.or_eq_true_iff.2 (.inr (List.any_eq_true.2 ⟨e, he, by simp [List.ne_nil_of_mem hte]⟩)))

/-- 題名: 渡された変換が呼ぶどの外部の処理にも、プロジェクトの契約があり、契約が閉包の中で使われないなら、前提には現れない

渡された契約の全体は、呼ぶものと呼ばないものに、過不足なく分かれる。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体。例: `mart.valid_orders` を対象とする最後の段の入力
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換。例: `mart.valid_orders` 1 ノードの変換
* `cs` — 渡された契約の全体。例: `ML.PREDICT` の契約 1 つ
* `c` — 契約
* `n` — ノード。例: `mart.churn_scores` -/
theorem step_contracts : ∃ cs, contractsOf sha i = .ok cs ∧
    (∀ c, c ∈ cs ↔ c ∈ d.contracts ∨ c ∈ d.unusedContracts) ∧
    (∀ c ∈ d.contracts, ∃ n ∈ d.nodes, c.callee ∈ n.calls) ∧ ∀ c ∈ d.unusedContracts, ∀ n ∈ d.nodes, c.callee ∉ n.calls :=
  run_contracts (step_done h)

end

/-- 題名: 操作 read が答えを届けない成果物からは、どの段でも変換が渡されない

解析器の答えが何であっても同じである。したがって検証も行われない。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体。例: `--empty` を付けてコンパイルした成果物を渡した入力
* `format`、`toFile`、`d` — 出力の形式、ファイルに書くかどうか、変換（どれについても、渡されない） -/
theorem refused_reading_never_translated (sha : ByteArray → String) (i : StepInput) (hr : i.reading.outcome ≠ .delivered)
    (format : Cli.Format) (toFile : Bool) (d : Delivered) : step sha i ≠ .done format toFile d :=
  fun h => hr (step_closure h).1

/-- 題名: 判定の1〜5と、テーブル名を求める解析器への要求は、渡された解析器の答えによらない

したがって、段を重ねても、読み取り、対象、閉包、入力と契約の宣言、各ノードの SQL と、それらだけから決まる最初の要求（`namesRequests`）は変わらない。

変数:
* `sha` — バイト列の SHA-256 を求める関数
* `i` — シェルが渡したもの全体
* `rs` — 別の答えの一覧。例: 次の段で渡される、答えが 1 つ増えた一覧 -/
theorem fixed_responses (sha : ByteArray → String) (i : StepInput) (rs : List Response) :
    fixed sha { i with responses := rs } = fixed sha i := rfl

end Flowtract.Translate
