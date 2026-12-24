import Flowtract.Translate.Step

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

/-- 意味: 解析器の答えを見る前の段階が終わったときに、成果物について成り立っていること。 -/
structure FixedFacts (sha : ByteArray → String) (i : StepInput) (f : Fixed) : Prop where
  delivered : i.reading.outcome = .delivered
  report : i.reading.report = some f.static.report
  target : f.static.report.target = some f.static.tr
  contracts : contractsOf sha i = .ok f.contracts
  external : ∀ n ∈ f.external, n ∈ f.static.tr.sources ∧ isExternal f.contracts n = true
  sources : f.static.sources.map (·.table) = f.static.tr.sources.filter (¬ f.external.contains ·)
  names : f.static.sqls.map (·.1.name) = f.static.tr.closure
  nodes : ∀ x ∈ f.static.sqls, x.1 ∈ f.static.content.nodes ∧ x.1.compiledSql = some x.2 ∧ x.1.incremental = none

theorem fixed_facts {f : Fixed} (h : fixed sha i = .ok f) : FixedFacts sha i f := by
  unfold fixed at h
  obtain ⟨inv, -, h⟩ := bind_ok h
  obtain ⟨-, -, h⟩ := bind_ok h
  obtain ⟨⟨rep, tr⟩, hread, h⟩ := bind_ok h
  obtain ⟨-, -, h⟩ := bind_ok h
  obtain ⟨⟨declared, digest⟩, -, h⟩ := bind_ok h
  obtain ⟨cs, hcs, h⟩ := bind_ok h
  obtain ⟨sources, hsrc, h⟩ := bind_ok h
  obtain ⟨nodes, hnodes, h⟩ := bind_ok h
  obtain ⟨⟨⟩, hkinds, h⟩ := bind_ok h
  obtain ⟨sqls, hsqls, h⟩ := bind_ok h
  cases h
  obtain ⟨h1, h2, h3⟩ := targetReading_ok hread
  have hfst : sqls.map (·.1) = nodes := by
    have := mapM_map_eq _ (fun n : RawNode => n) (fun x : RawNode × String => x.1)
      (fun x y hxy => by split at hxy <;> cases hxy; rfl) nodes sqls hsqls
    simpa using this
  refine ⟨h1, h2, h3, hcs, fun n hn => ?_, ?_, ?_, ?_⟩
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
    simpa using this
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

/-- The content whose dependency graph is checked. -/
def checkedContent (f : Fixed) : Content := { f.static.content with nodes := f.static.content.nodes.map (tablesOnly f.external) }

theorem prepared_ok {ds : Descriptors} {rs : List Response} {f : Fixed} {mg : List Mentioned × Graph} (h : prepared sha ds rs f = .ok mg) :
    mg.1.map (fun m => (m.node, m.sql)) = f.static.sqls ∧ mg.2 = graphOf sha (checkedContent f) mg.1 ∧
      checkClosure mg.2 f.static.tr.name f.static.tr.closure = true := by
  unfold prepared at h
  obtain ⟨-, -, h⟩ := bind_ok h
  obtain ⟨asked, hasked, h⟩ := bind_ok h
  obtain ⟨mentioned, hm, h⟩ := bind_ok h
  have hmap := roundA_ok (mapM_length _ _ _ hasked) hm
  dsimp only at h
  split at h
  · cases h
  · rename_i hc
    cases h
    exact ⟨hmap, rfl, by simpa using hc⟩

/-! ## Where a tree comes from -/

/-- 意味: 解析木 `stmt` の出どころ。渡された答えの中に、ノードの SQL と、`tables` と、プロジェクトの契約とから作った要求への答えが
あり、それを復号して読んだものが `stmt` である。 -/
def Answers (ds : Descriptors) (rs : List Response) (cs : List ContractDecl) (env : GoogleSql.Tree.Env) (tables : List Schema.Table)
    (node sql : String) (stmt : GoogleSql.Tree.Stmt) : Prop :=
  ∃ r resp payload m, request ds tables cs node sql = .ok r ∧ rs.find? (·.id == r.id) = some resp ∧ resp.reply = .answer 0 payload ∧
    Proto.decode ds GoogleSql.Analyzer.Entry.analyze.responseType payload = .ok m ∧ GoogleSql.Tree.read env sql m = .ok stmt

theorem request_entry {ds : Descriptors} {tables : List Schema.Table} {cs : List ContractDecl} {node sql : String} {r : Request}
    (h : request ds tables cs node sql = .ok r) : r.id = analyzeId node ∧ r.entry = .analyze := by
  unfold request at h
  split at h
  · unfold encodeRequest at h
    split at h <;> cases h
    exact ⟨rfl, rfl⟩
  · unfold stopAsk at h; dsimp only at h; split at h <;> cases h

theorem stopReasons_ne {α : Type} {node : String} {r : GoogleSql.Tree.Refusals} {l : List String} {x : α} : stopReasons node r l ≠ .ok x := by
  unfold stopReasons; dsimp only; split <;> nofun

theorem understood_ok {D : GoogleSql.Tree.Decls} {node sql : String} {m : Proto.Msg} {s : GoogleSql.Tree.Stmt}
    {cols : List (String × GoogleSql.Core.SqlType)} {q : GoogleSql.Core.Rel} (h : understood D node sql m = .ok (s, cols, q)) :
    GoogleSql.Tree.read D.env sql m = .ok s ∧ s.conv D = .ok (cols, q) ∧ nameFault? (cols.map (·.1)) = none := by
  unfold understood at h
  split at h
  · exact absurd h stopReasons_ne
  · rename_i s' h1
    split at h
    · exact absurd h stopReasons_ne
    · rename_i cols' q' h2
      split at h
      · cases h
      · rename_i h3
        split at h <;> cases h
        exact ⟨h1, h2, h3⟩

/-- What a list of names without a fault is. -/
theorem nameFault_none : ∀ {l : List String}, nameFault? l = none → (∀ n ∈ l, n ≠ "" ∧ isIdent n = true) ∧ (l.map fold).Nodup
  | [], _ => ⟨nofun, List.nodup_nil⟩
  | n :: ns, h => by
    unfold nameFault? at h
    split at h; · cases h
    rename_i h1
    split at h; · cases h
    rename_i h2
    split at h; · cases h
    split at h; · cases h
    rename_i h4
    obtain ⟨i1, i2⟩ := nameFault_none h
    refine ⟨?_, ?_⟩
    · intro m hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact ⟨fun e => h1 (.inl e), by simpa using h2⟩
      · exact i1 m hm
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => h4 ?_, i2⟩
      obtain ⟨m, hm, e⟩ := List.mem_map.1 hm
      exact List.any_eq_true.2 ⟨m, hm, by simpa using e⟩

/-- 意味: 読み終えたノード `d` と、そのもとになった、SQL の挙げるテーブル名つきの閉包のノード `x` の関係。 -/
structure NodeFacts (ds : Descriptors) (rs : List Response) (f : Fixed) (env : GoogleSql.Tree.Env) (g : Graph) (x : Mentioned) (d : Done) : Prop where
  raw : d.raw = x.node
  sql : d.sql = x.sql
  tables : d.tables.map (·.table) = x.node.declaredDeps.filter (¬ f.external.contains ·)
  origin : Answers ds rs f.contracts env d.tables d.raw.name d.sql d.stmt
  reads : ∀ t ∈ d.reads, t ∈ x.names.filterMap g.resolve
  called : ∀ n ∈ x.node.declaredDeps, n ∈ f.external → ∃ c ∈ d.calls, c.fn = n ∨ c.model = some n
  columns : d.columns = d.stmt.output.map (·.1)
  usable : nameFault? d.columns = none

/-- The names and types of the converted columns are those of the output of the tree. -/
theorem conv_columns {s : GoogleSql.Tree.Stmt} {D : GoogleSql.Tree.Decls} {cols r} (h : s.conv D = .ok (cols, r)) :
    cols.map (·.1) = s.output.map (·.1) ∧ s.output.mapM (fun c => GoogleSql.Tree.sqlType c.2.type) = .ok (cols.map (·.2)) := by
  simp only [GoogleSql.Tree.Stmt.conv, GoogleSql.Tree.bind_ok] at h
  obtain ⟨q, -, ts, h2, ps, -, h⟩ := h
  have hl := mapM_length _ _ _ h2
  generalize (if ps = List.range q.cols.length then q.rel else GoogleSql.Core.Rel.project (ps.map .col) q.rel) = r' at h
  split at h
  · cases h
    rw [List.map_fst_zip (by simp [hl]), List.map_snd_zip (by simp [hl])]
    exact ⟨rfl, h2⟩
  · cases h

theorem nodesConv_columns : ∀ {nodes : List GoogleSql.Tree.Node} {D : GoogleSql.Tree.Decls} {C : GoogleSql.Core.Decls} {vs : GoogleSql.Core.Views}
    {cl : Closure}, GoogleSql.Tree.nodesConv D C vs nodes = .ok cl → ∀ (k : Nat) (x : GoogleSql.Tree.Node), nodes[k]? = some x →
    ∃ (y : String × GoogleSql.Core.Node) (cols : List (String × GoogleSql.Core.SqlType)) (r : GoogleSql.Core.Rel) (D' : GoogleSql.Tree.Decls), cl[k]? = some y ∧ y.2.cols = cols.map (·.2) ∧ x.stmt.conv D' = .ok (cols, r)
  | [], _, _, _, _, _, k, x, hk => by simp at hk
  | x :: rest, D, C, vs, cl, h, k, y, hk => by
    obtain ⟨-, cols, r, cl', h1, -, -, h⟩ := GoogleSql.Tree.nodesConv_cons h
    cases k with
    | zero =>
      cases hk
      rcases h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> exact ⟨_, cols, r, D, rfl, rfl, h1⟩
    | succ k =>
      rcases h with ⟨-, h2, rfl⟩ | ⟨-, h2, rfl⟩ <;> exact nodesConv_columns h2 k y hk

theorem env_add (D : GoogleSql.Tree.Decls) (n : String) (ns : List String) (ts : List GoogleSql.Core.SqlType) : (D.add n ns ts).env = D.env := rfl

theorem found_tables {ts : List Schema.Table} : ∀ (l : List String), (∀ d ∈ l, (ts.any (·.table = d)) = true) →
    (l.filterMap fun d => ts.find? (·.table = d)).map (·.table) = l
  | [], _ => rfl
  | a :: l, h => by
    obtain ⟨t, ht, he⟩ := List.any_eq_true.1 (h a List.mem_cons_self)
    obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := fun t => decide (t.table = a)) |>.2 ⟨t, ht, he⟩)
    simp only [List.filterMap_cons, ht', List.map_cons]
    rw [found_tables l fun d hd => h d (List.mem_cons_of_mem _ hd)]
    congr 1; simpa using List.find?_some ht'

theorem nodeStep_facts {ds : Descriptors} {rs : List Response} {f : Fixed} {g : Graph} {p p' : Progress} {x : Mentioned}
    (h : nodeStep sha ds rs f g p x = .ok p') :
    p'.decls.env = p.decls.env ∧ (p'.done = p.done ∨ ∃ d, p'.done = p.done ++ [d] ∧ NodeFacts ds rs f p.decls.env g x d) := by
  unfold nodeStep at h
  dsimp only at h
  split at h
  · cases h; exact ⟨rfl, .inl rfl⟩
  · rename_i hdeps
    split at h
    · cases h
    · rename_i r hr
      split at h
      · cases h
      · cases h; exact ⟨rfl, .inl rfl⟩
      · rename_i m payload hans
        split at h
        · cases h
        · rename_i s cols q hu
          obtain ⟨h1, h2, h3⟩ := understood_ok hu
          split at h
          · cases h
          · rename_i hreads
            split at h
            · cases h
            · rename_i hcalled
              cases h
              refine ⟨env_add _ _ _ _, .inr ⟨_, rfl, rfl, rfl, ?_, ?_, ?_, ?_, (conv_columns h2).1, h3⟩⟩
              · simp only [Bool.not_eq_true, Bool.not_eq_false', List.all_eq_true] at hdeps
                exact found_tables _ hdeps
              · obtain ⟨-, he⟩ := request_entry hr
                obtain ⟨resp, hf, hrep, hd⟩ := answerOf_some hans
                exact ⟨r, resp, payload, m, hr, hf, hrep, he ▸ hd, h1⟩
              · intro t ht
                simp only [Bool.not_eq_true, Bool.not_eq_false', List.all_eq_true] at hreads
                simpa using hreads t (List.mem_eraseDups.1 ht)
              · intro n hn hx
                have := List.find?_eq_none.1 hcalled n hn
                simp only [List.contains_iff_mem, hx, Bool.and_eq_true, true_and, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_false,
                  List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
                obtain ⟨c, hc, h⟩ := this
                exact ⟨c, List.mem_eraseDups.2 hc, h⟩

theorem conv_nodes {D : GoogleSql.Tree.Decls} {nodes : List GoogleSql.Tree.Node} {target : String} {cl : Closure}
    (h : GoogleSql.Tree.Pipeline.conv D nodes target = .ok cl) : GoogleSql.Tree.nodesConv D D.core [] nodes = .ok cl := by
  unfold GoogleSql.Tree.Pipeline.conv at h
  dsimp only at h
  split at h
  · rw [GoogleSql.Tree.bind_ok] at h; obtain ⟨_, h, -⟩ := h; simp at h
  · split at h
    · rw [GoogleSql.Tree.bind_ok] at h; obtain ⟨_, h, -⟩ := h; simp at h
    · exact h

theorem rounds_of {F : Progress → Mentioned → M Progress} {P : GoogleSql.Tree.Env → Mentioned → Done → Prop}
    (hF : ∀ {p p' x}, F p x = .ok p' → p'.decls.env = p.decls.env ∧
      (p'.done = p.done ∨ ∃ d, p'.done = p.done ++ [d] ∧ d.raw = x.node ∧ P p.decls.env x d)) :
    ∀ (l : List Mentioned) (p r : Progress), l.foldlM F p = .ok r →
    ∃ added, r.done = p.done ++ added ∧ (added.map (·.raw.name)).Sublist (l.map (·.node.name)) ∧
      ∀ d ∈ added, ∃ x ∈ l, P p.decls.env x d
  | [], p, r, h => by
    cases h
    exact ⟨[], (List.append_nil _).symm, .slnil, fun _ h => nomatch h⟩
  | x :: l, p, r, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨p', hp, h⟩ := bind_ok h
    obtain ⟨added, hd, hs, hf⟩ := rounds_of hF l p' r h
    obtain ⟨he, hp⟩ := hF hp
    rw [he] at hf
    have hf : ∀ d ∈ added, ∃ y ∈ x :: l, P p.decls.env y d := fun d hd =>
      let ⟨y, hy, h⟩ := hf d hd; ⟨y, List.mem_cons_of_mem _ hy, h⟩
    rcases hp with e | ⟨n, e, hn, hP⟩
    · exact ⟨added, by rw [hd, e], hs.cons _, hf⟩
    · refine ⟨n :: added, by rw [hd, e]; simp, ?_, fun m hm => ?_⟩
      · simp only [List.map_cons, hn]
        exact hs.cons_cons _
      · rcases List.mem_cons.1 hm with rfl | hm
        · exact ⟨x, List.mem_cons_self, hP⟩
        · exact hf m hm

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

/-- 意味: 渡された変換の、解析木のパイプライン。 -/
def Delivered.trees (d : Delivered) : List GoogleSql.Tree.Node := d.nodes.map fun n => ⟨n.name, n.view, n.stmt⟩

/-- 意味: 渡された変換の、変換に使った宣言。`cs` はプロジェクトの契約の全体。 -/
def Delivered.treeDecls (d : Delivered) (cs : List ContractDecl) : GoogleSql.Tree.Decls :=
  { Translate.treeDecls d.inputs cs with contracts := d.contracts.map (·.contract) }

theorem assembled_closure {f : Fixed} {p : Progress} {cl : Closure}
    (h : cl.map (fun x => (x.1, x.2.isView)) = (p.done.map (·.node)).map fun x => (x.name, x.isView)) :
    (assembled sha i f p cl).closure = cl ∧ (assembled sha i f p cl).trees = p.done.map (·.node) := by
  simp only [assembled, Delivered.closure, Delivered.trees]
  generalize p.done = l at h ⊢
  induction l generalizing cl with
  | nil => cases cl <;> simp_all
  | cons d l ih => cases cl with
    | nil => simp at h
    | cons x cl =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨h1, h2⟩, h⟩ := h
      obtain ⟨i1, i2⟩ := ih h
      obtain ⟨n, x⟩ := x
      simp only [List.zipWith_cons_cons, List.map_cons, i1, i2]
      dsimp only at h1 h2
      subst h1
      constructor
      · cases x <;> simp [coreNode, CoreNode.node, GoogleSql.Core.Node.isView, GoogleSql.Core.Node.cols, Done.node, Function.comp_def, List.zipIdx_map_fst]
      · simp [coreNode, Done.node, h2]

theorem coreNode_names {d : Done} {n : GoogleSql.Core.Node} (k : Nat) (hk : k < (coreNode sha d n).columns.length) :
    ((coreNode sha d n).columns.map (·.1))[k]? = some (d.columns[k]?.getD "") := by
  have hk : k < n.cols.length := by simpa [coreNode] using hk
  simp [coreNode, hk]

/-- Everything a run says that ends with a translation. -/
theorem run_facts {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : run sha i = .ok (format, toFile, d)) :
    ∃ f ds mentioned, FixedFacts sha i f ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧
      mentioned.map (fun m : Mentioned => (m.node, m.sql)) = f.static.sqls ∧
      checkClosure (graphOf sha (checkedContent f) mentioned) f.static.tr.name f.static.tr.closure = true ∧
      d.target = f.static.tr.name ∧ d.inputs = f.static.sources ∧ d.nodes.map (·.name) = f.static.tr.closure ∧
      d.Checked ∧ GoogleSql.Tree.Pipeline.conv (d.treeDecls f.contracts) d.trees d.target = .ok d.closure ∧
      ∀ n ∈ d.nodes, ∃ x ∈ mentioned, ∃ e : Done, NodeFacts ds i.responses f (d.treeDecls f.contracts).env (graphOf sha (checkedContent f) mentioned) x e ∧
        n.name = e.raw.name ∧ n.view = (e.raw.kind == .view) ∧ n.kind = Adapter.kindName e.raw.kind ∧ n.stmt = e.stmt ∧ n.reads = e.reads ∧ n.calls = e.calls ∧
          ∀ k, k < n.columns.length → (n.columns.map (·.1))[k]? = some (e.columns[k]?.getD "") := by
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
        · rename_i p hfold
          split at h
          · cases h
          · rename_i d' hfin
            cases h
            unfold finished at hfin
            split at hfin
            · cases hfin
            · split at hfin
              · cases hfin
              · rename_i hlen
                split at hfin
                · exact absurd hfin stopReasons_ne
                · rename_i cl hconv
                  dsimp only at hfin
                  split at hfin
                  · rename_i hck
                    cases hfin
                    obtain ⟨hm, hg, hc⟩ := prepared_ok hprep
                    have hs := fixed_facts hf
                    rw [hg] at hc hfold
                    obtain ⟨added, hd, hsub, hN⟩ := rounds_of (P := fun env x d => NodeFacts ds i.responses f env (graphOf sha (checkedContent f) mg.1) x d)
                      (fun h => (nodeStep_facts h).imp id (.imp id fun ⟨d, h1, h2⟩ => ⟨d, h1, h2.raw, h2⟩)) _ _ _ hfold
                    have hd : p.done = added := by simpa using hd
                    have hnames : mg.1.map (·.node.name) = f.static.tr.closure := by rw [← hs.names, ← hm]; simp
                    have hsame : p.done.map (·.raw.name) = f.static.tr.closure := by
                      rw [hd, ← hnames]
                      refine hsub.eq_of_length ?_
                      have : f.static.sqls.length = mg.1.length := by rw [← hm]; simp
                      simp only [List.length_map]
                      rw [← hd, ← this]
                      simpa using hlen
                    have hconv' := conv_nodes hconv
                    obtain ⟨h1, h2⟩ := assembled_closure (sha := sha) (i := i) (f := f) (GoogleSql.Tree.nodesConv_names _ hconv').1
                    have hlen' : cl.length = p.done.length := by
                      simpa using congrArg List.length (GoogleSql.Tree.nodesConv_names _ hconv').1
                    refine ⟨f, ds, mg.1, hs, hds, hm, hc, rfl, rfl, ?_, hck, ?_, ?_⟩
                    · rw [← hsame, show p.done.map (·.raw.name) = (p.done.map (·.node)).map (·.name) by simp [Done.node], ← h2]
                      simp [Delivered.trees]
                    · rw [h1, h2]; exact hconv
                    · intro n hn
                      simp only [assembled] at hn
                      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hn
                      simp only [List.length_zipWith] at hk
                      have hk : k < p.done.length := by omega
                      obtain ⟨x, hx, hN⟩ := hN p.done[k] (by rw [← hd]; exact List.getElem_mem hk)
                      refine ⟨x, hx, p.done[k], hN, ?_⟩
                      have hv : (cl[k].2.isView) = (p.done[k].raw.kind == .view) := by
                        have := congrArg (fun l => (l[k]?).map (·.2)) (GoogleSql.Tree.nodesConv_names _ hconv').1
                        simpa [Done.node, hk, hlen'] using this
                      rw [List.getElem_zipWith]
                      exact ⟨rfl, hv, rfl, rfl, rfl, rfl, fun j hj => coreNode_names j hj⟩
                  · cases hfin

/-- What a run delivers is put together from its phases. -/
theorem run_assembled {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : run sha i = .ok (format, toFile, d)) :
    ∃ f p cl, fixed sha i = .ok f ∧ d = assembled sha i f p cl ∧ cl.length = p.done.length := by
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
        · rename_i p _
          split at h
          · cases h
          · rename_i d' hfin
            cases h
            unfold finished at hfin
            split at hfin
            · cases hfin
            · split at hfin
              · cases hfin
              · split at hfin
                · exact absurd hfin stopReasons_ne
                · rename_i cl hconv
                  dsimp only at hfin
                  split at hfin <;> cases hfin
                  exact ⟨f, p, cl, hf, rfl, by simpa using congrArg List.length (GoogleSql.Tree.nodesConv_names _ (conv_nodes hconv)).1⟩

theorem run_premises {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : run sha i = .ok (format, toFile, d)) :
    ∃ r, d.readingPremises = Adapter.outsidePremises r := by
  obtain ⟨f, p, cl, -, rfl, -⟩ := run_assembled h
  exact ⟨_, rfl⟩

theorem run_contracts {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : run sha i = .ok (format, toFile, d)) :
    ∃ cs, contractsOf sha i = .ok cs ∧ (∀ c, c ∈ cs ↔ c ∈ d.contracts ∨ c ∈ d.unusedContracts) ∧
      (∀ c ∈ d.contracts, ∃ n ∈ d.nodes, c.callee ∈ n.calls) ∧ ∀ c ∈ d.unusedContracts, ∀ n ∈ d.nodes, c.callee ∉ n.calls := by
  obtain ⟨f, p, cl, hf, rfl, hlen⟩ := run_assembled h
  refine ⟨_, (fixed_facts hf).contracts, fun c => ?_, fun c hc => ?_, fun c hc n hn hx => ?_⟩
  · simp only [assembled, usedContracts, List.mem_filter]
    cases p.done.any (·.calls.contains c.callee) <;> simp
  · obtain ⟨e, he, hx⟩ := List.any_eq_true.1 (List.mem_filter.1 hc).2
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
    refine ⟨coreNode sha p.done[k] (cl[k]'(by omega)).2, List.mem_iff_getElem.2 ⟨k, by simp [assembled]; omega, by simp [assembled]⟩, ?_⟩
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

/-- 題名: 渡された変換の形式モデルは、各ノードの解析木を並べたパイプラインを変換したものそのものである

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `cs` — 渡された契約の全体 -/
theorem step_converts {cs : List ContractDecl} (hc : contractsOf sha i = .ok cs) :
    GoogleSql.Tree.Pipeline.conv (d.treeDecls cs) d.trees d.target = .ok d.closure := by
  obtain ⟨f, _, _, hf, _, _, _, _, _, _, _, h, _⟩ := run_facts (step_done h)
  have := hf.contracts.symm.trans hc
  cases this; exact h

/-- 題名: 外部の入力テーブルは、どれも 1 回だけ宣言されている

Every external input table is declared once. -/
theorem step_inputs : (d.inputs.map (·.table)).Nodup := by
  obtain ⟨f, -, -, hf, -, -, -, -, h2, -⟩ := run_facts (step_done h)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hsrc⟩ := Adapter.delivered_target _ _ _ hf.delivered hf.report hf.target
  rw [h2, hf.sources, show f.static.tr.sources = Adapter.closureSources f.static.content f.static.tr.closure from hsrc]
  exact (GoogleSql.Core.nodup_eraseDups _ _ (Nat.le_refl _)).filter _

/-- 題名: 渡された変換のどのノードの列も、名前・型・順序のとおり、そのノードの解析木の出力の列である

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `n` — 変換したノード -/
theorem step_columns : ∀ n ∈ d.nodes, n.columns.map (·.1) = n.stmt.output.map (·.1) ∧
    n.stmt.output.mapM (fun c => GoogleSql.Tree.sqlType c.2.type) = .ok (n.columns.map (·.2)) := by
  obtain ⟨f, ds, me, hf, -, -, -, -, -, -, -, hconv, hn⟩ := run_facts (step_done h)
  intro n hn'
  obtain ⟨x, -, e, hN, -, -, -, e4, -, -, e7⟩ := hn n hn'
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hn'
  obtain ⟨y, cols, r, D', h1, h2, h3⟩ := nodesConv_columns (conv_nodes hconv) k ⟨n.name, n.view, n.stmt⟩ (by simp [Delivered.trees, hk])
  have hy : y = n.node := by simpa [Delivered.closure, hk, eq_comm] using h1
  have ht : n.columns.map (·.2) = cols.map (·.2) := by
    rw [← h2, hy]; simp only [CoreNode.node]; split <;> rfl
  obtain ⟨h4, h5⟩ := conv_columns h3
  refine ⟨?_, ht ▸ h5⟩
  have hl : n.columns.length = n.stmt.output.length := by
    have a := congrArg List.length ht
    have b := congrArg List.length h4
    simp only [List.length_map] at a b
    exact a.trans b
  apply List.ext_getElem?
  intro j
  by_cases hj : j < n.columns.length
  · rw [e7 j hj, hN.columns, ← e4, List.getElem?_eq_getElem (by simpa [← hl] using hj)]; rfl
  · rw [List.getElem?_eq_none (by simpa using hj), List.getElem?_eq_none (by simpa [← hl] using hj)]

/-- 題名: 渡された変換のどのノードの出力の列にも、英字か _ で始まる普通の名前があり、大文字と小文字を区別しない重複は無い

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `n` — ノード
* `c` — ノードの出力の列の、名前と型 -/
theorem step_names : ∀ n ∈ d.nodes, (∀ c ∈ n.columns, c.1 ≠ "" ∧ isIdent c.1 = true) ∧ (n.columns.map (fold ·.1)).Nodup := by
  obtain ⟨f, ds, me, -, -, -, -, -, -, -, -, -, hn⟩ := run_facts (step_done h)
  intro n hn'
  obtain ⟨x, -, e, hN, -, -, -, e4, -⟩ := hn n hn'
  have hc : n.columns.map (·.1) = e.columns := by rw [(step_columns h n hn').1, hN.columns, e4]
  obtain ⟨h1, h2⟩ := nameFault_none hN.usable
  rw [← hc] at h1 h2
  exact ⟨fun c hc => h1 _ (List.mem_map_of_mem hc), by simpa [List.map_map, Function.comp_def] using h2⟩

/-- What is known of the node of the artifact a delivered node comes from. -/
theorem node_facts : ∃ rep ds cs, i.reading.outcome = .delivered ∧ i.reading.report = some rep ∧
    Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ contractsOf sha i = .ok cs ∧
    ∀ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ n.view = (raw.kind == .view) ∧
      n.kind = Adapter.kindName raw.kind ∧ raw.incremental = none ∧ ∃ sql tables, raw.compiledSql = some sql ∧
        Answers ds i.responses cs (d.treeDecls cs).env tables n.name sql n.stmt ∧
        (∀ t ∈ n.reads, t ∈ tables.map (·.table)) ∧ ∀ t, (t ∈ tables.map (·.table) ↔ t ∈ raw.declaredDeps ∧
          (t ∈ d.inputs.map (·.table) ∨ (t ∈ d.nodes.map (·.name) ∧ (d.nodes.map (·.name)).idxOf t < (d.nodes.map (·.name)).idxOf n.name))) ∧
          (t ∈ raw.declaredDeps → t ≠ n.name ∧
            (t ∈ tables.map (·.table) ∨ (isExternal cs t = true ∧ ∃ c ∈ n.calls, c.fn = t ∨ c.model = some t))) := by
  obtain ⟨f, ds, me, hf, hds, hm, hc, h1, h2, h3, -, -, hn⟩ := run_facts (step_done h)
  refine ⟨_, ds, _, hf.delivered, hf.report, hds, hf.contracts, fun n hn' => ?_⟩
  obtain ⟨x, hx, e, hN, e1, e2, e3, e4, e5, e6, -⟩ := hn n hn'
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
  have ext : ∀ t ∈ f.external, t ∉ f.static.tr.closure := by
    intro t ht hC
    have := (hf.external t ht).1
    rw [show f.static.tr.sources = Adapter.closureSources f.static.content f.static.tr.closure from hsrc] at this
    have := (List.mem_filter.1 (List.mem_eraseDups.1 this)).2
    have hno : t ∉ f.static.content.names := by simp only [Adapter.Content.external, Bool.and_eq_true] at this; simpa using this.2
    exact hno (c3 t hC).1
  have htab : ∀ t, t ∈ e.tables.map (·.table) ↔ t ∈ x.node.declaredDeps ∧ t ∉ f.external := by simp [hN.tables]
  refine ⟨x.node, m1, hname.symm, by rw [e2, hN.raw], by rw [e3, hN.raw], m3, x.sql, e.tables, m2, ?_, ?_, fun t => ⟨?_, ?_⟩⟩
  · rw [e1, e4, ← hN.sql]; exact hN.origin
  · intro t ht
    obtain ⟨r, hr, hrt⟩ := List.mem_filterMap.1 (hN.reads t (e5 ▸ ht))
    obtain ⟨node, hg, hrefs, -⟩ := (Dependency.checkClosure_facts _ _ _ hc).inS _ hnC
    have hmeN : (me.map (·.node.name)).Nodup := by
      have : me.map (·.node.name) = f.static.tr.closure := by rw [← hf.names, ← hm]; simp
      rw [this]; exact (Dependency.checkClosure_facts _ _ _ hc).closureNodup
    have hme := find_mentioned hmeN hx
    have hnode : node.declaredDeps = x.node.declaredDeps.filter (¬ f.external.contains ·) ∧ node.sqlRefs = x.names := by
      simp only [Graph.find?, graphOf, checkedContent, List.map_map, List.find?_map, Option.map_eq_some_iff] at hg
      obtain ⟨raw, hraw, rfl⟩ := hg
      have hraw : f.static.content.nodes.find? (·.name == x.node.name) = some raw := hraw
      rw [show f.static.content.nodes.find? (·.name == x.node.name) = some x.node from hfind] at hraw
      cases hraw
      refine ⟨rfl, ?_⟩
      simp only [Function.comp_apply, Adapter.RawNode.toNode, tablesOnly, m2, m3, hme, Option.map_some, Option.getD_some, Option.bind_none,
        Option.map_none, Option.getD_none, List.append_nil]
    rw [hnode.2] at hrefs
    obtain ⟨y, hy, -, hyd⟩ := hrefs r hr
    rw [hy] at hrt; cases hrt
    rw [hN.tables, ← hnode.1]; exact hyd
  · rw [htab, h2, h3, hf.sources, hname]
    constructor
    · rintro ⟨ht, hx⟩
      refine ⟨ht, ?_⟩
      rcases place t ht with hp | hp
      · exact .inr hp
      · exact .inl (List.mem_filter.2 ⟨source t ht hp, by simpa using hx⟩)
    · rintro ⟨ht, hp⟩
      refine ⟨ht, fun hx => ?_⟩
      rcases hp with hp | hp
      · simpa [hx] using (List.mem_filter.1 hp).2
      · exact ext t hx hp.1
  · intro ht
    refine ⟨fun he => ?_, ?_⟩
    · rcases place t ht with hp | hp
      · rw [he, hname] at hp; exact Nat.lt_irrefl _ hp.2
      · exact hp.2 (he ▸ hname ▸ (c3 _ hnC).1)
    by_cases hx : t ∈ f.external
    · exact .inr ⟨(hf.external t hx).2, e6 ▸ hN.called t ht hx⟩
    · exact .inl ((htab t).2 ⟨ht, hx⟩)

/-- **Every tree is the reading of the answer to the request made of the compiled SQL of this run.**

題名: 渡された変換のどのノードの解析木も、成果物にあるそのノードのコンパイル済み SQL から作った要求への答えを読んだものである

要求は、その SQL と、宣言された依存先の表と、プロジェクトの契約とから作る。

述べていないこと: 解析器の答えが、その SQL を正しく解決したものであること。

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
* `sql` — そのコンパイル済み SQL
* `tables` — 解析のときに宣言した表 -/
theorem step_origin : ∃ rep ds cs, i.reading.report = some rep ∧
    Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ contractsOf sha i = .ok cs ∧
    ∀ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ n.view = (raw.kind == .view) ∧
      ∃ sql tables, raw.compiledSql = some sql ∧ (∀ t ∈ tables, t.table ∈ raw.declaredDeps) ∧
        Answers ds i.responses cs (d.treeDecls cs).env tables n.name sql n.stmt := by
  obtain ⟨rep, ds, cs, -, h2, h3, h4, hn⟩ := node_facts h
  refine ⟨rep, ds, cs, h2, h3, h4, fun n hn' => ?_⟩
  obtain ⟨raw, a1, a2, a3, -, -, sql, tables, a4, a5, -, a6⟩ := hn n hn'
  exact ⟨raw, a1, a2, a3, sql, tables, a4, fun t ht => ((a6 _).1.1 (List.mem_map_of_mem ht)).1, a5⟩

/-- 題名: 渡された変換のどのノードも、成果物が依存先と宣言した表だけを読み、宣言された依存先は、ノード自身ではなく、並びでそのノードより前にある

読む表は、どれも宣言されている。SQL が読むかどうかによらず、宣言された依存先は、外部の入力か、並びでより前にあるノードか、呼んでいる外部の処理のどれかである。外部の処理（モデルやルーチンのように表でないもの）は、
契約が名前を挙げていて、そのノードの問い合わせが実際に呼んでいるものに限る。どのノードも、自分自身を依存先に持たず、自分自身を
読まない。

述べていないこと: SQL の中の、解析器が答えに載せない参照。成果物の宣言が、実際のプロジェクトの依存を正しく表していること。順序だけの依存は、
`ordering` に別に載る。更新前の自分の表を読む増分更新のノードは、変換が受け付けない（`step_closure`）。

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
* `c` — ノードが呼ぶ、契約のある相手 -/
theorem step_reads_declared : ∃ rep cs, i.reading.report = some rep ∧ contractsOf sha i = .ok cs ∧
    ∀ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧
      (∀ t ∈ n.reads, t ∈ raw.declaredDeps ∧ (t ∈ d.inputs.map (·.table) ∨
        (t ∈ d.nodes.map (·.name) ∧ (d.nodes.map (·.name)).idxOf t < (d.nodes.map (·.name)).idxOf n.name))) ∧
      ∀ t ∈ raw.declaredDeps, t ≠ n.name ∧ (t ∈ d.inputs.map (·.table) ∨
        (t ∈ d.nodes.map (·.name) ∧ (d.nodes.map (·.name)).idxOf t < (d.nodes.map (·.name)).idxOf n.name) ∨
        (isExternal cs t = true ∧ ∃ c ∈ n.calls, c.fn = t ∨ c.model = some t)) := by
  obtain ⟨rep, ds, cs, -, h2, -, h4, hn⟩ := node_facts h
  refine ⟨rep, cs, h2, h4, fun n hn' => ?_⟩
  obtain ⟨raw, a1, a2, -, -, -, sql, tables, -, -, a5, a6⟩ := hn n hn'
  refine ⟨raw, a1, a2, fun t ht => (a6 t).1.1 (a5 t ht), fun t ht => ?_⟩
  refine ⟨((a6 t).2 ht).1, ?_⟩
  rcases ((a6 t).2 ht).2 with h | h
  · exact ((a6 t).1.1 h).2.imp id .inl
  · exact .inr (.inr h)

/-- 題名: 渡された変換の対象とノードは、成果物の読み取りが決めた対象とその依存閉包で、依存先が先に並び、どれも対応範囲の中にある

依存閉包に、必要なコンパイル結果の不足も、読み取りの時点で分かる対応範囲外の理由も、増分更新のノードも無い。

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
    ∀ raw ∈ rep.reading.extraction.content.nodes, raw.name ∈ d.nodes.map (·.name) → raw.unsupported = [] ∧ raw.incremental = none := by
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
  obtain ⟨r, hr⟩ := run_premises (step_done h)
  rw [hr]
  exact Adapter.noInterference_listed _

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
