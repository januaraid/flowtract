import Flowtract.Translate.ConvertedAt
import Flowtract.Translate.Graph
import Flowtract.Translate.Noted
import Flowtract.GoogleSql.Tree.Script.LoneQuery

/-!
# Flowtract.Translate.Checked — the plan that was checked, and the plan that is delivered

The checks for materialized views and for the current time look at the plan of a view before the conversion writes into it that rows can be gone by age, or that a stored value can differ from
a computed one (`Done.plain`). Here: that plan and the delivered one are conversions of two texts of the same query, and what the second has that the first has not is a named function
(`step_view_plans`).
-/

namespace Flowtract.Translate

open Proto (Descriptors)
open Adapter (RawNode)
open GoogleSql.Tree (Stmt Command Fading Scope Names)
open GoogleSql.Core (Rel)

/-! ## The same statements without the expirations -/

/-- 意味: 宣言 `t` から、期限を除いたもの。 -/
def lastingTable (t : Schema.Table) : Schema.Table := { t with expires := .never }

theorem tableEntries_lasting (ts : List Schema.Table) : tableEntries (ts.map lastingTable) = tableEntries ts := by
  have h : ∀ n : String, (ts.map lastingTable).any (fun x => x.table == n) = ts.any fun x => x.table == n := fun n => by rw [List.any_map]; rfl
  unfold tableEntries
  rw [List.mapM_map]
  simp only [h]
  rfl

theorem ask_lasting (s) (ts : List Schema.Table) (cs sql) : ask s (ts.map lastingTable) cs sql = ask s ts cs sql := by
  unfold ask
  have h : ((ts.map lastingTable).filter fun t => !distinctNames (t.columns.map (·.name))).map (fun t => AskRefusal.columns t.table) =
      (ts.filter fun t => !distinctNames (t.columns.map (·.name))).map fun t => AskRefusal.columns t.table := by
    rw [List.filter_map, List.map_map]; rfl
  simp only [tableEntries_lasting, h]

theorem unsaid_lasting (cs : List ContractDecl) (ts : List Schema.Table) (s sql) : unsaidCall? cs (ts.map lastingTable) s sql = unsaidCall? cs ts s sql := by
  have h : columnsSeen (ts.map lastingTable) s = columnsSeen ts s := by
    funext n
    unfold columnsSeen
    split
    · rfl
    · rw [List.find?_map, Option.map_map]; rfl
  unfold unsaidCall? unsaid?
  rw [h]

theorem statement_lasting (t : Desk) (j k s it) : ({ t with tables := t.tables.map lastingTable } : Desk).statement j k s it = t.statement j k s it := by
  unfold Desk.statement
  have h1 : (t.tables.map lastingTable).map (·.table) = t.tables.map (·.table) := by rw [List.map_map]; rfl
  have h2 : (t.tables.map lastingTable).filter (fun x => (s.table? x.table).isNone) = (t.tables.filter fun x => (s.table? x.table).isNone).map lastingTable := by
    rw [List.filter_map]; rfl
  simp only [h1, h2, ask_lasting, unsaid_lasting]

/-- **The statements read do not depend on the expirations**: the analyzer is asked the same. -/
theorem jobs_lasting {t : Desk} {j s texts cs s'} (h : Jobs { t with tables := t.tables.map lastingTable } j s texts cs s') : Jobs t j s texts cs s' := by
  have items : ∀ {j k s its cs s'}, Items { t with tables := t.tables.map lastingTable } j k s its cs s' → Items t j k s its cs s' := by
    intro j k s its cs s' h
    induction h with
    | nil => exact .nil
    | cons h1 h2 h3 _ ih => exact .cons ((statement_lasting ..).symm.trans h1) h2 h3 ih
  induction h with
  | nil => exact .nil
  | cons h1 h2 h3 h4 _ ih => exact .cons h1 h2 h3 (items h4) ih

/-! ## The losses of the copies are not read -/

theorem expiring_table {ts : List Schema.Table} {f : Fading} (h : f ∈ expiring ts) : ∃ t ∈ ts, t.table = f.table ∧ t.expires ≠ .never := by
  obtain ⟨t, ht, he⟩ := List.mem_filterMap.1 h
  unfold fadingOf GoogleSql.Tree.Fading.of at he
  refine ⟨t, ht, ?_⟩
  split at he <;> cases he <;> exact ⟨rfl, by simp_all⟩

theorem expiring_lasting (ts : List Schema.Table) : expiring (ts.map lastingTable) = [] := List.filterMap_eq_nil_iff.2 fun t ht => by
  obtain ⟨u, -, rfl⟩ := List.mem_map.1 ht; rfl

/-- A query that reads no copy says the same with and without the losses of the copies. -/
theorem lossy_copies {ws : List String} {ts : List Schema.Table} {q : Stmt} (h : q.scan.only (GoogleSql.Tree.noCopy ws) = true) : q.lossy (expiringCopies ws ts) = q.lossy (expiring ts) := by
  rw [GoogleSql.Tree.Stmt.lossy_eq, GoogleSql.Tree.Stmt.lossy_eq]
  have key : ∀ n, GoogleSql.Tree.noCopy ws n = true → (expiringCopies ws ts).find? (·.table = n) = (expiring ts).find? (·.table = n) := fun n hn => by
    unfold expiringCopies
    rw [expiring, List.filterMap_append, List.find?_append]
    have : (List.filterMap fadingOf ((ts.filter fun t => ws.contains t.table).map fun t => { t with table := GoogleSql.Tree.copyName t.table })).find? (·.table = n) = none := by
      refine List.find?_eq_none.2 fun f hf => ?_
      obtain ⟨t, ht, e, -⟩ := expiring_table (ts := _) hf
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
      have hw := List.contains_iff_mem.1 (List.mem_filter.1 hu).2
      have := List.all_eq_true.1 hn _ hw
      simp only [bne_iff_ne, ne_eq] at this
      simpa [← e] using fun e => this e.symm
    rw [this, Option.or_none]; rfl
  have : (q.scan.rename (id : String → String)).rename (GoogleSql.Tree.losses (expiringCopies ws ts)) = q.scan.rename (GoogleSql.Tree.losses (expiring ts)) :=
    GoogleSql.Tree.Scan.rename_twice (p := GoogleSql.Tree.noCopy ws) (τ := GoogleSql.Tree.losses (expiringCopies ws ts)) (ρ := GoogleSql.Tree.losses (expiring ts))
      (fun hd n a is hn => by simp only [GoogleSql.Tree.Swap.names_scan, GoogleSql.Tree.Scan.rename, GoogleSql.Tree.losses, id_eq, key n hn]) (fun _ => rfl) rfl rfl rfl q.scan h
  rw [GoogleSql.Tree.Scan.rename_id] at this
  simp only [Stmt.rename, this]

theorem asks_only {p : String → Bool} : ∀ {c : Command} {q : Stmt}, c.asks = some q → c.only p = true → q.scan.only p = true ∨ ∀ σ : GoogleSql.Tree.Swap, (∀ s, σ.over s = s) → q.rename σ = q
  | .create .., _, h, ho | .set .., _, h, ho | .assert _, _, h, ho | .query .., _, h, ho => by cases h; exact .inl ho
  | .empty _ _ _ cs, _, h, _ => by cases h; exact .inr fun σ hσ => GoogleSql.Tree.noRows_kept hσ cs
  | .gated _ c, _, h, ho => by
    simp only [Command.only, Bool.and_eq_true] at ho
    exact asks_only (c := c) h ho.1.2
  | .dml .., _, h, _ | .drop .., _, h, _ => by cases h

/-! ## A view that is sent with other SQL -/

theorem GoogleSql.Tree.pair_of_lookup {α : Type} : ∀ {l : List (String × α)} {n : String} {v : α}, l.lookup n = some v → (n, v) ∈ l
  | (a, b) :: l, n, v, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; rw [eq_of_beq e]; exact .head _
    · exact .tail _ (pair_of_lookup h)

/-- **Where one query is left of a script**, no statement of it changes rows, and nothing is written into it but the losses inside the queries. -/
theorem Script.lone {w : Script} {t : Desk} {st : Scope} {cs all : List Command} {c : GoogleSql.Tree.Node} {ms : List String} (hall : w.all st cs = all) (hw : w.there = none)
    (htypes : ∀ x ∈ w.start.types, (x.1, x.1) ∈ w.start.cur)
    (h : GoogleSql.Tree.Script.nodes w.helpers w.start w.before.target w.before.target (w.commands t st cs) = .ok ([c], ms)) (hp : w.placed t all = true) :
    let k := GoogleSql.Tree.Known.first (w.table t all) (w.start.has.lookup ·)
    let outs := expiringCopies (w.loose t all) t.tables
    (∀ x ∈ all, x.target? = none) ∧ w.changing t all = [] ∧ k.table w.before.target = none ∧ (∀ f ∈ outs, k.used f.table = false) ∧ (∀ x ∈ w.start.cur, x.2 ≠ w.before.target) ∧
      ∃ s', GoogleSql.Tree.Script.steps (w.before.target :: w.helpers) [] w.before.target w.before.target 0 w.start
        ((GoogleSql.Tree.planOf (GoogleSql.Tree.aside (w.loose t all)) [w.before.target] (w.age t) outs k all).map GoogleSql.Tree.Frame.kept) = .ok ([c], ms, s') := by
  obtain ⟨s', h1, h2, h3, h4⟩ := GoogleSql.Tree.nodes_ends h
  have look : ∀ {α : Type} {l : List (String × α)} {n : String} {v : α}, l.lookup n = some v → (n, v) ∈ l := fun h => GoogleSql.Tree.pair_of_lookup h
  have hcur : w.start.cur.lookup w.before.target ≠ some w.before.target := fun e => h2 _ (look e) rfl
  have htypes : w.start.types.lookup w.before.target = none := Option.eq_none_iff_forall_not_mem.2 fun v hv => h2 _ (htypes _ (look hv)) rfl
  have hcom : w.commands t st cs = GoogleSql.Tree.plannedOf (w.loose t all) (w.names t all) (w.age t) (expiringCopies (w.loose t all) t.tables)
      (.first (w.table t all) (w.start.has.lookup ·)) all := by unfold Script.commands; rw [hall]
  have h5 := GoogleSql.Tree.steps_targets_none h1 hcur htypes h4
  rw [hcom] at h5 h1
  obtain ⟨h6, h7⟩ := GoogleSql.Tree.plannedOf_lone h5
  have hch : w.changing t all = [] := by
    refine List.eq_nil_iff_forall_not_mem.2 fun n hn => ?_
    unfold Script.placed at hp
    simp only [Bool.and_eq_true, List.all_eq_true] at hp
    have hq := (hp.1.1.1.1.2 n hn).2
    obtain ⟨x, hx, hxa⟩ := List.any_eq_true.1 (List.mem_filter.1 hn).2
    have := hq x hx
    rw [hxa, h7 x hx] at this
    cases this
  have hnames : w.names t all = [w.before.target] := by rw [Script.names, hch]
  have htab : ∀ m, w.table t all m = none := fun m => by
    unfold Script.table; rw [hch, hw]; split <;> rfl
  refine ⟨h7, hch, htab _, fun f _ => by show (w.table t all f.table).isSome = false; rw [htab]; rfl, h2, s', ?_⟩
  rw [h6, hnames] at h1
  exact h1

theorem startOf_types (n : RawNode) (moved : List String) (tables : List Schema.Table) : ∀ x ∈ (startOf n moved tables).names.types, (x.1, x.1) ∈ (startOf n moved tables).names.cur := fun x hx => by
  simp only [startOf, besideNames, startNames, List.append_nil, List.mem_map] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  exact List.mem_append_left _ (List.mem_map.2 ⟨t, ht, rfl⟩)

theorem startOf_has (n : RawNode) (moved : List String) (tables : List Schema.Table) : ∀ x ∈ (startOf n moved tables).names.has, (x.1, x.1) ∈ (startOf n moved tables).names.cur := fun x hx => by
  simp only [startOf, besideNames, startNames, List.append_nil, List.mem_map] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  exact List.mem_append_left _ (List.mem_map.2 ⟨t, ht, rfl⟩)

/-- **Both readings of a view that is sent with other SQL leave the same query**, once with the losses by age written in and once without. -/
theorem view_pair {n : RawNode} {moved : List String} {tables : List Schema.Table} {texts : List String} {desk : String → Desk} {c c' : GoogleSql.Tree.Node} (ht : (desk "create").tables = tables)
    (h : (tableScript n (startOf n moved tables) texts).Gives desk [c])
    (h' : (tableScript { n with expires := .never } (startOf n moved tables) texts).Gives (fun path => { desk path with tables := tables.map fun t => { t with expires := .never } }) [c']) :
    ∃ cs st x s, Jobs (desk "create") 0 (.start n.name none (aroundTables n tables)) texts cs st ∧ x ∈ (tableScript n (startOf n moved tables) texts).all st cs ∧ x.asks = some s ∧
      c'.stmt = s.rename (startOf n moved tables).names.now ∧ c.stmt = (s.lossy (expiring tables)).rename (startOf n moved tables).names.now := by
  obtain ⟨st, cs, ms, h1, h2, -, -, -, -, -, -, -, -, hap, hpl, -⟩ := h
  obtain ⟨st', cs', ms', h1', h2', -, -, -, -, -, -, -, -, -, hpl', -⟩ := h'
  have h1'' : Jobs (desk "create") 0 (.start n.name none (aroundTables n tables)) texts cs' st' := by
    refine jobs_lasting ?_
    rw [ht]; exact h1'
  obtain ⟨rfl, rfl⟩ := Jobs.unique h1 h1''
  obtain ⟨a1, a2, a3, a4, a5, s1, a6⟩ := Script.lone (w := tableScript n (startOf n moved tables) texts) (t := desk "create") rfl rfl (startOf_types n moved tables) h2 hpl
  obtain ⟨b1, b2, b3, b4, b5, s2, b6⟩ := Script.lone (w := tableScript { n with expires := .never } (startOf n moved tables) texts)
    (t := { desk "create" with tables := tables.map lastingTable }) rfl rfl (startOf_types n moved tables) h2' hpl'
  generalize hw : tableScript n (startOf n moved tables) texts = w at *
  generalize ha : w.all st cs = all at *
  have hall' : (tableScript { n with expires := .never } (startOf n moved tables) texts).all st cs = all := by rw [← ha, ← hw]; rfl
  rw [hall'] at b1 b6
  have w1 : w.before.target = n.name := by rw [← hw]; rfl
  have w4 : w.start = (startOf n moved tables).names := by rw [← hw]; rfl
  have w6 : w.helpers = n.helpers ++ n.beside := by rw [← hw]; rfl
  have hp : w.path = "create" := by rw [← hw]; rfl
  rw [hp] at hap
  have h3 : GoogleSql.Tree.Script.steps (w.before.target :: w.helpers) [] w.before.target w.before.target 0 w.start all = .ok ([c'], ms', s2) := by
    have e1 : expiringCopies ((tableScript { n with expires := .never } (startOf n moved tables) texts).loose { desk "create" with tables := tables.map lastingTable } all) (tables.map lastingTable) = [] := by
      unfold expiringCopies
      refine List.filterMap_eq_nil_iff.2 fun t ht => ?_
      have : t.expires = .never := by
        rcases List.mem_append.1 ht with h | h
        · obtain ⟨u, -, rfl⟩ := List.mem_map.1 h; rfl
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h
          obtain ⟨u, -, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hv).1; rfl
      rw [fadingOf, this]; rfl
    rw [e1, GoogleSql.Tree.planOf_lasting (fun m hm => by rw [List.mem_singleton.1 hm]; exact ite_eq_left rfl)] at b6
    rw [w1, w4, w6]; exact b6
  have hw2 : ∀ x ∈ all, ∀ f ∈ expiringCopies (w.loose (desk "create") all) (desk "create").tables, x.touches f.table = true → (GoogleSql.Tree.aside (w.loose (desk "create") all)).contains f.table = true := by
    intro x hx f hf hxf
    refine List.contains_iff_mem.2 ?_
    obtain ⟨t, htm, e, hne⟩ := expiring_table (ts := _) hf
    rcases List.mem_append.1 htm with htm | htm
    · refine List.mem_append_left _ ?_
      by_cases hs : w.shared.contains f.table
      · exact List.mem_append_left _ (List.contains_iff_mem.1 hs)
      · have hag : f.table ∈ w.aging (desk "create") all := List.mem_map.2 ⟨t, List.mem_filter.2 ⟨htm, by
          simp only [Bool.and_eq_true, Bool.not_eq_true', e, List.any_eq_true]
          exact ⟨⟨by simpa [Schema.Expiry.loses] using hne, by simpa using hs⟩, x, hx, hxf⟩⟩, e⟩
        refine List.mem_append_right _ (List.mem_filter.2 ⟨hag, ?_⟩)
        have := List.filter_eq_nil_iff.1 a2 _ hag
        simpa using this
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 htm
      exact List.mem_append_right _ (List.mem_map.2 ⟨_, List.contains_iff_mem.1 (List.mem_filter.1 hu).2, e⟩)
  obtain ⟨x, hx, s, h4, h5, h6⟩ := GoogleSql.Tree.paired h3 a6 a1 hw2 a3 (fun e => a5 _ (w4 ▸ startOf_has n moved tables _ (w4 ▸ GoogleSql.Tree.pair_of_lookup e)) rfl) a4
  refine ⟨cs, st, x, s, h1'', ha ▸ hx, h4, w4 ▸ h5, ?_⟩
  unfold Script.copiesApart at hap
  simp only [Bool.and_eq_true, List.all_eq_true] at hap
  have hq := hap.2 x hx
  simp only [Command.leavesCopies, Bool.and_eq_true] at hq
  have e : s.lossy (expiringCopies (w.loose (desk "create") all) tables) = s.lossy (expiring tables) := by
    rcases asks_only h4 hq.1.1.1 with ho | ho
    · exact lossy_copies ho
    · rw [GoogleSql.Tree.Stmt.lossy_eq, GoogleSql.Tree.Stmt.lossy_eq, ho _ fun _ => rfl, ho _ fun _ => rfl]
  rw [h6, ht, e, w4]

/-! ## The declarations of the delivered translation -/

theorem filter_contract (p : GoogleSql.Core.Callee → Bool) (f : GoogleSql.Core.Callee) : ∀ {l : List ContractDecl} {c}, ((l.filter fun c => p c.callee).map (·.contract)).find? (fun c => c.callee = f) = some c →
    (l.map (·.contract)).find? (fun c => c.callee = f) = some c
  | [], _, h => h
  | x :: l, c, h => by
    rw [List.filter_cons] at h
    rw [List.map_cons, List.find?_cons]
    by_cases hx : x.contract.callee = f
    · have hp : p x.callee = true := by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some h)
        have hf : y.contract.callee = f := by simpa using List.find?_some h
        have hm : y ∈ (x :: l).filter fun c => p c.callee := by rw [List.filter_cons]; exact hy
        have e : y.callee = x.callee := hf.trans hx.symm
        rw [← e]; exact (List.mem_filter.1 hm).2
      rw [ite_eq_left hp, List.map_cons, List.find?_cons] at h
      simpa [hx] using h
    · simp only [hx, decide_false]
      split at h
      · rw [List.map_cons, List.find?_cons] at h
        simp only [hx, decide_false] at h
        exact filter_contract p f h
      · exact filter_contract p f h

/-- 意味: 種別 `k` のノードの問い合わせ `s` の、渡されたパイプラインでの形。`snap` なら、読んだ時点の結果を写し取るもの。論理ビューは、写し取るなら、読む問い合わせに見える値のまま、マテリアライズドビューは、保存すると値が変わりうる列を、保存した値でも計算した値でもよいものにする。ほかは `s` のまま。 -/
def viewForm (snap : Bool) (k : Dependency.NodeKind) (s : Stmt) : Stmt :=
  match k with
  | .view => if snap then s.read else s
  | .materializedView => s.answered
  | _ => s

section
variable {sha : ByteArray → String} {i : StepInput}

/-- 意味: 渡された変換の入力テーブルのうち、操作が作る外部テーブルの、ファイルの行を表すもの（`filesTable`）。プロジェクトの宣言には無い。 -/
def Delivered.fileInputs (d : Delivered) : List Schema.Table := d.inputs.filter fun t => GoogleSql.Core.fromFiles t.table

/-- What the delivered pipeline is converted with is declared alike where the nodes are read, beside the tables that stand for the files of external tables. -/
theorem run_within {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : run sha i = .ok (format, toFile, d)) {cs : List ContractDecl} (hc : contractsOf sha i = .ok cs) :
    (d.treeDecls cs).Within (treeDecls (d.fileInputs ++ i.declared) cs) := by
  obtain ⟨f, p, cl, hok, ⟨_, _, _, rfl⟩, -⟩ := run_assembled h
  have hf := fixed_facts hok
  cases hf.contracts.symm.trans hc
  refine ⟨fun n l hl => ?_, fun g c hg => filter_contract (fun c => p.done.any (·.calls.contains c)) g hg, rfl, rfl, rfl⟩
  obtain ⟨declared, digest, h1, -, h2⟩ := hf.declared
  have hd : i.declared = declared := by unfold StepInput.declared; rw [(declaredSchemas_once h1).1]
  simp only [Delivered.treeDecls, treeDecls, Option.map_eq_some_iff] at hl ⊢
  obtain ⟨t, ht, rfl⟩ := hl
  have hn : t.table = n := by simpa using List.find?_some ht
  cases hx : GoogleSql.Core.fromFiles t.table with
  | true =>
    refine ⟨t, ?_, rfl⟩
    rw [List.find?_append, Delivered.fileInputs, List.find?_filter, show (fun a : Schema.Table => decide (GoogleSql.Core.fromFiles a.table = true ∧ decide (a.table = n) = true)) = fun a => decide (a.table = n) from ?_, ht]
    · rfl
    · funext a
      by_cases e : a.table = n
      · simp [e, ← hn, hx]
      · simp [e]
  | false =>
    have hm : t ∈ f.static.sources := by
      rcases List.mem_append.1 (List.mem_of_find?_eq_some ht) with hm | hm
      · exact (List.mem_filter.1 hm).1
      · obtain ⟨e, -, he⟩ := List.mem_flatMap.1 hm
        obtain ⟨cols, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 he)
        cases (GoogleSql.Core.fromFiles_append e.raw.name).symm.trans hx
    obtain ⟨b, hb, e⟩ := h2 t hm
    refine ⟨b, ?_, ?_⟩
    · rw [List.find?_append, List.find?_eq_none.2 fun a ha => ?_, hd, ← hn]
      · exact hb
      · have := (List.mem_filter.1 ha).2
        intro e'
        rw [of_decide_eq_true e', ← hn, hx] at this
        cases this
    · obtain ⟨a1, a2, -⟩ := aged_same i.ages b
      rw [e]; unfold layout; rw [show (aged i.ages b).columns = b.columns from a2, show modelColumns (aged i.ages b) = modelColumns b by unfold modelColumns; rw [a2]]

theorem Origin.named {snap : Bool} {desk : String → Desk} {ages tables : List Schema.Table} {moved : List String} {n : RawNode} {sql : String} {source : GoogleSql.Tree.Stage}
    (h : Origin snap desk ages tables moved n sql source) : OutsNamed (n.name, source) := by
  intro ns outs e o ho
  obtain ⟨_, h⟩ := h
  cases h <;> try (first | cases e | (unfold stageOf queryStage at e; repeat (first | cases e | split at e)))
  case script => cases List.mem_singleton.1 ho; exact .inl rfl
  case operation ws ms t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    obtain ⟨hm, hk⟩ := List.mem_filter.1 ho
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    have name : ∀ o : String, ownName? n = some o → o = n.name := fun o e => by unfold ownName? at e; split at e <;> cases e; rfl
    by_cases hn : o.1 = n.name
    · have hs : ((t.kept (operationOuts n ws)).lookup n.name).isSome := GoogleSql.Tree.lookup_mem.2 (List.mem_map.2 ⟨o, ho, hn⟩)
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hs
      have e := name v (h7 v hv)
      have := (List.mem_filter.1 (GoogleSql.Tree.pair_of_lookup hv)).2
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      refine .inl (Prod.ext hn ?_)
      rw [hn, this.1] at hk
      exact (Option.some.inj hk.1).symm.trans e
    · refine .inr ⟨hn, ?_⟩
      rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
        exact absurd (name a (Option.mem_toList.1 ha)) hn
      · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hm; rfl

/-! ## The two plans of a node -/

/-- **What the text of the delivered plan is, beside the text whose plan is kept** (`Done.plain`), for a node of one query.

意味: 1 つの問い合わせからなるノード `n` について、渡されたパイプラインにある文 `s` と、検査のために記録した計画 `plain` の関係。`desk`、`tables`、`moved`、`sql`、`snap` は `Origin` のもの。`D` は、ノードの文から見える宣言。

* `same` — 何も記録していない。検査が見る計画は、渡された計画そのものである（`Done.asWritten`）。
* `query` — 送るのがクエリだけのノード。解析器の答えを読んだ文 `q` があり、記録した計画は、`q` を `D` で変換したもの、`s` は、`q` に、行が期限で消えることを書き加え（`losing`）、更新されるテーブルを読む名前を替え（`reading`）、
  ビューとしての形にしたもの（`viewForm`）である。
* `shown` — ビューを作る操作。操作の読んだ文のうち、ビューを作るものの問い合わせ `q`（`loneQuery?`）があり、記録した計画と `s` は、`q` から `sent` と同じに作ったものである。
* `sent` — ほかの文も送るビュー。送る文字列を読んだ文の 1 つの問い合わせ `q` があり、記録した計画は、`q` の読む名前を、スクリプトの前に分かっている名前に替えて `D` で変換したもの、`s` は、`q` に、行が期限で消えることを書き加えてから、
  同じ名前の替え方をし、ビューとしての形にしたものである。 -/
inductive PlainText (snap : Bool) (desk : String → Desk) (D : GoogleSql.Tree.Decls) (tables : List Schema.Table) (moved : List String) (n : RawNode) (sql : String) : Stmt → Option Rel → Prop
  | same {s} : PlainText snap desk D tables moved n sql s none
  | query {q cols p} : queryOnly n = true → Answers (desk "").ds (desk "").responses (desk "").contracts (desk "").env tables n.name (n.wholeText sql) q → q.conv D = .ok (cols, p) →
      PlainText snap desk D tables moved n sql (viewForm snap n.kind (reading moved p (losing n tables q))) (some p)
  | shown {texts cs st q cols p} : queryOnly n = false → n.kind = .operation → jobsOf n [] .create = .ok texts → Jobs (desk "create") 0 (.start n.name none (aroundTables n tables)) texts cs st →
      GoogleSql.Tree.loneQuery? (expiring tables) (startOf n moved tables).names.there (cs ++ st.lastChecks (n.lateOn [])) = some q → (q.rename (startOf n moved tables).names.now).conv D = .ok (cols, p) →
      PlainText snap desk D tables moved n sql (viewForm snap .view ((q.lossy (expiring tables)).rename (startOf n moved tables).names.now)) (some p)
  | sent {texts cs st x q cols p} : queryOnly n = false → n.kind.computed = true → jobsOf { n with contract := [] } [] .create = .ok texts →
      Jobs (desk "create") 0 (.start n.name none (aroundTables n tables)) texts cs st → x ∈ (tableScript n (startOf n moved tables) texts).all st cs → x.asks = some q →
      (q.rename (startOf n moved tables).names.now).conv D = .ok (cols, p) →
      PlainText snap desk D tables moved n sql (viewForm snap n.kind ((q.lossy (expiring tables)).rename (startOf n moved tables).names.now)) (some p)

theorem stageOf_query {snap : Bool} {k : Dependency.NodeKind} {t s : Stmt} (h : (∃ v, stageOf snap k t = .single v s) ∨ stageOf snap k t = .cached s) : s = viewForm snap k t := by
  cases snap <;> cases k <;> rcases h with ⟨v, h⟩ | h <;> cases h <;> rfl

theorem PlainPlan.text {snap : Bool} {desk : String → Desk} {D : GoogleSql.Tree.Decls} {tables : List Schema.Table} {moved : List String} {n : RawNode} {sql : String} {source : GoogleSql.Tree.Stage}
    {plain : Option Rel} (ht : (desk "create").tables = tables) (h : PlainPlan snap desk D tables moved n sql source plain) {s : Stmt} (hs : (∃ v, source = .single v s) ∨ source = .cached s) :
    PlainText snap desk D tables moved n sql s plain := by
  cases h with
  | other => exact .same
  | @shown _ _ _ _ _ h1 h2 _ h4 h5 h6 h7 h8 =>
    rw [stageOf_query hs]
    cases hr : loses n tables with
    | false => rw [h7 hr]; exact .same
    | true => obtain ⟨cols, p, a, rfl⟩ := h8 hr; exact .shown h1 h2 h4 h5 h6 a
  | query h1 h2 h3 =>
    rw [stageOf_query hs]
    split
    · exact .query h1 h2 h3
    · exact .same
  | @view texts c plain h1 h2 h3 h4 h5 h6 h7 =>
    cases hr : rewrites n tables c.stmt with
    | false => rw [h6 hr]; exact .same
    | true =>
      obtain ⟨c', cols, p, a, b, rfl⟩ := h7 hr
      obtain ⟨cs, st, x, q, c1, c2, c3, c4, c5⟩ := view_pair ht h5 a
      rw [stageOf_query hs, c5]
      exact .sent h1 h2 h4 c1 c2 c3 (c4 ▸ b)

variable {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d)
include h

/-- **The plan that was checked and the plan that is delivered.** For a node of one query both are conversions of one text the analyzer answered; what the delivered one has besides is `losing`, `reading` and the form of a view.

題名: 渡された変換の、1 つの問い合わせからなるどのノードでも、検査が見た計画と渡された計画は、同じ SQL への答えを読んだ 1 つの文から、行が期限で消えることの書き加え、更新されるテーブルを読む名前の替え、ビューとしての形のほかに違いの無い 2 つの文を、同じ宣言で変換したものである

検査とは、マテリアライズドビューのもの（`step_kept_checked`）と、トランザクションの中の時刻のもの（`step_clock_views`）である。どちらも、記録した計画があればそれを、無ければ渡された計画を見る（`Done.asWritten`）。どちらの述べる `done` にも、この定理が当てはまる。

違いが何であるかは `PlainText` が述べる。渡された計画の宣言は、それより前のノードの処理から決まる（`convertedBefore`）。それが述べるテーブルと契約を、読んだときの宣言（`declsBefore`）に、外部テーブルのファイルの行を表す入力（`Delivered.fileInputs`）を加えたものも、同じ内容で述べる。

述べていないこと: 2 つの計画の結果の違い。前のノードか、操作の残すテーブルの名前が `@after` で終わるときに、渡された文が、読んだときの宣言でも同じ計画になること。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `ds` — 記述子
* `cs` — 渡された契約の全体
* `done` — 変換を作った、読み終えたノードの並び
* `xs` — その変換の並び
* `k` — 並びの中の位置
* `e`、`x` — その位置の、読み終えたノードと、その変換
* `s` — そのノードの、渡されたパイプラインにある文 -/
theorem step_view_plans {ds : Descriptors} {cs : List ContractDecl} {done : List Done} {xs : List GoogleSql.Tree.Converted} (hc : contractsOf sha i = .ok cs) (ht : d.trees = done.map fun e => (e.raw.name, e.source))
    (hx : d.nodes.map (fun n => (n.name, n.stage)) = xs.map fun x => (x.name, x.stage)) (hr : ReadInTurn i d ds cs done) :
    ∀ k e x, done[k]? = some e → xs[k]? = some x → ∀ s, ((∃ v, e.source = .single v s) ∨ e.source = .cached s) → ∃ snap cols q,
      PlainText snap (deskOf ds i.responses cs (d.treeDecls cs).env e.tables e.raw) (declsBefore (treeDecls i.declared cs) (d.trees.take k)) e.tables (movedBefore (d.trees.take k)) e.raw e.sql s e.plain ∧
      s.conv (convertedBefore (d.treeDecls cs) (d.trees.take k)) = .ok (cols, q) ∧
      (x.stage = .view q (cols.map (·.2)) ∨ x.stage = .cached q (cols.map (·.2)) ∨ ∃ y, x.stage = .result q y) ∧
      ((∀ m ∈ keptNames (d.trees.take k), ∀ n, m ≠ GoogleSql.Core.after n) → s.conv (declsBefore (treeDecls (d.fileInputs ++ i.declared) cs) (d.trees.take k)) = .ok (cols, q)) := by
  intro k e x he hk s hs
  obtain ⟨L, hconv, hL, -⟩ := step_stages h hc
  obtain ⟨-, -, -, hsc⟩ := GoogleSql.Tree.Stages.conv_ok hconv
  have htk : d.trees.take k = treesOf (done.take k) := by rw [ht, treesOf, List.map_take]
  have hte : d.trees[k]? = some (e.raw.name, e.source) := by rw [ht, List.getElem?_map, he]; rfl
  have hLx : L.map (fun x => (x.name, x.stage)) = xs.map fun x => (x.name, x.stage) := hL.symm.trans hx
  have hLk : ∃ c, L[k]? = some c ∧ c.stage = x.stage := by
    have := congrArg (·[k]?) hLx
    simp only [List.getElem?_map, hk, Option.map_some, Option.map_eq_some_iff] at this
    obtain ⟨c, h1, h2⟩ := this
    exact ⟨c, h1, (Prod.mk.inj h2).2⟩
  obtain ⟨c, hck, hcx⟩ := hLk
  obtain ⟨cols, q, h1, h2⟩ := stagesConv_at hsc k _ c hte hck s hs
  obtain ⟨-, -, -, snap, hw⟩ := hr k e he
  refine ⟨snap, cols, q, by rw [htk]; exact hw.plain.text rfl hs, h1, hcx ▸ h2, fun hafter => ?_⟩
  have node : ∀ y ∈ d.trees.take k, ∃ n ∈ d.nodes, n.name = y.1 ∧ n.source = y.2 := fun y hy => by
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 (List.mem_of_mem_take hy); exact ⟨n, hn, rfl, rfl⟩
  have hap := List.nodup_append.1 (step_names_apart h)
  refine GoogleSql.Tree.Stmt.conv_within (convertedBefore_within _ (run_within (step_done h) hc) ?_ (fun y hy => ?_) (fun y hy w hw' z hz e' => ?_) fun m hm => ⟨?_, hafter m hm⟩) _ _ h1
  · refine ((List.take_sublist _ _).map _).nodup ?_
    have : d.trees.map (·.1) = d.nodes.map (·.name) := by simp [Delivered.trees, Function.comp_def]
    rw [this]; exact hap.1
  · rw [htk] at hy
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    obtain ⟨j, hj⟩ := List.getElem?_of_mem (List.mem_of_mem_take hb)
    obtain ⟨-, -, -, _, hb'⟩ := hr j b hj
    exact hb'.origin.named
  · obtain ⟨n, hn, e1, e2⟩ := node y hy
    obtain ⟨m, hm, e3, -⟩ := node z hz
    exact (step_operations h n hn w (by rw [e1, e2]; exact hw')).1 m hm (e3.trans e')
  · have key : ∀ t ∈ d.inputs, t.table ≠ m := by
      obtain ⟨y, hy, hm⟩ := List.mem_flatMap.1 hm
      obtain ⟨n, hn, e1, e2⟩ := node y hy
      rcases List.mem_cons.1 hm with rfl | hm
      · exact fun t ht e' => hap.2.2 _ (List.mem_map_of_mem hn) _ (List.mem_map_of_mem ht) (e1.trans e'.symm)
      · exact fun t ht => ((step_operations h n hn m (by rw [e1, e2]; exact hm)).2.2.2.2 t ht).1
    simp only [Delivered.treeDecls, treeDecls, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq]
    exact key

end

end Flowtract.Translate
