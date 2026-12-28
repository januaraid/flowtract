import Flowtract.Translate.Lines
import Flowtract.Translate.BranchesRun
import Flowtract.Translate.Rollback

/-!
# Flowtract.Translate.StepBranches — the branches of the scripts of a delivered translation

`step_branches_run`: for every node of a delivered translation, in every case of a run, the nodes that the goal is made of permit what the scripts of the node do along their branches.
What `turned_branches` asks about the tables before a script is shown here from the checks of `step` and from what every goal assumes of the tables before the run.
-/

namespace Flowtract.Translate

open Flowtract.Adapter (RawNode)
open GoogleSql.Core (RunWorld)
open Flowtract.GoogleSql.Tree (Part Scope State Tables Item Helpers)

/-- 意味: ノードの文の並び `ns` が、スクリプト `texts` の、分岐に沿った実行に許されることを、許すこと。`before` は、最初の文の前に見えるもの、`T` は入力の内容、`its` は、それまでのノードの内容、
`outs` は、残すテーブルの、スクリプトでの名前と、後のノードが読む名前の組、`M` は、文が使う関数の意味。

* ジョブの文字列は、読んだ文 `js` に分けてあり、分岐のあるスクリプト `ps` は、その文字列から来る（`FromTexts`）。`rs` は、`ps` の文と条件を、読んだものに置き換えたものである（`JobsRead`）。
* 分岐に沿って成功して終わりうるなら、`ns` も成功して終わりえて、残すテーブルの行は同じである。
* 分岐に沿って失敗することは無い。 -/
def KeepsBranches (t : Desk) (before : Scope) (texts : List String) (start : GoogleSql.Tree.Names) (outs : List (String × String)) (T : Tables) (M : String → Meaning)
    (its : List (String × Item)) (ns : List GoogleSql.Tree.Node) : Prop :=
  ∀ M0 : Meaning, ∃ js ps rs, ∃ ms : List Meaning, t.readJobs 0 before texts = some js ∧ FromTexts t 0 texts ps js ∧ ms.length = (GoogleSql.Tree.stmtsOf js).length ∧ (∀ N ∈ ms, ∃ n, N = M n) ∧
    GoogleSql.Tree.JobsRead M0 ms ps js rs ∧
    (∀ st new, AlongBranches (start.has.lookup ·) (GoogleSql.Tree.before T its start) rs (.on st) → GoogleSql.Tree.Left st outs new →
      ∃ its', GoogleSql.Tree.Nodes.Ev T M its ns (.ok its') ∧ GoogleSql.Tree.SameRows outs st its') ∧
    ∀ st, ¬ AlongBranches (start.has.lookup ·) (GoogleSql.Tree.before T its start) rs (.fail st)

/-- **As `KeepsBranches`, with the node of every statement.**

意味: `KeepsBranches` と同じことが、読んだ文の `k` 番目（先頭が 0）に、`names` の `is[k]` 番目のノードの意味を付けて成り立つこと。 -/
def KeepsLines (is : List Nat) (names : List String) (t : Desk) (before : Scope) (texts : List String) (start : GoogleSql.Tree.Names) (outs : List (String × String)) (T : Tables) (M : String → Meaning)
    (its : List (String × Item)) (ns : List GoogleSql.Tree.Node) : Prop :=
  ∀ M0 : Meaning, ∃ js ps rs, t.readJobs 0 before texts = some js ∧ FromTexts t 0 texts ps js ∧ is.length = (GoogleSql.Tree.stmtsOf js).length ∧
    GoogleSql.Tree.JobsRead M0 (is.map fun i => M (names.getD i "")) ps js rs ∧
    (∀ st new, AlongBranches (start.has.lookup ·) (GoogleSql.Tree.before T its start) rs (.on st) → GoogleSql.Tree.Left st outs new →
      ∃ its', GoogleSql.Tree.Nodes.Ev T M its ns (.ok its') ∧ GoogleSql.Tree.SameRows outs st its') ∧
    ∀ st, ¬ AlongBranches (start.has.lookup ·) (GoogleSql.Tree.before T its start) rs (.fail st)

theorem KeepsLines.branches {is : List Nat} {names : List String} {t : Desk} {before : Scope} {texts : List String} {start : GoogleSql.Tree.Names} {outs : List (String × String)} {T : Tables}
    {M : String → Meaning} {its : List (String × Item)} {ns : List GoogleSql.Tree.Node} (h : KeepsLines is names t before texts start outs T M its ns) : KeepsBranches t before texts start outs T M its ns :=
  fun M0 => by
    obtain ⟨js, ps, rs, h1, h2, h3, h4⟩ := h M0
    exact ⟨js, ps, rs, _, h1, h2, by simpa using h3, fun N hN => (by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hN; exact ⟨_, rfl⟩), h4⟩

theorem stored_laid {U : Type} {F : FullTables U} {t : Schema.Table} (hF : F.Fits [t]) (hc : ∀ c ∈ t.columns, (columnType? c).isSome = true) :
    Laid F.stored t.table (modelColumns t).length := by
  obtain ⟨rows, h1, h2⟩ := hF t List.mem_cons_self
  refine ⟨rows.map FullRow.kept, fun r => ?_, fun r hr => ?_⟩
  · have e : (rows.map FullRow.kept).map GoogleSql.Tree.store = rows.map FullRow.stored := by
      rw [List.map_map]
      exact List.map_congr_left fun r hr => (stored_kept (h2 r hr) hc).symm
    rw [e]
    constructor
    · rintro ⟨l, h3, rfl⟩
      have h3 : (F t.table).map (·.map FullRow.stored) = some l := h3
      rw [h1] at h3
      cases h3; rfl
    · rintro rfl
      exact ⟨_, show (F t.table).map (·.map FullRow.stored) = _ by rw [h1]; rfl, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
    exact kept_length (h2 x hx)

theorem sql_length : ∀ l : List (Schema.Column × GoogleSql.Core.SqlType),
    ((l.map fun c => (c.1.name, GoogleSql.Tree.plainTy c.2)).filterMap (·.2.sql?)).length = l.length
  | [] => rfl
  | c :: l => by
    rw [List.map_cons, List.filterMap_cons, GoogleSql.Tree.plainTy_sql, List.length_cons, List.length_cons, sql_length l]

/-- The tables that the statements of a node may write have the rows of their declaration. -/
theorem beside_laid {U : Type} {F : FullTables U} {raw : RawNode} {tables : List Schema.Table} (hF : F.Fits (tables.filter (raw.beside.contains ·.table))) {x : GoogleSql.Tree.ScopeTable}
    (hx : x ∈ besideTables raw tables) : Laid F.stored x.name (x.cols.filterMap (·.2.sql?)).length := by
  obtain ⟨u, hu, h⟩ := List.mem_filterMap.1 hx
  unfold writable? at h
  split at h
  · rename_i hall
    cases h
    rw [sql_length]
    refine stored_laid (fun t ht => (by cases List.mem_singleton.1 ht; exact hF u hu)) fun c hc => ?_
    have := List.all_eq_true.1 hall c hc
    simp only [Bool.and_eq_true] at this
    cases e : columnType? c with
    | none => rw [e] at this; cases this.2
    | some => rfl
  · cases h

section
variable {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered}

theorem step_laid (h : step sha i = .done format toFile d) {cs : List ContractDecl} (hc : contractsOf sha i = .ok cs) {n : CoreNode} (hn : n ∈ d.nodes)
    (hu : n.source.isUpdate = true) {p : String → GoogleSql.Core.Branch} (hp : (p n.name).present = true) {U : Type} {F : FullTables U} (hF : F.Fits (d.inputs ++ d.present p)) :
    Laid F.stored n.name (n.columns.map (·.2)).length := by
  obtain ⟨t, ht, e, -, h2, h3⟩ := step_state h hc hn hu hp
  have := stored_laid (F := F) (t := t) (fun t' ht' => (by cases List.mem_singleton.1 ht'; exact hF _ ht)) h3
  rw [← h2, ← e]
  simpa [layout, modelColumns] using this

/-- **Wherever the external processing keeps to its contracts, its answers can be taken as rows with the declared columns**, without a change to an answer to arguments of the declared types. -/
theorem Delivered.Sound.regular {cs : List ContractDecl} (h : d.Sound cs) (p : String → GoogleSql.Core.Branch) {all : List GoogleSql.Core.Contract} (ha : d.ContractsOk all) {E : RunWorld}
    (hE : E.Conforms (d.declsAt all p).contracts) : ∃ E' : RunWorld, E'.env = E.env ∧ E'.Conforms (d.declsAt all p).contracts ∧
      (∀ c ∈ (d.declsAt all p).contracts, ∀ s a, c.TypedArgs a → E'.ext s c.callee a = E.ext s c.callee a) ∧ ∀ n, GoogleSql.Tree.Regular (d.caseDecls cs p) (E'.at n) := by
  have hn := d.contractsOf_nodup h.distinct ha
  let E' : RunWorld := { E with ext := (GoogleSql.Tree.fitted (E.at "") (d.declsAt all p).contracts).ext }
  have hat : ∀ n, E'.at n = GoogleSql.Tree.fitted (E.at n) (d.declsAt all p).contracts := fun _ => rfl
  refine ⟨E', rfl, fun n => hat n ▸ GoogleSql.Tree.fitted_conforms hn (hE n), fun c hc s a ht => GoogleSql.Tree.fitted_typed hn (hE "") hc s ht, fun n => ⟨h.known p, ?_⟩⟩
  intro c hk s a t he r hr
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hk)
  obtain ⟨c, h4, -, h5, h6⟩ := d.goal_contract ha hy
  have := GoogleSql.Tree.fitted_widths (w := E.at n) c h4 s a t (by rw [h5]; exact he) r hr
  rw [this, h6]; rfl

/-- **The nodes of a delivered translation permit what the scripts do along their branches, with the node of every statement.** The nodes are known before the run: `is` is chosen for the translation, and every world, every input
and every meaning come after it. So a run of the script in which every statement has a time and a meaning of its own can be given to the nodes.

題名: 渡された変換のどのノードのスクリプトについても、読んだ文のそれぞれに、その意味を持つノードが、実行の前に決まっていて、その意味で、分岐に沿って許される終わり方は、検証の対象にした文の並びでも許される

ノードの番号は、文の順に後戻りしない。スクリプトの変数を指す名前のテーブルは、スクリプトの前には無い。ほかは、`step_branches_run` のとおりである。

検証の対象にした文の並び `all` は、読んだ文 `cmds` のどれをも、その順に 1 回ずつ含み、そのほかには、Flowtract の加える文だけを含む（`GoogleSql.Tree.Extended`、`GoogleSql.Tree.Adds`）。加える理由は、このノードと、
このノードの文から見えるテーブルの宣言する期限とキーだけである（`dueOf`）。変換の警告（`addedWarning`）が名前を挙げないノードでは、加わるのは、最初の文の前と最後の文の後の、キーを確かめる ASSERT だけである（`GoogleSql.Tree.Asserted`）。結論は、そのような並びについてのものである。`k` は、前に加わった文の数。ただし、`cmds` には、書かれた文の 1 つを
読んで作った文のすべてが入る。文が変えたテーブルのキーを確かめる ASSERT と、ROLLBACK のために行を控える文も、`cmds` の側にある。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `cs` — 渡された契約の全体
* `p` — 場合。例: どのテーブルも既に在り、全件更新は求められていない
* `n` — ノード
* `l`、`r` — その前のノードと、後のノード -/
theorem step_lines_run (h : step sha i = .done format toFile d) {cs : List ContractDecl} (hc : contractsOf sha i = .ok cs) (p : String → GoogleSql.Core.Branch) {n : CoreNode}
    {l r : List CoreNode} (hl : d.nodes = l ++ n :: r) :
    ∃ rep ds, i.reading.report = some rep ∧ Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ ∃ sql snap tables moved fades, queryOf cs raw = .ok sql ∧
      OriginWith snap (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables moved raw sql fades n.source ∧
      (((∀ y ∈ n.source.nodes n.name (p n.name), y.gate = none) ∧ OneQuery snap (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) tables moved raw sql n.source) ∨
      ∃ t before texts cmds start outs all names,
        OfJobs (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables moved raw (p n.name) t before texts cmds (.script start outs all names) ∧
        t.follows before texts = true ∧ outs.map (·.2) = n.source.left n.name ∧
        GoogleSql.Tree.Extended (dueOf i.ages raw tables fades) cmds all ∧ (addedWarning n.name ∉ d.warnings → ∃ k, GoogleSql.Tree.Asserted k cmds all) ∧
        (∀ k, GoogleSql.Tree.Asserted k cmds all → ∃ is : List Nat, is.Pairwise (· < ·) ∧ (∀ i ∈ is, i < all.length) ∧
        ∀ (con : List GoogleSql.Core.Contract) (E : RunWorld) (U : Type) (F : FullTables U), F.Fits (d.inputs ++ d.present p) → (d.declsAt con p).Fits F.kept →
          F.Fits (tables.filter (raw.beside.contains ·.table)) → (∀ m, isScriptVar m = true → F m = none) → (∀ m, GoogleSql.Tree.Regular (d.caseDecls cs p) (E.at m)) →
          ∀ its, GoogleSql.Tree.Nodes.Ev F.stored (fun m => GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at m) m) [] (l.flatMap fun m => m.source.nodes m.name (p m.name)) (.ok its) →
            (names.length = all.length ∧ names.Nodup ∧ ∀ m ∈ names, m ∉ (l.flatMap fun m => m.source.nodes m.name (p m.name)).map (·.name)) ∧ (∀ M n r, isScriptVar n = true → ¬ GoogleSql.Tree.before F.stored its start M n r) ∧ ((∀ e, ¬ d.Ev cs p E F (.error e)) → KeepsLines is names t before texts start outs F.stored (fun m => GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at m) m) its (n.source.nodes n.name (p n.name))))) := by
  obtain ⟨rep, ds, cs', -, hrep, hds, hc', facts⟩ := node_facts h
  cases hc'.symm.trans hc
  have hn : n ∈ d.nodes := hl ▸ List.mem_append_right _ List.mem_cons_self
  obtain ⟨raw, a1, snap, -, a2, -, -, -, -, sql, tables, moved, a4, a5, -, -, -, -, -, -, -, -, a6, -, -, told⟩ := facts n hn
  -- where the answer does not name the node, the tables its statements give an expiration are none
  obtain ⟨fades, a5, quiet⟩ := a5.quiet told
  refine ⟨rep, ds, hrep, hds, raw, a1, a2, sql, snap, tables, moved, fades, a4, a5, ?_⟩
  rcases node_scripts h (desk := deskOf ds i.responses cs (d.treeDecls cs).env tables raw) (fun _ => rfl) hn a2 a5 (fun w hw => (a6 w hw).1) (p n.name) with ⟨⟨_, rfl, h1⟩, h2⟩ | ⟨t, before, texts, cmds, start, outs, all, names, h1, h2, h3, h4, hsp, ⟨h6, h7⟩, h5⟩
  · exact .inl ⟨h1, h2⟩
  refine .inr ⟨t, before, texts, cmds, start, outs, all, names, h1, h3, h4, h6, fun hw => h7 (quiet hw), fun k hall => ?_⟩
  obtain ⟨s, hjobs⟩ := h1.jobs
  obtain ⟨is, vs, i1, i2, i3, i4, i5⟩ := hjobs.placed (case_helpers d cs p ⟨fun _ => ⟨0, by decide⟩, .plain, fun _ _ _ => .ok [], fun _ => .plain⟩ "")
  have shorter : k + cmds.length ≤ all.length := by obtain ⟨a, b, rfl, rfl, -⟩ := hall; simp only [List.length_append]; omega
  refine ⟨is.map (k + ·), List.pairwise_map.2 (i1.imp fun h => Nat.add_lt_add_left h k), fun i hi => ?_, fun con E U F hF hf hb hv hE its hits => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (i2 j hj) k) shorter
  -- the names of the nodes before this one
  have hnd := step_owns h
  rw [Delivered.trees, GoogleSql.Tree.Stages.names, List.flatMap_map] at hnd
  have made : ∀ {m : CoreNode}, ∀ x ∈ (m.source.nodes m.name (p m.name)).map (·.name), x ∈ m.source.names m.name := fun x hx =>
    GoogleSql.Tree.Stage.made_names _ _ _ (GoogleSql.Tree.Stage.nodes_made _ _ _ x hx)
  have old : ∀ x, (∀ m ∈ l, x ∉ m.source.names m.name) → its.lookup x = none := fun x hx => by
    refine (hits.items.1 x fun hm => ?_).trans rfl
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm
    obtain ⟨m, hm, hy⟩ := List.mem_flatMap.1 hy
    exact hx m hm (made _ (List.mem_map_of_mem hy))
  have within : ∀ {m x}, m ∈ d.nodes → x ∈ m.source.names m.name → x ∈ d.trees.names := fun {m x} hm hx =>
    List.mem_flatMap.2 ⟨(m.name, m.source), List.mem_map_of_mem hm, hx⟩
  have before' : ∀ {m}, m ∈ l → m ∈ d.nodes := fun hm => hl ▸ List.mem_append_left _ hm
  have own : ∀ m ∈ n.source.names n.name, its.lookup m = none := fun m hm => old m fun k hk hk' => by
    rw [hl, List.flatMap_append, List.flatMap_cons] at hnd
    exact (List.nodup_append.1 hnd).2.2 m (List.mem_flatMap.2 ⟨k, hk, hk'⟩) m (List.mem_append_left _ hm) rfl
  have besides : ∀ m ∈ besideOf raw tables, its.lookup m = none := fun m hm => old m fun k hk hk' => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
    exact (a6 _ (besideTables_stored hx).2).1 (within (before' hk) hk')
  have novars := (Bool.and_eq_true_iff.1 (step_separate h hc).noVariables).2
  have held : Around.Held F.stored its raw tables := by
    refine ⟨fun x hx => ⟨besides _ (List.mem_map_of_mem hx), beside_laid hb hx⟩, fun m hm => ⟨old m fun k hk hk' => ?_, ?_⟩⟩
    · have := List.all_eq_true.1 novars m (within (before' hk) hk')
      rw [hm] at this; cases this
    · rintro r ⟨rows, h6, -⟩
      have h6 : (F m).map (·.map FullRow.stored) = some rows := h6
      rw [hv m hm] at h6
      cases h6
  obtain ⟨turned, starts⟩ := h5 F.stored its held own fun hu hp => ⟨step_fits h hc hn hu hp hF hf, step_laid h hc hn hu hp hF⟩
  -- the nodes of the pipeline, cut at a place inside this node
  have cut : ∀ a b, n.source.nodes n.name (p n.name) = a ++ b →
      d.trees.nodes p = ((l.flatMap fun m => m.source.nodes m.name (p m.name)) ++ a) ++ (b ++ r.flatMap fun m => m.source.nodes m.name (p m.name)) := by
    intro a b e
    rw [Delivered.trees, GoogleSql.Tree.Stages.nodes, List.flatMap_map, hl, List.flatMap_append, List.flatMap_cons]
    show _ ++ (n.source.nodes n.name (p n.name) ++ _) = _
    rw [e]; simp only [List.append_assoc]
  have goes : GoogleSql.Tree.Goes F.stored (fun m => GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at m) m) its (n.source.nodes n.name (p n.name)) := by
    intro a b i1 e hev
    have sound := step_sound h hc
    have conv := sound.converts p
    rw [cut a b e] at conv
    obtain ⟨res, h6⟩ := GoogleSql.Tree.Pipeline.run_after conv hE (FullTables.run hF cs) (GoogleSql.Tree.nodes_append.2 (.inl ⟨its, hits, hev⟩))
    rcases GoogleSql.Tree.nodes_append.1 h6 with ⟨i2, h7, -⟩ | ⟨e, h7, -⟩
    · exact ⟨_, h7⟩
    · exact ⟨_, h7⟩
  have free : ∀ m ∈ n.source.names n.name ++ besideOf raw tables, its.lookup m = none := fun m hm => (List.mem_append.1 hm).elim (own m) (besides m)
  obtain ⟨_, _, _, _, _, hsteps, -, -⟩ := turned.steps free
  have len := GoogleSql.Tree.steps_names hsteps
  -- no name of the script is the name of a node before this one
  have apart : ∀ m ∈ names, m ∉ (l.flatMap fun m => m.source.nodes m.name (p m.name)).map (·.name) := fun m hm hm' => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm'
    obtain ⟨k, hk, hy⟩ := List.mem_flatMap.1 hy
    have hy := made _ (List.mem_map_of_mem hy)
    rw [hl, List.flatMap_append, List.flatMap_cons] at hnd
    have once : ∀ {x}, x ∈ k.source.names k.name → x ∉ n.source.names n.name := fun h1 h2 =>
      (List.nodup_append.1 hnd).2.2 _ (List.mem_flatMap.2 ⟨k, hk, h1⟩) _ (List.mem_append_left _ h2) rfl
    rcases hsp _ hm with h1 | ⟨t, h1⟩
    · exact once hy (made _ h1)
    · have hx : (n.name, n.source) ∈ d.trees := List.mem_map_of_mem hn
      have hk' : (k.name, k.source) ∈ d.trees := List.mem_map_of_mem (before' hk)
      have e := GoogleSql.Tree.Stages.signed_own (step_checked h).signed hx hk' h1 hy
      cases step_owner h hn (before' hk) e
      exact once hy hy
  refine ⟨⟨len, turned.nodup, apart⟩, fun M m r hm hr => (starts.own m hm).2 r ((seen_old (starts.own m hm).1).1 hr), fun normal M0 => ?_⟩
  -- an error of this node is one of the pipeline
  have safe : ∀ e, ¬ GoogleSql.Tree.Nodes.Ev F.stored (fun m => GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at m) m) its (n.source.nodes n.name (p n.name)) (.error e) := by
    intro e he
    refine normal e (.fail ?_)
    rw [cut _ [] (List.append_nil _).symm]
    exact GoogleSql.Tree.nodes_append.2 (.inr ⟨e, GoogleSql.Tree.nodes_append.2 (.inl ⟨its, hits, he⟩), rfl⟩)
  let M : String → GoogleSql.Tree.Meaning := fun m => GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at m) m
  let μ : Nat → GoogleSql.Tree.Meaning := fun i => M (names.getD (k + i) "")
  have e1 : (GoogleSql.Tree.placedAt μ is vs).map (·.1) = (is.map (k + ·)).map fun i => M (names.getD i "") := by
    rw [List.map_map]; exact List.map_fst_zip (by simp [i3])
  have e2 : (GoogleSql.Tree.placedAt μ is vs).map (·.2) = vs := List.map_snd_zip (by simp [i3])
  have e3 : ((names.map M).drop k).zip cmds = GoogleSql.Tree.placedAt μ (List.range cmds.length) cmds := by
    have e : ((names.map M).drop k).take cmds.length = (List.range cmds.length).map μ := by
      refine List.ext_getElem (by simp only [List.length_take, List.length_drop, List.length_map, List.length_range]; omega) fun i h1 h2 => ?_
      simp only [List.length_map, List.length_range] at h2
      have h3 : k + i < names.length := by omega
      simp [μ, List.getD, List.getElem?_eq_getElem h3]
    rw [GoogleSql.Tree.zip_short, e]; rfl
  obtain ⟨js, ps, rs, b1, b2, b3, b4, b5⟩ := turned_lines hall h2 h3 (case_helpers d cs p E) (fun m => truths_declared (cs := cs) rfl) M0 turned free starts goes safe
    (ws := GoogleSql.Tree.placedAt μ is vs) (e2.symm ▸ i4)
    (fun x hx => by
      have := List.mem_map_of_mem (f := (·.1)) hx
      rw [e1, List.map_map] at this
      obtain ⟨i, hi, e⟩ := List.mem_map.1 this
      have h3 : k + i < names.length := by have := i2 i hi; omega
      rw [← e]
      simp only [Function.comp_def, List.getD, List.getElem?_eq_getElem h3, Option.getD_some]
      exact List.mem_map_of_mem (List.getElem_mem h3))
    (e3 ▸ i5 μ fun i => case_helpers d cs p E _)
  rw [e1] at b3 b4
  exact ⟨js, ps, rs, b1, b2, by simpa using b3, b4, b5⟩

/-- **The nodes of a delivered translation permit what the scripts do along their branches.**

題名: 渡された変換のどのノードのスクリプトについても、分岐に沿って許される終わり方は、検証の対象にした文の並びでも許される

検証の対象にした文の並びは、条件を変数に入れて、分岐を無くしたものである。スクリプトが分岐に沿って成功して終わりうるなら、並びも、同じ行を残して成功しうる。並びが失敗しえないなら、スクリプトも
失敗しえない。条件が変数を読むだけのスクリプトも含む。

仮定のうち、スクリプトについてのものは、加わった文が、前と後のキーの確認だけであること（`GoogleSql.Tree.Asserted`）だけである。期限で消える行と、ほかの者も書くテーブルの写しのための文が加わらず、変換の警告（`addedWarning`）に載らないノードで、成り立つ。パイプラインが失敗しえないことは、
検証が成立したときに成り立つ（`Verify.verified_branches`）。ほかの仮定は、実行の前のテーブルと、外部の処理についてのものである。

どの場合にも、`tables`（文から見えるテーブル）と `moved`（名前を後の内容へ替えたノード）は、渡されたノードを作ったときのものである（`Origin`）。スクリプトの無いノードは、
送るものが 1 つの問い合わせだけである（`OneQuery`）。

述べていないこと: スクリプトが、どの文にも結果のある実行を持つこと。分岐に沿った実行に、結果の無い文があれば、その実行については何も述べない。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `cs` — 渡された契約の全体
* `p` — 場合。例: どのテーブルも既に在り、全件更新は求められていない
* `n` — ノード
* `l`、`r` — その前のノードと、後のノード -/
theorem step_branches_run (h : step sha i = .done format toFile d) {cs : List ContractDecl} (hc : contractsOf sha i = .ok cs) (p : String → GoogleSql.Core.Branch) {n : CoreNode}
    {l r : List CoreNode} (hl : d.nodes = l ++ n :: r) :
    ∃ rep ds, i.reading.report = some rep ∧ Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ ∃ sql snap tables moved fades, queryOf cs raw = .ok sql ∧
      OriginWith snap (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables moved raw sql fades n.source ∧
      (((∀ y ∈ n.source.nodes n.name (p n.name), y.gate = none) ∧ OneQuery snap (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) tables moved raw sql n.source) ∨
      ∃ t before texts cmds start outs all names,
        OfJobs (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables moved raw (p n.name) t before texts cmds (.script start outs all names) ∧
        t.follows before texts = true ∧ outs.map (·.2) = n.source.left n.name ∧
        GoogleSql.Tree.Extended (dueOf i.ages raw tables fades) cmds all ∧ (addedWarning n.name ∉ d.warnings → ∃ k, GoogleSql.Tree.Asserted k cmds all) ∧
        ∀ (con : List GoogleSql.Core.Contract) (E : RunWorld) (U : Type) (F : FullTables U), F.Fits (d.inputs ++ d.present p) → (d.declsAt con p).Fits F.kept →
          F.Fits (tables.filter (raw.beside.contains ·.table)) → (∀ m, isScriptVar m = true → F m = none) → (∀ m, GoogleSql.Tree.Regular (d.caseDecls cs p) (E.at m)) →
          ∀ its, GoogleSql.Tree.Nodes.Ev F.stored (fun m => GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at m) m) [] (l.flatMap fun m => m.source.nodes m.name (p m.name)) (.ok its) →
            ∀ k, GoogleSql.Tree.Asserted k cmds all →
            (∀ e, ¬ d.Ev cs p E F (.error e)) →
            KeepsBranches t before texts start outs F.stored (fun m => GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at m) m) its (n.source.nodes n.name (p n.name))) := by
  obtain ⟨rep, ds, h1, h2, raw, h3, h4, sql, snap, tables, moved, fades, h5, h6, h7⟩ := step_lines_run h hc p hl
  refine ⟨rep, ds, h1, h2, raw, h3, h4, sql, snap, tables, moved, fades, h5, h6, h7.imp_right ?_⟩
  rintro ⟨t, before, texts, cmds, start, outs, all, names, k1, k2, k3, k6, k7, k4⟩
  refine ⟨t, before, texts, cmds, start, outs, all, names, k1, k2, k3, k6, k7, fun con E U F g1 g2 g3 g4 g5 its hits k hall normal => ?_⟩
  obtain ⟨is, -, -, k5⟩ := k4 k hall
  exact ((k5 con E U F g1 g2 g3 g4 g5 its hits).2.2 normal).branches

end

end Flowtract.Translate
