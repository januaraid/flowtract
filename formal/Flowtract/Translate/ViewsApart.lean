import Flowtract.Translate.BranchesRun
import Flowtract.Translate.Noted
import Flowtract.GoogleSql.Tree.Script.ReferenceViews

/-!
# Flowtract.Translate.ViewsApart — no view of an earlier node shows a table that a script writes

BigQuery evaluates a view when it is read, the model gives the content it had before the script. The translation computes whether that can make a difference (`viewsBefore`) and refuses every node for which it cannot say no
(`viewsFault?`). `node_read` says of every delivered node: whatever a script of it writes, makes or drops, no view of a node before it names it. With `GoogleSql.Tree.still_of_apart` this is the premise about views, `World.Still`, of
the theorems about the script as it is written.
-/

namespace Flowtract.Translate

open Adapter (RawNode)
open Flowtract.GoogleSql.Tree (Scope Command)

theorem Items.commands {t : Desk} {j k : Nat} {s : Scope} {its cs s'} (h : Items t j k s its cs s') : s'.commands = s.commands ++ cs := by
  induction h with
  | nil => simp
  | cons _ _ h3 _ ih => rw [ih, GoogleSql.Tree.item_adds (Desk.reads_ok h3), List.append_assoc]

theorem Jobs.commands {t : Desk} {j : Nat} {s : Scope} {texts cs s'} (h : Jobs t j s texts cs s') : s'.commands = s.commands ++ cs := by
  induction h with
  | nil => simp
  | cons _ _ _ h4 _ ih => rw [ih, ← List.append_assoc, ← h4.commands]; rfl

theorem Jobs.touched {t : Desk} {j : Nat} {s : Scope} {texts cs s'} (h : Jobs t j s texts cs s') : s'.touched = s.touched ++ cs.flatMap Command.touched := by
  simp only [Scope.touched, h.commands, List.flatMap_append]

/-- The script of a case is one of the scripts that were read for the node. -/
theorem OfJobs.sent {desk : String → Desk} {ages tables : List Schema.Table} {moved : List String} {n : RawNode} {b : GoogleSql.Core.Branch} {t before texts cs w}
    (h : OfJobs desk ages tables moved n b t before texts cs w) (hk : n.incremental = none → n.kind.computed = false) : ∃ path, t = desk path ∧ Sent desk (aroundTables n tables) n path before texts := by
  have made : ∀ {ts}, jobsOf n [] .create = .ok ts → creationOf n = .ok ts := fun {ts} hj => by
    unfold creationOf
    split
    · rename_i e
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at e
      rw [hk e.1] at e; cases e.2
    · exact hj
  cases h with
  | operation _ _ hj => exact ⟨_, rfl, .create (made hj)⟩
  | script hc =>
    cases hc with
    | table _ _ hj => exact ⟨_, rfl, .create (made hj)⟩
    | create _ _ _ hj => exact ⟨_, rfl, .create (made hj)⟩
    | first _ _ _ hj => exact ⟨_, rfl, .create (made hj)⟩
    | update hi _ _ hj hcr ho ht =>
      obtain ⟨_, _, hjobs, -⟩ := hcr
      exact ⟨_, rfl, .update (made hj) hjobs ho (.inl ⟨by rw [hi]; rfl, ht⟩)⟩
    | refresh hi _ hf hj hcr ho ht =>
      obtain ⟨_, _, hjobs, -⟩ := hcr
      exact ⟨_, rfl, .refresh (made hj) hjobs ho hi hf ht⟩
    | again hk' hi _ hj hw hcr ho =>
      obtain ⟨_, _, hjobs, -⟩ := hcr
      obtain ⟨cs1, s1, h1, h2⟩ := hw
      obtain ⟨rfl, rfl⟩ := Jobs.unique h1 hjobs
      exact ⟨_, rfl, .update (made hj) hjobs ho (.inr ⟨hi, hk', h2, rfl⟩)⟩

/-- 意味: ノード `n` のスクリプトが書くテーブルを `ws` がすべて含み、`n` より前のどのノードのビューも `ws` のどれも指さないこと。`n` は、成果物の `raw` から来る。 -/
def ApartFrom (d : Delivered) (desk : String → Desk) (tables : List Schema.Table) (raw : RawNode) (ws : List String) : Prop :=
  (∀ path before texts, Sent desk (aroundTables raw tables) raw path before texts → ∀ cs s, Jobs (desk path) 0 before texts cs s → ∀ c ∈ cs, ∀ w ∈ c.touched, w ∈ ws) ∧
    GoogleSql.Tree.viewsApart (d.trees.takeWhile (·.1 != raw.name)) ws = true

/-- 意味: ノード `raw` の送るスクリプトが、書かれた 1 つの文を 2 つ以上に分けて読んだものを含むなら、答えが、警告 `splitWarning` にそのノードを挙げること。 -/
def SplitNamed (d : Delivered) (desk : String → Desk) (tables : List Schema.Table) (raw : RawNode) : Prop :=
  splitWarning raw.name ∉ d.warnings → ∀ path before texts, Sent desk (aroundTables raw tables) raw path before texts → ∀ cs s, Jobs (desk path) 0 before texts cs s → ∀ c ∈ cs, c.isBeside = false

/-- 意味: ノード `raw` のスクリプトが、どのテーブルの写しでも働かず、期限つきで宣言された依存先 `tables` の、スクリプトの前の内容の形が分かること（`wearsKnown`）。`moved` は、後の内容の名前で読むテーブル。 -/
def Uncopied (d : Delivered) (desk : String → Desk) (tables : List Schema.Table) (moved : List String) (raw : RawNode) : Prop :=
  raw.shared = [] ∧
    (∀ path before texts, Sent desk (aroundTables raw tables) raw path before texts → ∀ cs s, Jobs (desk path) 0 before texts cs s → ∀ x ∈ tables, x.expires.loses = true → ∀ c ∈ cs, x.table ∉ c.touched) ∧
    moved = movedBefore (d.trees.before raw.name) ∧ wearsKnown d.inputs (d.trees.before raw.name) raw tables = true

theorem take_before {β : Type} {f : β → String} : ∀ {l : List β} {k : Nat} {e : β}, l[k]? = some e → (l.map f).Nodup → l.take k = l.takeWhile (f · != f e)
  | [], _, _, h, _ => by simp at h
  | a :: l, 0, e, h, _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    simp [h]
  | a :: l, k + 1, e, h, hn => by
    simp only [List.getElem?_cons_succ] at h
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hn
    have : f a ≠ f e := fun e' => h1 (e' ▸ List.mem_map_of_mem (List.mem_of_getElem? h))
    rw [List.take_succ_cons, List.takeWhile_cons, take_before h h2]
    simp [this]

variable {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered}

/-- **What a delivered node was read from, and what its scripts write.**

意味は、`node_facts` と同じところから来る。ノードの送るどのスクリプトについても、それが書くか、作るか、消すテーブルは、前のノードのどのビューも指さない。 -/
theorem node_read (h : step sha i = .done format toFile d) : ∃ rep ds cs, i.reading.report = some rep ∧ Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ contractsOf sha i = .ok cs ∧
    ∀ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ ∃ snap sql tables moved fades, queryOf cs raw = .ok sql ∧
      OriginWith snap (deskOf i.ages ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables moved raw sql fades n.source ∧ (addedWarning n.name ∉ d.warnings → mayAdd i.ages raw tables fades = false) ∧
      (∀ w ∈ raw.beside, w ∉ d.trees.names) ∧
      (queryOnly raw = false → ∃ ws, ApartFrom d (deskOf i.ages ds i.responses cs (d.treeDecls cs).env tables raw) tables raw ws) ∧
      (queryOnly raw = false → SplitNamed d (deskOf i.ages ds i.responses cs (d.treeDecls cs).env tables raw) tables raw) ∧
      (queryOnly raw = false → copyWarning n.name ∉ d.warnings → Uncopied d (deskOf i.ages ds i.responses cs (d.treeDecls cs).env tables raw) tables moved raw) := by
  obtain ⟨f, ds, done, hf, hds, hd⟩ := run_noted (step_done h)
  obtain ⟨rep, _, _, -, hrep, -, -, facts⟩ := node_facts h
  cases hf.report.symm.trans hrep
  obtain ⟨-, -, -, -, -, -, -, -, hcons, -⟩ := Adapter.delivered_target _ _ _ hf.delivered hf.report hf.target
  refine ⟨_, ds, _, hf.report, hds, hf.contracts, fun n hn => ?_⟩
  obtain ⟨e, he, e1⟩ := hd.named n hn
  obtain ⟨n', hn', a1, a2, -⟩ := hd.made e he
  obtain ⟨k, hk⟩ := List.getElem?_of_mem he
  obtain ⟨g, x, snap, hx, hN⟩ := hd.facts k e hk
  have before' : treesOf (done.take k) = d.trees.before e.raw.name := by
    obtain ⟨_, -, -, -, ht, -⟩ := hd.fits
    rw [ht, take_before hk hd.once, treesOf, GoogleSql.Tree.Stages.before, List.takeWhile_map]; rfl
  clear hk
  obtain rfl : n' = n := by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hn
    obtain ⟨k', hk', rfl⟩ := List.mem_iff_getElem.1 hn'
    have e : (d.nodes.map (·.name))[k']'(by simpa using hk') = (d.nodes.map (·.name))[k]'(by simpa using hk) := by simpa using a1.trans e1
    have := (List.Nodup.getElem_inj (step_apart h).1).1 e
    subst this; rfl
  have ho := hN.began
  obtain ⟨m1, m2, -⟩ := hf.nodes _ hx
  have m1 : e.raw ∈ f.static.content.nodes := hN.raw ▸ m1
  obtain ⟨raw, b1, _, -, b2, -, -, -, -, _, _, -, -, -, -, -, -, -, -, -, -, b3, -⟩ := facts _ hn
  obtain rfl : raw = e.raw := by
    have h1 := Adapter.find_by_name _ hcons.unique e.raw m1
    have h2 := Adapter.find_by_name _ hcons.unique raw b1
    rw [b2, ← e1, h1] at h2
    cases h2; rfl
  refine ⟨_, m1, e1, snap, e.sql, e.tables, movedBefore (treesOf (done.take k)), e.fading, by rw [hN.raw, hN.sql]; exact m2, ?_, fun quiet => ?_, fun w hw => (b3 w hw).1, fun hq => ⟨e.touched, ?_, ?_⟩, fun hq quiet path before texts hs cs s hj c hc => ?_, fun hq quiet => ?_⟩
  · rw [a2, ← hf.ages.1]; exact ho
  · refine Bool.eq_false_iff.2 fun hc => quiet ?_
    rw [← hf.ages.1] at hc
    exact e1 ▸ hd.added e he hc
  · intro path before texts hs cs s hj c hc w hw
    obtain ⟨cs', s', h1, h2, -⟩ := (hd.scripted hf he hq).2.2 path before texts hs
    obtain ⟨rfl, rfl⟩ := Jobs.unique h1 hj
    exact List.mem_flatMap.2 ⟨c, h2.commands (by rw [hj.commands]; exact List.mem_append_right _ hc), hw⟩
  · obtain ⟨_, -, -, -, ht, -⟩ := hd.fits
    rw [ht]; exact hd.views e he
  · obtain ⟨cs', s', h1, h2, -⟩ := (hd.scripted hf he hq).2.2 path before texts hs
    obtain ⟨rfl, rfl⟩ := Jobs.unique h1 hj
    refine Bool.eq_false_iff.2 fun hb => quiet (hd.splits e he (List.any_eq_true.2 ⟨c, h2.commands (by rw [hj.commands]; exact List.mem_append_right _ hc), hb⟩))
  · have hc : d.copies done e = false := Bool.eq_false_iff.2 fun hc => quiet (e1 ▸ hd.copies e he hc)
    obtain ⟨_, -, -, -, ht, -⟩ := hd.fits
    simp only [Delivered.copies, hq, Bool.not_false, Bool.true_and, Bool.or_eq_false_iff, Done.onCopy, Bool.not_eq_false', List.isEmpty_iff, List.any_eq_false, Bool.and_eq_true, not_and, List.contains_iff_mem] at hc
    obtain ⟨⟨c1, c2⟩, c3⟩ := hc
    refine ⟨c1, fun path before texts hs cs s hj x hx hl c hc hw => c2 x hx hl ?_, by rw [before'], ?_⟩
    · obtain ⟨cs', s', h1, h2, -⟩ := (hd.scripted hf he hq).2.2 path before texts hs
      obtain ⟨rfl, rfl⟩ := Jobs.unique h1 hj
      exact List.mem_flatMap.2 ⟨c, h2.commands (by rw [hj.commands]; exact List.mem_append_right _ hc), hw⟩
    · rw [ht]; exact c3

/-- **No view that stands before shows a table that the statements `cmds` write.**

意味: 文 `cmds` が書くか、作るか、消すテーブルのすべてを含む名前 `ws` で、ノード `l` の、場合 `p` に置くどのビューの問い合わせも、`ws` のどれも、その名前でも、更新した後の内容の名前でも、読まないものがあること。 -/
def ViewsClear (l : List CoreNode) (p : String → GoogleSql.Core.Branch) (cmds : List Command) : Prop :=
  ∃ ws : List String, (∀ c ∈ cmds, ∀ w ∈ c.touched, w ∈ ws) ∧ ∀ y ∈ l.flatMap fun m => m.source.nodes m.name (p m.name), y.isView = true →
    y.stmt.scan.only (GoogleSql.Tree.unshown ws) = true ∧ GoogleSql.Tree.unshown ws GoogleSql.Core.workName = true

theorem views_clear (h : step sha i = .done format toFile d) {n : CoreNode} {l r : List CoreNode} (hl : d.nodes = l ++ n :: r) {raw : RawNode} (hname : raw.name = n.name)
    {desk : String → Desk} {ages tables : List Schema.Table} {moved : List String} {p : String → GoogleSql.Core.Branch} {t before texts cs w}
    (hj : OfJobs desk ages tables moved raw (p n.name) t before texts cs w) (hk : raw.incremental = none → raw.kind.computed = false)
    (hv : ∃ ws, ApartFrom d desk tables raw ws) : ViewsClear l p cs := by
  obtain ⟨ws, h1, h2⟩ := hv
  obtain ⟨path, rfl, hs⟩ := hj.sent hk
  obtain ⟨s, hjobs⟩ := hj.jobs
  refine ⟨ws, h1 path before texts hs cs s hjobs, ?_⟩
  intro y hy hy'
  obtain ⟨m, hm, hy⟩ := List.mem_flatMap.1 hy
  have hin : (m.name, m.source) ∈ d.trees.takeWhile (·.1 != raw.name) := by
    have e : d.trees = l.map (fun m => (m.name, m.source)) ++ (n.name, n.source) :: r.map fun m => (m.name, m.source) := by unfold Delivered.trees; rw [hl]; simp
    have hnd := (step_apart h).1
    rw [hl, List.map_append, List.map_cons] at hnd
    rw [e, List.takeWhile_append_of_pos fun x hx => ?_]
    · exact List.mem_append_left _ (List.mem_map_of_mem hm)
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
      rw [hname]
      exact bne_iff_ne.2 ((List.nodup_append.1 hnd).2.2 _ (List.mem_map_of_mem hk) _ List.mem_cons_self)
  have h3 := List.all_eq_true.1 (List.all_eq_true.1 h2 _ hin) _ (GoogleSql.Tree.Stage.nodes_views y hy hy')
  exact Bool.and_eq_true_iff.1 h3

/-- What is known of all scripts of a node is known of the one of a case. -/
theorem OfJobs.unsplit {desk : String → Desk} {ages tables : List Schema.Table} {moved : List String} {raw : RawNode} {b : GoogleSql.Core.Branch} {t before texts cs w}
    (hj : OfJobs desk ages tables moved raw b t before texts cs w) (hk : raw.incremental = none → raw.kind.computed = false) (h : SplitNamed d desk tables raw) {m : String} (hm : raw.name = m)
    (hs : splitWarning m ∉ d.warnings) : ∀ c ∈ cs, c.isBeside = false := by
  subst hm
  obtain ⟨path, rfl, h1⟩ := hj.sent hk
  obtain ⟨s, hjobs⟩ := hj.jobs
  exact h hs path before texts h1 cs s hjobs

/-- What would have to be false: that some table beside the target, written by a finished node, is named neither in the premises nor in the warnings. The "or" names both tables and texts, so a node that writes no such table is the
only case in which it says nothing.

題名: 渡された変換では、ノードの文が書くほかのテーブルを、ほかの誰も同時に書かないという仮定は、どのテーブルについても、外部で確認する前提か、警告に載っている

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_alone_named (h : step sha i = .done format toFile d) : ∃ f ds done, fixed sha i = .ok f ∧ Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ Finished ds i.responses f d done ∧
    ∀ e ∈ done, ∀ w ∈ besideOf e.raw e.tables, (e.raw.name, aloneText e.raw.unseen w) ∈ d.statementPremises ∨ aloneWarning e.raw.name w ∈ d.warnings := by
  obtain ⟨f, ds, done, hf, hds, hd, hs⟩ := step_said h
  refine ⟨f, ds, done, hf, hds, hd, fun e he w hw => ?_⟩
  by_cases hc : (e.raw.kind != .operation && ofStatements e.source && e.raw.beside.contains w && relies e.raw.name e.source w) = true
  · simp only [Bool.and_eq_true, bne_iff_ne, List.contains_iff_mem] at hc
    exact .inl (((hs e he).2 w).1 (((hs e he).1 hc.1.1.1 hc.1.1.2 w hc.1.2).1 hc.2))
  · exact .inr (hd.alone e he w (List.mem_filter.2 ⟨hw, by rw [Bool.not_eq_true']; exact Bool.eq_false_iff.2 hc⟩))

/-- **An expiration that the project declares is used for the tables that the statements around a query make.** `step_ages` says it of the tables a node was given, `operationWear` of those an operation makes.

題名: 前後の文が作るか変えるテーブルに、期限の宣言があれば、そのテーブルは、文を読んだとおりに行う実行で、その期限で行を失う

`Script.wear` は、読んだとおりの文の実行（`Meanwhile`）で、どのテーブルの行がいつ消えうるかである。その実行の結果のどれをも、渡された変換が許すことは、`step_meanwhile` が述べる。
依存先としても渡されたテーブルでは、その宣言の期限による。プロジェクトのほかの要素も書くテーブル（`shared`）を除く。その内容は、文と文の間でどう変わってもよいとしてある。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_ages_beside {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ f ds done, i.reading.report = some f.static.report ∧ Finished ds i.responses f d done ∧
      ∀ e ∈ done, ∀ m ∈ e.raw.beside, (declaredExpiry i.ages m).loses = true → m ∉ e.raw.shared → m ≠ e.raw.name →
        ∀ moved b w S, let desk := deskOf i.ages ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw
          Chosen desk e.tables moved e.raw b w → ((w.wear (desk w.path) S).age m).loses = true ∧
            ((∀ t ∈ e.tables, t.table = m → t.expires.loses = false) → (w.wear (desk w.path) S).age m = declaredExpiry i.ages m) := by
  obtain ⟨f, ds, done, hf, -, hd⟩ := run_noted (step_done h)
  refine ⟨f, ds, done, hf.report, hd, ?_⟩
  intro e _ m hm hl hs hne moved b w S desk hw
  have h1 : w.before.target = e.raw.name := by cases hw <;> rfl
  have h2 : w.helpers = e.raw.helpers ++ e.raw.beside := by cases hw <;> rfl
  have h3 : w.shared = e.raw.shared := by cases hw <;> rfl
  have age : (w.wear (desk w.path) S).age m = if w.brings (desk w.path) m then declaredExpiry i.ages m else ageIn e.tables m := by
    show w.age (desk w.path) m = _
    rw [Script.age, h1, ite_eq_right hne]; rfl
  have brings : w.brings (desk w.path) m = !(e.tables.any fun x => x.table == m && x.expires.loses) := by
    show (_ && (declaredExpiry i.ages m).loses) = _
    have h4 : (e.raw.helpers ++ e.raw.beside).contains m = true := List.contains_iff_mem.2 (List.mem_append_right _ hm)
    rw [hl, h1, h2, h3, h4, bne_iff_ne.2 hne, show e.raw.shared.contains m = false by simpa using hs]
    simp only [Bool.not_false, Bool.true_and, Bool.and_true]; rfl
  rw [age, brings]
  cases ha : e.tables.any fun x => x.table == m && x.expires.loses with
  | false => exact ⟨hl, fun _ => rfl⟩
  | true =>
    obtain ⟨t, ht, h5⟩ := List.any_eq_true.1 ha
    simp only [Bool.and_eq_true, beq_iff_eq] at h5
    refine ⟨?_, fun h6 => by rw [h6 t ht h5.1] at h5; cases h5.2⟩
    show (ageIn e.tables m).loses = true
    unfold ageIn
    cases hf : e.tables.find? fun x => x.table == m && x.expires.loses with
    | none => exact absurd (List.find?_eq_none.1 hf t ht) (by simp [h5])
    | some x => have h7 := List.find?_some hf; exact (Bool.and_eq_true_iff.1 h7).2

end Flowtract.Translate
