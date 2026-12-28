import Flowtract.Translate.KeysMeanwhile

/-!
# Flowtract.Translate.KeysAsked — a check that the conversion counts on stands in the list that is delivered

`Done.asksFirst` is what the conversion counts on when it lets a node rely on a key of a table that the node only reads. Here it is tied to the delivery: whatever kind of node it is said of, the statements delivered for that node begin
with the check, in every case. A kind of node that runs its statements in a new way adds a constructor to `Sends`, and this does not build until it is said where its checks stand.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql (TableKey)

/-- **What is counted as asked is asked.**

題名: 渡された変換で、最初の文の前にキーを確かめると数えたどのノードも、どの場合にも、送る文の並びの初めで、そのキーを確かめる

ノードの種類によらない。操作でも、テーブルでも、増分更新のどの場合でも同じである。確認より前には、ほかの確認と、期限で消えうる行を除く DELETE しか無いので（`Leads`、`Leads.begins`）、どの文が行を読むよりも先である。
確認が欠けていてもよいとする行も、`Leads` が決める。期限で消えうる行だけである。実行がそこを越えて進むなら、行はキーを守っている（`ReadsMeanwhile`）。

述べていないこと: キーが、宣言されたもののすべてであること。確かめると数えない（`Done.asksFirst` の成り立たない）キーについては、`step_keys_read` が、ほかの確認があるか、変換を断ることを述べる。仮定することは `Expiring` に挙げる。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_keys_asked {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ f ds done, i.reading.report = some f.static.report ∧ Finished ds i.responses f d done ∧
      ∀ e ∈ done, ∀ t k, e.asksFirst t k = true → ∃ n ∈ d.nodes, n.name = e.raw.name ∧ ∀ b : GoogleSql.Core.Branch,
        (∃ w, Sends (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw) i.ages e.tables (movedBefore (d.trees.before n.name)) e.raw n.source b w) ∧
        ∀ w, Sends (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw) i.ages e.tables (movedBefore (d.trees.before n.name)) e.raw n.source b w →
          ∃ start outs all ms v, w = .script start outs all ms ∧ Ran (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw) i.ages e.tables (movedBefore (d.trees.before n.name)) e.raw b v all ∧
            AsksKey v t k ∧ Leads (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw) i.ages e.tables e.raw v all ∧ ∀ p, ReadsMeanwhile (d.caseDecls f.contracts p) v t k := by
  obtain ⟨f, ds, done, hf, -, hd⟩ := run_noted (step_done h)
  obtain ⟨inv, rep, -, -, hr, hrec, -⟩ := Adapter.read_delivered _ ((Adapter.read_exit_zero_iff _).2 hf.delivered)
  cases hf.report.symm.trans hr
  refine ⟨f, ds, done, hf.report, hd, fun e he t k ha => ?_⟩
  obtain ⟨j, hj⟩ := List.getElem?_of_mem he
  obtain ⟨g, x, snap, hx, hN⟩ := hd.facts j e hj
  obtain ⟨m1, -, m3⟩ := hf.nodes _ hx
  dsimp only at m1 m3
  rw [← hN.raw] at m1 m3
  obtain ⟨n, hn, e1, e2, -⟩ := hd.made e he
  obtain ⟨_, -, -, -, ht, -⟩ := hd.fits
  have ht : d.trees = treesOf done := ht
  have hbefore : d.trees.before n.name = treesOf (done.take j) := by
    have hl : j < d.trees.length := by rw [ht, treesOf, List.length_map]; exact (List.getElem?_eq_some_iff.1 hj).1
    have hnd : (d.trees.map (·.1)).Nodup := by rw [ht, treesOf, List.map_map]; exact hd.once
    have := before_take hnd hl
    rw [show d.trees[j].1 = n.name by
      have : d.trees[j]? = some (e.raw.name, e.source) := by rw [ht, treesOf, List.getElem?_map, hj]; rfl
      rw [(List.getElem?_eq_some_iff.1 this).2, e1]] at this
    rw [this, ht, treesOf, treesOf, List.map_take]
  have ho := hN.origin
  rw [← e2, ← hbefore] at ho
  have ha' : agesOf f.declared = i.ages := hf.ages.1
  simp only [Done.asksFirst, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem, Option.all_eq_true, List.any_eq_true, beq_iff_eq] at ha
  obtain ⟨⟨hut0, hv⟩, hp⟩ := ha
  have hf1 := (List.mem_filter.1 hut0).1
  have hk := Done.firstKeys_raw hf1
  have hut : (t, k) ∈ untouched e.commands e.raw.readKeys := List.mem_filter.2 ⟨hk, (List.mem_filter.1 hut0).2⟩
  have keyed : e.raw.kind.computed = false := Bool.eq_false_iff.2 fun hc => by
    rw [Adapter.read_entries hrec m1 hc] at hk; cases hk
  have some : queryOnly e.raw = false := Bool.eq_false_iff.2 fun hq => by
    simp only [queryOnly, Bool.and_eq_true, List.isEmpty_iff] at hq
    rw [hq.2] at hk; cases hk
  refine ⟨n, hn, e1, fun b => ⟨let ⟨w, hw, _⟩ := node_piece h hn e1.symm ho b; ⟨w, ha' ▸ hw⟩, fun w hw => ?_⟩⟩
  have hs := hw
  cases hw with
  | query hq =>
    rcases hq with hq | hq | hq
    · rw [some] at hq; cases hq
    · rw [keyed] at hq; cases hq
    · -- a view or an external table has no key that is checked first
      rename_i hsrc
      rw [e2] at hsrc
      unfold Done.firstKeys Done.seenAs at hf1
      rw [hq.1, hsrc] at hf1
      dsimp only at hf1
      split at hf1 <;> first | (cases hf1; done) | skip
      rename_i hs
      split at hs <;> cases hs
  | cached hc =>
    rw [e2] at hc
    unfold Done.firstKeys Done.seenAs at hf1
    by_cases ho' : e.raw.kind = .operation
    · obtain ⟨_, ho⟩ := ho
      rw [e2, hc] at ho
      generalize hst : GoogleSql.Tree.Stage.cached _ = st at ho
      cases ho with
      | query hq => rw [some] at hq; cases hq
      | view _ hq => rw [keyed] at hq; cases hq
      | shown => cases snap <;> cases hst
      | _ => cases hst
    · have := ho.isRead m3 ho'
      rw [e2, hc, keyed, Bool.and_false] at this
      cases this
  | script | operation =>
    obtain ⟨v, hr⟩ := hs.ran
    obtain ⟨-, -, -, h3, -⟩ := ran_first (Adapter.known_entries hrec m1) hr
    have both := fun p => ran_reads (D := d.caseDecls f.contracts p) (cs := f.contracts) rfl hr hk (left_alone (hd.free e he some).1 hut) hv fun r hr => (hp r hr).2
    exact ⟨_, _, _, _, v, rfl, hr, (both fun _ => ⟨false, false⟩).1, h3, fun p => (both p).2⟩

end Flowtract.Translate
