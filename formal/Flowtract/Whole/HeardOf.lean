import Flowtract.Whole.Sent

/-!
# Flowtract.Whole.HeardOf — a delivered translation holds an answer about every script it was made from

`Whole.Heard` says which answers a run holds. Here: every job of every script from which a delivered node was read (`Translate.OfJobs`) has such answers, a syntax tree and one answer per statement. So `Heard.script` is met on the path the product takes, and
`Spoken` says something of every text Flowtract read.

Not here: that the texts Flowtract read are those the tool sends (`Sent`), and what the answers say (`Tells`).
-/

namespace Flowtract.Whole

open Adapter (RawNode)
open Translate (Desk Jobs OfJobs Chosen StepInput ContractDecl CoreNode)
open GoogleSql.Tree (Scope)

/-- What is visible before the first statement of a script in a case, and its texts, are those of `Opens`. -/
theorem opens_of {desk : String → Desk} {ages tables : List Schema.Table} {moved : List String} {n : RawNode} {b : GoogleSql.Core.Branch} {t before texts cmds w} (h : OfJobs desk ages tables moved n b t before texts cmds w) :
    ∃ way : Way, t = desk way.name ∧ Opens desk tables n way texts before := by
  cases h with
  | operation _ _ h1 _ => exact ⟨.create, rfl, .create h1⟩
  | script hc _ =>
    cases hc with
    | table _ _ h1 => exact ⟨.create, rfl, .create h1⟩
    | create _ _ _ h1 => exact ⟨.create, rfl, .create h1⟩
    | first _ _ _ h1 _ _ => exact ⟨.create, rfl, .create h1⟩
    | update h0 _ _ h1 h2 h3 h4 => obtain ⟨_, _, h2, -⟩ := h2; exact ⟨.incremental, rfl, .incremental (by rw [h0]; nofun) h1 h2 h3 h4⟩
    | again _ h0 _ h1 _ h2 h3 _ _ => obtain ⟨_, _, h2, -⟩ := h2; exact ⟨.incremental, rfl, .again h0 h1 h2 h3⟩
    | @refresh _ created _ _ _ texts _ _ _ h1 h2 h3 h4 =>
      obtain ⟨_, _, h2, -⟩ := h2
      by_cases e : texts = created
      · subst e; exact ⟨.create, by simp [Translate.refreshScript, Way.name], .create h1⟩
      · exact ⟨.refresh, by simp [Translate.refreshScript, Way.name, e], .refresh h1 h2 h3 h4 e⟩

/-- **Every script a delivered node was read from has its answers.**

題名: 渡された変換のどのノードについても、読み取ったどのジョブの文字列にも、構文木と、文ごとの答えがある

変数:
* `sha`、`i`、`format`、`toFile`、`cs` — 変換の段の引数と、プロジェクトの契約
* `d` — 渡された変換
* `n` — ノード -/
theorem step_scripts_heard {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Translate.Delivered} (h : Translate.step sha i = .done format toFile d) {cs : List ContractDecl}
    (hc : Translate.contractsOf sha i = .ok cs) {n : CoreNode} (hn : n ∈ d.nodes) :
    ∃ rep ds, i.reading.report = some rep ∧ Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ ∃ snap sql tables moved fades blind,
      Translate.OriginWith snap (Translate.deskOf ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables moved raw sql fades n.source ∧ Translate.Asked sha i n.name tables blind ∧
      ∀ b t before texts cmds w, OfJobs (Translate.deskOf ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables moved raw b t before texts cmds w →
        ∃ way : Way, ∀ j text, texts[j]? = some text → ∃ as, Heard sha i cs ⟨n.name, .job way j⟩ [] text blind as := by
  obtain ⟨f, ds, me, hf, hds, hm, -, -, -, -, -, -, hn'⟩ := Translate.run_facts (Translate.step_done h)
  cases Except.ok.inj (hf.contracts.symm.trans hc)
  obtain ⟨x, hx, e, snap, -, ⟨before, -, -, hN⟩, e1, -, -, e4, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨blind, asked, -⟩, -⟩ := hn' n hn
  obtain ⟨m1, -, -⟩ := hf.nodes (x.node, x.sql) (hm ▸ List.mem_map.2 ⟨x, hx, rfl⟩)
  obtain ⟨-, -, -, -, -, -, -, -, hcons, -⟩ := Adapter.delivered_target _ _ _ hf.delivered hf.report hf.target
  have hfind := Adapter.find_by_name _ hcons.unique x.node m1
  have hbeg := hN.began
  rw [hN.raw, hf.ages.1, ← e4] at hbeg
  rw [hN.raw] at e1 asked
  refine ⟨_, ds, hf.report, hds, x.node, m1, e1.symm, snap, _, e.tables, _, _, blind, hbeg, e1 ▸ asked, fun b t s texts cmds w hw => ?_⟩
  obtain ⟨way, rfl, ho⟩ := opens_of hw
  obtain ⟨_, hj⟩ := hw.jobs
  refine ⟨way, fun j text ht => ?_⟩
  obtain ⟨z, r, m, its, as, h1, h2, h3, h4, h5⟩ := hj.heard j text ht
  rw [Nat.zero_add] at h1 h2 h4 h5
  exact ⟨_, .script ⟨_, x.node, ds, e.tables, texts, s, z, r, its, hf.report, by rw [e1]; exact hfind, hds, e1 ▸ asked, ho, h1, h2, h3, h4, h5⟩⟩

end Flowtract.Whole
