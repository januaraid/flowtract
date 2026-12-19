import Flowtract.Describe.Check
import Flowtract.Verify.Run

/-!
# Flowtract.Verify.Shown — what the catalog shows of a requirement system is what is proved

The catalog and the verification read the same requirement systems. `system_shown`
(`Flowtract.Describe.Check`) says what the page of a requirement holds of its propositions;
`established_goals_named` says what an established verification proved. Here the two are
put together: every proposition on a page is proved, and the proof rests only on assumptions
that are on the page. That a saved result and a catalog are about the same requirement system
is decided by comparing identifications (`Flowtract.Verify.Saved`), not here.
-/

namespace Flowtract.Verify

open Flowtract Flowtract.Catalog Flowtract.Describe.Check

/-- A list whose elements all come from `l` under `f` is the image of a list of elements of `l`. -/
theorem exists_preimage {α β : Type} (f : α → β) (l : List α) : ∀ u : List β,
    (∀ a ∈ u, ∃ m ∈ l, f m = a) → ∃ v : List α, (∀ a ∈ v, a ∈ l) ∧ v.map f = u
  | [], _ => ⟨[], by simp, rfl⟩
  | a :: u, h => by
    obtain ⟨m, hm, rfl⟩ := h a (by simp)
    obtain ⟨v, hv, rfl⟩ := exists_preimage f l u fun a ha => h a (List.mem_cons_of_mem _ ha)
    exact ⟨m :: v, by simpa using ⟨hm, hv⟩, rfl⟩

/-- 題名: 検証が成立したとき、要件のページに載る命題はどれも、ページに載る前提だけのもとで証明されている

**表示される命題は、証明された命題である。** 検証の終了コードが 0 なら、同じ要件体系から作ったカタログの
要件のページに載る命題のどれについても、その文が、この実行のモデルについて、証明の使った前提のもとで
成り立つ。証明の使った前提は、どれも、その命題だけに置かれた前提か、要件体系の共通の前提としてページに
載っている。

変数:
* `i` — 検証の入力。例: `mart.valid_orders` の要件体系と、今回の実装のモデルと、証拠の事実の表
* `L` — プロジェクトの文と前提の定義を、名前と識別値から引く表。例: `Shop` の定義の表
* `en` — 証拠の項目。例: `R-01.positive` の証明
* `limit` — 依存をたどる歩数の上限。例: 10000
* `x` — カタログのもとの抽出結果。例: 同じプロジェクトの抽出結果
* `b` — 比較の相手として指定された 2 つ目の抽出結果（指定が無ければ「無し」）。例: 以前の時点の抽出結果
* `group` — 索引の名前。例: `requirements`
* `j` — 要件体系から作った索引の項目。例: `R-01` の項目
* `r` — 要件体系の要件。例: `R-01`
* `g` — その要件のページ。例: `R-01` のページ
* `q` — ページに載る命題。例: `R-01.positive`
* `n` — 文の定数の名前。例: `Shop.amountsPositive`
* `used` — 証明の使った前提の名前。例: `Shop.ordersUnique`
* `a` — その 1 つ。例: `Shop.ordersUnique`
* `rd` — 文の定義。例: 「どの行の金額も正である」
* `as` — 使った前提の定義。例: 「注文番号は重ならない」 -/
theorem shown_is_proved (i : Input) (L : ReqLib)
    (hproof : ∀ en ∈ entries i, en.proofAccepted = true → en.proofClean = true →
      en.ProofHolds i L)
    (h : Cli.exitCode (outcomeWith i L) = 0)
    (limit : Nat) (x : Extraction) (b : Option Extraction) (group : String)
    (hs : ∀ j ∈ systemItems group i.system, j ∈ x.index)
    (r : Spec.Requirement) (hr : r ∈ i.system.requirements) :
    ∃ g ∈ (display limit x b).catalog.general,
      g.item.target = i.system.target ∧ g.item.id = r.id ∧
      ∀ q ∈ g.item.parts.flatMap (·.propositions),
        ∃ (n : Lean.Name) (used : List Lean.Name) (rd : ReqDef) (as : List AssumptionDef),
          q.statement = n.toString ∧
          (∀ a ∈ used, a.toString ∈ q.assumptions ∨
            a.toString ∈ shownCommonAssumptions g.item) ∧
          L.req (Spec.refOf i.consts n).2 = some rd ∧
          (used.map (Spec.refOf i.consts)).map L.assume = as.map some ∧
          ((q.kind = kindWord .post ∧ postGoal i.model rd as) ∨
            (q.kind = kindWord .success ∧ successGoal i.model rd as)) := by
  obtain ⟨g, hg, ht, hid, -, hparts, hcommon⟩ := system_shown limit x b group i.system hs r
    (List.mem_append_left _ hr)
  refine ⟨g, hg, ht, hid, fun q hq => ?_⟩
  -- the proposition of the system that `q` shows
  have hprops : g.item.parts.map (·.propositions) =
      r.conditions.map fun c => c.propositions.map propositionInfo := by
    simpa [List.map_map, Function.comp_def] using congrArg (List.map fun t => t.2.2) hparts
  obtain ⟨p, hp, hqp⟩ := List.mem_flatMap.1 hq
  have : p.propositions ∈ r.conditions.map fun c => c.propositions.map propositionInfo :=
    hprops ▸ List.mem_map.2 ⟨p, hp, rfl⟩
  obtain ⟨c, hc, hcp⟩ := List.mem_map.1 this
  rw [← hcp] at hqp
  obtain ⟨sp, hsp, rfl⟩ := List.mem_map.1 hqp
  have hall : sp ∈ i.system.allPropositions := by
    refine (Spec.System.mem_allPropositions i.system).1 sp ?_
    simp only [Spec.System.propositions, List.mem_flatMap]
    exact ⟨r, hr, c, hc, hsp⟩
  -- the author uses the reserved identifier nowhere, so `q` shows the statement of the author
  have hid' : sp.id ≠ Spec.normalExecutionId := fun he =>
    reserved_identifier_not_established i L (Or.inr ⟨sp, by
      simp only [Spec.System.propositions, List.mem_flatMap]
      exact ⟨r, hr, c, hc, hsp⟩, he⟩) h
  obtain ⟨user, rd, as, hstated, hprem, hreq, hasm, hgoal⟩ := established_goals_named i L hproof h
    ⟨sp.id, sp.kind, (Spec.refOf i.consts sp.statement).2, sp.assumptions.map (Spec.refOf i.consts)⟩
    (by simp only [Input.spec, Spec.System.identity]; exact List.mem_map.2 ⟨sp, hall, rfl⟩)
  have hnames : ∀ a ∈ user, ∃ m ∈ i.system.commonAssumptions ++ sp.assumptions,
      Spec.refOf i.consts m = a := by
    intro a ha
    have h1 := hstated a ha
    simp only [SpecIdentity.statedFor, Input.spec, Spec.System.identity, List.mem_append,
      List.mem_map] at h1
    rcases h1 with (h1 | ⟨m, hm, rfl⟩) | ⟨m, hm, rfl⟩
    · exact absurd h1 (hprem a ha)
    · exact ⟨m, List.mem_append_left _ hm, rfl⟩
    · exact ⟨m, List.mem_append_right _ hm, rfl⟩
  obtain ⟨used, hused, rfl⟩ := exists_preimage _ _ user hnames
  refine ⟨sp.statement, used, rd, as, by simp [propositionInfo, shownStatement, hid'], fun a ha => ?_, hreq, hasm, ?_⟩
  · rcases List.mem_append.1 (hused a ha) with hm | hm
    · exact Or.inr (hcommon ▸ List.mem_map.2 ⟨a, hm, rfl⟩)
    · exact Or.inl (List.mem_map.2 ⟨a, hm, rfl⟩)
  · cases hk : sp.kind <;> simp only [hk] at hgoal
    · exact Or.inl ⟨by simp [propositionInfo, hk], hgoal⟩
    · exact Or.inr ⟨by simp [propositionInfo, hk], hgoal⟩

end Flowtract.Verify
