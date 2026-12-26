import ShopStorage.Recent.Goals
import Flowtract.GoogleSql.Core.Several
import Flowtract.GoogleSql.Tree.Kept

/-! # ShopStorage.Recent.Proofs -/

namespace ShopStorage.Recent.Proofs

open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify
open Flowtract.GoogleSql.Tree (Aging)

/-- 意味: `mart.orders_30d` の分割の期限。日ごとの分割で、30 日。 -/
abbrev month : Aging := ⟨"day", 2, .simple "DATE", .day, 2592000000000⟩

/-- 意味: 期限のある `mart.orders_30d` に残る行。 -/
abbrev stored : Rel := .project [.col 0, .col 1, .col 2] (month.survivors 2 3 (.scan "flowtract-fixture.raw.orders"))

/-- 意味: `mart.recent_order_ids` が `mart.orders_30d` から読む行。 -/
abbrev read : Rel := .project [.col 0] (.project [.col 1, .col 2, .col 3]
  (month.survivors 0 4 (.project [.col 2, .col 0, .col 1, .col 2] (.scan "flowtract-fixture.mart.orders_30d"))))

theorem both : Closure.Goal (ShopStorage.Recent.Goals.model.decls []) ShopStorage.Recent.Goals.model.required
    ShopStorage.Recent.Goals.model.nodes ShopStorage.Recent.Goals.model.target
    (assumeOf ShopStorage.Recent.Goals.model []) (postOf ShopStorage.Recent.recentOrders) := by
  refine Closure.Goal.tables fun E db _ _ _ ha => ?_
  obtain ⟨orders, hdb, -⟩ := inputsConform_iff.1 ha.1.1 _ (.head _)
  replace hdb : db "flowtract-fixture.raw.orders" = some orders := hdb
  -- the moments of the two statements: both in the premised range, and `mart.orders_30d` is written before `mart.recent_order_ids`
  have he := ha.2.2.inService "flowtract-fixture.mart.orders_30d" (by decide)
  have hl := ha.2.2.inService "flowtract-fixture.mart.recent_order_ids" (by decide)
  have hle := ha.2.2.ordered ("flowtract-fixture.mart.orders_30d", "flowtract-fixture.mart.recent_order_ids") (by decide)
  -- what stays when `mart.recent_order_ids` is written stayed when `mart.orders_30d` was
  have late : ∀ d, @Recent ⟨E.day "flowtract-fixture.mart.recent_order_ids", E.day⟩ d → month.stays (E.day "flowtract-fixture.mart.recent_order_ids").now (some (.date d)) = true :=
    fun d h => Aging.stays_day (n := 30) rfl rfl (by decide) hl (by have := h.1; simp only [RunMoment.today] at this; omega) h.2
  have early : ∀ d, @Recent ⟨E.day "flowtract-fixture.mart.recent_order_ids", E.day⟩ d → month.stays (E.day "flowtract-fixture.mart.orders_30d").now (some (.date d)) = true :=
    fun d h => Aging.stays_before he (by decide) hle (late d h)
  have day : ∀ d, @Recent ⟨E.day "flowtract-fixture.mart.recent_order_ids", E.day⟩ d → Aging.Timed (some (.date d)) := fun d h =>
    .inl (hasType_some.2 (by
      have := h.1
      simp only [RunMoment.today, Clock.InService, serviceStart, serviceEnd, Clock.today, dayMicros] at this hl
      have := h.2
      show dateMin ≤ d ∧ d ≤ dateMax
      simp only [dateMin, dateMax]; omega))
  -- `mart.orders_30d`
  refine Closure.Steps.table stored fun ch => ?_
  refine ⟨⟨Aging.survivors_risks rfl trivial, exprsSafe_static (by decide)⟩, fun h1 e hs => ?_⟩
  obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) h1
  rw [r1] at hs
  have kept : ∀ id amount d, [id, amount, some (.date d)] ∈ orders → @Recent ⟨E.day "flowtract-fixture.mart.recent_order_ids", E.day⟩ d → [id, amount, some (.date d)] ∈ e := by
    intro id amount d hm hd
    obtain ⟨x, y, z, h⟩ := Aging.survivors_mem rfl (by decide) h1 ((Rel.scan_rows hdb).mem_iff.2 hm) rfl (day d hd) (early d hd)
    exact hs.mem_iff.1 (List.mem_map.2 ⟨_, h, rfl⟩)
  clear hs h1 r1
  -- `mart.recent_order_ids`
  refine Closure.Steps.table read fun ch => ?_
  refine ⟨⟨⟨Aging.survivors_risks rfl ⟨trivial, exprsSafe_static (by decide)⟩, exprsSafe_static (by decide)⟩, exprsSafe_static (by decide)⟩,
    fun h1 t ht => ⟨t, by simp [Database.set, ShopStorage.Recent.Goals.model], orders, hdb, fun id amount d hm hd => ?_⟩⟩
  obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) h1
  obtain ⟨h2, r2⟩ := Rel.project_rows (o := []) h1
  obtain ⟨-, r3⟩ := Rel.project_rows (o := []) (Aging.survivors_errs h2)
  obtain ⟨x, y, z, h⟩ := Aging.survivors_mem (r := [some (.date d), id, amount, some (.date d)]) rfl (by decide) h2
    (by rw [r3]; exact List.mem_map.2 ⟨_, (Rel.scan_rows (t := e) (by simp [Database.set])).mem_iff.2 (kept id amount d hm hd), rfl⟩) rfl (day d hd) (late d hd)
  rw [r1, r2] at ht
  exact ht.mem_iff.1 (List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, h, rfl⟩, rfl⟩)

theorem recent : ShopStorage.Recent.Goals.«O-01.recent».post := (goals_iff.2 both).2

theorem normalExecution : ShopStorage.Recent.Goals.normalExecution := (goals_iff.2 both).1

theorem sat : ShopStorage.Recent.Goals.«O-01.recent».post.sat :=
  satGoal_nil (by decide) nofun (by decide)

theorem runSat : ShopStorage.Recent.Goals.normalExecution.sat :=
  satGoal_nil (by decide) nofun (by decide)

end ShopStorage.Recent.Proofs

namespace ShopStorage.Recent

def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "O-01.recent"
      proof := ``ShopStorage.Recent.Proofs.recent
      witness := ``ShopStorage.Recent.Proofs.sat },
    { proposition := "flowtract:normal-execution"
      kind := .success
      proof := ``ShopStorage.Recent.Proofs.normalExecution
      witness := ``ShopStorage.Recent.Proofs.runSat } ]

end ShopStorage.Recent
