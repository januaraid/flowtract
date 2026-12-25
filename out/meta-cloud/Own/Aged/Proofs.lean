import Own.Aged.Goals
import Flowtract.GoogleSql.Core.Several
import Flowtract.GoogleSql.Tree.Kept

/-! # Own.Aged.Proofs -/

namespace Own.Aged.Proofs

open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify
open Flowtract.GoogleSql.Tree (Aging)

/-- 意味: `mart.e` の分割の期限。日ごとの分割で、30 日。 -/
abbrev month : Aging := ⟨"day", 2, .simple "DATE", .day, 2592000000000⟩

/-- 意味: 期限のある `mart.e` に残る行。 -/
abbrev stored : Rel := .project [.col 0, .col 1, .col 2] (month.survivors 2 3 (.scan "flowtract-fixture.raw.orders"))

/-- 意味: `mart.a` が `mart.e` から読む行。 -/
abbrev read : Rel := .project [.col 0] (.project [.col 1, .col 2, .col 3]
  (month.survivors 0 4 (.project [.col 2, .col 0, .col 1, .col 2] (.scan "flowtract-fixture.mart.e"))))

theorem both : Closure.Goal (Own.Aged.Goals.model.decls []) Own.Aged.Goals.model.required
    Own.Aged.Goals.model.nodes Own.Aged.Goals.model.target
    (assumeOf Own.Aged.Goals.model []) (postOf Own.Aged.recentOrders) := by
  refine Closure.Goal.tables fun E db _ _ _ ha => ?_
  obtain ⟨orders, hdb, -⟩ := inputsConform_iff.1 ha.1.1 _ (.head _)
  replace hdb : db "flowtract-fixture.raw.orders" = some orders := hdb
  -- the moments of the two statements: both in the premised range, and `mart.e` is written before `mart.a`
  have he := ha.2.2.inService "flowtract-fixture.mart.e" (by decide)
  have hl := ha.2.2.inService "flowtract-fixture.mart.a" (by decide)
  have hle := ha.2.2.ordered ("flowtract-fixture.mart.e", "flowtract-fixture.mart.a") (by decide)
  -- what stays when `mart.a` is written stayed when `mart.e` was
  have late : ∀ d, @Recent ⟨E.day "flowtract-fixture.mart.a"⟩ d → month.stays (E.day "flowtract-fixture.mart.a").now (some (.date d)) = true :=
    fun d h => Aging.stays_day (n := 30) rfl rfl (by decide) hl (by have := h.1; simp only [RunMoment.today] at this; omega) h.2
  have early : ∀ d, @Recent ⟨E.day "flowtract-fixture.mart.a"⟩ d → month.stays (E.day "flowtract-fixture.mart.e").now (some (.date d)) = true :=
    fun d h => Aging.stays_before rfl he (by decide) hle (late d h)
  have day : ∀ d, @Recent ⟨E.day "flowtract-fixture.mart.a"⟩ d → Aging.Timed (some (.date d)) := fun d h =>
    .inl (hasType_some.2 (by
      have := h.1
      simp only [RunMoment.today, Clock.InService, serviceStart, serviceEnd, Clock.today, dayMicros] at this hl
      have := h.2
      show dateMin ≤ d ∧ d ≤ dateMax
      simp only [dateMin, dateMax]; omega))
  -- `mart.e`
  refine Closure.Steps.table stored fun ch => ?_
  refine ⟨⟨Aging.survivors_risks rfl trivial, exprsSafe_static (by decide)⟩, fun h1 e hs => ?_⟩
  obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) h1
  rw [r1] at hs
  have kept : ∀ id amount d, [id, amount, some (.date d)] ∈ orders → @Recent ⟨E.day "flowtract-fixture.mart.a"⟩ d → [id, amount, some (.date d)] ∈ e := by
    intro id amount d hm hd
    obtain ⟨x, y, z, h⟩ := Aging.survivors_mem rfl (by decide) h1 ((Rel.scan_rows hdb).mem_iff.2 hm) rfl (day d hd) (early d hd)
    exact hs.mem_iff.1 (List.mem_map.2 ⟨_, h, rfl⟩)
  clear hs h1 r1
  -- `mart.a`
  refine Closure.Steps.table read fun ch => ?_
  refine ⟨⟨⟨Aging.survivors_risks rfl ⟨trivial, exprsSafe_static (by decide)⟩, exprsSafe_static (by decide)⟩, exprsSafe_static (by decide)⟩,
    fun h1 t ht => ⟨t, by simp [Database.set, Own.Aged.Goals.model], orders, hdb, fun id amount d hm hd => ?_⟩⟩
  obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) h1
  obtain ⟨h2, r2⟩ := Rel.project_rows (o := []) h1
  obtain ⟨-, r3⟩ := Rel.project_rows (o := []) (Aging.survivors_errs h2)
  obtain ⟨x, y, z, h⟩ := Aging.survivors_mem (r := [some (.date d), id, amount, some (.date d)]) rfl (by decide) h2
    (by rw [r3]; exact List.mem_map.2 ⟨_, (Rel.scan_rows (t := e) (by simp [Database.set])).mem_iff.2 (kept id amount d hm hd), rfl⟩) rfl (day d hd) (late d hd)
  rw [r1, r2] at ht
  exact ht.mem_iff.1 (List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, h, rfl⟩, rfl⟩)

theorem recent : Own.Aged.Goals.«O-01.recent».post := (goals_iff.2 both).2

theorem normalExecution : Own.Aged.Goals.normalExecution := (goals_iff.2 both).1

theorem sat : Own.Aged.Goals.«O-01.recent».post.sat :=
  satGoal_nil (by decide) nofun (by decide)

theorem runSat : Own.Aged.Goals.normalExecution.sat :=
  satGoal_nil (by decide) nofun (by decide)

end Own.Aged.Proofs

namespace Own.Aged

def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "O-01.recent"
      proof := ``Own.Aged.Proofs.recent
      witness := ``Own.Aged.Proofs.sat },
    { proposition := "flowtract:normal-execution"
      kind := .success
      proof := ``Own.Aged.Proofs.normalExecution
      witness := ``Own.Aged.Proofs.runSat } ]

end Own.Aged
