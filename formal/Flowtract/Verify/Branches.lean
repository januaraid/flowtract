import Flowtract.Verify.CaseParts

/-!
# Flowtract.Verify.Branches — the goals of a program with one table that keeps its content

A goal of a program speaks about every case: is the table there before the run, and is it fully refreshed. With one such table these are four
cases, and `Program.goals_by_branch` lets an author treat them one by one, both goals at once. `satShown_empty` is the witness for
assumptions that hold of empty tables, also where a query measures a size (a MERGE numbers rows, so it does).
-/

namespace Flowtract.Verify

open Flowtract.GoogleSql.Core (Closure Branch Database Table)

/-- 題名: 実行の前の内容を持つテーブルが 1 つなら、証明目標は、そのテーブルの場合ごとに示せばよい

正常実行と要件の証明目標を、いっしょに示す。

変数:
* `n` — 実行の前の内容を持つテーブル
* `h` — `b` の場合に、証明目標が成り立つこと
* `one` — ほかのテーブルについての場合が、モデルを変えないこと。具体的なパイプラインでは計算で決まる -/
theorem Program.goals_by_branch {P : Program} {all : List GoogleSql.Core.Contract} {rd : ReqDef} {as : List AssumptionDef} (n : String)
    (h : ∀ b : Branch, Closure.Goal ((P.at fun _ => b).decls all) (P.at fun _ => b).required (P.at fun _ => b).nodes (P.at fun _ => b).target
      (assumeOf (P.at fun _ => b) as) (postOf rd (P.at fun _ => b).target))
    (one : ∀ p : Case, P.at p = P.at fun _ => p n := by intro p; rfl) : P.runGoal all as ∧ P.postGoal all rd as :=
  ⟨fun p => by rw [one p]; exact (goals_iff.2 (h (p n))).1, fun p => by rw [one p]; exact (goals_iff.2 (h (p n))).2⟩

/-- An assumption sees the tables it declares, as they are. -/
theorem restrictTo_eq {db : Database} {ns : List String} {n : String} {t : Table} (h : db n = some t) (hn : n ∈ ns := by decide) :
    restrictTo db ns n = some t := by
  simp only [restrictTo, hn, ↓reduceIte, h]

/-- 題名: 作成者の前提が、テーブルがどれも空のデータベースで成り立ち、契約が満たせるなら、前提をすべて満たす実行がある

示されるのは、入力のテーブルがどれも空のときに前提が両立することだけである。実行の時点を名指しする前提は、2000-01-01 に始まる実行で成り立てばよい。 -/
theorem satShown_empty {m : Model} {all : List GoogleSql.Core.Contract} {as : List AssumptionDef}
    (hd : ((m.contractsOf all).map (·.callee)).Nodup) (hc : ∀ c ∈ m.contractsOf all, c.Realizable)
    (h : m.nodes.calm (fun n => ((m.decls all).tables n).isSome) m.target = true)
    (ha : ∀ a ∈ as, ∀ db : Database, (∀ n t, db n = some t → t = []) → @a.pred ⟨.sample⟩ db) (hn : m.absent = [] := by rfl) : satShown m all as .empty := by
  obtain ⟨E, hv, hE, -, -, hs⟩ := Closure.premises_together (D := m.decls all) ⟨.sample, .plain⟩ hd hc h
  have he : NoRows m (Closure.emptyInputs (m.decls all)) := by
    intro t ht
    have : ((m.inputs.find? (·.table = t.table))).isSome := List.find?_isSome.2 ⟨t, ht, by simp⟩
    simp [Closure.emptyInputs, Model.decls, GoogleSql.Core.decide_nameEq, this]
  have hp : ∀ a ∈ as, @a.holds ⟨.sample⟩ (Closure.emptyInputs (m.decls all)) := fun a h _ => ha a h _ fun n t ht => by
    unfold restrictTo Closure.emptyInputs at ht
    split at ht
    · split at ht <;> cases ht
      rfl
    · cases ht
  exact ⟨E, Closure.emptyInputs (m.decls all), fun _ => {}, ⟨hE, ⟨inputsConform_iff.2 fun t ht => ⟨[], he t ht, nofun⟩, by rw [Model.moment, show E.day m.target = .sample from congrArg GoogleSql.Core.Env.toClock (hv _)]; exact hp⟩, by simp [hn], hs _, sample_env hv⟩, he⟩

end Flowtract.Verify
