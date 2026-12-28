import Flowtract.GoogleSql.Tree.Script.ReferenceSim
import Flowtract.GoogleSql.Tree.Script.Passed

/-!
# Statements that change neither a row nor a column

GRANT, `SET OPTIONS` and the like, CREATE FUNCTION and CREATE PROCEDURE: the read script has no command for them, and as they are written they can fail. Two kinds of failure are kept apart.

* **What the script itself decides**: a name that it has made before, a statement in a transaction. This is no premise: the theorems ask for the state in which it does not happen, and what comes before in the script
  has to give that state. Of the statements that leave something behind the job the reader accepts OR REPLACE only, so that no run depends on what an earlier run left.
* **What something outside decides** (`World.refuses`): rights, and the check of a body. That such a statement is not refused is a premise on the run. For a statement that is passed over it is the one the report
  states: `World.Confirmed` speaks of the sentences that were delivered (`Translate.Delivered.statementPremises`) and of nothing else, so that a statement without a sentence leaves its theorem without a premise. For a
  body it is the premise that the SQL is valid.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value)
open Control (Flow)

variable {α : Type} {W : World} {S : Meaning → Tables} {P : String → Bool} {wr : String → Prop} {Can : α → Nat → Meaning → Prop} {R : Parts α} {Γ : Scene}

/-- 意味: 前提の文 `t` が、`name` についての文 `what` が成功することを言うものであること。 -/
def Asks (t what name : String) : Prop := (∃ effect, t = passedNote what name effect) ∨ t = fadeNote what name ∨ t = absentNote what name

/-- **The premise on statements that are passed over.** `ts` are the sentences that were delivered.

意味: 前提の文の並び `ts` が成功すると言う文は、どの状態でも断られないこと。 -/
def World.Confirmed (W : World) (ts : List String) : Prop := ∀ what name, (∃ t ∈ ts, Asks t what name) → ∀ m, ¬ W.refuses m (.passed what name)

/-- **The premise on statements that change columns.** `ts` are the sentences that were delivered.

意味: 前提の文の並び `ts` が、列を変える文が成功すると言うテーブルでは、列を変える文が、どの状態でも断られないこと。外で決まること（権限、行の流し込み、ポリシー、キーと分割とクラスタ化の列）についてだけ言う。
列そのもののための失敗は、書かれた文の意味（`Altered`）にあり、この前提には入らない。 -/
def World.Alterable (W : World) (ts : List String) : Prop :=
  ∀ name, (∃ t ∈ ts, ∃ what cast known, t = alterNote what name cast known) → ∀ m acts, ¬ W.refuses m (.altered name acts)

/-- 題名: 何もしない文は、断られないなら、読んだ側に何も無くてよい

変数:
* `hs` — トランザクションの外にあること
* `h` — 断られないこと -/
theorem sim_passed {what name : String} (hs : Γ.saved = none) (h : ∀ m, ¬ W.refuses m (.passed what name)) :
    Sim W (Level W S P wr Γ) (Level W S P wr Γ) (readsAny Can (W.Off P) R W.there S) (.passed what name) .done := by
  intro n m s hm
  have h0 := hm.1.choose_spec.2
  have key : ∀ o, (Code.passed what name).Run W n m o → o = .on m := fun o ho => by
    obtain ⟨below, hr⟩ := run_step W n
    rw [hr] at ho
    refine ho.resolve_left fun h1 => h1.1.elim (fun h2 => ?_) (h m)
    rw [h0.saved, hs] at h2
    cases h2
  exact ⟨fun t ht => by cases key _ ht; exact .inl ⟨s, rfl, hm⟩, fun o ho h => by cases key _ ho; exact h.elim⟩

/-- 意味: 関数を作る文が、`Γ` で、スクリプト自身のために失敗することがないこと。一時的な関数は、まだ作っていない名前のものだけ。後に残る関数は、OR REPLACE のものだけで、トランザクションの外にあること。 -/
def Creates (Γ : Scene) (n : String) (mode : CreateMode) (temp : Bool) : Prop :=
  (temp = true ∧ mode = .new ∧ Γ.funs.lookup n = none) ∨ (temp = false ∧ mode = .replace ∧ Γ.saved = none)

/-- **A function that the script makes.** Nothing is read for the statement itself; that the definition is seen from here on is in the scene, and every later expression is compared with it (`VarTypes.Sees`).

題名: 関数を作る文は、読んだ側に何も無くてよく、後の文からは、その関数が見える

変数:
* `d` — 関数の定義
* `hc` — スクリプト自身のために失敗することがないこと
* `h` — 本体の検査で断られないこと。一時的な関数の本体が、テーブルを読まず、組み込みの関数とスクリプトの作った関数だけを呼ぶなら、要らない -/
theorem sim_function {n : String} {mode : CreateMode} {temp : Bool} {d : FunDef} (hc : Creates Γ n mode temp)
    (h : (temp = true ∧ d.body.mentions = [] ∧ d.body.Meets (.known Γ.funs)) ∨ ∀ m, ¬ W.refuses m (.function n d)) :
    Sim W (Level W S P wr Γ) (Level W S P wr { Γ with funs := (n, d) :: Γ.funs }) (readsAny Can (W.Off P) R W.there S) (.function n mode temp d) .done := by
  intro k m s hm
  have h0 := hm.1.choose_spec.2
  have key : ∀ o, (Code.function n mode temp d).Run W k m o → o = .on { m with funs := (n, d) :: m.funs } := fun o ho => by
    obtain ⟨below, hr⟩ := run_step W k
    rw [hr] at ho
    simp only [Code.Step, h0.saved, h0.funs] at ho
    rcases hc with ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩
    · rw [ite_eq_right (fun h => by cases h.1), h1] at ho
      rcases ho with ⟨h2, _⟩ | ⟨h2, _⟩ | ⟨_, h2⟩
      · rcases h with ⟨_, h3, h4⟩ | h
        · rcases h2.1 with h | h | h | h
          · cases h
          · exact (h rfl).elim
          · exact (h h3).elim
          · exact (h h4).elim
        · exact (h m h2.2).elim
      · exact (h2 rfl).elim
      · rw [h2, h0.funs, h0.saved]
    · rw [ite_eq_right (fun h => by rw [h1] at h; cases h.2)] at ho
      rcases ho with ⟨h2, _⟩ | h2
      · exact (h.elim (fun h => by cases h.1) fun h => h m h2.2).elim
      · rw [h2, h0.funs, h0.saved]
  exact ⟨fun t ht => by
    cases key _ ht
    exact .inl ⟨s, rfl, hm.map rfl fun _ h1 => ⟨h1.tables, h1.clean, h1.scope, h1.names, h1.vars, by rw [h1.funs], h1.rest, h1.saved, h1.zone, h1.wrote, h1.holds⟩⟩, fun o ho h => by cases key _ ho; exact h.elim⟩

/-- 題名: `CREATE OR REPLACE PROCEDURE` は、読んだ側に何も無くてよく、後の文からは、その手続きを呼び出せる

変数:
* `d` — 手続きの定義
* `hs` — トランザクションの外にあること
* `h` — 本体の検査で断られないこと -/
theorem sim_procedure {n : String} {d : Procedure} (hs : Γ.saved = none) (h : ∀ m, ¬ W.refuses m (.procedure n d)) :
    Sim W (Level W S P wr Γ) (Level W S P wr { Γ with procs := (n, d) :: Γ.procs }) (readsAny Can (W.Off P) R W.there S) (.procedure n .replace d.params d.body) .done := by
  intro k m s hm
  have h0 := hm.1.choose_spec.2
  have key : ∀ o, (Code.procedure n .replace d.params d.body).Run W k m o → o = .on { m with procs := (n, d) :: m.procs } := fun o ho => by
    obtain ⟨below, hr⟩ := run_step W k
    rw [hr] at ho
    simp only [Code.Step, h0.saved, hs] at ho
    rcases ho with h1 | h1
    · exact (h m h1.1).elim
    · rw [h1, h0.saved, hs]
  exact ⟨fun t ht => by
    cases key _ ht
    have h2 := h0.rest
    exact .inl ⟨s, rfl, hm.map rfl fun _ h1 => ⟨h1.tables, h1.clean, h1.scope, h1.names, h1.vars, h1.funs, by simp only [Prod.mk.injEq] at h2 ⊢; exact ⟨by rw [h2.1], h2.2⟩, h1.saved, h1.zone, h1.wrote, h1.holds⟩⟩,
    fun o ho h => by cases key _ ho; exact h.elim⟩

end Flowtract.GoogleSql.Tree.Reference
