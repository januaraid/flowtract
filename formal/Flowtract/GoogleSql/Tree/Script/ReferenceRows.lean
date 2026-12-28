import Flowtract.GoogleSql.Tree.Script.ReferenceAssign
import Flowtract.GoogleSql.Tree.Script.ReferenceLoops

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceRows — FOR over rows that the script itself writes

The reader accepts a FOR only over constants, and writes for every round a statement that gives the variable its row (`Tree.for_round` says that it is the row of the query). `sim_each`: what is read that way can do
what the FOR does, or it can fail.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each)
open Control (Flow Out)

variable {W : World} {α : Type} {S : Meaning → Tables} {P : String → Bool} {wr : String → Prop} {Γ : Scene} {R : Parts α} {Can : α → Nat → Meaning → Prop} {m : Memory} {s : State × Nat}

/-- 意味: FOR の 1 回分の、読んだもの。

* `a` — 行の変数に値を入れる文の場所
* `f` — 本体
* `row` — 行の値
* `before` — 前に見えるもの
* `after` — 本体の後に見えるもの -/
structure Round (α : Type) where
  a : α
  f : Flow α
  row : List Value
  before : Scene
  after : Scene

/-- 意味: 回 `r` で、行の変数 `x` が見えるときに、見えるもの。 -/
def Round.scene (r : Round α) (x : String) (u : Ty) : Scene := { r.before with vars := (x, u, .keep) :: r.before.vars }

/-- 意味: 回 `rs` を続けた、読んだもの。 -/
def turnsOf : List (Round α) → Flow α
  | [] => .done
  | r :: rs => .stmt r.a (r.f.append (turnsOf rs))

/-- 意味: 回 `rs` が、`Γ` から始まり、前の回の変数が終わった所から次の回が始まって、`Γ'` で終わること。 -/
def Linked (Γ' : Scene) : Scene → List (Round α) → Prop
  | Γ, [] => Γ = Γ'
  | Γ, r :: rs => r.before = Γ ∧ (∃ N, r.after.vars = N ++ Γ.vars) ∧ Linked Γ' { r.after with vars := Γ.vars } rs

/-- 意味: 回 `r` の初めの文が、型 `u` の変数 `x` に、その行を入れるものであること。 -/
def Fills (R : Parts α) (x : String) (u : Ty) (r : Round α) : Prop :=
  ∃ b, R.stmt r.a = .set b ∧ b.tables = [x] ∧ b.cols.map (·.type) = [u] ∧ ∀ N T, Stmt.Ev N T b.query (.ok [[some (.struct r.row)]])

/-- The statement that gives the variable its row. -/
theorem fills_ends (hC : ∀ a k, ∃ M, Can a k M) {x : String} {fs : List (String × Ty)} {q : Core.SqlType} {r : Round α} (hr : Fills R x (.struct fs) r)
    (hq : (Ty.struct fs).sql? = some q) (hy : q.storedAsIs = true) (hx : x ∉ r.before.vars.map (·.1)) (hP : P x = true) (hm : Level W S P wr r.before m s) :
    (∀ w, Stored (.struct fs) (some (.struct r.row)) (.ok w) → (∃ z, (readsAny Can (W.Off P) R W.there S).Ends (.stmt r.a .done) s (.on z) ∧ Level W S P wr (r.scene x (.struct fs)) (m.turned x (.struct fs) w) z) ∨
        ∃ z, (readsAny Can (W.Off P) R W.there S).Ends (.stmt r.a .done) s (.fail z)) ∧
      ∀ e, Stored (.struct fs) (some (.struct r.row)) (.error e) → ∃ z, (readsAny Can (W.Off P) R W.there S).Ends (.stmt r.a .done) s (.fail z) := by
  obtain ⟨b, hs, hbt, hbc, hb⟩ := hr
  obtain ⟨⟨st, hw0, hm'⟩, hk⟩ := hm
  have hw : writtenAs (.struct fs) (some (.struct r.row)) = .ok (some (.struct r.row)) := by simp only [writtenAs, hq, write_same hy]; rfl
  refine ⟨fun w h => ?_, fun e h => by rcases h with h | h; cases h; rw [hw] at h; cases h⟩
  have hw : w = some (.struct r.row) := by rcases h with h | h; cases h; rfl; rw [hw] at h; cases h; rfl
  subst hw
  obtain ⟨M, hM⟩ := hC r.a m.clock
  have hbl : b.cols.length = 1 := by simpa using congrArg List.length hbc
  have hbu : ∀ c ∈ b.cols, c.type.sql?.isSome = true ∧ Steady c.type := fun c hc => by
    have : c.type ∈ [Ty.struct fs] := hbc ▸ List.mem_map_of_mem (f := fun c : Col => c.type) hc
    rw [List.mem_singleton.1 this]
    exact ⟨by rw [hq]; rfl, steady_ok (by simp [Ty.steady, hq, hy])⟩
  rcases gives_ends (W := W) (R := Parts.under R fun _ => M) (s := st) hs hbu (r := .ok [some (.struct r.row)]) (.inl ⟨_, _, rfl, hbl.symm, hb _ _, restAll_same _ _⟩) with ⟨vs, h1, _, h2⟩ | ⟨u, h2⟩
  · cases h1
    refine .inl ⟨_, ends_worn hM hk.1 hw0 h2, Like.level (m := m.turned x (.struct fs) (some (.struct r.row))) (s := (_, m.clock)) ⟨?_, ?_, ?_, ?_, ?_, hm'.funs, hm'.rest, hm'.saved, hm'.zone, hm'.wrote, hm'.holds⟩ ⟨Nat.le_refl _, hk.2⟩⟩
    · exact More.overAll hm'.clean hm'.tables fun y hy => by
        have := (List.of_mem_zip hy).1
        rw [hbt] at this; rw [List.mem_singleton.1 this]; exact hP
    · exact hm'.clean
    · show (x, Ty.struct fs, Core.Conv.keep) :: m.vars.map _ = _
      rw [hm'.scope]; rfl
    · exact List.nodup_cons.2 ⟨hx, hm'.names⟩
    · rw [hbt, hbc]
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨hP, by simp [cells]⟩
      · obtain ⟨h3, h4⟩ := hm'.vars y hy
        have h5 : y.name ≠ x := fun e => hx (by rw [← hm'.scope, List.map_map]; exact e ▸ List.mem_map_of_mem (f := fun x : Var => x.name) hy)
        exact ⟨h3, by simp only [cells, List.zipWith, List.map, List.zip, List.cons_append, List.nil_append, List.lookup_cons, beq_false_of_ne h5]; exact h4⟩
  · exact .inr ⟨_, ends_worn hM hk.1 hw0 h2⟩

/-- **FOR over rows that are the same at every time.** No round is left out and none is added: the rounds that were read are the rows, in their order.

題名: 行の並びがいつも同じ FOR では、行ごとに、変数に行を入れてから本体を行うと読んだものは、FOR のすることを許すか、失敗しうる

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 変数のテーブルの名前であること
* `Γ` — 前に見えるもの
* `Γ'` — 後に見えるもの
* `R` — 読んだ部分
* `Can` — 場所ごとの、選べる意味
* `x` — 行の変数の名前
* `rows` — 書かれた行の並び
* `q` — 行の、SQL の型
* `p` — 書かれた本体
* `rs` — 読んだ回の並び -/
theorem sim_each (hC : ∀ a k, ∃ M, Can a k M) {Γ' : Scene} {x : String} {rows : Rows} {q : Core.SqlType} {p : Code} {rs : List (Round α)}
    (hrow : ∀ N m r, m.Wrote wr → W.At m N → W.Listed N m rows (some r) → r = .ok (rs.map (·.row))) (hq : (Ty.struct rows.fields).sql? = some q) (hy : q.storedAsIs = true)
    (hx : x ∉ Γ.vars.map (·.1)) (hP : P x = true) (hl : Linked Γ' Γ rs) (hf : ∀ r ∈ rs, Fills R x (.struct rows.fields) r)
    (hp : ∀ r ∈ rs, Sim W (Level W S P wr (r.scene x (.struct rows.fields))) (Level W S P wr r.after) (readsAny Can (W.Off P) R W.there S) p r.f) :
    Sim W (Level W S P wr Γ) (Level W S P wr Γ') (readsAny Can (W.Off P) R W.there S) (.each x rows p) (turnsOf rs) := .of fun n m s hm o ho => by
  obtain ⟨below, _, hr⟩ := run_below W n
  rw [hr] at ho
  generalize hz : (deep (turnsOf rs) m ≤ n) = z
  replace hz : z → deep (turnsOf rs) m ≤ n := fun h => hz ▸ h
  have go : ∀ (rs : List (Round α)) (Γ : Scene) (m : Memory) (s : State × Nat) (o : Outcome), x ∉ Γ.vars.map (·.1) → Linked Γ' Γ rs → (∀ r ∈ rs, Fills R x (.struct rows.fields) r) →
      (∀ r ∈ rs, Sim W (Level W S P wr (r.scene x (.struct rows.fields))) (Level W S P wr r.after) (readsAny Can (W.Off P) R W.there S) p r.f) → Level W S P wr Γ m s → (z → deep (turnsOf rs) m ≤ n) →
      rounds (fun vs t => bound (.struct rows.fields) (some (.struct vs)) (fun w => withVar (fun u => p.Step W below u) { name := x, type := .struct rows.fields, value := w } t) t) (rs.map (·.row)) m o →
      Meets z (Level W S P wr Γ') (readsAny Can (W.Off P) R W.there S) (turnsOf rs) s o := by
    intro rs
    induction rs with
    | nil => intro Γ m s o _ hl _ _ hm _ ho; cases hl; cases ho; exact idle_meets (fun _ => rfl) hm
    | cons r rs ih =>
      rintro Γ m s o hx ⟨h1, ⟨N, h2⟩, h3⟩ hf hp hm hz ho
      subst h1
      refine each_turn (L := Level W S P wr r.before) (L0 := Level W S P wr (r.scene x (.struct rows.fields))) (L1 := Level W S P wr r.after) (L2 := Level W S P wr { r.after with vars := r.before.vars })
        (n := n) (fun m s hm => fills_ends hC (hf r List.mem_cons_self) hq hy hx hP hm) hr (hp r List.mem_cons_self) (fun m s t u hm h => h.map rfl fun _ h => hm.1.choose_spec.2.leave h h2)
        hz (fun k s o hk hm h => ih { r.after with vars := r.before.vars } k s o hx h3 (fun r h => hf r (List.mem_cons_of_mem _ h)) (fun r h => hp r (List.mem_cons_of_mem _ h)) hm (fun h => by have := hz h; simp only [deep, turnsOf, Flow.size, size_append] at this ⊢; omega) h) hm ho
  rcases ho with ⟨h1, _⟩ | ⟨m', M, ha, hM, ⟨r, h1, h2⟩ | ⟨_, h2⟩⟩
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h1
    obtain ⟨h2, h3⟩ := var_name hy
    exact absurd (by rw [← hm.1.choose_spec.2.scope, List.map_map]; exact h3 ▸ List.mem_map_of_mem (f := fun x : Var => x.name) h2) hx
  · have := hrow _ _ _ (hm.ages ha).1.choose_spec.2.wrote hM h1
    subst this
    exact go rs Γ m' s o hx hl hf hp (hm.ages ha) (fun h => by have := hz h; have := SameDepth.ages ha; simp only [deep] at *; omega) h2
  · subst h2; exact .quiet nofun id

end Flowtract.GoogleSql.Tree.Reference
