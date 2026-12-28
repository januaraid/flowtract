import Flowtract.GoogleSql.Tree.Script.ReferenceJoin

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceSaid — forms for which nothing is asked of the reading any more

`Matched` relates a written script to what was read for it by conditions on meanings. Here are the forms for which these conditions follow from facts that can be computed from the parse and from the statements that were read.

* `Says plain code p r` — `code` is the parse: `p` is the script as `parse_script` gave it, with its loops written out, and `r` has the statement that was read at every place of `p`. Every statement of `p` has one read statement, a
  command on tables; every condition is one that is written (`plain`). Loops, blocks, EXECUTE IMMEDIATE, CALL, transactions and statements read as none or as several have no rule here, so no `code` is said of them.
* `Covered` — the same without `code`, so that it can be computed; `Covered.said` gives a `code`.
* `said_matched` — then `Matched` holds.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err)
open Control (Flow Out)

variable {α : Type} {W : World} {S : Meaning → Tables} {rd wr : String → Prop}

/-- 意味: 書かれた文 1 つを読んだものとして、そのまま通る文。Flowtract が加える、条件の付いた文、落とす行の上の計算（`Command.query true`）と、変数への代入は、当たらない。 -/
def _root_.Flowtract.GoogleSql.Tree.Command.bare : Command → Bool
  | .dml .. | .create .. | .empty .. | .drop .. | .assert _ | .query false _ => true
  | .query true _ | .set .. | .gated .. => false

/-- 意味: 場所 `a` の文が、`x` として読んだ 1 つの文 `c` であること。`plain` は、条件か文として書かれた場所であること。 -/
def Stands (plain : α → Bool) (a : α) (x : Reading α) (c : Command) : Prop :=
  plain a = true ∧ x.part = a ∧ x.on = true ∧ x.vars.defs = [] ∧ x.stmt = .other c ∧ c.bare = true

/-- **The written script, by the statements that were read.**

意味: `code` が、構文木のスクリプト `p` を、場所ごとに読んだもの `r` の文と条件で書いたものであること。普通に終わらない分岐の中は、読まないので、そこの `code` は、普通に終わらないことだけが求められる。
RAISE の後ろは、行われないので、何も求めない。RAISE の伝える文言も問わない。 -/
inductive Says (W : World) (plain : α → Bool) : Code → Flow α → Flow (Reading α) → Prop
  | done : Says W plain .skip .done .done
  | stmt {a p x r c q} : Stands plain a x c → Says W plain q p r → Says W plain (.seq (.tables [c]) q) (.stmt a p) (.stmt x r)
  | raise {e a p x r} : Says W plain (.raise e) (.raise a p) (.raise x r)
  | ifs {a a1 a2 x x1 x2 y n q py pn p ry rn r} : plain a = true → x.part = a → x.on = true → x.vars.defs = [] → Says W plain y py ry → Says W plain n pn rn → Says W plain q p r →
      Says W plain (.seq (.ifs x.cond y n) q) (.ifs a a1 a2 py pn p) (.ifs x x1 x2 ry rn r)
  | failsYes {a a1 a2 x x1 x2 y n q py pn p ry rn r} : plain a = true → x.part = a → x.on = true → x.vars.defs = [] → y.Fails W → ry.fails = true → (∀ b ∈ ry.places, b.on = false) → Says W plain n pn rn →
      Says W plain q p r → Says W plain (.seq (.ifs x.cond y n) q) (.ifs a a1 a2 py pn p) (.ifs x x1 x2 ry rn r)
  | failsNo {a a1 a2 x x1 x2 y n q py pn p ry rn r} : plain a = true → x.part = a → x.on = true → x.vars.defs = [] → Says W plain y py ry → n.Fails W → rn.fails = true → (∀ b ∈ rn.places, b.on = false) →
      Says W plain q p r → Says W plain (.seq (.ifs x.cond y n) q) (.ifs a a1 a2 py pn p) (.ifs x x1 x2 ry rn r)

/-- 意味: `p` と `r` が、`Says` の扱う形であること。計算できる。 -/
def covered [DecidableEq α] (plain : α → Bool) : Flow α → Flow (Reading α) → Bool
  | .done, .done => true
  | .stmt a p, .stmt x r => plain a && decide (x.part = a) && x.on && x.vars.defs.isEmpty && (match x.stmt with
    | .other c => c.bare
    | _ => false) && covered plain p r
  | .raise .., .raise .. => true
  | .ifs a _ _ py pn p, .ifs x _ _ ry rn r => plain a && decide (x.part = a) && x.on && x.vars.defs.isEmpty && (match covered plain py ry, covered plain pn rn with
    | true, true => true
    | true, false => rn.fails && rn.places.all fun b => !b.on
    | false, true => ry.fails && ry.places.all fun b => !b.on
    | false, false => false) && covered plain p r
  | _, _ => false

theorem fails_raise (W : World) (e : Option Expr) : (Code.raise e).Fails W := by
  intro n m t h
  obtain ⟨_, hr⟩ := run_step W n
  rw [hr] at h
  cases h

theorem Says.trail {plain : α → Bool} {code : Code} {p : Flow α} {r : Flow (Reading α)} (h : Says W plain code p r) : code.trail = code := by
  induction h with
  | done | raise => rfl
  | stmt _ _ ih | ifs _ _ _ _ _ _ _ _ _ ih | failsYes _ _ _ _ _ _ _ _ _ _ ih | failsNo _ _ _ _ _ _ _ _ _ _ ih => exact congrArg (Code.seq _) ih

/-- 題名: 計算で確かめた形のスクリプトには、読んだ文と条件で書いた、もとのスクリプトがある

変数:
* `W` — スクリプトの周り
* `plain` — 条件か文として書かれた場所であること
* `p` — 構文木のスクリプト
* `r` — 場所ごとに読んだもの -/
theorem covered_said [DecidableEq α] (W : World) {plain : α → Bool} : ∀ {p : Flow α} {r : Flow (Reading α)}, covered plain p r = true → ∃ code, Says W plain code p r
  | .done, .done, _ => ⟨_, .done⟩
  | .stmt a p, .stmt x r, h => by
    simp only [covered, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    obtain ⟨q, hq⟩ := covered_said W h6
    split at h5
    · rename_i c hc; exact ⟨_, .stmt ⟨h1, h2, h3, h4, hc, h5⟩ hq⟩
    · cases h5
  | .raise .., .raise .., _ => ⟨.raise none, .raise⟩
  | .ifs a _ _ py pn p, .ifs x _ _ ry rn r, h => by
    simp only [covered, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h7⟩ := h
    obtain ⟨q, hq⟩ := covered_said W h7
    split at h5
    · rename_i e1 e2; obtain ⟨y, hy⟩ := covered_said W e1; obtain ⟨n, hn⟩ := covered_said W e2; exact ⟨_, .ifs h1 h2 h3 h4 hy hn hq⟩
    · rename_i e1 _; obtain ⟨y, hy⟩ := covered_said W e1
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h5
      exact ⟨_, .failsNo h1 h2 h3 h4 hy (fails_raise W none) h5.1 h5.2 hq⟩
    · rename_i _ e2; obtain ⟨n, hn⟩ := covered_said W e2
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h5
      exact ⟨_, .failsYes h1 h2 h3 h4 (fails_raise W none) h5.1 h5.2 hn hq⟩
    · cases h5
  | .guarded .., _, h | .done, .stmt .., h | .done, .raise .., h | .done, .ifs .., h | .done, .guarded .., h | .stmt .., .done, h | .stmt .., .raise .., h | .stmt .., .ifs .., h | .stmt .., .guarded .., h
  | .raise .., .done, h | .raise .., .stmt .., h | .raise .., .ifs .., h | .raise .., .guarded .., h | .ifs .., .done, h | .ifs .., .stmt .., h | .ifs .., .raise .., h | .ifs .., .guarded .., h => by simp [covered] at h

/-- 意味: 読んだ文と条件のどれも、`rd` の名前だけを読み、`wr` の名前だけを書くこと。読まない所には、何も求めない。 -/
def _root_.Flowtract.GoogleSql.Tree.Reading.Uses (rd wr : String → Prop) (a : Reading α) : Prop :=
  a.on = true → a.cond.Meets (.within rd) ∧ ∀ c, a.stmt = .other c → c.Meets (.within rd) ∧ ∀ n ∈ c.writes ++ c.dropped, wr n

theorem map_stmt {β γ : Type} {h : β → γ} {f : Flow β} {x : γ} {r : Flow γ} (hf : f.map h = .stmt x r) : ∃ a g, f = .stmt a g ∧ h a = x ∧ g.map h = r := by
  cases f <;> cases hf
  exact ⟨_, _, rfl, rfl, rfl⟩

theorem map_ifs {β γ : Type} {h : β → γ} {f : Flow β} {x x1 x2 : γ} {ry rn r : Flow γ} (hf : f.map h = .ifs x x1 x2 ry rn r) :
    ∃ c a b y n g, f = .ifs c a b y n g ∧ h c = x ∧ y.map h = ry ∧ n.map h = rn ∧ g.map h = r := by
  cases f <;> cases hf
  exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl⟩

theorem unread_places {f : Flow (List Nat × Reading α)} (h : ∀ b ∈ (f.map (·.2)).places, b.on = false) : ∀ a ∈ f.places, ¬ (places α).read a := fun a ha e => by
  have h1 := h a.2 (by rw [places_map]; exact List.mem_map_of_mem ha)
  have e : a.2.on = true := e
  rw [h1] at e; cases e

/-- **For these forms the reading is the written script.**

題名: 書かれた文を 1 つずつ、そのまま読んだスクリプトは、書かれたスクリプトに対応する

変数:
* `W` — スクリプトの周り
* `rd` — 読む名前
* `wr` — 書く名前
* `S` — 前からあるものの内容
* `plain` — 条件か文として書かれた場所であること
* `Can` — 場所ごとの、選べる意味。どの場所でも、`W` のどの時刻の意味も選べる
* `code` — 書かれたスクリプト
* `p` — 構文木のスクリプト
* `r` — 場所ごとに読んだもの
* `f` — `r` に、場所の印を付けたもの -/
theorem said_matched {plain : α → Bool} {Can : List Nat × Reading α → Nat → Meaning → Prop} (hC : ∀ a k, a.2.on = true → Can a k (W.meaning k k none)) {code : Code} {p : Flow α} {r : Flow (Reading α)}
    (h : Says W plain code p r) : ∀ (f : Flow (List Nat × Reading α)), f.map (·.2) = r → (∀ a ∈ r.places, a.Uses rd wr) → Matched W S (fun _ => false) rd wr Can (places α) {} code f {} := by
  have sees : ∀ {τ : VarTypes}, τ.defs = [] → VarTypes.Sees τ {} := fun hd => .flat nofun hd fun f d h => by unfold definition at h; split at h <;> cases h
  have can : ∀ a : List Nat × Reading α, a.2.on = true → ∀ j k, (({} : Scene).saved = none → j = k) → Can a j (W.meaning j k ({} : Scene).zone) := fun a ha j k h => by cases h rfl; exact hC a _ ha
  have test : ∀ {a : List Nat × Reading α}, a.2.on = true → (W.frozen S).Timely {} (Can a) (fun N m => (W.frozen S).Eval N m a.2.cond) := fun ha => timely_all (W := W.frozen S) (can _ ha)
  induction h with
  | done => intro f hf _; cases f <;> cases hf; exact .skip
  | raise => intro f hf _; cases f <;> cases hf; exact .dead (fails_raise W _) rfl nofun
  | stmt h1 _ ih =>
    intro f hf hu
    obtain ⟨_, _, h3, h4, h5, _⟩ := h1
    obtain ⟨a, g, rfl, rfl, rfl⟩ := map_stmt hf
    have u := (hu a.2 List.mem_cons_self h3).2 _ h5
    refine .seq (f := .stmt a .done) (Γ1 := {}) (.tables (as := [a]) (I := fun _ _ _ => True) ?_ ?_ (.inl rfl) ?_ (Covers.refl _) (fun _ _ _ _ => trivial) ?_) (ih _ rfl fun b hb => hu b (List.mem_cons_of_mem _ hb))
    · intro c hc; cases List.mem_singleton.1 hc; exact u
    · intro c hc; cases List.mem_singleton.1 hc; exact u.2
    · exact timely_all (W := W.frozen S) fun j k h b hb => by cases List.mem_singleton.1 hb; exact can _ h3 j k h
    · exact ⟨⟨sees h4, h5, fun _ _ => rfl⟩, trivial⟩
  | ifs _ _ h3 h4 _ _ _ i1 i2 i3 =>
    intro f hf hu
    obtain ⟨c, a, b, f, g, r, rfl, rfl, rfl, rfl, rfl⟩ := map_ifs hf
    simp only [Flow.places, List.mem_cons, List.mem_append] at hu
    exact .seq (f := .ifs c a b f g .done) (.ifs (hu _ (.inl rfl) h3).1 (test h3) (sees h4) (i1 _ rfl fun b hb => hu b (.inr (.inl hb))) (i2 _ rfl fun b hb => hu b (.inr (.inr (.inl hb)))))
      (i3 _ rfl fun b hb => hu b (.inr (.inr (.inr hb))))
  | failsYes _ _ h3 h4 h5 h6 h7 _ _ i2 i3 =>
    intro f hf hu
    obtain ⟨c, a, b, f, g, r, rfl, rfl, rfl, rfl, rfl⟩ := map_ifs hf
    simp only [Flow.places, List.mem_cons, List.mem_append] at hu
    exact .seq (f := .ifs c a b f g .done) (.ifs (hu _ (.inl rfl) h3).1 (test h3) (sees h4) (.dead h5 (by rwa [map_fails] at h6) (unread_places h7)) (i2 _ rfl fun b hb => hu b (.inr (.inr (.inl hb)))))
      (i3 _ rfl fun b hb => hu b (.inr (.inr (.inr hb))))
  | failsNo _ _ h3 h4 _ h5 h6 h7 _ i1 i3 =>
    intro f hf hu
    obtain ⟨c, a, b, f, g, r, rfl, rfl, rfl, rfl, rfl⟩ := map_ifs hf
    simp only [Flow.places, List.mem_cons, List.mem_append] at hu
    exact .seq (f := .ifs c a b f g .done) (.ifs (hu _ (.inl rfl) h3).1 (test h3) (sees h4) (i1 _ rfl fun b hb => hu b (.inr (.inl hb))) (.dead h5 (by rwa [map_fails] at h6) (unread_places h7)))
      (i3 _ rfl fun b hb => hu b (.inr (.inr (.inr hb))))
end Flowtract.GoogleSql.Tree.Reference
