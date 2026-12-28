import Flowtract.GoogleSql.Tree.Script.Items
import Flowtract.GoogleSql.Tree.Script.Said.Returns

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceOnward — what the reader makes of a RETURN on the way has the shape of the written script without RETURN

The reader puts what stands behind an IF with a RETURN into the ELSE part (`onward`, `listFlow`); the written side does so by `Code.trail`. Here the two are compared by their shape: which statement stands in which branch, in which order.

* `Gathers L c f`: the statements `f` were made of the written script `c`, by the ways the reader has of putting parts together (`listFlow_gathers` says so of the lists). `L` says which written statement each part without a RETURN and without a RAISE of the script's own
  stands for, which written condition the part of a branch tests, which value the part of a `CASE x` holds, and which message the part of a RAISE has; it is any relation (`Pairing`), so nothing is presumed about it.
* `Shaped L c f`: `c` and `f` have the same shape, place by place, and what stands in a place is related by `L`: a condition, a value or a statement that belongs to another place would not be. No constructor speaks of `onward`.
* `gathers_trail`: `Gathers L c f → Shaped L c.trail f`. `Reference.run_trail` says that every run of `c` is one of `c.trail`.
* `Gathers.returns`, `Gathers.quits`: `returnsIn` and `quitsIn` decide of what was read exactly what `Code.returns` and `Code.quits` say of the script.

What would have to be false for `gathers_trail` to fail: that `onward` puts a statement into another branch than `Code.then`, pairs a branch with the condition of another one, or accepts a form that `Code.then` leaves as it is, such as a RETURN in a `CASE x` with statements behind it.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Flowtract.GoogleSql.Tree.Control (Prog)
open Proto (Msg Val)

/-- 意味: 書かれたスクリプト `c` が、RETURN でも RAISE でもなく、ほかの部分から組み立てたものでもない、文 1 つか、繰り返し 1 つであること。 -/
def Code.single : Code → Bool
  | .skip | .return | .raise _ | .seq .. | .ifs .. | .block _ | .guarded .. | .hold .. => false
  | _ => true

/-- 意味: 書かれたものと、読んだ部分の対応。中身は問わない。
* `whole` — 文 1 つか、繰り返し 1 つと、そこから読んだ並び
* `test` — IF か CASE の節の条件と、それを調べる部分
* `subject` — `CASE x` の `x` と、その値を持つ部分
* `raised` — RAISE のメッセージと、RAISE の部分 -/
structure Pairing where
  whole : Code → Prog Part → Prop
  test : Expr → Part → Prop
  subject : Expr → Part → Prop
  raised : Option Expr → Part → Prop

/-- 意味: 書かれたスクリプト `c` と、文の並び `f` が、同じ形であること。どの文がどの分岐の何番目にあるかが同じである。`L` は、文 1 つか繰り返し 1 つが、`f` のどの部分に当たるか。RETURN のあった所は、書かれた側では何もしない文になっている。 -/
inductive Shaped (L : Pairing) : Code → Prog Part → Prop where
  | single {c f} : L.whole c f → Shaped L c f
  | skip : Shaped L .skip .done
  | returned {a} : a.shape = .leave → Shaped L .skip (.stmt a .done)
  | raise {e a} : L.raised e a → Shaped L (.raise e) (.raise a .done)
  | seq {c d f g} : Shaped L c f → Shaped L d g → Shaped L (.seq c d) (f.append g)
  | ifs {e c d f g x y n} : L.test e x → Shaped L c f → Shaped L d g → Shaped L (.ifs e c d) (.ifs x y n f g .done)
  | block {c f a ns} : a.shape = .close ns → Shaped L c f → Shaped L (.block c) (f.append (.stmt a .done))
  | guarded {c d f g p} : Shaped L c f → Shaped L d g → Shaped L (.guarded c d) (.guarded f p g .done)
  | hold {n e c f a v} : a.shape = .subject v → L.subject e a → Shaped L c f → Shaped L (.hold n e c) (.stmt a f)

/-- 意味: 書かれたスクリプト `c` から、読み取りの組み立て方で、文の並び `f` ができること。`L` は、文 1 つか繰り返し 1 つから、できるもの。途中に RETURN のある文の後の文は、`onward` でつなぐ。 -/
inductive Gathers (L : Pairing) : Code → Prog Part → Prop where
  | single {c f} : L.whole c f → c.single = true → returnsIn f = false → quitsIn f = false → Gathers L c f
  | skip : Gathers L .skip .done
  | «return» {a} : a.shape = .leave → Gathers L .return (.stmt a .done)
  | raise {e a} : a.away = false → L.raised e a → Gathers L (.raise e) (.raise a .done)
  | seq {c d f g} : Gathers L c f → Gathers L d g → returnsIn f = false → Gathers L (.seq c d) (f.append g)
  | onward {c d f g h place} : Gathers L c f → Gathers L d g → returnsIn f = true → onward place g f = some h → Gathers L (.seq c d) h
  | ifs {e c d f g x y n} : L.test e x → Gathers L c f → Gathers L d g → Gathers L (.ifs e c d) (.ifs x y n f g .done)
  | block {c f a ns} : a.shape = .close ns → Gathers L c f → Gathers L (.block c) (f.append (.stmt a .done))
  | guarded {c d f g p} : Gathers L c f → Gathers L d g → returnsIn g = false → Gathers L (.guarded c d) (.guarded f p g .done)
  | hold {n e c f g a v x y z} : a.shape = .subject v → L.subject e a → Gathers L c (.ifs x y z f g .done) → Gathers L (.hold n e c) (.stmt a (.ifs x y z f g .done))

/-! ### Which forms `onward` accepts, without the places -/

/-- 意味: 途中に RETURN のある並びの後に `q` を続けた結果。`onward` の受け付ける形を、場所を除いて述べたもの。 -/
inductive Moves (q : Prog Part) : Prog Part → Prog Part → Prop where
  | done : Moves q .done q
  | stmt {a r r'} : a.shape ≠ .leave → ((∃ v, a.shape = .subject v) → turnsBack r = false) → Moves q r r' → Moves q (.stmt a r) (.stmt a r')
  | raise {a r r'} : a.away = true → Moves q r r' → Moves q (.raise a r) (.raise a r')
  | turn {c y n n' yes no k} : (returnsIn yes || returnsIn no) = true → quitsIn yes = true → quitsIn no = false → Moves q no k → Moves q (.ifs c y n yes no .done) (.ifs c y n' yes k .done)
  | ifs {c y n yes no r r'} : (returnsIn yes || returnsIn no) = false → Moves q r r' → Moves q (.ifs c y n yes no r) (.ifs c y n yes no r')
  | guarded {b h hd r r'} : (returnsIn b || returnsIn hd) = false → Moves q r r' → Moves q (.guarded b h hd r) (.guarded b h hd r')
  | each {rows b r r'} : Moves q r r' → Moves q (.each rows b r) (.each rows b r')
  | loop {k d a b r r'} : Moves q r r' → Moves q (.loop k d a b r) (.loop k d a b r')

theorem moves_onward {place : Part} {q : Prog Part} : ∀ {f h}, onward place q f = some h → Moves q f h := by
  intro f
  induction f with
  | done => rintro h ⟨⟩; exact .done
  | stmt a r ih =>
    intro h e
    have h1 : a.shape ≠ .leave := fun x => by simp [onward, x] at e
    have h2 : (∃ v, a.shape = .subject v) → turnsBack r = false := fun ⟨v, x⟩ => Bool.eq_false_iff.2 fun y => by simp [onward, x, y] at e
    have h3 : (onward place q r).map (Prog.stmt a) = some h := by
      unfold onward at e
      cases hs : a.shape with
      | leave => exact absurd hs h1
      | subject v => simpa [hs, h2 ⟨v, hs⟩] using e
      | _ => simpa [hs] using e
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h3
    exact .stmt h1 h2 (ih hk)
  | raise a r ih =>
    intro h e
    unfold onward at e
    split at e
    · next ha => obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 e; exact .raise ha (ih hk)
    · cases e
  | ifs c y n yes no r _ ih2 ih =>
    intro h e
    unfold onward at e
    split at e
    · next hr =>
      split at e
      · split at e
        · next hq =>
          obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 e
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq
          exact .turn hr hq.1 hq.2 (ih2 hk)
        · cases e
      · cases e
    · next hr => obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 e; exact .ifs (Bool.eq_false_iff.2 hr) (ih hk)
  | guarded b h' hd r _ _ ih =>
    intro h e
    unfold onward at e
    split at e
    · cases e
    · next hr => obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 e; exact .guarded (Bool.eq_false_iff.2 hr) (ih hk)
  | each rows b r _ ih => intro h e; obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 e; exact .each (ih hk)
  | loop k d a b r _ _ ih => intro h e; obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 e; exact .loop (ih hk)

theorem returnsIn_append {g : Prog Part} : ∀ {f : Prog Part}, returnsIn (f.append g) = (returnsIn f || returnsIn g) := by
  intro f; induction f <;> simp_all [Prog.append, returnsIn, Bool.or_assoc]

theorem quitsIn_append {g : Prog Part} : ∀ {f : Prog Part}, quitsIn (f.append g) = (quitsIn f || quitsIn g) := by
  intro f; induction f <;> simp_all [Prog.append, quitsIn, Bool.or_assoc]

theorem Moves.returns {q f h : Prog Part} (m : Moves q f h) : returnsIn h = (returnsIn f || returnsIn q) := by
  induction m <;> simp_all [returnsIn, Bool.or_assoc]

theorem Moves.open_ {q f h : Prog Part} (m : Moves q f h) : quitsIn f = false := by
  induction m <;> simp_all [quitsIn]

theorem Moves.quits {q f h : Prog Part} (m : Moves q f h) : quitsIn h = quitsIn q := by
  induction m with
  | done => rfl
  | stmt h1 _ _ ih => simp [quitsIn, ih]
  | raise h1 _ ih => simp [quitsIn, h1, ih]
  | turn h1 h2 _ m ih =>
    have := m.returns
    simp only [quitsIn, h2, ih, this, Bool.or_false, Bool.and_true, ← Bool.or_assoc, h1, Bool.true_or, Bool.true_and]
  | ifs h1 _ ih => simp [quitsIn, h1, ih]
  | guarded _ _ ih | each _ ih | loop _ ih => simpa [quitsIn] using ih

/-- Behind a part without a RETURN everything stays in its place. -/
theorem Moves.past {q g h : Prog Part} : ∀ {f : Prog Part}, returnsIn f = false → Moves q (f.append g) h → ∃ g', h = f.append g' ∧ Moves q g g' := by
  intro f
  induction f generalizing h with
  | done => exact fun _ m => ⟨h, rfl, m⟩
  | stmt a r ih =>
    intro hr m; simp only [returnsIn, Bool.or_eq_false_iff] at hr
    cases m with | stmt _ _ m => obtain ⟨g', rfl, m1⟩ := ih hr.2 m; exact ⟨g', rfl, m1⟩
  | raise a r ih => intro hr m; cases m with | raise _ m => obtain ⟨g', rfl, m1⟩ := ih hr m; exact ⟨g', rfl, m1⟩
  | ifs c y n yes no r _ _ ih =>
    intro hr m; simp only [returnsIn, Bool.or_eq_false_iff] at hr
    generalize he : (Prog.ifs c y n yes no r).append g = w at m
    cases m with
    | turn h1 => injection he with _ _ _ e1 e2 _; subst e1 e2; simp [hr.1.1, hr.1.2] at h1
    | ifs _ m => cases he; obtain ⟨g', rfl, m1⟩ := ih hr.2 m; exact ⟨g', rfl, m1⟩
    | _ => cases he
  | guarded b h' hd r _ _ ih =>
    intro hr m; simp only [returnsIn, Bool.or_eq_false_iff] at hr
    cases m with | guarded _ m => obtain ⟨g', rfl, m1⟩ := ih hr.2 m; exact ⟨g', rfl, m1⟩
  | each rows b r _ ih => intro hr m; cases m with | each m => obtain ⟨g', rfl, m1⟩ := ih hr m; exact ⟨g', rfl, m1⟩
  | loop k d a b r _ _ ih => intro hr m; cases m with | loop m => obtain ⟨g', rfl, m1⟩ := ih hr m; exact ⟨g', rfl, m1⟩

theorem append_done : ∀ {f : Prog Part}, f.append .done = f := by
  intro f; induction f <;> simp_all [Prog.append]

theorem Moves.after {q f h : Prog Part} (hf : returnsIn f = false) (m : Moves q f h) : h = f.append q := by
  rw [← append_done (f := f)] at m
  obtain ⟨g, rfl, m1⟩ := m.past hf
  cases m1; rfl

/-- In a block nothing is moved: its end stands behind the RETURN. -/
theorem Moves.behind {q h : Prog Part} {a : Part} : ∀ {f : Prog Part}, Moves q (f.append (.stmt a .done)) h → returnsIn f = false := by
  intro f
  induction f generalizing h with
  | done => exact fun _ => rfl
  | stmt b r ih => intro m; cases m with | stmt h1 _ m => simp [returnsIn, ih m]
  | raise b r ih => intro m; cases m with | raise _ m => exact ih m
  | ifs c y n yes no r _ _ ih =>
    intro m
    generalize he : (Prog.ifs c y n yes no r).append (.stmt a .done) = w at m
    cases m with
    | turn => injection he with _ _ _ _ _ he; cases r <;> cases he
    | ifs h1 m => cases he; simp only [returnsIn, h1, ih m]; rfl
    | _ => cases he
  | guarded b h' hd r _ _ ih => intro m; cases m with | guarded h1 m => simp only [returnsIn, h1, ih m]; rfl
  | each rows b r _ ih => intro m; cases m with | each m => exact ih m
  | loop k d a b r _ _ ih => intro m; cases m with | loop m => exact ih m

/-- Two lists behind a script go behind it one after the other. -/
theorem Moves.trans {q q' f h h' : Prog Part} (m : Moves q f h) (m' : Moves q' h h') : ∃ k, Moves q' q k ∧ Moves k f h' := by
  induction m generalizing h' with
  | done => exact ⟨_, m', .done⟩
  | stmt h1 h2 m ih => cases m' with | stmt _ _ m' => obtain ⟨k, a, b⟩ := ih m'; exact ⟨k, a, .stmt h1 h2 b⟩
  | raise h1 m ih => cases m' with | raise _ m' => obtain ⟨k, a, b⟩ := ih m'; exact ⟨k, a, .raise h1 b⟩
  | turn h1 h2 h3 m ih =>
    cases m' with
    | turn _ _ _ m' => obtain ⟨k, a, b⟩ := ih m'; exact ⟨k, a, .turn h1 h2 h3 b⟩
    | ifs h4 _ => rw [m.returns, ← Bool.or_assoc, h1] at h4; cases h4
  | ifs h1 m ih =>
    cases m' with
    | turn h4 => rw [h1] at h4; cases h4
    | ifs _ m' => obtain ⟨k, a, b⟩ := ih m'; exact ⟨k, a, .ifs h1 b⟩
  | guarded h1 m ih => cases m' with | guarded _ m' => obtain ⟨k, a, b⟩ := ih m'; exact ⟨k, a, .guarded h1 b⟩
  | each m ih => cases m' with | each m' => obtain ⟨k, a, b⟩ := ih m'; exact ⟨k, a, .each b⟩
  | loop m ih => cases m' with | loop m' => obtain ⟨k, a, b⟩ := ih m'; exact ⟨k, a, .loop b⟩

/-! ### The written side -/

theorem single_plain {c : Code} (h : c.single = true) : c.returns = false ∧ c.quits = false ∧ c.then none = c ∧ ∀ k, c.then (some k) = .seq c k := by
  cases c <;> first | cases h; done | exact ⟨rfl, rfl, rfl, fun _ => rfl⟩

theorem then_none {c : Code} : c.returns = false → c.then none = c := by
  induction c with
  | seq p q ih1 ih2 =>
    intro h; simp only [Code.returns, Bool.or_eq_false_iff] at h
    rw [then_seq, ite_eq_right (by simp [h.1]), ite_self, ih2 h.2]
  | ifs e p q ih1 ih2 => intro h; simp only [Code.returns, Bool.or_eq_false_iff] at h; show Code.ifs e (p.then none) (q.then none) = _; rw [ih1 h.1, ih2 h.2]
  | guarded p q ih1 _ => intro h; simp only [Code.returns, Bool.or_eq_false_iff] at h; show Code.guarded (p.then none) q = _; rw [ih1 h.1]
  | block p ih => intro h; show Code.block (p.then none) = _; rw [ih h]
  | hold n e p ih => intro h; show Code.hold n e (p.then none) = _; rw [ih h]
  | «return» => intro h; cases h
  | _ => exact fun _ => rfl

variable {L : Pairing}

theorem Gathers.facts {c : Code} {f : Prog Part} (h : Gathers L c f) : returnsIn f = c.returns ∧ quitsIn f = c.quits := by
  induction h with
  | single _ h1 h2 h3 => exact ⟨h2.trans (single_plain h1).1.symm, h3.trans (single_plain h1).2.1.symm⟩
  | skip => exact ⟨rfl, rfl⟩
  | «return» h => simp [returnsIn, quitsIn, h, Code.returns, Code.quits]
  | raise h _ => simp [returnsIn, quitsIn, h, Code.returns, Code.quits]
  | seq _ _ _ ih1 ih2 => simp [returnsIn_append, quitsIn_append, ih1, ih2, Code.returns, Code.quits]
  | onward _ _ _ h ih1 ih2 =>
    have m := moves_onward h
    exact ⟨by rw [m.returns, ih1.1, ih2.1]; rfl, by rw [m.quits, ih2.2]; simp [Code.quits, ← ih1.2, m.open_]⟩
  | ifs _ _ _ ih1 ih2 => simp [returnsIn, quitsIn, ih1, ih2, Code.returns, Code.quits]
  | block h _ ih => simp [returnsIn_append, quitsIn_append, returnsIn, quitsIn, h, ih, Code.returns, Code.quits]
  | guarded _ _ _ ih1 ih2 => simp [returnsIn, quitsIn, ih1, ih2, Code.returns, Code.quits]
  | hold h _ _ ih => rw [returnsIn, quitsIn, ih.1, ih.2]; simp [h, Code.returns, Code.quits]

/-- 題名: 読んだ文の並びに RETURN があると判定されるのは、書かれたスクリプトに、繰り返しの外の RETURN があるとき、かつそのときに限る

変数:
* `L` — 書かれた文、条件、CASE の値、RAISE と、読んだ部分の対応
* `c` — 書かれたスクリプト
* `f` — `c` から組み立てた文の並び -/
theorem Gathers.returns {c : Code} {f : Prog Part} (h : Gathers L c f) : returnsIn f = c.returns := h.facts.1

/-- 題名: 読んだ文の並びが後ろの文に進まないと判定されるのは、書かれたスクリプトがそうであると、形から分かるとき、かつそのときに限る

変数:
* `L` — 書かれた文、条件、CASE の値、RAISE と、読んだ部分の対応
* `c` — 書かれたスクリプト
* `f` — `c` から組み立てた文の並び -/
theorem Gathers.quits {c : Code} {f : Prog Part} (h : Gathers L c f) : quitsIn f = c.quits := h.facts.2

/-- `gathers_trail`, together with what holds with more statements behind the script. -/
theorem Gathers.shaped {c : Code} {f : Prog Part} (h : Gathers L c f) :
    Shaped L (c.then none) f ∧ ∀ {k q h}, Moves q f h → Shaped L k q → Shaped L (c.then (some k)) h := by
  -- a part without a RETURN and what follows it
  have plain : ∀ {c f}, Gathers L c f → Shaped L (c.then none) f → returnsIn f = false → ∀ {k q h}, Moves q f h → Shaped L k q → Shaped L (.seq c k) h := by
    intro c f hc hs hr k q h m hk
    rw [then_none (hc.returns ▸ hr)] at hs
    rw [m.after hr]; exact .seq hs hk
  induction h with
  | single h1 h2 h3 h4 =>
    obtain ⟨_, _, e1, e2⟩ := single_plain h2
    refine ⟨by rw [e1]; exact .single h1, fun m hk => ?_⟩
    rw [e2, m.after h3]; exact .seq (.single h1) hk
  | skip => exact ⟨.skip, fun m hk => by rw [m.after rfl]; exact .seq .skip hk⟩
  | «return» h => exact ⟨.returned h, fun m => by cases m with | stmt h1 => exact absurd h h1⟩
  | raise h h2 => exact ⟨.raise h2, fun m => by cases m with | raise h1 => rw [h] at h1; cases h1⟩
  | @seq c d f g hc hd hr ih1 ih2 =>
    have hc' : c.returns = false := hc.returns ▸ hr
    have hs := ih1.1
    rw [then_none hc'] at hs
    constructor
    · rw [then_seq, ite_eq_right (by simp [hc']), ite_self]; exact .seq hs ih2.1
    · intro k q h m hk
      have ho := m.open_
      rw [quitsIn_append, hc.quits, Bool.or_eq_false_iff] at ho
      obtain ⟨g', rfl, m1⟩ := m.past hr
      rw [then_seq, ite_eq_right (by simp [hc']), ite_eq_right (by simp [ho.1])]
      exact .seq hs (ih2.2 m1 hk)
  | @onward c d f g h _ hc hd hr e ih1 ih2 =>
    have hc' : c.returns = true := hc.returns ▸ hr
    constructor
    · rw [then_seq, ite_eq_left hc']; exact ih1.2 (moves_onward e) ih2.1
    · intro k q h m hk
      obtain ⟨g', m1, m2⟩ := (moves_onward e).trans m
      rw [then_seq, ite_eq_left hc']; exact ih1.2 m2 (ih2.2 m1 hk)
  | @ifs e c d f g x y n ht hc hd ih1 ih2 =>
    have h0 : Shaped L ((Code.ifs e c d).then none) (.ifs x y n f g .done) := .ifs ht ih1.1 ih2.1
    refine ⟨h0, fun {k q h} m hk => ?_⟩
    have hall := m
    cases m with
    | turn h1 h2 h3 m =>
      rw [hc.returns, hd.returns] at h1
      rw [then_ifs h1, quits_then (hc.quits ▸ h2)]
      exact .ifs ht ih1.1 (ih2.2 m hk)
    | ifs h1 _ =>
      have : (Code.ifs e c d).then (some k) = .seq (.ifs e c d) k := by
        conv => lhs; unfold Code.then
        rw [ite_eq_right (by rw [← hc.returns, ← hd.returns, h1]; simp)]
      rw [this]
      exact plain (.ifs ht hc hd) h0 (by simp only [returnsIn, h1]; rfl) hall hk
  | @block c f a ns h1 hc ih =>
    have h0 : Shaped L ((Code.block c).then none) (f.append (.stmt a .done)) := .block h1 ih.1
    refine ⟨h0, fun {k q h} m hk => ?_⟩
    have ho := (Gathers.block h1 hc).quits ▸ m.open_
    have : (Code.block c).then (some k) = .seq (.block c) k := by
      conv => lhs; unfold Code.then
      rw [ite_eq_right (by simpa [Code.quits] using ho)]
    rw [this]
    exact plain (.block h1 hc) h0 (by simp [returnsIn_append, m.behind, returnsIn, h1]) m hk
  | @guarded c d f g p hc hd hr ih1 ih2 =>
    have h2 := ih2.1
    rw [then_none (hd.returns ▸ hr)] at h2
    have h0 : Shaped L ((Code.guarded c d).then none) (.guarded f p g .done) := .guarded ih1.1 h2
    refine ⟨h0, fun {k q h} m hk => plain (.guarded hc hd hr) h0 ?_ m hk⟩
    cases m with | guarded h1 _ => simp only [returnsIn, h1]; rfl
  | @hold n e c f g a v x y z h1 hs hc ih =>
    have h0 : Shaped L ((Code.hold n e c).then none) (.stmt a (.ifs x y z f g .done)) := .hold h1 hs ih.1
    refine ⟨h0, fun {k q h} m hk => ?_⟩
    have ho := (Gathers.hold (n := n) h1 hs hc).quits ▸ m.open_
    have : (Code.hold n e c).then (some k) = .seq (.hold n e c) k := by
      conv => lhs; unfold Code.then
      rw [ite_eq_right (by simpa [Code.quits] using ho)]
    rw [this]
    refine plain (.hold h1 hs hc) h0 ?_ m hk
    cases m with | stmt _ h2 _ => have := h2 ⟨v, h1⟩; simp only [turnsBack] at this; simp only [returnsIn, h1, this]; rfl

/-- **The reader moves what follows a RETURN to where the reference has it.**

題名: 途中に RETURN のある、書かれたスクリプトから組み立てた文の並びは、RETURN を除いたスクリプトと同じ形である

変数:
* `L` — 書かれた文、条件、CASE の値、RAISE と、読んだ部分の対応
* `c` — 書かれたスクリプト
* `f` — `c` から組み立てた文の並び -/
theorem gathers_trail {c : Code} {f : Prog Part} (h : Gathers L c f) : Shaped L c.trail f := h.shaped.1

/-- 意味: 文の並びの、書かれたスクリプト。`code` は、1 つずつの文のもの。 -/
def seqOf (code : Msg → Code) : List Val → Code
  | [.msg z] => code z
  | .msg z :: vs => .seq (code z) (seqOf code vs)
  | _ => .skip

/-- **`Gathers` is what the reader does with a list of statements.** The statement is about any `code` of the single statements, for which the parts are read.

題名: 1 つずつの文が、書かれた文から組み立てられていれば、`listFlow` が受け付ける文の並びも、書かれた文の並びから組み立てられている

変数:
* `L` — 書かれた文、条件、CASE の値、RAISE と、読んだ部分の対応
* `code` — 構文木の文の、書かれたスクリプト
* `read` — 文を 1 つ読むもの
* `last` — RETURN を受け付ける所であること
* `vs` — 文の並び
* `f` — 読んだ結果 -/
theorem listFlow_gathers {code : Msg → Code} {read : Bool → Msg → V (Prog Part)} {last : Bool} : ∀ {vs : List Val} {f : Prog Part}, (∀ z, .msg z ∈ vs → ∀ p, read last z = .ok p → Gathers L (code z) p) →
    listFlow read last vs = .ok f → Gathers L (seqOf code vs) f
  | [], f, _, h => by cases h; exact .skip
  | .msg z :: vs, f, hr, h => by
    simp only [listFlow] at h
    obtain ⟨p, hp, h⟩ := bind_ok.1 h
    obtain ⟨q, hq, h⟩ := bind_ok.1 h
    have h1 := hr z List.mem_cons_self p hp
    have h2 := listFlow_gathers (fun y hy => hr y (List.mem_cons_of_mem _ hy)) hq
    cases vs with
    | nil => cases hq; cases h; rw [append_done]; exact h1
    | cons v vs =>
      show Gathers L (.seq (code z) (seqOf code (v :: vs))) f
      split at h
      · next hn => cases h; exact .seq h1 h2 (by simpa using hn)
      · next hn =>
        obtain ⟨place, _, h⟩ := bind_ok.1 h
        split at h
        · next e => cases h; exact .onward h1 h2 (by simpa using hn) e
        · cases h
  | .int _ :: _, _, _, h | .nat _ :: _, _, _, h | .bool _ :: _, _, _, h | .enum _ :: _, _, _, h | .str _ :: _, _, _, h | .bytes _ :: _, _, _, h | .float _ :: _, _, _, h | .double _ :: _, _, _, h => by cases h

/-- 意味: 条件を順に調べる、書かれたスクリプト。`test` は、条件の節の表す式。どれも成り立たなければ `els` を実行する。 -/
def ladderOf (code : Msg → Code) (test : Msg → Expr) (els : List Val) : List Branch → Code
  | [] => seqOf code els
  | c :: cs => .ifs (test c.condition) (seqOf code c.body) (ladderOf code test els cs)

/-- 題名: 1 つずつの文が、書かれた文から組み立てられ、節の条件を調べる部分が、その節の書かれた条件に対応するなら、IF と CASE の、条件と分岐の並びも、書かれた分岐から組み立てられている

変数:
* `L` — 書かれた文、条件、CASE の値、RAISE と、読んだ部分の対応
* `code` — 構文木の文の、書かれたスクリプト
* `test` — 条件の節の、書かれた式
* `read` — 文を 1 つ読むもの
* `last` — RETURN を受け付ける所であること
* `away` — 手続きの本体を読んでいること
* `subject` — `CASE x` の `x` の場所
* `els` — ELSE の文
* `cs` — 条件と、その文の並び
* `f` — 読んだ結果 -/
theorem ladder_gathers {code : Msg → Code} {test : Msg → Expr} {read : Bool → Msg → V (Prog Part)} {last away : Bool} {subject : Option Nat} {els : List Val} (hr : ∀ z p, read last z = .ok p → Gathers L (code z) p) :
    ∀ {cs : List Branch} {f : Prog Part × Part}, (∀ c ∈ cs, ∀ start value, spanOf 16 c.place = .ok start → spanIn 8 c.condition = .ok value → L.test (test c.condition) ⟨.test subject value, (start.1, value.2), away, .other ""⟩) → ladder read last away subject els cs = .ok f → Gathers L (ladderOf code test els cs) f.1
  | [], f, _, h => listFlow_gathers (fun z _ => hr z) (both_ok.1 h).1
  | c :: cs, f, ht, h => by
    simp only [ladder] at h
    obtain ⟨start, h1, h⟩ := bind_ok.1 h
    obtain ⟨value, h2, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨x, hx, h⟩ := bind_ok.1 h
    cases h
    exact .ifs (ht c List.mem_cons_self start value h1 h2) (listFlow_gathers (fun z _ => hr z) (both_ok.1 hx).1) (ladder_gathers hr (fun c hc => ht c (List.mem_cons_of_mem _ hc)) (both_ok.1 hx).2)

end Flowtract.GoogleSql.Tree.Reference
