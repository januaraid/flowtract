import Flowtract.GoogleSql.Tree.Script.Said.Makes
import Flowtract.GoogleSql.Tree.Script.ReferenceSaid
import Flowtract.GoogleSql.Tree.Script.Said.Settled

/-!
# Flowtract.GoogleSql.Tree.Script.Said.Calls — CALL of a procedure that the script makes

What is read for a CALL is a list of statements that give one variable a value each (`callPieces`, `backPieces`): the arguments, the variables of the caller that the body hides, and at the end the values
that come back. Here the condition is stated on these statements as they were read:

* `Handing`, `Hand` — the value of one argument, and the statement that computes it.
* `Copied` — a statement that puts the value of one variable into another.
* `Enters`, `Leaves` — the statements before and after the body, with the names of the tables they use; the parts on names are computed (`entersB`, `leavesB`).
* `call_matched` — with them, the CALL corresponds to these statements around what was read for the body.

An argument whose expression can have neither a value nor an error (a choice of the engine that no page describes) is outside: `Hand.value` asks for it, and `settledB` computes it for expressions without a query. An OUT or INOUT argument of an array type is refused by
the reader for now (`scalarOut`).
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each)
open Control (Flow)

variable {α : Type} {W : World} {S : Meaning → Tables} {P : String → Bool} {rd wr : String → Prop} {Γ Γ' : Scene} {m : Memory} {s : State} {Q : Meaning → Prop}

/-! ## The value of one argument -/

/-- 意味: CALL の引数 `a` の、手続きの始まりの値が、式 `e` の値を型 `t` の変数に入れたものであること。引数が式なら、その式。INOUT の引数に渡した変数なら、その変数を読む式。OUT の引数なら、定数の NULL。
渡した変数の型は、引数の型と同じである。 -/
inductive Handing (Γ : Scene) : Param × Argument → Ty → Expr → Prop
  | value {p e} : p.gives = false → Handing Γ (p, .value e) (p.type.getD e.type) e
  | both {p x t l f} : p.gives = true → p.reads = true → (x, t, l) ∈ Γ.vars → p.type.getD t = t → Fn.variable? f = some x → Handing Γ (p, .variable x) t (.call f t [])
  | back {p x t l s i} : p.gives = true → p.reads = false → (x, t, l) ∈ Γ.vars → p.type.getD t = t → Handing Γ (p, .variable x) t (.lit t .null s i)

theorem Handing.typed {p : Param} {e : Expr} {t : Ty} (h : p.gives = false) (ht : p.type.getD e.type = t) : Handing Γ (p, .value e) t e := ht ▸ .value h

theorem like_var (h : Like W S P wr Γ m s) {x : String} {t : Ty} {l : Core.Conv} (hx : (x, t, l) ∈ Γ.vars) : ∃ y, m.var? x = some y ∧ y.type = t := by
  rw [← h.scope] at hx
  obtain ⟨y, hy, e⟩ := List.mem_map.1 hx
  cases e
  refine ⟨y, ?_, rfl⟩
  have hn : (m.vars.map (·.name)).Nodup := by
    have := h.names; rw [← h.scope, List.map_map] at this; exact this
  unfold Memory.var?
  cases hf : m.vars.find? (·.name = y.name) with
  | none => exact absurd (List.find?_eq_none.1 hf y hy) (by simp)
  | some z =>
    have h1 := List.find?_some hf
    exact congrArg some (nodup_inj (f := fun v : Var => v.name) hn (List.mem_of_find?_eq_some hf) hy (by simpa using h1))

theorem variable_eager {f : Fn} {x : String} (h : f.variable? = some x) : f.name ∉ lazyNames := fun hn => by
  have key : ∀ n ∈ lazyNames, variablePrefix.toList.isPrefixOf n.toList = false := by decide +kernel
  unfold Fn.variable? at h
  rw [key _ hn] at h
  cases h

theorem reads_ev {M : Meaning} {m : Memory} {f : Fn} {t : Ty} {x : String} {y : Var} (hf : f.variable? = some x) (hy : m.var? x = some y) (ht : y.type = t) : W.Eval M m (.call f t []) (.ok y.value) := by
  subst ht
  refine .call (variable_eager hf) .nil ?_
  · simp only [Memory.meaning, Meaning.reading, hf]
    exact .inl ⟨trivial, y.value, by simp [Memory.values, hy], rfl⟩

/-- 題名: 引数の始まりの値は、`Handing` の式の値を、その型の変数に入れたものである -/
theorem Handing.passed {a : Param × Argument} {n : String} {t : Ty} {e : Expr} (h : Handing Γ a t e) : Passed W S P wr Γ a (⟨n, t, fun M m => W.Given M m t .keep e⟩, a.1.name) := by
  intro m s M r hm hr
  cases h with
  | value hg =>
    simp only [World.Passes, hg, Bool.false_eq_true, ↓reduceIte] at hr
    obtain ⟨x, h1, h2⟩ := hr
    refine ⟨x, h1, ?_⟩
    match x, h2 with
    | some (.ok v), h2 => exact h2
    | some (.error _), h2 => exact h2
    | none, h2 => exact h2
  | @both p x _ l f hg hrd hx ht hf =>
    obtain ⟨y, h1, rfl⟩ := like_var hm hx
    simp only [World.Passes, h1, ht, hrd, ↓reduceIte] at hr
    obtain ⟨x, h2, h3⟩ := hr
    refine ⟨x, ⟨some (.ok y.value), reads_ev hf h1 rfl, ?_⟩, ?_⟩
    · show Converts M ((Expr.call f y.type []).coercion y.type) y.type y.type .keep y.value x
      rw [show (Expr.call f y.type []).coercion y.type = .same from coercion_own (.call f y.type [])]
      rwa [sameType, coercion_self] at h2
    · match x, h3 with
      | some (.ok v), h3 => exact h3
      | some (.error _), h3 => exact h3
      | none, h3 => exact h3
  | @back p x _ l sg i hg hrd hx ht =>
    obtain ⟨y, h1, rfl⟩ := like_var hm hx
    simp only [World.Passes, h1, ht, hrd, Bool.false_eq_true, ↓reduceIte] at hr
    obtain ⟨x, ⟨z, h2, rfl⟩, h3⟩ := hr
    refine ⟨some z, ⟨some (.ok none), .lit rfl, ?_⟩, ?_⟩
    · show Converts M ((Expr.lit y.type .null sg i).coercion y.type) y.type y.type .keep none (some z)
      rw [show (Expr.lit y.type .null sg i).coercion y.type = .same from coercion_own (.lit y.type .null sg i)]
      exact ⟨some (.ok none), rfl, z, h2, rfl⟩
    · match z, h3 with
      | .ok v, h3 => exact h3
      | .error _, h3 => exact h3

/-- 意味: 引数 `a` の値が、名前 `h.2` の引数のために、テーブル `h.1.1` に、型 `h.1.2` で入るものとして、`x` を読んだこと。`total` は、引数の値に、値かエラーのどちらかがあること。 -/
structure Hand (W : World) (S : Meaning → Tables) (P : String → Bool) (wr : String → Prop) (Q : Meaning → Prop) (Γ : Scene) (a : Param × Argument) (x : Reading α) (h : (String × Ty) × String) : Prop where
  on : x.on = true
  sees : VarTypes.Sees x.vars Γ
  own : P h.1.1 = true
  name : h.2 = a.1.name
  value : ∃ e e', Handing Γ a h.1.2 e ∧ Assigns h.1.2 .keep e e' ∧ Puts h.1.1 h.1.2 e' x.stmt ∧ ∀ m s M, Like W S P wr Γ m s → Q M → ¬ W.Given M m h.1.2 .keep e none

/-- 題名: 値かエラーのある式の値は、その型の変数に入れるとき、値かエラーを持つ -/
theorem total_given {M : Meaning} {m : Memory} {e : Expr} (h : ∃ r, W.Eval M m e r) : ¬ W.Given M m e.type .keep e none := by
  rintro ⟨x, h1, h2⟩
  match x, h1, h2 with
  | some (.ok w), _, h2 =>
    rw [coercion_own] at h2
    obtain ⟨y, h3, h4⟩ := h2
    cases h3
    obtain ⟨_, _, h5⟩ := h4
    cases h5
  | some (.error _), _, h2 => cases h2
  | none, h1, _ => exact h1 h

/-- 題名: 値かエラーのある式の値は、どの値の変換にも結果があるとき、別の型の変数に入れても、値かエラーを持つ -/
theorem total_cast {M : Meaning} {m : Memory} {t : Ty} {e : Expr} (hc : e.coercion t = .cast) (h : ∃ r, W.Eval M m e r) (hM : ∀ v, ∃ r, M.cast e.type t false v r) : ¬ W.Given M m t .keep e none := by
  rintro ⟨x, h1, h2⟩
  match x, h1, h2 with
  | some (.ok w), _, h2 =>
    rw [hc] at h2
    obtain ⟨y, h3, h4⟩ := h2
    match y, h3, h4 with
    | some (.ok _), _, h4 => obtain ⟨_, _, h5⟩ := h4; cases h5
    | some (.error _), _, h4 => cases h4
    | none, h3, _ => exact h3 (hM w)
  | some (.error _), _, h2 => cases h2
  | none, h1, _ => exact h1 h

/-- 題名: 変数を渡した引数の値には、値かエラーのどちらかがある -/
theorem Handing.total {a : Param × Argument} {t : Ty} {e : Expr} (h : Handing Γ a t e) {n : String} (hn : a.2 = .variable n) : ∀ m s N, Like W S P wr Γ m s → ¬ W.Given N m t .keep e none := by
  intro m s N hm
  cases h with
  | value => cases hn
  | both _ _ hx _ hf => obtain ⟨y, h1, h2⟩ := like_var hm hx; exact total_given ⟨_, reads_ev hf h1 h2⟩
  | back => exact total_given ⟨_, .lit (v := none) rfl⟩

/-- 意味: 読んだ文 `x` が、変数の値を、変えずに別の変数に入れるものであること。 -/
structure Copied (P : String → Bool) (x : Reading α) (c : Copy) : Prop where
  on : x.on = true
  own : P c.dst = true
  type : c.type.sql?.isSome = true ∧ Ty.steady c.type = true
  sees : x.vars c.src = some c.type
  reads : ∃ f : Fn, f.variable? = some c.src ∧ Puts c.dst c.type (.call f c.type []) x.stmt

theorem Copied.copies {Can : List Nat × Reading α → Nat → Meaning → Prop} {a : List Nat × Reading α} {c : Copy} (h : Copied P a.2 c) : Copies P Can (places α) a c := by
  obtain ⟨f, h1, h2⟩ := h.reads
  obtain ⟨b, hb⟩ := h2.assign
  rw [hb] at h2
  obtain ⟨c1, c2, c3⟩ := h2.computes h.type.1
  refine ⟨h.own, h.type, h.sees, b, hb, c1, c2, fun k M _ V T v hv => .inl ⟨[v], [v], rfl, ?_, (c3 _ _).1 _ (.cons (.call (variable_eager h1) .nil ?_) .nil), restAll_same _ _⟩⟩
  · simpa using (congrArg List.length c2).symm
  · simp only [Meaning.reading, h1]
    exact .inl ⟨trivial, v, hv, rfl⟩

theorem Hand.hands (hS : W.Fixed S) (hP : ∀ M n r, P n = true → ¬ S M n r) {Can : List Nat × Reading α → Nat → Meaning → Prop} (hL : ∀ a k M, a.2.on = true → Can a k M → M.Limiting ∧ Q M)
    {a : Param × Argument} {b : List Nat × Reading α} {h : (String × Ty) × String} (hh : Hand W S P wr Q Γ a b.2 h) :
    ∃ v, Hands W S P wr Can (places α) Γ b ⟨h.1.1, h.1.2, v⟩ ∧ Passed W S P wr Γ a (⟨h.1.1, h.1.2, v⟩, h.2) := by
  obtain ⟨e, e', h1, h2, h3, h4⟩ := hh.value
  obtain ⟨d, hd⟩ := h3.assign
  rw [hd] at h3
  obtain ⟨c1, c2, c3⟩ := h3.computes h2.type
  refine ⟨_, hands_given hS hP hh.sees hh.own h2.type h2.steady (fun m s k M hm hM => h4 m s M hm (hL b k M hh.on hM).2) hd c1 c2 c3 fun k M hM => h2.takes (hL b k M hh.on hM).1, ?_⟩
  rw [hh.name]
  exact h1.passed

/-! ## The statement -/

/-- 意味: 手続き `p` の、引数 `args` での CALL の前に読んだ `xs` と `xs'` が、CALL の始まりにすることであること。`xs` は、引数の値を、`hs` のテーブルに入れる。`xs'` は、呼び出した側の変数を取っておき、引数を
本体の名前のテーブルに入れる（`cs`）。`save` は、呼び出した側の変数の値を、本体の間に持つテーブル。 -/
structure Enters (W : World) (S : Meaning → Tables) (P : String → Bool) (wr : String → Prop) (Q : Meaning → Prop) (Γ : Scene) (ps : List (Param × Argument)) (xs xs' : List (Reading α)) (hs : List ((String × Ty) × String)) (cs : List Copy)
    (save : String → String) : Prop where
  hand : Each (fun (a : Param × Argument) (y : Reading α × ((String × Ty) × String)) => Hand W S P wr Q Γ a y.1 y.2) ps (xs.zip hs)
  length : xs.length = hs.length
  names : (hs.map (·.1.1)).Nodup
  fresh : ∀ n ∈ hs.map (·.1.1), n ∉ Γ.vars.map (·.1)
  copy : Each (Copied P) xs' cs
  sound : Sound (Γ.vars.map (fun x => (x.1, x.2.1)) ++ hs.map fun h => (h.1.1, h.1.2)) cs
  given : ∀ h ∈ hs, trace cs h.2 = h.1.1
  own : (∀ h ∈ hs, P h.2 = true) ∧ (hs.map (·.2)).Nodup
  save : ∀ x ∈ Γ.vars, trace cs (save x.1) = x.1

/-- 意味: CALL の後に読んだ `xs` が、取っておいた値を呼び出した側の変数に戻し、OUT と INOUT の引数 `outs` の値を、渡した変数に入れるものであること。渡した変数には、制限が無く、型は、書き込んでも値の形が変わらない。 -/
structure Leaves (P : String → Bool) (Γ Γ' : Scene) (ps : List Param) (args : List Argument) (xs : List (Reading α)) (cs : List Copy) (save : String → String) (outs : List (String × String × Ty)) : Prop where
  gives : givesBack ps args = outs.map fun o => (o.1, o.2.1)
  types : ∀ o ∈ outs, (o.1, o.2.2, .keep) ∈ Γ'.vars ∧ (o.2.1, o.2.2, .keep) ∈ Γ.vars ∧ P o.2.1 = true ∧ ∃ q, o.2.2.sql? = some q ∧ q.storedAsIs = true
  names : (outs.map (·.2.1)).Nodup
  copy : Each (Copied P) xs cs
  sound : Sound (Γ.vars.map (fun x => (save x.1, x.2.1)) ++ outs.map fun o => (o.1, o.2.2)) cs
  old : ∀ x ∈ Γ.vars, x.1 ∉ outs.map (·.2.1) → trace cs x.1 = save x.1
  out : ∀ o ∈ outs, trace cs o.2.1 = o.1

theorem hands_all (hS : W.Fixed S) (hP : ∀ M n r, P n = true → ¬ S M n r) {Can : List Nat × Reading α → Nat → Meaning → Prop} (hL : ∀ a k M, a.2.on = true → Can a k M → M.Limiting ∧ Q M) :
    ∀ {ps : List (Param × Argument)} {as : List (List Nat × Reading α)} {hs : List ((String × Ty) × String)}, as.length = hs.length →
      Each (fun (a : Param × Argument) (y : Reading α × ((String × Ty) × String)) => Hand W S P wr Q Γ a y.1 y.2) ps ((as.map (·.2)).zip hs) →
      ∃ ks : List (Handed × String), ks.map (fun k => ((k.1.table, k.1.type), k.2)) = hs ∧ Each (Hands W S P wr Can (places α) Γ) as (ks.map (·.1)) ∧ Each (Passed W S P wr Γ) ps ks
  | [], [], [], _, _ => ⟨[], rfl, trivial, trivial⟩
  | p :: ps, a :: as, h :: hs, hl, ⟨h1, h2⟩ => by
    obtain ⟨v, h3, h4⟩ := h1.hands hS hP hL
    obtain ⟨ks, rfl, h5, h6⟩ := hands_all hS hP hL (by simpa using hl) h2
    exact ⟨(⟨h.1.1, h.1.2, v⟩, h.2) :: ks, rfl, ⟨h3, h5⟩, ⟨h4, h6⟩⟩
  | [], _ :: _, _ :: _, _, h => h.elim
  | _ :: _, [], [], _, h => h.elim

theorem copied_all {Can : List Nat × Reading α → Nat → Meaning → Prop} : ∀ {as : List (List Nat × Reading α)} {cs : List Copy}, Each (Copied P) (as.map (·.2)) cs → Each (Copies P Can (places α)) as cs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨h1.copies, copied_all h2⟩

theorem on_all : ∀ {as : List (List Nat × Reading α)} {cs : List Copy}, Each (Copied P) (as.map (·.2)) cs → ∀ a ∈ as, a.2.on = true
  | _ :: _, _ :: _, ⟨h1, h2⟩, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h1.on
    · exact on_all h2 a ha

theorem hand_on : ∀ {ps : List (Param × Argument)} {as : List (List Nat × Reading α)} {hs : List ((String × Ty) × String)}, as.length = hs.length →
    Each (fun (a : Param × Argument) (y : Reading α × ((String × Ty) × String)) => Hand W S P wr Q Γ a y.1 y.2) ps ((as.map (·.2)).zip hs) → ∀ a ∈ as, a.2.on = true
  | _ :: _, _ :: _, _ :: _, hl, ⟨h1, h2⟩, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h1.on
    · exact hand_on (by simpa using hl) h2 a ha
  | [], _ :: _, _ :: _, _, h, _, _ => h.elim

theorem Handing.matched {a : Param × Argument} {t : Ty} {e : Expr} (h : Handing Γ a t e) (hg : a.1.gives = true) {n : String} (hn : a.2 = .variable n) : ∃ t l, (n, t, l) ∈ Γ.vars ∧ sameType (a.1.type.getD t) t = .same := by
  cases h with
  | value h => rw [h] at hg; cases hg
  | both _ _ hx ht => cases hn; exact ⟨_, _, hx, by simp only [ht, sameType, coercion_self]⟩
  | back _ _ hx ht => cases hn; exact ⟨_, _, hx, by simp only [ht, sameType, coercion_self]⟩

theorem hand_each : ∀ {ps : List (Param × Argument)} {ys : List (Reading α × ((String × Ty) × String))}, Each (fun (a : Param × Argument) (y : Reading α × ((String × Ty) × String)) => Hand W S P wr Q Γ a y.1 y.2) ps ys →
    ∀ a ∈ ps, ∃ t e, Handing Γ a t e
  | _ :: _, _ :: _, ⟨h1, h2⟩, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · obtain ⟨e, _, h, _⟩ := h1.value; exact ⟨_, e, h⟩
    · exact hand_each h2 a ha

/-- **A CALL, by the statements that were read for it.**

題名: 引数の値を入れ、呼び出した側の変数を取っておき、本体を行い、値を戻すと読んだものは、手続きの CALL に対応する

変数:
* `n` — 手続きの名前
* `p` — 手続き
* `args` — 引数
* `as`、`as'` — 本体の前に読んだ文の場所
* `f` — 本体として読んだもの
* `as''` — 本体の後に読んだ文の場所
* `Γ`、`Γ'` — CALL の前と、本体の終わりに見えるもの -/
theorem call_matched (hS : (W.frozen S).Fixed S) (hP : ∀ M n r, P n = true → ¬ S M n r) {Can : List Nat × Reading α → Nat → Meaning → Prop} (hC : ∀ a j k, a.2.on = true → Can a j (W.meaning j k none))
    (hL : ∀ a k M, a.2.on = true → Can a k M → M.Limiting ∧ Q M) {n : String} {p : Procedure} {args : List Argument} {as as' as'' : List (List Nat × Reading α)} {hs : List ((String × Ty) × String)} {cs cs' : List Copy}
    {save : String → String} {outs : List (String × String × Ty)} {f : Flow (List Nat × Reading α)} (hl : Γ.procs.lookup n = some p) (hd : Γ.depth + 1 < depthLimit) (ha : p.params.length = args.length)
    (hz : Γ.zone = none) (hu : ∀ a ∈ args, a.Uses rd) (he : Enters (W.frozen S) S P wr Q Γ (p.params.zip args) (as.map (·.2)) (as'.map (·.2)) hs cs save)
    (hb : Leaves P Γ Γ' p.params args (as''.map (·.2)) cs' save outs)
    (hp : ∀ C, Matched W S P rd wr Can (places α) { Γ with vars := hs.map fun h => (h.2, h.1.2, .keep), depth := Γ.depth + 1, callers := C } p.body f { Γ' with callers := C })
    (hf : Γ'.funs = Γ.funs) (hg : Γ'.saved = Γ.saved) (hz' : Γ'.zone = none) (hk : ∀ x ∈ Γ.vars, Spares (places α) (save x.1) f) :
    Matched W S P rd wr Can (places α) Γ (.call n args) (Flow.append (Flow.append (as.foldr .stmt .done) (as'.foldr .stmt .done)) (f.append (as''.foldr .stmt .done))) { Γ with procs := Γ'.procs, holds := Γ'.holds } := by
  have len : as.length = hs.length := by simpa using he.length
  obtain ⟨ks, rfl, h1, h2⟩ := hands_all hS hP hL len he.hand
  have now : ∀ {β : Type} {Q : Meaning → Memory → β → Prop} (bs : List (List Nat × Reading α)), (∀ b ∈ bs, b.2.on = true) → (W.frozen S).Timely Γ (fun k M => ∀ b ∈ bs, Can b k M) Q := fun bs h =>
    timely_all (W := W.frozen S) fun j k _ b hb => by rw [hz]; exact hC b j k (h b hb)
  refine .call (hs := ks) hl hd ha hz hu ⟨h1, by simpa [Function.comp_def] using he.names, by simpa [Function.comp_def] using he.fresh, h2, copied_all he.copy, by simpa [Function.comp_def] using he.sound, fun h hh => he.given _ (List.mem_map_of_mem hh),
    ⟨fun h hh => he.own.1 _ (List.mem_map_of_mem hh), by simpa [Function.comp_def] using he.own.2⟩, he.save, now _ fun b hb => (List.mem_append.1 hb).elim (hand_on len he.hand b) (on_all he.copy b)⟩
    ⟨fun a h h' n hn => ?_, hb.gives, hb.types, hb.names, copied_all hb.copy, hb.sound, hb.old, hb.out, now _ (on_all hb.copy)⟩ (fun C => ?_) hf hg hz' hk
  · obtain ⟨t, e, h3⟩ := hand_each he.hand a h
    exact h3.matched h' hn
  · have := hp C
    simpa only [Scene.called, List.map_map, Function.comp_def] using this

/-! ## The check -/

/-- 意味: 式 `e` が、変数 `v` を型 `t` で読む式であること。 -/
def readsVar (v : String) (t : Ty) : Expr → Bool
  | .call f u [] => decide (f.variable? = some v ∧ u = t)
  | _ => false

theorem readsVar_ok {v : String} {t : Ty} {e : Expr} (h : readsVar v t e = true) : ∃ f : Fn, f.variable? = some v ∧ e = .call f t [] := by
  unfold readsVar at h
  split at h
  · obtain ⟨h1, rfl⟩ := of_decide_eq_true h; exact ⟨_, h1, rfl⟩
  · cases h

/-- 意味: 値を返す引数の始まりの値として、式 `e` が、変数 `v` を読む式（`r` が真のとき）か、定数の NULL であること。 -/
def startsB (r : Bool) (v : String) (t : Ty) (e : Expr) : Bool := match r, e with
  | true, e => readsVar v t e
  | false, .lit _ .null _ _ => true
  | false, _ => false

/-- 意味: 引数 `a` のために読んだ `x` が `Hand` の形なら、値を入れるテーブル、型と、引数の名前。引数の式は、引数の型と同じか、文書が暗黙に変換すると述べる型で（`taken`）、`settledB` を通るものだけ。`n` は、式の深さの上限。 -/
def handB (P : String → Bool) (n : Nat) (ok : Fn → List Int → Ty → Nat → Bool) (okc : Ty → Ty → Bool → Bool) (Γ : Scene) (a : Param × Argument) (x : Reading α) : Option ((String × Ty) × String) :=
  if x.on then
    match putsOf x.stmt with
    | some (d, t, e) =>
      if P d = true ∧ t.sql?.isSome = true ∧ Ty.steady t = true ∧ e.type = t then
        match a.2 with
        | .variable v =>
          if a.1.gives = true ∧ a.1.type.getD t = t ∧ (Γ.vars.any fun y => decide (y.1 = v ∧ y.2.1 = t)) = true ∧
              startsB a.1.reads v t e = true then some ((d, t), a.1.name) else none
        | .value e0 => if a.1.gives = false ∧ Expr.same n (taken t e0) e = true ∧ a.1.type.getD e0.type = t ∧ (e0.coercion t = .same ∨ e0.coercion t = .cast) ∧ settledB ok okc (Γ.vars.map fun y => (y.1, y.2.1)) n e = true then some ((d, t), a.1.name) else none
      else none
    | none => none
  else none

theorem handB_ok {n : Nat} {ok : Fn → List Int → Ty → Nat → Bool} {okc : Ty → Ty → Bool → Bool} (hQ : ∀ M, Q M → M.Settles ok okc) {a : Param × Argument} {x : Reading α} {h : (String × Ty) × String} (hh : handB P n ok okc Γ a x = some h) (hv : VarTypes.Sees x.vars Γ) : Hand W S P wr Q Γ a x h := by
  obtain ⟨p, v⟩ := a
  have hn : ∀ {D : List (String × Ty)} {t : Ty} {a : Expr}, settledB ok okc D n (.cast t a false) = true → okc a.type t false = true ∧ settledB ok okc D (n - 1) a = true := by
    intro D t a h
    cases n with
    | zero => cases h
    | succ n => simpa only [settledB, Bool.and_eq_true, Nat.add_sub_cancel] using h
  unfold handB at hh
  split at hh
  · rename_i h0
    split at hh
    · rename_i n t e h1
      split at hh
      · rename_i h2
        obtain ⟨h2, h3, h4, rfl⟩ := h2
        have asg : Assigns e.type .keep e e := ⟨h3, h4, .inl (coercion_own e), taken_keep (coercion_own e)⟩
        dsimp only at hh
        split at hh
        · rename_i v
          split at hh
          · rename_i h5
            cases hh
            obtain ⟨h5, h6, h7, h8⟩ := h5
            obtain ⟨⟨v', t', l⟩, hy, h9⟩ := List.any_eq_true.1 h7
            obtain ⟨h9, h10⟩ := of_decide_eq_true h9
            dsimp only at h9 h10; subst h9 h10
            have hd : Handing Γ (p, .variable v') e.type e := by
              unfold startsB at h8
              split at h8
              · rename_i hr
                obtain ⟨f, h10, h11⟩ := readsVar_ok h8
                have := Handing.both (p := p) h5 hr hy h6 h10
                rwa [← h11] at this
              · rename_i hr; exact .back h5 hr hy h6
              · cases h8
            exact ⟨h0, hv, h2, rfl, e, e, hd, asg, putsOf_ok h1, fun m s M hm _ => hd.total rfl m s M hm⟩
          · cases hh
        · rename_i e0
          split at hh
          · rename_i h5
            cases hh
            obtain ⟨h5, h6, h7, h9, h8⟩ := h5
            have h10 := Expr.same_eq _ _ _ h6
            have h12 : Bounded e.type e0 .keep e := by have := Bounded.keep (u := e.type) (e := e0); rwa [h10] at this
            refine ⟨h0, hv, h2, rfl, e0, e, .typed h5 h7, ⟨h3, h4, h9, h12⟩, putsOf_ok h1, fun m s M hm hM => ?_⟩
            rcases h9 with h9 | h9
            · rw [taken_same h9] at h10
              subst h10
              exact total_given (settledB_ok (hQ M hM) hm h8)
            · have h11 : e = .cast e.type e0 false := by rw [← h10]; unfold taken; rw [ite_eq_left h9]; rfl
              generalize e.type = t at h9 h11
              subst h11
              exact total_cast h9 (settledB_ok (hQ M hM) hm (hn h8).2) fun v => (hQ M hM).cast _ _ _ v (hn h8).1
          · cases hh
      · cases hh
    · cases hh
  · cases hh

/-- 意味: `Copied` の検査。 -/
def copiedB (P : String → Bool) (x : Reading α) : Option Copy :=
  if x.on then
    match putsOf x.stmt with
    | some (n, t, .call f u []) => match f.variable? with
      | some v => if P n = true ∧ t.sql?.isSome = true ∧ Ty.steady t = true ∧ x.vars v = some t ∧ u = t then some ⟨n, v, t⟩ else none
      | none => none
    | _ => none
  else none

theorem copiedB_ok {x : Reading α} {c : Copy} (h : copiedB P x = some c) : Copied P x c := by
  unfold copiedB at h
  split at h
  · rename_i h0
    split at h
    · rename_i h1
      split at h
      · rename_i hv
        split at h
        · rename_i hc
          cases h
          obtain ⟨h2, h3, h4, h5, rfl⟩ := hc
          exact ⟨h0, h2, ⟨h3, h4⟩, h5, _, hv, putsOf_ok h1⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-- 意味: `f` を、2 つの並びの組ごとに計算した結果。長さが違うか、どれかが「なし」なら「なし」。 -/
def pairedB {β γ δ : Type} (f : β → γ → Option δ) : List β → List γ → Option (List δ)
  | [], [] => some []
  | b :: bs, c :: cs => match f b c, pairedB f bs cs with
    | some d, some ds => some (d :: ds)
    | _, _ => none
  | _, _ => none

theorem pairedB_ok {β γ δ : Type} {f : β → γ → Option δ} : ∀ {bs : List β} {cs : List γ} {ds : List δ}, pairedB f bs cs = some ds →
    cs.length = ds.length ∧ Each (fun b (y : γ × δ) => (y.1 ∈ cs) ∧ f b y.1 = some y.2) bs (cs.zip ds)
  | [], [], _, h => by cases h; exact ⟨rfl, trivial⟩
  | b :: bs, c :: cs, _, h => by
    unfold pairedB at h
    split at h
    · rename_i h1 h2
      cases h
      obtain ⟨h3, h4⟩ := pairedB_ok h2
      exact ⟨by simp [h3], ⟨List.mem_cons_self, h1⟩, each_imp (fun _ _ _ _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩) h4⟩
    · cases h
  | [], _ :: _, _, h | _ :: _, [], _, h => by cases h

theorem copiedB_all : ∀ {xs : List (Reading α)} {cs : List Copy}, xs.mapM (copiedB P) = some cs → Each (Copied P) xs cs := fun h =>
  each_imp (fun _ _ _ _ h => copiedB_ok h) (each_mapM.1 h)

/-- 意味: `Sound` の検査。 -/
def soundB : List (String × Ty) → List Copy → Bool
  | _, [] => true
  | D, c :: cs => decide ((c.src, c.type) ∈ D) && soundB ((c.dst, c.type) :: D.filter (·.1 ≠ c.dst)) cs

theorem soundB_ok : ∀ {cs : List Copy} {D : List (String × Ty)}, soundB D cs = true → Sound D cs
  | [], _, _ => trivial
  | _ :: _, _, h => by
    simp only [soundB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, soundB_ok h.2⟩

/-- 意味: `Enters` の検査。通れば、引数の値のテーブルと名前、写す文。 -/
def entersB (P : String → Bool) (n : Nat) (ok : Fn → List Int → Ty → Nat → Bool) (okc : Ty → Ty → Bool → Bool) (Γ : Scene) (ps : List (Param × Argument)) (xs xs' : List (Reading α)) (save : String → String) : Option (List ((String × Ty) × String) × List Copy) :=
  match pairedB (handB P n ok okc Γ) ps xs, xs'.mapM (copiedB P) with
  | some hs, some cs =>
    if (hs.map (·.1.1)).Nodup ∧ (∀ n ∈ hs.map (·.1.1), n ∉ Γ.vars.map (·.1)) ∧ soundB (Γ.vars.map (fun x => (x.1, x.2.1)) ++ hs.map fun h => (h.1.1, h.1.2)) cs = true ∧ (∀ h ∈ hs, trace cs h.2 = h.1.1) ∧
        (∀ h ∈ hs, P h.2 = true) ∧ (hs.map (·.2)).Nodup ∧ ∀ x ∈ Γ.vars.map (·.1), trace cs (save x) = x then some (hs, cs) else none
  | _, _ => none

theorem entersB_ok {n : Nat} {ok : Fn → List Int → Ty → Nat → Bool} {okc : Ty → Ty → Bool → Bool} (hQ : ∀ M, Q M → M.Settles ok okc) {ps : List (Param × Argument)} {xs xs' : List (Reading α)} {save : String → String} {r : List ((String × Ty) × String) × List Copy} (h : entersB P n ok okc Γ ps xs xs' save = some r)
    (hv : ∀ x ∈ xs, VarTypes.Sees x.vars Γ) : Enters W S P wr Q Γ ps xs xs' r.1 r.2 save := by
  unfold entersB at h
  split at h
  · rename_i h1 h2
    split at h
    · rename_i h3
      cases h
      obtain ⟨h3, h4, h5, h6, h7, h8, h9⟩ := h3
      obtain ⟨h10, h11⟩ := pairedB_ok h1
      exact ⟨each_imp (fun _ _ _ _ h => handB_ok hQ h.2 (hv _ h.1)) h11, h10, h3, h4, copiedB_all h2, soundB_ok h5, h6, ⟨h7, h8⟩, fun x hx => h9 _ (List.mem_map_of_mem hx)⟩
    · cases h
  · cases h

/-- 意味: `Leaves` の検査。`outs` は、値を返す引数、受け取る変数と、型。通れば、写す文。 -/
def leavesB (P : String → Bool) (Γ Γ' : Scene) (ps : List Param) (args : List Argument) (xs : List (Reading α)) (save : String → String) (outs : List (String × String × Ty)) : Option (List Copy) :=
  match xs.mapM (copiedB P) with
  | some cs =>
    if givesBack ps args = outs.map (fun o => (o.1, o.2.1)) ∧ (∀ o ∈ outs, (o.1, o.2.2, .keep) ∈ Γ'.vars ∧ (o.2.1, o.2.2, .keep) ∈ Γ.vars ∧ P o.2.1 = true ∧ o.2.2.sql?.any (·.storedAsIs) = true) ∧
        (outs.map (·.2.1)).Nodup ∧ soundB (Γ.vars.map (fun x => (save x.1, x.2.1)) ++ outs.map fun o => (o.1, o.2.2)) cs = true ∧
        (∀ x ∈ Γ.vars.map (·.1), x ∉ outs.map (·.2.1) → trace cs x = save x) ∧ ∀ o ∈ outs, trace cs o.2.1 = o.1 then some cs else none
  | none => none

theorem leavesB_ok {Γ' : Scene} {ps : List Param} {args : List Argument} {xs : List (Reading α)} {save : String → String} {outs : List (String × String × Ty)} {cs : List Copy}
    (h : leavesB P Γ Γ' ps args xs save outs = some cs) : Leaves P Γ Γ' ps args xs cs save outs := by
  unfold leavesB at h
  split at h
  · rename_i h1
    split at h
    · rename_i h2
      cases h
      obtain ⟨h2, h3, h4, h5, h6, h7⟩ := h2
      refine ⟨h2, fun o ho => ?_, h4, copiedB_all h1, soundB_ok h5, fun x hx => h6 _ (List.mem_map_of_mem hx), h7⟩
      obtain ⟨a, b, c, d⟩ := h3 o ho
      exact ⟨a, b, c, by simpa [Option.any_eq_true] using d⟩
    · cases h
  · cases h

end Flowtract.GoogleSql.Tree.Reference
