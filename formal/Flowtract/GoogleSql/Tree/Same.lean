import Flowtract.GoogleSql.Tree.Sim

/-!
# Flowtract.GoogleSql.Tree.Same — a part of a tree may be replaced by one with the same outcomes

The meaning of `Tree.Sem` looks at a part of a tree only through its outcomes, its columns and its type. So if every
part of a scan is replaced by one that permits the same, the scan permits the same (`Expr.Same`, `Scan.Same`). This is
what lets a clause be written with other clauses before the conversion (`Tree.Plain`).

Every theorem goes in one direction; the relations are symmetric, which gives the other.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each)

variable {M : Meaning}

/-- 意味: 式 `a`（場所 `x`）と `a'`（場所 `x'`）が、どの行でも同じ結果を許すこと。型も、定数の種類も、式とは別に計算される部分の失敗も同じ。 -/
structure Expr.Same (M : Meaning) (x x' : Ctx) (a a' : Expr) : Prop where
  type : a.type = a'.type
  part : partOf a = partOf a'
  ev : ∀ o r res, Expr.Ev M x o r a res ↔ Expr.Ev M x' o r a' res
  apart : ∀ o r e, (∃ p, Apart M a p ∧ Expr.Ev M x o r p (.error e)) ↔ ∃ p, Apart M a' p ∧ Expr.Ev M x' o r p (.error e)

/-- 意味: 走査 `s`（場所 `x`）と `s'`（場所 `x'`）が、同じ列を渡し、どの外側の行でも同じ結果を許すこと。 -/
structure Scan.Same (M : Meaning) (x x' : Ctx) (s s' : Scan) : Prop where
  head : s.head = s'.head
  ev : ∀ o res, Scan.Ev M x o s res ↔ Scan.Ev M x' o s' res

theorem Expr.Same.symm {x x' : Ctx} {a a' : Expr} (h : Expr.Same M x x' a a') : Expr.Same M x' x a' a :=
  ⟨h.type.symm, h.part.symm, fun o r res => (h.ev o r res).symm, fun o r e => (h.apart o r e).symm⟩

theorem Scan.Same.symm {x x' : Ctx} {s s' : Scan} (h : Scan.Same M x x' s s') : Scan.Same M x' x s' s :=
  ⟨h.head.symm, fun o res => (h.ev o res).symm⟩

theorem Each.nil {α β : Type} {R : α → β → Prop} : Each R [] [] := trivial

theorem Each.cons {α β : Type} {R : α → β → Prop} {a : α} {b : β} {l : List α} {m : List β} (h : R a b) (t : Each R l m) : Each R (a :: l) (b :: m) := ⟨h, t⟩

theorem Each.ind {α β : Type} {R : α → β → Prop} {P : (l : List α) → (m : List β) → Each R l m → Prop} (nil : P [] [] trivial)
    (cons : ∀ {a b l m} (h : R a b) (t : Each R l m), P l m t → P (a :: l) (b :: m) ⟨h, t⟩) : ∀ {l : List α} {m : List β} (h : Each R l m), P l m h
  | [], [], _ => nil
  | _ :: _, _ :: _, ⟨h, t⟩ => cons h t (Each.ind nil cons t)

theorem Each.symm {α : Type} {R S : α → α → Prop} (h : ∀ a b, R a b → S b a) : ∀ {l m : List α}, Each R l m → Each S m l
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨a, b⟩ => ⟨h _ _ a, Each.symm h b⟩

/-- The same, of what may be missing. -/
def OptSame {α : Type} (R : α → α → Prop) : Option α → Option α → Prop
  | none, none => True
  | some a, some b => R a b
  | _, _ => False

theorem OptSame.symm {α : Type} {R S : α → α → Prop} (h : ∀ a b, R a b → S b a) : ∀ {a b : Option α}, OptSame R a b → OptSame S b a
  | none, none, _ => trivial
  | some _, some _, r => h _ _ r

/-- 意味: 2 つの場所が、同じ表を持ち、WITH の同じ名前が同じ結果を許す問い合わせを指すこと。 -/
def Ctx.Same (M : Meaning) (x x' : Ctx) : Prop :=
  x.tables = x'.tables ∧ ∀ n, match x.withs.lookup n, x'.withs.lookup n with
    | none, none => True
    | some (s, o, y), some (s', o', y') => s.head = s'.head ∧ ∀ res, Scan.Ev M y o s res ↔ Scan.Ev M y' o' s' res
    | _, _ => False

theorem Ctx.Same.symm {x x' : Ctx} (h : Ctx.Same M x x') : Ctx.Same M x' x := by
  refine ⟨h.1.symm, fun n => ?_⟩
  have := h.2 n
  revert this
  cases x.withs.lookup n <;> cases x'.withs.lookup n
  · exact id
  · exact id
  · exact id
  · exact fun h => ⟨h.1.symm, fun res => (h.2 res).symm⟩

theorem Ctx.Same.add {x x' : Ctx} (h : Ctx.Same M x x') (n : String) {s s' : Scan} (hs : Scan.Same M x x' s s') (o : Asn) :
    Ctx.Same M (x.add n s o) (x'.add n s' o) := by
  refine ⟨h.1, fun m => ?_⟩
  by_cases e : m = n
  · subst e
    simp only [Ctx.add, Ctx.withs, List.lookup_cons, beq_self_eq_true]
    exact ⟨hs.head, fun res => hs.ev o res⟩
  · have := h.2 m
    simpa only [Ctx.add, Ctx.withs, List.lookup_cons, beq_eq_false_iff_ne.2 e] using this

/-- Inside a recursion both see the same working table. -/
theorem Ctx.Same.bind {x x' : Ctx} (h : Ctx.Same M x x') (rows : List (List Value)) : Ctx.Same M (x.bind rows) (x'.bind rows) :=
  ⟨congrArg (fun T : Tables => fun n r => if n = Core.workName then r = Except.ok (rows.map fun (v : List Value) (i : Nat) => v[i]?) else T n r) h.1, h.2⟩

/-! ## Lists of expressions -/

/-- 意味: 式 `a` に、場所 `x`、外側の行 `o`、行 `r` で許される結果が、式 `a'` にも、場所 `x'`、外側の行 `o'`、行 `r'` で許されること。 -/
structure Expr.To (M : Meaning) (x : Ctx) (o r : Asn) (x' : Ctx) (o' r' : Asn) (a a' : Expr) : Prop where
  type : a.type = a'.type
  part : partOf a = partOf a'
  ev : ∀ {res}, Expr.Ev M x o r a res → Expr.Ev M x' o' r' a' res
  apart : ∀ {e}, (∃ p, Apart M a p ∧ Expr.Ev M x o r p (.error e)) → ∃ p, Apart M a' p ∧ Expr.Ev M x' o' r' p (.error e)

theorem Expr.Same.to {x x' : Ctx} {a a' : Expr} (h : Expr.Same M x x' a a') (o r : Asn) : Expr.To M x o r x' o r a a' :=
  ⟨h.type, h.part, (h.ev o r _).1, (h.apart o r _).1⟩

section
variable {x x' : Ctx} {o r o' r' : Asn}

theorem valueArgs_to {as as' : List Expr} (h : Each (Expr.To M x o r x' o' r') as as') : Each (Expr.To M x o r x' o' r') (valueArgs as) (valueArgs as') := by
  induction h using Each.ind with
  | nil => trivial
  | cons a _ ih =>
    simp only [valueArgs, List.filter_cons, a.part] at ih ⊢
    split
    · exact ⟨a, ih⟩
    · exact ih

theorem parts_to {as as' : List Expr} (h : Each (Expr.To M x o r x' o' r') as as') : as.filterMap partOf = as'.filterMap partOf := by
  induction h using Each.ind with
  | nil => rfl
  | cons a _ ih => simp only [List.filterMap_cons, a.part, ih]

theorem Each.to_mem {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β}, Each R l l' → ∀ a ∈ l, ∃ b ∈ l', R a b
  | _ :: _, _ :: _, ⟨h, hs⟩, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self .., h⟩
    · obtain ⟨b, hb, hr⟩ := Each.to_mem hs a ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

theorem same_to {as as' : List Expr} (h : Each (Expr.Same M x x') as as') (o r : Asn) : Each (Expr.To M x o r x' o r) as as' := by
  induction h using Each.ind with
  | nil => trivial
  | cons a _ ih => exact ⟨a.to o r, ih⟩

theorem Exprs.Ev.to {as as' : List Expr} {res} (h : Each (Expr.To M x o r x' o' r') as as') (hv : Exprs.Ev M x o r as res) : Exprs.Ev M x' o' r' as' res := by
  induction h using Each.ind generalizing res with
  | nil => cases hv with
    | nil => exact .nil
    | err h _ => cases h
  | cons a e ih => cases hv with
    | cons h1 h2 => exact .cons (a.ev h1) (ih h2)
    | err h1 h2 =>
      obtain ⟨b, hb, hr⟩ := Each.to_mem (Each.cons a e) _ h1
      exact .err hb (hr.ev h2)

theorem Exprs.Ev.same {as as' : List Expr} {res} (h : Each (Expr.Same M x x') as as') (hv : Exprs.Ev M x o r as res) : Exprs.Ev M x' o r as' res :=
  hv.to (same_to h o r)

theorem Operands.Ev.to {as as' : List Expr} {rs} (h : Each (Expr.To M x o r x' o' r') as as') (hv : Operands.Ev M x o r as rs) : Operands.Ev M x' o' r' as' rs := by
  induction h using Each.ind generalizing rs with
  | nil => cases hv; exact .nil
  | cons a _ ih => cases hv with
    | cons h1 h2 => exact .cons (a.ev h1) (ih h2)

theorem FirstNonNull.Ev.to {as as' : List Expr} {res} (h : Each (Expr.To M x o r x' o' r') as as') (hv : FirstNonNull.Ev M x o r as res) :
    FirstNonNull.Ev M x' o' r' as' res := by
  induction h using Each.ind generalizing res with
  | nil => cases hv; exact .nil
  | cons a _ ih => cases hv with
    | found h1 => exact .found (a.ev h1)
    | next h1 h2 => exact .next (a.ev h1) (ih h2)
    | err h1 => exact .err (a.ev h1)

theorem Case.Ev.to : ∀ {as as' : List Expr} {v res}, Each (Expr.To M x o r x' o' r') as as' → Case.Ev M x o r v as res → Case.Ev M x' o' r' v as' res
  | [_], [_], _, _, ⟨a, _⟩, .else h => .else (a.ev h)
  | _ :: _ :: _, _ :: _ :: _, _, _, ⟨a, b, _⟩, .hit h1 h2 h3 => .hit (a.ev h1) h2 (b.ev h3)
  | _ :: _ :: _, _ :: _ :: _, _, _, ⟨a, _, c⟩, .miss h1 h2 h3 => .miss (a.ev h1) h2 (Case.Ev.to c h3)
  | _ :: _ :: _, _ :: _ :: _, _, _, ⟨a, _, _⟩, .err h1 => .err (a.ev h1)
  | _ :: _ :: _, _ :: _ :: _, _, _, ⟨a, _, _⟩, .bad h1 h2 => .bad (a.ev h1) h2

/-! ## Expressions -/

theorem filterMap_to {R : Expr → Expr → Prop} {l l' : List Expr} (h : Each R l l') : ∀ is : List Nat, Each R (is.filterMap fun i : Nat => l[i]?) (is.filterMap fun i : Nat => l'[i]?)
  | [] => trivial
  | i :: is => by
    have ih := filterMap_to h is
    rw [List.filterMap_cons, List.filterMap_cons]
    have key : ∀ {l l' : List Expr}, Each R l l' → ∀ i : Nat, (l[i]? = none ∧ l'[i]? = none) ∨ ∃ a b, l[i]? = some a ∧ l'[i]? = some b ∧ R a b := by
      intro l l' h
      induction h using Each.ind with
      | nil => exact fun _ => .inl ⟨rfl, rfl⟩
      | cons a _ ih => exact fun i => match i with
        | 0 => .inr ⟨_, _, rfl, rfl, a⟩
        | i + 1 => by simpa using ih i
    rcases key h i with ⟨h1, h2⟩ | ⟨a, b, h1, h2, h3⟩
    · simp only [h1, h2]; exact ih
    · simp only [h1, h2]; exact ⟨h3, ih⟩

theorem lit_to (t : Ty) (l : Lit) (e : Bool) (i : Int) : Expr.To M x o r x' o' r' (.lit t l e i) (.lit t l e i) :=
  ⟨rfl, rfl, fun h => by cases h with | lit h => exact .lit h, fun ⟨_, h, _⟩ => by cases h⟩

theorem insideArgs_to {as as' : List Expr} (h : Each (Expr.To M x o r x' o' r') as as') (is : List Nat) :
    Each (Expr.To M x o r x' o' r') (insideArgs is as) (insideArgs is as') := by
  have h1 := filterMap_to (valueArgs_to h) is
  unfold insideArgs
  generalize 0 :: is = js
  induction js with
  | nil => exact h1
  | cons j js ih => exact ⟨lit_to .., ih⟩

theorem apart_to {f : Fn} {t : Ty} {as as' : List Expr} (h : Each (Expr.To M x o r x' o' r') as as')
    (he : ∀ f as as' res, Each (Expr.To M x o r x' o' r') as as' → Expr.Ev M x o r (.call f t as) res → Expr.Ev M x' o' r' (.call f t as') res) {e : Err} :
    (∃ p, Apart M (.call f t as) p ∧ Expr.Ev M x o r p (.error e)) → ∃ p, Apart M (.call f t as') p ∧ Expr.Ev M x' o' r' p (.error e) := by
  rintro ⟨p, h1, h2⟩
  cases h1 with
  | extern h1 => exact ⟨_, .extern h1, he _ _ _ _ h h2⟩
  | inside h1 => exact ⟨_, .inside h1, he _ _ _ _ (insideArgs_to h _) h2⟩
  | call h3 h4 =>
    obtain ⟨b, hb, hr⟩ := Each.to_mem (valueArgs_to h) _ h3
    obtain ⟨p', h5, h6⟩ := hr.apart ⟨p, h4, h2⟩
    exact ⟨p', .call hb h5, h6⟩

theorem call_ev {f : Fn} {t : Ty} {as as' : List Expr} {res} (h : Each (Expr.To M x o r x' o' r') as as')
    (hv : Expr.Ev M x o r (.call f t as) res) : Expr.Ev M x' o' r' (.call f t as') res := by
  have hp := parts_to h
  have hs := valueArgs_to h
  cases hv with
  | call h1 h2 h3 => exact .call h1 (h2.to hs) (hp ▸ h3)
  | callErr h1 h2 => exact .callErr h1 (h2.to hs)
  | callForm h1 h2 h3 => exact .callForm h1 (h2.to hs) (hp ▸ h3)
  | conn h1 h2 h3 => exact .conn h1 (h2.to h) h3
  | connBad h1 h2 h3 h4 => exact .connBad h1 (h2.to h) h3 h4
  | ifTrue h1 h2 h3 => match as', h with
    | [_, _, _], ⟨a, b, _, _⟩ => exact .ifTrue h1 (a.ev h2) (b.ev h3)
  | ifElse h1 h2 h3 h4 => match as', h with
    | [_, _, _], ⟨a, _, c, _⟩ => exact .ifElse h1 (a.ev h2) h3 (c.ev h4)
  | ifErr h1 h2 => match as', h with
    | [_, _, _], ⟨a, _, _, _⟩ => exact .ifErr h1 (a.ev h2)
  | ifBad h1 h2 h3 => match as', h with
    | [_, _, _], ⟨a, _, _, _⟩ => exact .ifBad h1 (a.ev h2) h3
  | first h1 h2 => exact .first h1 (h2.to h)
  | caseNo h1 h2 => exact .caseNo h1 (h2.to h)
  | caseWith h1 h2 h3 => match as', h with
    | _ :: _, ⟨a, as⟩ => exact .caseWith h1 (a.ev h2) (h3.to as)
  | caseErr h1 h2 => match as', h with
    | _ :: _, ⟨a, as⟩ => exact .caseErr h1 (a.ev h2)
  | early h1 h2 h3 h4 =>
    obtain ⟨b, hb, hr⟩ := Each.to_mem hs _ h2
    obtain ⟨p', h5, h6⟩ := hr.apart ⟨_, h3, h4⟩
    exact .early h1 hb h5 h6

theorem call_to (f : Fn) (t : Ty) {as as' : List Expr} (h : Each (Expr.To M x o r x' o' r') as as') : Expr.To M x o r x' o' r' (.call f t as) (.call f t as') :=
  ⟨rfl, rfl, call_ev h, apart_to h fun _ _ _ _ h => call_ev h⟩

theorem cast_to (t : Ty) {a a' : Expr} (s : Bool) (h : Expr.To M x o r x' o' r' a a') : Expr.To M x o r x' o' r' (.cast t a s) (.cast t a' s) := by
  refine ⟨rfl, rfl, fun hv => ?_, ?_⟩
  · cases hv with
    | cast h1 h2 => exact .cast (h.ev h1) (h.type ▸ h2)
    | castErr h1 => exact .castErr (h.ev h1)
  · rintro e ⟨p, h1, h2⟩
    cases h1 with
    | cast h1 => obtain ⟨p', h5, h6⟩ := h.apart ⟨p, h1, h2⟩; exact ⟨p', .cast h5, h6⟩

theorem getField_to (t : Ty) {a a' : Expr} (i : Nat) (h : Expr.To M x o r x' o' r' a a') : Expr.To M x o r x' o' r' (.getField t a i) (.getField t a' i) := by
  refine ⟨rfl, rfl, fun hv => ?_, ?_⟩
  · cases hv with
    | getField h1 h2 => exact .getField (h.ev h1) h2
    | getNull h1 => exact .getNull (h.ev h1)
    | getBad h1 h2 => exact .getBad (h.ev h1) h2
    | getErr h1 => exact .getErr (h.ev h1)
  · rintro e ⟨p, h1, h2⟩
    cases h1 with
    | getField h1 => obtain ⟨p', h5, h6⟩ := h.apart ⟨p, h1, h2⟩; exact ⟨p', .getField h5, h6⟩

theorem withExpr_to (t : Ty) (vs : List (Col × Expr)) (a : Expr) {b b' : Expr} (h : Expr.To M x o r x' o' r' b b') :
    Expr.To M x o r x' o' r' (.withExpr t vs a b) (.withExpr t vs a b') := by
  refine ⟨rfl, rfl, fun hv => ?_, ?_⟩
  · cases hv with
    | withExpr h1 => exact .withExpr (h.ev h1)
  · rintro e ⟨p, h1, h2⟩
    cases h1 with
    | withExpr h1 => obtain ⟨p', h5, h6⟩ := h.apart ⟨p, h1, h2⟩; exact ⟨p', .withExpr h5, h6⟩

theorem makeStruct_to (t : Ty) {as as' : List Expr} (h : Each (Expr.To M x o r x' o' r') as as') : Expr.To M x o r x' o' r' (.makeStruct t as) (.makeStruct t as') := by
  refine ⟨rfl, rfl, fun hv => ?_, ?_⟩
  · cases hv with
    | makeStruct h1 => exact .makeStruct (h1.to h)
    | makeErr h1 => exact .makeErr (h1.to h)
  · rintro e ⟨p, h1, h2⟩
    cases h1 with
    | makeStruct h0 h1 =>
      obtain ⟨b, hb, hr⟩ := Each.to_mem h _ h0
      obtain ⟨p', h5, h6⟩ := hr.apart ⟨p, h1, h2⟩; exact ⟨p', .makeStruct hb h5, h6⟩

/-- Outcomes that go over in both directions. -/
theorem Expr.Same.of_to {a a' : Expr} (h : ∀ o r, Expr.To M x o r x' o r a a') (h' : ∀ o r, Expr.To M x' o r x o r a' a) : Expr.Same M x x' a a' :=
  ⟨(h .empty .empty).type, (h .empty .empty).part, fun o r _ => ⟨(h o r).ev, (h' o r).ev⟩, fun o r _ => ⟨(h o r).apart, (h' o r).apart⟩⟩

/-- Two expressions with the same outcomes in both directions. -/
theorem Expr.Same.of {a a' : Expr} (ht : a.type = a'.type) (hp : partOf a = partOf a')
    (h : ∀ o r res, Expr.Ev M x o r a res → Expr.Ev M x' o r a' res) (h' : ∀ o r res, Expr.Ev M x' o r a' res → Expr.Ev M x o r a res)
    (k : ∀ o r e, (∃ p, Apart M a p ∧ Expr.Ev M x o r p (.error e)) → ∃ p, Apart M a' p ∧ Expr.Ev M x' o r p (.error e))
    (k' : ∀ o r e, (∃ p, Apart M a' p ∧ Expr.Ev M x' o r p (.error e)) → ∃ p, Apart M a p ∧ Expr.Ev M x o r p (.error e)) :
    Expr.Same M x x' a a' := ⟨ht, hp, fun o r res => ⟨h o r res, h' o r res⟩, fun o r e => ⟨k o r e, k' o r e⟩⟩

theorem call_same (f : Fn) (t : Ty) {as as' : List Expr} (h : Each (Expr.Same M x x') as as') : Expr.Same M x x' (.call f t as) (.call f t as') :=
  .of_to (fun o r => call_to f t (same_to h o r)) fun o r => call_to f t (same_to (Each.symm (fun _ _ => Expr.Same.symm) h) o r)

theorem lit_same (t : Ty) (l : Lit) (b : Bool) (i : Int) : Expr.Same M x x' (.lit t l b i) (.lit t l b i) := by
  refine .of rfl rfl ?_ ?_ ?_ ?_
  · rintro o r res ⟨h⟩; exact .lit h
  · rintro o r res ⟨h⟩; exact .lit h
  · rintro o r e ⟨p, h, -⟩; cases h
  · rintro o r e ⟨p, h, -⟩; cases h

theorem col_same (c : Col) (b : Bool) : Expr.Same M x x' (.col c b) (.col c b) := by
  refine .of rfl rfl ?_ ?_ ?_ ?_
  · intro o r res h; cases h with
    | col h => exact .col h
    | outer h => exact .outer h
  · intro o r res h; cases h with
    | col h => exact .col h
    | outer h => exact .outer h
  · rintro o r e ⟨p, h, -⟩; cases h
  · rintro o r e ⟨p, h, -⟩; cases h

theorem cast_same (t : Ty) {a a' : Expr} (s : Bool) (h : Expr.Same M x x' a a') : Expr.Same M x x' (.cast t a s) (.cast t a' s) :=
  .of_to (fun o r => cast_to t s (h.to o r)) fun o r => cast_to t s (h.symm.to o r)

theorem getField_same (t : Ty) {a a' : Expr} (i : Nat) (h : Expr.Same M x x' a a') : Expr.Same M x x' (.getField t a i) (.getField t a' i) :=
  .of_to (fun o r => getField_to t i (h.to o r)) fun o r => getField_to t i (h.symm.to o r)

theorem withExpr_same (t : Ty) (vs : List (Col × Expr)) (a : Expr) {b b' : Expr} (h : Expr.Same M x x' b b') :
    Expr.Same M x x' (.withExpr t vs a b) (.withExpr t vs a b') :=
  .of_to (fun o r => withExpr_to t vs a (h.to o r)) fun o r => withExpr_to t vs a (h.symm.to o r)

theorem makeStruct_same (t : Ty) {as as' : List Expr} (h : Each (Expr.Same M x x') as as') : Expr.Same M x x' (.makeStruct t as) (.makeStruct t as') :=
  .of_to (fun o r => makeStruct_to t (same_to h o r)) fun o r => makeStruct_to t (same_to (Each.symm (fun _ _ => Expr.Same.symm) h) o r)

theorem ids_same {s s' : Scan} (h : Scan.Same M x x' s s') : s.head.ids = s'.head.ids := by rw [h.head]

theorem subquery_same (t : Ty) (k : String) (ps : List (Col × Bool)) {i i' : Option Expr} {s s' : Scan} (hi : OptSame (Expr.Same M x x') i i')
    (hs : Scan.Same M x x' s s') : Expr.Same M x x' (.subquery t k ps i s) (.subquery t k ps i' s') := by
  have key : ∀ {x x' : Ctx} {i i' : Option Expr} {s s' : Scan}, OptSame (Expr.Same M x x') i i' → Scan.Same M x x' s s' →
      ∀ o r res, Expr.Ev M x o r (.subquery t k ps i s) res → Expr.Ev M x' o r (.subquery t k ps i' s') res := by
    intro x x' i i' s s' hi hs o r res hv
    have hh := ids_same hs
    cases hv with
    | «exists» h1 h2 => cases i' with
      | none => exact .exists h1 ((hs.ev ..).1 h2)
      | some _ => exact hi.elim
    | scalarNone h1 h2 => cases i' with
      | none => exact .scalarNone h1 ((hs.ev ..).1 h2)
      | some _ => exact hi.elim
    | scalarOne h1 h2 h3 => cases i' with
      | none => exact .scalarOne h1 ((hs.ev ..).1 h2) (hh ▸ h3)
      | some _ => exact hi.elim
    | scalarMany h1 h2 => cases i' with
      | none => exact .scalarMany h1 ((hs.ev ..).1 h2)
      | some _ => exact hi.elim
    | array h1 h2 h3 => cases i' with
      | none => exact .array h1 ((hs.ev ..).1 h2) (hh ▸ h3)
      | some _ => exact hi.elim
    | arrayMany h1 h2 h3 => cases i' with
      | none => exact .arrayMany h1 ((hs.ev ..).1 h2) h3
      | some _ => exact hi.elim
    | «in» hk h0 h1 h2 h3 => cases i' with
      | some _ => exact .in hk ((Expr.Same.ev hi ..).1 h0) h1 ((hs.ev ..).1 h2) (hh ▸ h3)
      | none => exact hi.elim
    | inNone hk h0 h1 h2 => cases i' with
      | some _ => exact .inNone hk ((Expr.Same.ev hi ..).1 h0) h1 ((hs.ev ..).1 h2)
      | none => exact hi.elim
    | inErr hk h0 => cases i' with
      | some _ => exact .inErr hk ((Expr.Same.ev hi ..).1 h0)
      | none => exact hi.elim
    | subErr h1 h2 => exact .subErr h1 ((hs.ev ..).1 h2)
  have key' : ∀ {x x' : Ctx} {i i' : Option Expr} {s s' : Scan}, OptSame (Expr.Same M x x') i i' → Scan.Same M x x' s s' →
      ∀ o r e, (∃ p, Apart M (.subquery t k ps i s) p ∧ Expr.Ev M x o r p (.error e)) →
      ∃ p, Apart M (.subquery t k ps i' s') p ∧ Expr.Ev M x' o r p (.error e) := by
    rintro x x' i i' s s' hi hs o r e ⟨p, h1, h2⟩
    cases h1 with
    | sub => exact ⟨_, .sub, key hi hs _ _ _ h2⟩
    | operand h0 h1 => cases i' with
      | none => exact hi.elim
      | some _ => obtain ⟨p', h5, h6⟩ := (Expr.Same.apart hi ..).1 ⟨p, h1, h2⟩; exact ⟨p', .operand h0 h5, h6⟩
  have hi' := OptSame.symm (fun _ _ => Expr.Same.symm) hi
  exact .of rfl rfl (key hi hs) (key hi' hs.symm) (key' hi hs) (key' hi' hs.symm)

/-! ## Rows -/

/-- 意味: 列の並びが同じで、式がそれぞれ同じ結果を許すこと。 -/
abbrev ComputedSame (M : Meaning) (x x' : Ctx) : List (Col × Expr) → List (Col × Expr) → Prop :=
  Each fun a b => a.1 = b.1 ∧ Expr.Same M x x' a.2 b.2

theorem ComputedSame.cols {cs cs' : List (Col × Expr)} (h : ComputedSame M x x' cs cs') : cs.map (·.1.id) = cs'.map (·.1.id) := by
  induction h using Each.ind with
  | nil => rfl
  | cons a _ ih => simp only [List.map_cons, a.1, ih]

theorem ComputedSame.exprs {cs cs' : List (Col × Expr)} (h : ComputedSame M x x' cs cs') : Each (Expr.Same M x x') (cs.map (·.2)) (cs'.map (·.2)) := by
  induction h using Each.ind with
  | nil => trivial
  | cons a _ ih => exact ⟨a.2, ih⟩

theorem ComputedSame.symm {cs cs' : List (Col × Expr)} (h : ComputedSame M x x' cs cs') : ComputedSame M x' x cs' cs :=
  Each.symm (fun _ _ h => ⟨h.1.symm, h.2.symm⟩) h

theorem Computed.Ev.same {cs cs' : List (Col × Expr)} (h : ComputedSame M x x' cs cs') : ∀ {l : List Asn} {res}, Computed.Ev M x o cs l res → Computed.Ev M x' o cs' l res
  | _, _, .nil => .nil
  | _, _, .cons h1 h2 => by rw [h.cols]; exact .cons (h1.same h.exprs) (Computed.Ev.same h h2)
  | _, _, .err h1 h2 => .err h1 (h2.same h.exprs)

theorem Keep.Ev.same : ∀ {p p' : Option Expr} {l : List Asn} {res}, OptSame (Expr.Same M x x') p p' → Keep.Ev M x o p l res → Keep.Ev M x' o p' l res
  | none, none, _, _, _, .all => .all
  | some _, some _, _, _, _, .nil => .nil
  | some _, some _, _, _, h, .yes h1 h2 => .yes ((Expr.Same.ev h ..).1 h1) (Keep.Ev.same h h2)
  | some _, some _, _, _, h, .no h1 h2 h3 => .no ((Expr.Same.ev h ..).1 h1) h2 (Keep.Ev.same h h3)
  | some _, some _, _, _, h, .err h1 h2 => .err h1 ((Expr.Same.ev h ..).1 h2)

theorem ArgRows.Ev.same {as as' : List Expr} (h : Each (Expr.Same M x x') as as') : ∀ {l : List Asn} {res}, ArgRows.Ev M x o as l res → ArgRows.Ev M x' o as' l res
  | _, _, .nil => .nil
  | _, _, .cons h1 h2 => .cons (h1.same h) (ArgRows.Ev.same h h2)
  | _, _, .err h1 h2 => .err h1 (h2.same h)

/-- 意味: 集約 `a` に、場所 `x` で許される結果が、集約 `b` に、場所 `x'` で許される結果とちょうど同じであること。 -/
def Agg.Same (M : Meaning) (x x' : Ctx) (a b : Agg) : Prop := ∀ o rows res, Agg.Ev M x o a rows res ↔ Agg.Ev M x' o b rows res

theorem Agg.Same.symm {a b : Agg} (h : Agg.Same M x x' a b) : Agg.Same M x' x b a := fun o rows res => (h o rows res).symm

theorem Agg.Ev.same {a b : Agg} {rows : List Asn} {res} (h : Agg.Same M x x' a b) (hv : Agg.Ev M x o a rows res) : Agg.Ev M x' o b rows res := (h ..).1 hv

/-- Calls that differ in the expressions of the arguments only. -/
theorem agg_same (f : Fn) (t : Ty) {as as' : List Expr} (d : Bool) (n : String) (hv : Option String) (is : List OrderItem) (l : Option Expr) (h : Each (Expr.Same M x x') as as') :
    Agg.Same M x x' (.mk f t as d n hv is l) (.mk f t as' d n hv is l) := by
  have key : ∀ {x x' : Ctx} {as as' : List Expr}, Each (Expr.Same M x x') as as' → ∀ o rows res,
      Agg.Ev M x o (.mk f t as d n hv is l) rows res → Agg.Ev M x' o (.mk f t as' d n hv is l) rows res := by
    intro x x' as as' h o rows res hv
    cases hv with
    | mk h1 h2 => exact .mk (h1.same h) (Each.length h ▸ h2)
    | err h1 => exact .err (h1.same h)
  exact fun o rows res => ⟨key h o rows res, key (Each.symm (fun _ _ => Expr.Same.symm) h) o rows res⟩

abbrev AggsSame (M : Meaning) (x x' : Ctx) : List (Col × Agg) → List (Col × Agg) → Prop :=
  Each fun a b => a.1 = b.1 ∧ Agg.Same M x x' a.2 b.2

theorem AggsSame.cols {cs cs' : List (Col × Agg)} (h : AggsSame M x x' cs cs') : cs.map (·.1.id) = cs'.map (·.1.id) := by
  induction h using Each.ind with
  | nil => rfl
  | cons a _ ih => simp only [List.map_cons, a.1, ih]

theorem AggsSame.symm {cs cs' : List (Col × Agg)} (h : AggsSame M x x' cs cs') : AggsSame M x' x cs' cs :=
  Each.symm (fun _ _ h => ⟨h.1.symm, h.2.symm⟩) h

theorem Aggs.Ev.same {as as' : List (Col × Agg)} {rows : List Asn} {res} (h : AggsSame M x x' as as') (hv : Aggs.Ev M x o as rows res) : Aggs.Ev M x' o as' rows res := by
  induction h using Each.ind generalizing res with
  | nil => cases hv with
    | nil => exact .nil
    | err h _ => cases h
  | @cons a b _ _ hab e ih => cases hv with
    | cons h1 h2 => exact .cons (h1.same hab.2) (ih h2)
    | err h1 h2 =>
      obtain ⟨⟨c', b'⟩, hb, hr⟩ := Each.to_mem (show AggsSame M x x' (a :: _) (b :: _) from ⟨hab, e⟩) _ h1
      exact .err hb (h2.same hr.2)

theorem Groups.Ev.same {cs : List ColId} {as as' : List (Col × Agg)} {rows : List (Asn × List Value)} (h : AggsSame M x x' as as') : ∀ {ks : List (List Value)} {res},
    Groups.Ev M x o cs as rows ks res → Groups.Ev M x' o cs as' rows ks res
  | _, _, .nil => .nil
  | _, _, .cons h1 h2 => by rw [h.cols]; exact .cons (h1.same h) (Groups.Ev.same h h2)
  | _, _, .err h1 h2 => .err h1 (h2.same h)

/-- 意味: 引数の式だけが違う、同じ窓関数の呼び出し。 -/
def Win.Same (M : Meaning) (x x' : Ctx) : Win → Win → Prop
  | .mk f t as d n fr, b => ∃ as', b = .mk f t as' d n fr ∧ Each (Expr.Same M x x') as as'

theorem Win.Same.symm : ∀ {a b : Win}, Win.Same M x x' a b → Win.Same M x' x b a
  | .mk .., _, ⟨_, rfl, h⟩ => ⟨_, rfl, Each.symm (fun _ _ => Expr.Same.symm) h⟩

theorem Win.Ev.same {is : List OrderItem} : ∀ {a b : Win} {part : List Asn} {res}, Win.Same M x x' a b → Win.Ev M x o is a part res → Win.Ev M x' o is b part res
  | .mk .., _, _, _, ⟨_, rfl, h⟩, hv => by
    cases hv with
    | whole h1 h2 => exact .whole (h1.same h) h2
    | place h1 h2 h3 h4 => exact .place (h1.same h) h2 h3 h4
    | placeErr h1 h2 h3 h4 h5 => exact .placeErr (h1.same h) h2 h3 h4 h5
    | frame h1 h2 h3 h4 => exact .frame (h1.same h) h2 h3 h4
    | frameErr h1 h2 h3 h4 h5 h6 => exact .frameErr (h1.same h) h2 h3 h4 h5 h6
    | err h1 => exact .err (h1.same h)

theorem Parts.Ev.same {is : List OrderItem} {c : Col} {f f' : Win} (h : Win.Same M x x' f f') : ∀ {ps : List (List Asn)} {res},
    Parts.Ev M x o is (c, f) ps res → Parts.Ev M x' o is (c, f') ps res
  | _, _, .nil => .nil
  | _, _, .cons h1 h2 => .cons (h1.same h) (Parts.Ev.same h h2)
  | _, _, .err h1 h2 => .err h1 (h2.same h)

abbrev WinsSame (M : Meaning) (x x' : Ctx) : List (Col × Win) → List (Col × Win) → Prop :=
  Each fun a b => a.1 = b.1 ∧ Win.Same M x x' a.2 b.2

/-- 意味: 引数の式だけが違う、同じ区画と順序の窓関数の組。 -/
def WinGroup.Same (M : Meaning) (x x' : Ctx) : WinGroup → WinGroup → Prop
  | .mk p is fs, .mk p' is' fs' => p = p' ∧ is = is' ∧ WinsSame M x x' fs fs'

theorem WinGroup.Same.symm : ∀ {a b : WinGroup}, WinGroup.Same M x x' a b → WinGroup.Same M x' x b a
  | .mk .., .mk .., ⟨h1, h2, h⟩ => ⟨h1.symm, h2.symm, Each.symm (fun _ _ h => ⟨h.1.symm, h.2.symm⟩) h⟩

theorem Each.app {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β} {m : List α} {m' : List β}, Each R l l' → Each R m m' → Each R (l ++ m) (l' ++ m')
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, _, _, ⟨a, b⟩, h => ⟨a, Each.app b h⟩

theorem flat_same {gs gs' : List WinGroup} (h : Each (WinGroup.Same M x x') gs gs') :
    Each (fun a b => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.1 = b.2.2.1 ∧ Win.Same M x x' a.2.2.2 b.2.2.2) (gs.flatMap WinGroup.flat) (gs'.flatMap WinGroup.flat) := by
  induction h using Each.ind with
  | nil => trivial
  | @cons a b _ _ hab _ ih =>
    obtain ⟨p, is, fs⟩ := a; obtain ⟨p', is', fs'⟩ := b
    obtain ⟨rfl, rfl, h⟩ := hab
    refine Each.app ?_ ih
    exact Each.map_left.1 (Each.map_right.1 (Each.mono (fun _ _ h => ⟨rfl, rfl, h.1, h.2⟩) h))

theorem Wins.Ev.same {ws ws' : List (List (Col × Bool) × List OrderItem × Col × Win)}
    (h : Each (fun a b => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.1 = b.2.2.1 ∧ Win.Same M x x' a.2.2.2 b.2.2.2) ws ws') {l : List Asn} {res}
    (hv : Wins.Ev M x o ws l res) : Wins.Ev M x' o ws' l res := by
  induction h using Each.ind generalizing l with
  | nil => cases hv; exact .nil
  | @cons a b _ _ hab _ ih =>
    obtain ⟨p, is, c, f⟩ := a; obtain ⟨p', is', c', f'⟩ := b
    obtain ⟨h1, h2, h3, h⟩ := hab
    dsimp only at h1 h2 h3 h; subst h1 h2 h3
    cases hv with
    | cons h1 h2 h3 => exact .cons h1 (h2.same h) (ih h3)
    | err h1 h2 => exact .err h1 (h2.same h)

theorem Unnest.Ev.same {a a' : Expr} {cs : List ColId} {on on' : Option Expr} {out : Bool} (h : Expr.Same M x x' a a') (hc : OptSame (Expr.Same M x x') on on') :
    ∀ {l : List Asn} {res}, Unnest.Ev M x o a cs on out l res → Unnest.Ev M x' o a' cs on' out l res
  | _, _, .nil => .nil
  | _, _, .cons h1 h2 h3 => .cons ((h.ev ..).1 h1) (h2.same hc) (Unnest.Ev.same h hc h3)
  | _, _, .err h1 h2 => .err h1 ((h.ev ..).1 h2)
  | _, _, .onErr h1 h2 h3 => .onErr h1 ((h.ev ..).1 h2) (h3.same hc)

theorem OnEach.Ev.alike : ∀ {on on' : Option Expr} {a : Asn} {rs : List Asn} {res}, OptSame (Expr.Same M x x') on on' → OnEach.Ev M x o on a rs res → OnEach.Ev M x' o on' a rs res
  | none, none, _, _, _, _, .cross => .cross
  | some _, some _, _, _, _, _, .nil => .nil
  | some _, some _, _, _, _, h, .cons h1 h2 => .cons ((Expr.Same.ev h ..).1 h1) (OnEach.Ev.alike h h2)
  | some _, some _, _, _, _, h, .err h1 h2 => .err h1 ((Expr.Same.ev h ..).1 h2)

theorem Pairs.Ev.same {on on' : Option Expr} {k : Bool} {n : Asn} (h : OptSame (Expr.Same M x x') on on') : ∀ {ls rs : List Asn} {res},
    Pairs.Ev M x o on k n ls rs res → Pairs.Ev M x' o on' k n ls rs res
  | _, _, _, .nil => .nil
  | _, _, _, .cons h1 h2 => .cons (h1.alike h) (Pairs.Ev.same h h2)
  | _, _, _, .err h1 h2 => .err h1 (h2.alike h)

/-! ## Inputs -/

abbrev InputsSame (M : Meaning) (x x' : Ctx) : List (Scan × List Col) → List (Scan × List Col) → Prop :=
  Each fun a b => Scan.Same M x x' a.1 b.1 ∧ a.2 = b.2

theorem Inputs.Ev.same {is is' : List (Scan × List Col)} {res} (h : InputsSame M x x' is is') (hv : Inputs.Ev M x o is res) : Inputs.Ev M x' o is' res := by
  induction h using Each.ind generalizing res with
  | nil => cases hv with
    | nil => exact .nil
    | err h _ => cases h
  | @cons a b _ _ hab e ih =>
    cases hv with
    | cons h1 h2 h3 =>
      obtain ⟨s', cs'⟩ := b
      obtain ⟨h, rfl⟩ := hab
      exact .cons ((h.ev ..).1 h1) h2 (ih h3)
    | err h1 h2 =>
      obtain ⟨⟨s', cs'⟩, hb, hr⟩ := Each.to_mem (show InputsSame M x x' (a :: _) (b :: _) from ⟨hab, e⟩) _ h1
      exact .err hb ((hr.1.ev ..).1 h2)

/-- 意味: 式や問い合わせだけが違う、同じ形の引数。 -/
def TvfArg.Same (M : Meaning) (x x' : Ctx) : TvfArg → TvfArg → Prop
  | .scalar a, .scalar b => Expr.Same M x x' a b
  | .relation s cs, .relation s' cs' => Scan.Same M x x' s s' ∧ cs = cs'
  | .model n i, .model m j => n = m ∧ i = j
  | _, _ => False

theorem TvfArg.Same.symm : ∀ {a b : TvfArg}, TvfArg.Same M x x' a b → TvfArg.Same M x' x b a
  | .scalar _, .scalar _, h => Expr.Same.symm h
  | .relation .., .relation .., h => ⟨h.1.symm, h.2.symm⟩
  | .model .., .model .., h => ⟨h.1.symm, h.2.symm⟩

theorem TvfArgs.Ev.same {as as' : List TvfArg} {res} (h : Each (TvfArg.Same M x x') as as') (hv : TvfArgs.Ev M x o as res) : TvfArgs.Ev M x' o as' res := by
  have fails : ∀ {as as' : List TvfArg} {e : Err}, Each (TvfArg.Same M x x') as as' →
      ((∃ a, .scalar a ∈ as ∧ Expr.Ev M x o .empty a (.error e)) ∨ ∃ s cs, .relation s cs ∈ as ∧ Scan.Ev M x o s (.error e)) → TvfArgs.Ev M x' o as' (.error e) := by
    rintro as as' e h (⟨a, h1, h2⟩ | ⟨s, cs, h1, h2⟩)
    · obtain ⟨b, hb, hr⟩ := Each.to_mem h _ h1
      cases b with
      | scalar b => exact .scalarErr hb ((Expr.Same.ev hr ..).1 h2)
      | _ => exact hr.elim
    · obtain ⟨b, hb, hr⟩ := Each.to_mem h _ h1
      cases b with
      | relation b _ => exact .relationErr hb ((hr.1.ev ..).1 h2)
      | _ => exact hr.elim
  induction h using Each.ind generalizing res with
  | nil => cases hv with
    | nil => exact .nil
    | scalarErr h _ => cases h
    | relationErr h _ => cases h
  | @cons a b _ _ hab e ih =>
    cases hv with
    | scalar h1 h2 => cases b with
      | scalar b => exact .scalar ((Expr.Same.ev hab ..).1 h1) (ih h2)
      | _ => exact hab.elim
    | relation h1 h2 h3 h4 => cases b with
      | relation b _ => obtain ⟨h, rfl⟩ := hab; exact .relation ((h.ev ..).1 h1) h2 h3 (ih h4)
      | _ => exact hab.elim
    | model h1 => cases b with
      | model b _ => obtain ⟨rfl, rfl⟩ := hab; exact .model (ih h1)
      | _ => exact hab.elim
    | scalarErr h1 h2 => exact fails (Each.cons hab e) (.inl ⟨_, h1, h2⟩)
    | relationErr h1 h2 => exact fails (Each.cons hab e) (.inr ⟨_, _, h1, h2⟩)

theorem InputOf.Ev.same : ∀ {i i' : Option Scan} {res}, OptSame (Scan.Same M x x') i i' → InputOf.Ev M x o i res → InputOf.Ev M x' o i' res
  | Option.none, Option.none, _, _, .none => .none
  | Option.some _, Option.some _, _, h, .some h1 => .some ((Scan.Same.ev h ..).1 h1)

/-! ## Scans -/

/-- Two scans of the same columns, each permitting what the other permits. -/
theorem Scan.Same.of {s s' : Scan} (hh : s.head = s'.head) (h : ∀ o res, Scan.Ev M x o s res → Scan.Ev M x' o s' res)
    (h' : ∀ o res, Scan.Ev M x' o s' res → Scan.Ev M x o s res) : Scan.Same M x x' s s' := ⟨hh, fun o res => ⟨h o res, h' o res⟩⟩

theorem ComputedSame.nil_iff {cs cs' : List (Col × Expr)} (h : ComputedSame M x x' cs cs') : cs = [] ↔ cs' = [] := by
  cases cs <;> cases cs' <;> first | exact h.elim | simp

theorem InputsSame.symm {is is' : List (Scan × List Col)} (h : InputsSame M x x' is is') : InputsSame M x' x is' is :=
  Each.symm (fun _ _ h => ⟨h.1.symm, h.2.symm⟩) h

end

section
variable {x x' : Ctx}

theorem singleRow_same (h : Head)  (hx : x.tables = x'.tables) :
    Scan.Same M x x' (.singleRow h) (.singleRow h) := by
  have key : ∀ {x x' : Ctx}, (x.tables = x'.tables) →
      ∀ o res, Scan.Ev M x o (.singleRow h) res → Scan.Ev M x' o (.singleRow h) res := by
    intro x x' hx o res hv
    cases hv with
    | singleRow => exact .singleRow
    | input hm _ => cases hm
  exact .of rfl (key hx) (key hx.symm)

theorem table_same (h : Head) (n a : String) (is : List Nat)  (hx : x.tables = x'.tables) :
    Scan.Same M x x' (.table h n a is) (.table h n a is) := by
  have key : ∀ {x x' : Ctx}, (x.tables = x'.tables) →
      ∀ o res, Scan.Ev M x o (.table h n a is) res → Scan.Ev M x' o (.table h n a is) res := by
    intro x x' hx o res hv
    cases hv with
    | table h1 h2 h3 => exact .table (hx ▸ h1) h2 h3
    | tableErr h1 => exact .tableErr (hx ▸ h1)
    | input hm _ => cases hm
  exact .of rfl (key hx) (key hx.symm)

theorem filter_same (h : Head) {i i' : Scan} {p p' : Expr} (hi : Scan.Same M x x' i i') (hp : Expr.Same M x x' p p') :
    Scan.Same M x x' (.filter h i p) (.filter h i' p') := by
  have key : ∀ {x x' : Ctx} {i i' : Scan} {p p' : Expr}, (Scan.Same M x x' i i') → (Expr.Same M x x' p p') →
      ∀ o res, Scan.Ev M x o (.filter h i p) res → Scan.Ev M x' o (.filter h i' p') res := by
    intro x x' i i' p p' hi hp o res hv
    cases hv with
    | filter h1 h2 h3 => exact .filter ((hi.ev ..).1 h1) (Keep.Ev.same (p := some p) (p' := some p') hp h2) h3
    | filterErr h1 h2 => exact .filterErr ((hi.ev ..).1 h1) (Keep.Ev.same (p := some p) (p' := some p') hp h2)
    | input hm h1 => cases List.mem_singleton.1 hm; exact .input (List.mem_singleton_self _) ((hi.ev ..).1 h1)
  exact .of rfl (key hi hp) (key hi.symm hp.symm)

theorem project_same (h : Head) {i i' : Scan} {cs cs' : List (Col × Expr)} (hi : Scan.Same M x x' i i') (hc : ComputedSame M x x' cs cs') :
    Scan.Same M x x' (.project h cs i) (.project h cs' i') := by
  have key : ∀ {x x' : Ctx} {i i' : Scan} {cs cs' : List (Col × Expr)}, (Scan.Same M x x' i i') → (ComputedSame M x x' cs cs') →
      ∀ o res, Scan.Ev M x o (.project h cs i) res → Scan.Ev M x' o (.project h cs' i') res := by
    intro x x' i i' cs cs' hi hc o res hv
    cases hv with
    | project h1 h2 h3 => exact .project ((hi.ev ..).1 h1) (h2.same hc) h3
    | projectErr h1 h2 => exact .projectErr ((hi.ev ..).1 h1) (h2.same hc)
    | input hm h1 => cases List.mem_singleton.1 hm; exact .input (List.mem_singleton_self _) ((hi.ev ..).1 h1)
  exact .of rfl (key hi hc) (key hi.symm hc.symm)

theorem joined_same (h : Head) (k : String) (u : Bool) {l l' r r' : Scan} {on on' : Option Expr} (hl : Scan.Same M x x' l l') (hr : Scan.Same M x x' r r') (hc : OptSame (Expr.Same M x x') on on') :
    Scan.Same M x x' (.join h k l r on u) (.join h k l' r' on' u) := by
  have key : ∀ {x x' : Ctx} {l l' r r' : Scan} {on on' : Option Expr}, (Scan.Same M x x' l l') → (Scan.Same M x x' r r') → (OptSame (Expr.Same M x x') on on') →
      ∀ o res, Scan.Ev M x o (.join h k l r on u) res → Scan.Ev M x' o (.join h k l' r' on' u) res := by
    intro x x' l l' r r' on on' hl hr hc o res hv
    cases hv with
    | join h0 h1 h2 h3 h4 => exact .join h0 ((hl.ev ..).1 h1) ((hr.ev ..).1 h2) (hr.head ▸ h3.same hc) (hl.head ▸ h4)
    | joinErr h1 h2 h3 => exact .joinErr ((hl.ev ..).1 h1) ((hr.ev ..).1 h2) (hr.head ▸ h3.same hc)
    | input hm h1 =>
      rcases List.mem_cons.1 hm with rfl | hm
      · exact .input (List.mem_cons_self ..) ((hl.ev ..).1 h1)
      · cases List.mem_singleton.1 hm; exact .input (List.mem_cons_of_mem _ (List.mem_singleton_self _)) ((hr.ev ..).1 h1)
  exact .of rfl (key hl hr hc) (key hl.symm hr.symm (hc.symm fun _ _ => Expr.Same.symm))

theorem aggregate_same (h : Head) {i i' : Scan} {ks ks' : List (Col × Expr)} {as as' : List (Col × Agg)} (hi : Scan.Same M x x' i i') (hk : ComputedSame M x x' ks ks') (ha : AggsSame M x x' as as') :
    Scan.Same M x x' (.aggregate h i ks as) (.aggregate h i' ks' as') := by
  have key : ∀ {x x' : Ctx} {i i' : Scan} {ks ks' : List (Col × Expr)} {as as' : List (Col × Agg)}, (Scan.Same M x x' i i') → (ComputedSame M x x' ks ks') → (AggsSame M x x' as as') →
      ∀ o res, Scan.Ev M x o (.aggregate h i ks as) res → Scan.Ev M x' o (.aggregate h i' ks' as') res := by
    intro x x' i i' ks ks' as as' hi hk ha o res hv
    cases hv with
    | aggregate h1 h2 h3 h4 h5 =>
      simp only [hk.nil_iff] at h3
      exact .aggregate ((hi.ev ..).1 h1) (h2.same hk.exprs) h3 (hk.cols ▸ h4.same ha) h5
    | keyErr h1 h2 => exact .keyErr ((hi.ev ..).1 h1) (h2.same hk.exprs)
    | aggErr h1 h2 h3 h4 =>
      simp only [hk.nil_iff] at h3
      exact .aggErr ((hi.ev ..).1 h1) (h2.same hk.exprs) h3 (hk.cols ▸ h4.same ha)
    | input hm h1 => cases List.mem_singleton.1 hm; exact .input (List.mem_singleton_self _) ((hi.ev ..).1 h1)
  exact .of rfl (key hi hk ha) (key hi.symm hk.symm ha.symm)

theorem keyed_same (h : Head) (s : Scan) {b b' : Scan} (hb : Scan.Same M x x' b b') :
    Scan.Same M x x' (.keyed h s b) (.keyed h s b') := by
  have key : ∀ {x x' : Ctx} {b b' : Scan}, (Scan.Same M x x' b b') →
      ∀ o res, Scan.Ev M x o (.keyed h s b) res → Scan.Ev M x' o (.keyed h s b') res := by
    intro x x' b b' hb o res hv
    cases hv with
    | keyed h1 h2 => exact .keyed ((hb.ev ..).1 h1) h2
    | keyedErr h1 => exact .keyedErr ((hb.ev ..).1 h1)
    | input hm _ => cases hm
  exact .of rfl (key hb) (key hb.symm)

theorem grouping_same (h : Head) (i : Scan) (ks : List (Col × Expr)) (as : List (Col × Agg)) (gs : List GroupingSet) (cs : List (Col × Col)) {b b' : Scan} (hb : Scan.Same M x x' b b') :
    Scan.Same M x x' (.grouping h i ks as gs cs b) (.grouping h i ks as gs cs b') := by
  have key : ∀ {x x' : Ctx} {b b' : Scan}, (Scan.Same M x x' b b') →
      ∀ o res, Scan.Ev M x o (.grouping h i ks as gs cs b) res → Scan.Ev M x' o (.grouping h i ks as gs cs b') res := by
    intro x x' b b' hb o res hv
    cases hv with
    | grouping h1 h2 => exact .grouping ((hb.ev ..).1 h1) h2
    | groupingErr h1 => exact .groupingErr ((hb.ev ..).1 h1)
    | input hm _ => cases hm
  exact .of rfl (key hb) (key hb.symm)

theorem analytic_same (h : Head) {i i' : Scan} {gs gs' : List WinGroup} (hi : Scan.Same M x x' i i') (hg : Each (WinGroup.Same M x x') gs gs') :
    Scan.Same M x x' (.analytic h i gs) (.analytic h i' gs') := by
  have key : ∀ {x x' : Ctx} {i i' : Scan} {gs gs' : List WinGroup}, (Scan.Same M x x' i i') → (Each (WinGroup.Same M x x') gs gs') →
      ∀ o res, Scan.Ev M x o (.analytic h i gs) res → Scan.Ev M x' o (.analytic h i' gs') res := by
    intro x x' i i' gs gs' hi hg o res hv
    cases hv with
    | analytic h1 h2 h3 => exact .analytic ((hi.ev ..).1 h1) (h2.same (flat_same hg)) h3
    | analyticErr h1 h2 => exact .analyticErr ((hi.ev ..).1 h1) (h2.same (flat_same hg))
    | input hm h1 => cases List.mem_singleton.1 hm; exact .input (List.mem_singleton_self _) ((hi.ev ..).1 h1)
  exact .of rfl (key hi hg) (key hi.symm (Each.symm (fun _ _ => WinGroup.Same.symm) hg))

theorem setOp_same (h : Head) (k : String) {is is' : List (Scan × List Col)} (hi : InputsSame M x x' is is') :
    Scan.Same M x x' (.setOp h k is) (.setOp h k is') := by
  have key : ∀ {x x' : Ctx} {is is' : List (Scan × List Col)}, (InputsSame M x x' is is') →
      ∀ o res, Scan.Ev M x o (.setOp h k is) res → Scan.Ev M x' o (.setOp h k is') res := by
    intro x x' is is' hi o res hv
    cases hv with
    | unionAll h1 h2 => exact .unionAll (h1.same hi) h2
    | unionDistinct h1 h2 h3 => exact .unionDistinct (h1.same hi) h2 h3
    | setRows h1 h2 h3 =>
      refine .setRows (h1.trans (Each.length hi)) (fun j i vs h4 h5 => ?_) h3
      obtain ⟨i', h6, h7⟩ := Each.get (Each.flip hi) h4
      exact (h2 j i' vs h6 h5).same (show InputsSame M x x' [i'] [i] from ⟨h7, trivial⟩)
    | unionErr h1 => exact .unionErr (h1.same hi)
    | input hm _ => cases hm
  exact .of rfl (key hi) (key (InputsSame.symm hi))

theorem array_same (h : Head) (es : List Col) (off : Option Col) (out : Bool) {i i' : Option Scan} {as as' : List Expr} {on on' : Option Expr} (hi : OptSame (Scan.Same M x x') i i') (ha : Each (Expr.Same M x x') as as') (hc : OptSame (Expr.Same M x x') on on') :
    Scan.Same M x x' (.array h i as es off on out) (.array h i' as' es off on' out) := by
  have key : ∀ {x x' : Ctx} {i i' : Option Scan} {as as' : List Expr} {on on' : Option Expr}, (OptSame (Scan.Same M x x') i i') → (Each (Expr.Same M x x') as as') → (OptSame (Expr.Same M x x') on on') →
      ∀ o res, Scan.Ev M x o (.array h i as es off on out) res → Scan.Ev M x' o (.array h i' as' es off on' out) res := by
    intro x x' i i' as as' on on' hi ha hc o res hv
    cases hv with
    | array h1 h2 h3 => match as', ha with
      | [_], ⟨ha, _⟩ => exact .array (h1.same hi) (h2.same ha hc) h3
    | arrayErr h1 h2 => match as', ha with
      | [_], ⟨ha, _⟩ => exact .arrayErr (h1.same hi) (h2.same ha hc)
    | input hm h1 => cases i with
      | none => cases hm
      | some i => cases i' with
        | none => exact hi.elim
        | some i' => cases List.mem_singleton.1 hm; exact .input (List.mem_singleton_self _) ((Scan.Same.ev hi ..).1 h1)
  exact .of rfl (key hi ha hc) (key (hi.symm fun _ _ => Scan.Same.symm) (Each.symm (fun _ _ => Expr.Same.symm) ha) (hc.symm fun _ _ => Expr.Same.symm))

theorem withs_same (h : Head) {es es' : List (String × Scan)} {q q' : Scan} (hq : ∀ o, Scan.Same M (x.addAll o es) (x'.addAll o es') q q') :
    Scan.Same M x x' (.withs h es q) (.withs h es' q') := by
  have key : ∀ {x x' : Ctx} {es es' : List (String × Scan)} {q q' : Scan}, (∀ o, Scan.Same M (x.addAll o es) (x'.addAll o es') q q') →
      ∀ o res, Scan.Ev M x o (.withs h es q) res → Scan.Ev M x' o (.withs h es' q') res := by
    intro x x' es es' q q' hq o res hv
    cases hv with
    | withs h1 h2 => exact .withs (((hq o).ev ..).1 h1) h2
    | withsErr h1 => exact .withsErr (((hq o).ev ..).1 h1)
    | input hm _ => cases hm
  exact .of rfl (key hq) (key fun o => (hq o).symm)

theorem withRef_same (h : Head) (n : String)  (hx : Ctx.Same M x x') :
    Scan.Same M x x' (.withRef h n) (.withRef h n) := by
  have key : ∀ {x x' : Ctx}, (Ctx.Same M x x') →
      ∀ o res, Scan.Ev M x o (.withRef h n) res → Scan.Ev M x' o (.withRef h n) res := by
    intro x x' hx o res hv
    cases hv with
    | withRef h1 h2 h3 h4 =>
      have hn := hx.2 n
      rw [h1] at hn
      cases h5 : x'.withs.lookup n with
      | none => rw [h5] at hn; exact hn.elim
      | some y => rw [h5] at hn; exact .withRef h5 ((hn.2 _).1 h2) (hn.1 ▸ h3) h4
    | withErr h1 h2 =>
      have hn := hx.2 n
      rw [h1] at hn
      cases h5 : x'.withs.lookup n with
      | none => rw [h5] at hn; exact hn.elim
      | some y => rw [h5] at hn; exact .withErr h5 ((hn.2 _).1 h2)
    | input hm _ => cases hm
  exact .of rfl (key hx) (key hx.symm)

theorem Rounds.Ev.same {x x' : Ctx} {o : Asn} {st st' : List (Scan × List Col)} (hs : ∀ rows, InputsSame M (x.bind rows) (x'.bind rows) st st') {f : Nat}
    {seen new : List (List Value)} {res} (h : Rounds.Ev M x o st f seen new res) : Rounds.Ev M x' o st' f seen new res := by
  match h with
  | .done => exact .done
  | .next hn h1 h2 => exact .next hn (h1.same (hs _)) (h2.same hs)
  | .err hn h1 => exact .err hn (h1.same (hs _))
  | .limit hn hf => exact .limit hn hf

theorem recursive_same (h : Head) {b b' st st' : List (Scan × List Col)} (hb : InputsSame M x x' b b')
    (hs : ∀ rows, InputsSame M (x.bind rows) (x'.bind rows) st st') : Scan.Same M x x' (.recursive h b st) (.recursive h b' st') := by
  have key : ∀ {x x' : Ctx} {b b' st st' : List (Scan × List Col)}, InputsSame M x x' b b' → (∀ rows, InputsSame M (x.bind rows) (x'.bind rows) st st') →
      ∀ o res, Scan.Ev M x o (.recursive h b st) res → Scan.Ev M x' o (.recursive h b' st') res := by
    intro x x' b b' st st' hb hs o res hv
    cases hv with
    | recursive h1 h2 h3 => exact .recursive (h1.same hb) (h2.same hs) h3
    | recursiveBaseErr h1 => exact .recursiveBaseErr (h1.same hb)
    | recursiveErr h1 h2 => exact .recursiveErr (h1.same hb) (h2.same hs)
    | input hm _ => cases hm
  exact .of rfl (key hb hs) (key (InputsSame.symm hb) fun rows => InputsSame.symm (hs rows))

theorem recursiveRef_same (h : Head) (hx : x.tables = x'.tables) : Scan.Same M x x' (.recursiveRef h) (.recursiveRef h) := by
  have ht := table_same (M := M) h Core.workName "" (List.range h.all.length) hx
  refine .of rfl (fun o res hv => ?_) fun o res hv => ?_ <;> cases hv with
    | recursiveRef h1 => first | exact .recursiveRef ((ht.ev ..).1 h1) | exact .recursiveRef ((ht.ev ..).2 h1)
    | input hm _ => cases hm

theorem tvf_same (h : Head) (n a : String) (rs : List Kept) (out : List (String × Ty)) (is : List Nat) (sig : Sig) {as as' : List TvfArg} (ha : Each (TvfArg.Same M x x') as as') :
    Scan.Same M x x' (.tvf h n a rs out as is sig) (.tvf h n a rs out as' is sig) := by
  have key : ∀ {x x' : Ctx} {as as' : List TvfArg}, (Each (TvfArg.Same M x x') as as') →
      ∀ o res, Scan.Ev M x o (.tvf h n a rs out as is sig) res → Scan.Ev M x' o (.tvf h n a rs out as' is sig) res := by
    intro x x' as as' ha o res hv
    cases hv with
    | tvf h1 h2 h3 h4 h5 => exact .tvf (h1.same ha) h2 h3 h4 h5
    | tvfErr h1 h2 => exact .tvfErr (h1.same ha) h2
    | tvfArgErr h1 => exact .tvfArgErr (h1.same ha)
    | input hm _ => cases hm
  exact .of rfl (key ha) (key (Each.symm (fun _ _ => TvfArg.Same.symm) ha))

/-! ## PIVOT, UNPIVOT, TABLESAMPLE -/

/-- 意味: 引数の式だけが違う、同じ集約関数の呼び出し。 -/
def Agg.Alike (M : Meaning) (x x' : Ctx) : Agg → Agg → Prop
  | .mk f t as d n h o l, b => ∃ as', b = .mk f t as' d n h o l ∧ Each (Expr.Same M x x') as as'

theorem Agg.Alike.symm : ∀ {a b : Agg}, Agg.Alike M x x' a b → Agg.Alike M x' x b a
  | .mk .., _, ⟨_, rfl, h⟩ => ⟨_, rfl, Each.symm (fun _ _ => Expr.Same.symm) h⟩

theorem each_at {α : Type} {R : α → α → Prop} : ∀ {l l' : List α} (n : Nat), Each R l l' → OptSame R l[n]? l'[n]?
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, 0, h => h.1
  | _ :: _, _ :: _, n + 1, h => each_at n h.2

theorem each_cut {α : Type} {R : α → α → Prop} : ∀ {l l' : List α} (n : Nat), Each R l l' → Each R (l.take n) (l'.take n) ∧ Each R (l.drop n) (l'.drop n)
  | [], [], n, _ => by simp [Each]
  | _ :: _, _ :: _, 0, h => ⟨trivial, h⟩
  | _ :: _, _ :: _, n + 1, h => ⟨⟨h.1, (each_cut n h.2).1⟩, (each_cut n h.2).2⟩

theorem whereSame_same {t t' v v' : Expr} (ht : Expr.Same M x x' t t') (hv : Expr.Same M x x' v v') : ∀ {a a' : Agg}, Agg.Alike M x x' a a' →
    OptSame (Agg.Same M x x') (a.whereSame t v) (a'.whereSame t' v')
  | .mk f ty as d n none is l, _, ⟨as', rfl, h⟩ => by
    have hl := Each.length h
    refine agg_same (M := M) f ty d n (some "WHERE") is l ?_
    rw [← hl]
    exact Each.app (each_cut _ h).1 ⟨call_same _ _ ⟨ht, hv, trivial⟩, (each_cut _ h).2⟩
  | .mk _ _ _ _ _ (some _) _ _, _, ⟨_, rfl, _⟩ => trivial

theorem pivotAggs_same {calls calls' : List Agg} {t t' : Expr} {vs vs' : List Expr} (hc : Each (Agg.Alike M x x') calls calls') (ht : Expr.Same M x x' t t')
    (hv : Each (Expr.Same M x x') vs vs') : ∀ cs : List (Col × Int × Int), OptSame (AggsSame M x x') (pivotAggs calls t vs cs) (pivotAggs calls' t' vs' cs)
  | [] => trivial
  | (c, i, j) :: cs => by
    have ih := pivotAggs_same hc ht hv cs
    unfold pivotAggs at ih ⊢
    have h1 := each_at i.toNat hc
    have h2 := each_at j.toNat hv
    simp only [List.mapM_cons]
    revert h1 h2
    cases calls[i.toNat]? <;> cases calls'[i.toNat]? <;> intro h1 h2 <;> first | exact h1.elim | trivial | skip
    revert h2
    cases vs[j.toNat]? <;> cases vs'[j.toNat]? <;> intro h2 <;> first | exact h2.elim | skip
    · simp [OptSame]
    · rename_i a a' v v'
      have h3 := whereSame_same ht h2 h1
      simp only [Option.bind_eq_bind, Option.bind_some]
      revert h3
      cases a.whereSame t v <;> cases a'.whereSame t' v' <;> intro h3 <;> first | exact h3.elim | trivial | skip
      revert ih
      simp only [Option.bind_some, Option.bind_eq_bind]
      generalize (List.mapM _ cs : Option (List (Col × Agg))) = u
      generalize (List.mapM _ cs : Option (List (Col × Agg))) = u'
      cases u <;> cases u' <;> intro ih <;> first | exact ih.elim | trivial | exact ⟨⟨rfl, h3⟩, ih⟩

theorem pivot_same (h : Head) {i i' : Scan} {ks ks' : List (Col × Expr)} {calls calls' : List Agg} {t t' : Expr} {vs vs' : List Expr} (cs : List (Col × Int × Int))
    (hi : Scan.Same M x x' i i') (hk : ComputedSame M x x' ks ks') (hc : Each (Agg.Alike M x x') calls calls') (ht : Expr.Same M x x' t t')
    (hv : Each (Expr.Same M x x') vs vs') : Scan.Same M x x' (.pivot h i ks calls t vs cs) (.pivot h i' ks' calls' t' vs' cs) := by
  have key : ∀ {x x' : Ctx} {i i' : Scan} {ks ks' : List (Col × Expr)} {calls calls' : List Agg} {t t' : Expr} {vs vs' : List Expr},
      Scan.Same M x x' i i' → ComputedSame M x x' ks ks' → Each (Agg.Alike M x x') calls calls' → Expr.Same M x x' t t' → Each (Expr.Same M x x') vs vs' →
      ∀ o res, Scan.Ev M x o (.pivot h i ks calls t vs cs) res → Scan.Ev M x' o (.pivot h i' ks' calls' t' vs' cs) res := by
    intro x x' i i' ks ks' calls calls' t t' vs vs' hi hk hc ht hv o res hp
    cases hp with
    | pivot h1 h2 =>
      have := pivotAggs_same hc ht hv cs
      rw [h1] at this
      cases e : pivotAggs calls' t' vs' cs with
      | none => rw [e] at this; exact this.elim
      | some as => rw [e] at this; exact .pivot e (((aggregate_same h hi hk this).ev ..).1 h2)
    | input hm _ => cases hm
  exact .of rfl (key hi hk hc ht hv) (key hi.symm hk.symm (Each.symm (fun _ _ => Agg.Alike.symm) hc) ht.symm (Each.symm (fun _ _ => Expr.Same.symm) hv))

theorem passedOn_same {i i' : Scan} {ps ps' : List (Col × Expr)} (hi : Scan.Same M x x' i i') (hp : ComputedSame M x x' ps ps') :
    Scan.Same M x x' (passedOn i ps) (passedOn i' ps') := by
  have e : ps.map (·.1) = ps'.map (·.1) := by
    clear hi
    induction hp using Each.ind with
    | nil => rfl
    | cons a _ ih => simp only [List.map_cons, a.1, ih]
  unfold passedOn
  rw [← hi.head, ← e]
  exact project_same _ hi hp

theorem unpivot_same (h : Head) {i i' : Scan} {ps ps' : List (Col × Expr)} (vs : List Col) (c : Col) (ls : List Expr) (as : List (List Col)) (n : Bool)
    (hi : Scan.Same M x x' i i') (hp : ComputedSame M x x' ps ps') : Scan.Same M x x' (.unpivot h i vs c ls as ps n) (.unpivot h i' vs c ls as ps' n) := by
  have key : ∀ {x x' : Ctx} {i i' : Scan} {ps ps' : List (Col × Expr)}, Scan.Same M x x' i i' → ComputedSame M x x' ps ps' →
      ∀ o res, Scan.Ev M x o (.unpivot h i vs c ls as ps n) res → Scan.Ev M x' o (.unpivot h i' vs c ls as ps' n) res := by
    intro x x' i i' ps ps' hi hp o res hv
    cases hv with
    | unpivot h1 h2 h3 h4 h5 h6 => exact .unpivot h1 h2 h3 (((passedOn_same hi hp).ev ..).1 h4) h5 h6
    | unpivotErr h1 => exact .unpivotErr (((passedOn_same hi hp).ev ..).1 h1)
    | input hm _ => cases hm
  exact .of rfl (key hi hp) (key hi.symm hp.symm)

theorem sample_same (h : Head) {i i' : Scan} (m : String) (z : Expr) (u : String) (hi : Scan.Same M x x' i i') :
    Scan.Same M x x' (.sample h i m z u) (.sample h i' m z u) := by
  have key : ∀ {x x' : Ctx} {i i' : Scan}, Scan.Same M x x' i i' →
      ∀ o res, Scan.Ev M x o (.sample h i m z u) res → Scan.Ev M x' o (.sample h i' m z u) res := by
    intro x x' i i' hi o res hv
    cases hv with
    | sample h1 h2 h3 => exact .sample ((hi.ev ..).1 h1) h2 h3
    | sampleErr h1 => exact .sampleErr ((hi.ev ..).1 h1)
    | input hm _ => cases hm
  exact .of rfl (key hi) (key hi.symm)

theorem orderBy_same (h : Head) (is : List OrderItem) {i i' : Scan} (hi : Scan.Same M x x' i i') :
    Scan.Same M x x' (.orderBy h i is) (.orderBy h i' is) := by
  have key : ∀ {x x' : Ctx} {i i' : Scan}, (Scan.Same M x x' i i') →
      ∀ o res, Scan.Ev M x o (.orderBy h i is) res → Scan.Ev M x' o (.orderBy h i' is) res := by
    intro x x' i i' hi o res hv
    cases hv with
    | orderBy h1 h2 h3 => exact .orderBy ((hi.ev ..).1 h1) h2 h3
    | input hm h1 => cases List.mem_singleton.1 hm; exact .input (List.mem_singleton_self _) ((hi.ev ..).1 h1)
  exact .of rfl (key hi) (key hi.symm)

theorem limit_same (h : Head) (c d : Option Expr) {i i' : Scan} (hi : Scan.Same M x x' i i') :
    Scan.Same M x x' (.limit h i c d) (.limit h i' c d) := by
  have key : ∀ {x x' : Ctx} {i i' : Scan}, (Scan.Same M x x' i i') →
      ∀ o res, Scan.Ev M x o (.limit h i c d) res → Scan.Ev M x' o (.limit h i' c d) res := by
    intro x x' i i' hi o res hv
    cases hv with
    | limit h1 h2 h3 h4 => exact .limit ((hi.ev ..).1 h1) h2 h3 h4
    | input hm h1 => cases List.mem_singleton.1 hm; exact .input (List.mem_singleton_self _) ((hi.ev ..).1 h1)
  exact .of rfl (key hi) (key hi.symm)

end

end Flowtract.GoogleSql.Tree
