import Flowtract.Reading.Logic

/-!
# Flowtract.Reading.Term — the check that a reading leads back to its proposition

A reading is shown only if the structure read back from its characters (`understand`, proved
unique) and turned into a term with the dictionary of the catalog is *the same proposition*
as the original. This module states what "the same" means and gives the check that decides
it, with its soundness theorem:

* `Term` is a first-order copy of a Lean term, as much of it as the comparison needs:
  constants with their universe levels, bound variables by de Bruijn index, applications with
  every argument marked as written (explicit) or not, the three binders, literals,
  projections, and three kinds of *gaps* that only the term rebuilt from a text has (a part
  shown in Lean's notation together with the term Lean reads from its characters at that
  place, a proof the text does not write, something not understood).
* `Corresponds O p a b` (an inductive relation, written down rule by rule and independent of
  any function) says that the term `b` rebuilt from the text corresponds to the original `a`:
  the same constants with the same universe levels at the same places, the same bound
  variables (so the same binding structure), the same binders (∀, `fun`, `let`) with the same
  types of their variables (the range of a ∀ or an ∃, the premise of an implication, the type
  of a `fun` or a `let`), the same written arguments, the same branches of a case
  distinction; a part shown in Lean's notation is the very term Lean reads from its
  characters, and its characters have no elision mark (`leafWhole`). Only where Lean itself
  does not write anything — arguments Lean infers and the matching function of a `match` —
  and for proofs may the two differ, and there the agreement is a question put to Lean
  (`Judge`). Nothing corresponds to a gap of the original or to something not copied
  (`corresponds_gapfree`).
* `check` is the executable comparison the catalog generator runs on every reading. It is a
  pure definition of the specification; the generator runs it as it is.
* `check_sound`: when `check` finds no difference and Lean answered yes to every question
  `check` put, the two terms correspond. `written_eq`: corresponding terms agree in everything
  that is written — their `written` forms, which drop exactly the parts Lean infers, are
  equal; the types of the variables of every binder are part of the written form.
  `written_resolved` says the same where the rebuilt term shows parts in Lean's notation, with
  each part replaced by the term Lean read from it, and `corresponds_determined` draws the
  consequence: two propositions that correspond to the same rebuilt term — so to the same
  characters — have the same written form. `readback_sound` puts the check together with the
  uniqueness of the reading back.

What stays trusted (and why the front end of the generator need not be proved):
`check` is given the original and the term rebuilt from the logic that was read from the
characters; it uses nothing the front end made. A part shown in Lean's notation is read back
from its characters by Lean's elaborator at its place in the rebuilt term, without looking at
the original. A mistake of the front end therefore either makes the comparison fail — and the
reading is not shown — or it does not matter. Trusted are: that `Term` is a faithful copy of
the two Lean terms and that the questions are answered about the parts at their places
(`Generator/Reading/Export.lean`); the elaboration of a logic into a term with the dictionary
(`Generator/Reading/Back.lean`), which *defines* what the words of the text stand for — a
reading is compared with the proposition through this meaning, and whether the words say it
in Japanese is for people; Lean's elaborator, which defines what the characters of a part in
Lean's notation stand for; and Lean's answers to the questions of `Judge`.
-/

namespace Flowtract.Reading

/-- 意味: `match` を実現する関数（照合関数）の形。固定の引数の数、調べる値の数、枝の数。 -/
structure MatchShape where
  params : Nat
  discrs : Nat
  alts : Nat
  deriving DecidableEq, Repr

/-- The number of arguments after the motive: the values looked at and the branches. -/
def MatchShape.rest (m : MatchShape) : Nat := m.discrs + m.alts

mutual
/-- 意味: 照合のための、Lean の項の写し。束縛された変数は、内側から数えた番号で表す。 -/
inductive Term where
  | bvar (i : Nat)
  /-- 定数。宇宙のレベル（正規化した文字列）と、照合関数ならその形。 -/
  | const (name : String) (levels : List String) (shape : Option MatchShape)
  | sort (level : String)
  | natLit (n : Nat)
  | strLit (s : String)
  /-- 関数と、その引数の並び。引数ごとに、Lean で書かれる（明示の）引数かどうかを持つ。 -/
  | app (fn : Term) (args : Args)
  /-- ∀（含意を含む）。束縛の型と本体。 -/
  | pi (ty body : Term)
  | lam (ty body : Term)
  | letE (ty val body : Term)
  | proj (struct : String) (idx : Nat) (e : Term)
  /-- 組み立てた項だけにある: 読み下しが Lean の表記のまま示した部分。その文字と、その文字を
  Lean がその場所で読んだ項（読めなければ `unknown`）。 -/
  | leaf (text : String) (read : Term)
  /-- 組み立てた項だけにある: 文に書かれない証明（その命題）。 -/
  | proof (ty : Term)
  /-- 写せなかった部分。何とも対応しない。 -/
  | unknown (what : String)
/-- 意味: 引数の並び。`written` は、Lean で書かれる（明示の）引数であること。 -/
inductive Args where
  | nil
  | cons (written : Bool) (t : Term) (rest : Args)
end

deriving instance DecidableEq for Term

instance : Inhabited Term := ⟨.unknown ""⟩

def Args.length : Args → Nat
  | .nil => 0
  | .cons _ _ r => r.length + 1

def Args.take : Nat → Args → Args
  | 0, _ => .nil
  | _, .nil => .nil
  | n + 1, .cons w t r => .cons w t (r.take n)

def Args.drop : Nat → Args → Args
  | 0, as => as
  | _, .nil => .nil
  | n + 1, .cons _ _ r => r.drop n

theorem Args.sizeOf_drop_le : ∀ (n : Nat) (as : Args), sizeOf (as.drop n) ≤ sizeOf as
  | 0, _ => Nat.le_refl _
  | _ + 1, .nil => Nat.le_refl _
  | n + 1, .cons w t r => by
    show sizeOf (r.drop n) ≤ sizeOf (Args.cons w t r)
    have := Args.sizeOf_drop_le n r
    simp only [Args.cons.sizeOf_spec]
    omega

/-- Whether a term is a constant. -/
def Term.isConst : Term → Bool
  | .const .. => true
  | _ => false

/-- The function of a `match` with its name and levels. -/
def Term.asMatch : Term → Option (String × List String × MatchShape)
  | .const c us (some m) => some (c, us, m)
  | _ => none

theorem Term.asMatch_eq {f : Term} {c : String} {us : List String} {m : MatchShape}
    (h : f.asMatch = some (c, us, m)) : f = .const c us (some m) := by
  cases f <;> simp [Term.asMatch] at h
  next s => cases s <;> simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; rfl

mutual
/-- Whether a term contains no gap: no part in Lean's notation, no unwritten proof, nothing
unknown. Every copy of an original proposition is plain. -/
def Term.plain : Term → Bool
  | .leaf _ _ | .proof _ | .unknown _ => false
  | .app f as => f.plain && as.plain
  | .pi t x | .lam t x => t.plain && x.plain
  | .letE t v x => t.plain && v.plain && x.plain
  | .proj _ _ e => e.plain
  | _ => true
def Args.plain : Args → Bool
  | .nil => true
  | .cons _ t r => t.plain && r.plain
end

mutual
/-- Whether a term contains a part in Lean's notation. -/
def Term.leafy : Term → Bool
  | .leaf _ _ => true
  | .proof t => t.leafy
  | .app f as => f.leafy || as.leafy
  | .pi t x | .lam t x => t.leafy || x.leafy
  | .letE t v x => t.leafy || v.leafy || x.leafy
  | .proj _ _ e => e.leafy
  | _ => false
def Args.leafy : Args → Bool
  | .nil => false
  | .cons _ t r => t.leafy || r.leafy
end

mutual
/-- Whether a term contains nothing that could not be copied (`unknown`). A part in Lean's
notation and an unwritten proof are allowed. -/
def Term.known : Term → Bool
  | .unknown _ => false
  | .proof t => t.known
  | .app f as => f.known && as.known
  | .pi t x | .lam t x => t.known && x.known
  | .letE t v x => t.known && v.known && x.known
  | .proj _ _ e => e.known
  | _ => true
def Args.known : Args → Bool
  | .nil => true
  | .cons _ t r => t.known && r.known
end

mutual
/-- A term without gaps has nothing unknown. -/
theorem Term.known_of_plain : ∀ {t : Term}, t.plain = true → t.known = true
  | .bvar _, _ | .const .., _ | .sort _, _ | .natLit _, _ | .strLit _, _ => rfl
  | .leaf _ _, h | .proof _, h | .unknown _, h => by simp [Term.plain] at h
  | .app f as, h => by
    simp only [Term.plain, Bool.and_eq_true] at h
    simp [Term.known, Term.known_of_plain h.1, Args.known_of_plain h.2]
  | .pi t x, h | .lam t x, h => by
    simp only [Term.plain, Bool.and_eq_true] at h
    simp [Term.known, Term.known_of_plain h.1, Term.known_of_plain h.2]
  | .letE t v x, h => by
    simp only [Term.plain, Bool.and_eq_true] at h
    simp [Term.known, Term.known_of_plain h.1.1, Term.known_of_plain h.1.2, Term.known_of_plain h.2]
  | .proj _ _ e, h => by
    simp only [Term.plain] at h
    simp [Term.known, Term.known_of_plain h]
theorem Args.known_of_plain : ∀ {as : Args}, as.plain = true → as.known = true
  | .nil, _ => rfl
  | .cons _ t r, h => by
    simp only [Args.plain, Bool.and_eq_true] at h
    simp [Args.known, Term.known_of_plain h.1, Args.known_of_plain h.2]
end

theorem Args.plain_split : ∀ (n : Nat) (as : Args),
    as.plain = ((as.take n).plain && (as.drop n).plain)
  | 0, as => by cases as <;> simp [Args.take, Args.drop, Args.plain]
  | _ + 1, .nil => by simp [Args.take, Args.drop, Args.plain]
  | n + 1, .cons w t r => by
    simp only [Args.take, Args.drop, Args.plain, Args.plain_split n r, Bool.and_assoc]

theorem Args.known_split : ∀ (n : Nat) (as : Args),
    as.known = ((as.take n).known && (as.drop n).known)
  | 0, as => by cases as <;> simp [Args.take, Args.drop, Args.known]
  | _ + 1, .nil => by simp [Args.take, Args.drop, Args.known]
  | n + 1, .cons w t r => by
    simp only [Args.take, Args.drop, Args.known, Args.known_split n r, Bool.and_assoc]

/-- 意味: Lean の原文で示す部分の文字列に、Lean の表示器が省略の印として書く `⋯` が無いこと。
表示器は、深い部分、証明、手順の上限を超えた部分などを書かずに `⋯` と書く。それを含む文字列
は元の部分のすべてを示さないので、原文の部分として示さない。 -/
def leafWhole (s : String) : Bool := !s.toList.contains '⋯'

/-! ## What Lean is asked -/

/-- 意味: 照合で、Lean に判断を任せる問い。場所は、元の命題の中の位置（内側が先頭）。 -/
inductive Ask where
  /-- 書かれない部分（推論される引数、束縛の型）が、Lean にとって同じであること。 -/
  | same (at_ : List Nat) (a b : Term)
  /-- 2 つの照合関数が、固定の引数と合わせて、同じ関数であること。 -/
  | sameMatch (at_ : List Nat) (a b : Term)
  /-- 元の命題のこの部分が、この命題の証明であること。 -/
  | proves (at_ : List Nat) (a ty : Term)
  deriving Inhabited

/-- 意味: Lean の答え（信頼するもの）。照合器の健全性は、これを前提にして述べる。 -/
structure Judge where
  same : Term → Term → Prop
  sameMatch : Term → Term → Prop
  proves : Term → Term → Prop

def Ask.Holds (O : Judge) : Ask → Prop
  | .same _ a b => O.same a b
  | .sameMatch _ a b => O.sameMatch a b
  | .proves _ a ty => O.proves a ty

/-! ## Correspondence -/

mutual
/-- 意味: **組み立てた項 `b` が、元の命題 `a` に対応すること。** `p` は元の命題の中の位置。
同じ場所に同じ定数、同じ束縛された変数（したがって同じ束縛の関係）、同じ種類の束縛（∀、
`fun`、`let`）、同じ束縛の型（∀ の範囲とならばの前提、∃ の範囲を含む `fun` の束縛の型、`let`
の型）、同じ書かれた引数、同じ場合分けの枝がある。Lean の表記のまま示した部分は、その文字を
Lean がその場所で読んだ項が、元の部分とまったく同じ項である。違ってよいのは、Lean が書かない
部分（推論される引数、照合関数）と証明だけで、そこでは Lean の判断（`Judge`）による。元の命題に
写せなかった部分（`unknown`）や空きがあれば、何とも対応しない（`corresponds_gapfree`）。 -/
inductive Corresponds (O : Judge) : List Nat → Term → Term → Prop where
  /-- Lean の表記のまま示した部分: その文字に省略の印が無く、その文字を Lean がその場所で読んだ
  項が、元のその部分そのものである。 -/
  | leaf {p a s} : leafWhole s = true → a.plain = true → Corresponds O p a (.leaf s a)
  | proof {p a ty} : a.plain = true → ty.known = true → O.proves a ty → Corresponds O p a (.proof ty)
  | bvar {p i} : Corresponds O p (.bvar i) (.bvar i)
  | const {p c us s} : Corresponds O p (.const c us s) (.const c us s)
  | sort {p u} : Corresponds O p (.sort u) (.sort u)
  | natLit {p n} : Corresponds O p (.natLit n) (.natLit n)
  | strLit {p s} : Corresponds O p (.strLit s) (.strLit s)
  | proj {p s i e} : e.plain = true → Corresponds O p (.proj s i e) (.proj s i e)
  /-- ∀（含意を含む）: 束縛の型（∀ の範囲、ならばの前提）と本体が、どちらも対応する。 -/
  | pi {p t x t' x'} : Corresponds O (0 :: p) t t' → Corresponds O (1 :: p) x x' →
      Corresponds O p (.pi t x) (.pi t' x')
  /-- `fun`（∃ の本体を含む）: 束縛の型（∃ の範囲）と本体が、どちらも対応する。 -/
  | lam {p t x t' x'} : Corresponds O (0 :: p) t t' → Corresponds O (1 :: p) x x' →
      Corresponds O p (.lam t x) (.lam t' x')
  /-- `let`: 型、値、本体が、どれも対応する。 -/
  | letE {p t v x t' v' x'} : Corresponds O (0 :: p) t t' → Corresponds O (1 :: p) v v' →
      Corresponds O (2 :: p) x x' → Corresponds O p (.letE t v x) (.letE t' v' x')
  /-- 適用: 関数が対応し、引数が順に対応する。 -/
  | app {p f as f' bs} : Corresponds O (0 :: p) f f' → ArgsCorrespond O p 1 as bs →
      Corresponds O p (.app f as) (.app f' bs)
  /-- 名前の違う 2 つの照合関数: 調べる値と枝の数が同じで、Lean にとって同じ関数であり、
  調べる値と枝が順に対応する。 -/
  | matchRename {p c us m as c' us' m' bs} : c ≠ c' → m.discrs = m'.discrs → m.alts = m'.alts →
      as.length = m.params + 1 + m.rest → bs.length = m'.params + 1 + m.rest →
      (as.take (m.params + 1)).plain = true → (bs.take (m'.params + 1)).known = true →
      O.sameMatch (.app (.const c us (some m)) (as.take (m.params + 1)))
        (.app (.const c' us' (some m')) (bs.take (m'.params + 1))) →
      ArgsCorrespond O p (m.params + 2) (as.drop (m.params + 1)) (bs.drop (m'.params + 1)) →
      Corresponds O p (.app (.const c us (some m)) as) (.app (.const c' us' (some m')) bs)
/-- 意味: 引数の並びが、`i` 番目の場所から順に対応すること。書かれる引数は対応し、書かれない
引数は等しいか Lean にとって同じ。書かれるかどうかの印も同じ。 -/
inductive ArgsCorrespond (O : Judge) : List Nat → Nat → Args → Args → Prop where
  | nil {p i} : ArgsCorrespond O p i .nil .nil
  | shown {p i a as b bs} : Corresponds O (i :: p) a b → ArgsCorrespond O p (i + 1) as bs →
      ArgsCorrespond O p i (.cons true a as) (.cons true b bs)
  | hidden {p i a as b bs} : a.plain = true → b.known = true → (a = b ∨ O.same a b) →
      ArgsCorrespond O p (i + 1) as bs →
      ArgsCorrespond O p i (.cons false a as) (.cons false b bs)
end

/-! ## The check -/

/-- The result of a comparison: the first place that differs, if any, and the questions put to
Lean on the way. -/
abbrev CheckOut := Option (List Nat) × List Ask

/-- Continue with `k` when `r` found no difference. -/
@[inline] def seqV (r : CheckOut) (k : Unit → CheckOut) : CheckOut :=
  match r.1 with
  | some d => (some d, r.2)
  | none => let r' := k (); (r'.1, r.2 ++ r'.2)

/-- Put one question; a no is a difference at `d`. -/
@[inline] def ask (ans : Ask → Bool) (q : Ask) (d : List Nat) : CheckOut :=
  (if ans q then none else some d, [q])

mutual
/-- **The comparison of the original `a` with the term `b` rebuilt from a text.** `ans` gives
Lean's answers to the questions; the generator computes them for the questions the check puts
(`CheckOut.2`). Run by the catalog generator for every reading. -/
def check (ans : Ask → Bool) (p : List Nat) (a b : Term) : CheckOut :=
  match b with
  | .leaf s t => (if leafWhole s && a.plain && decide (a = t) then none else some p, [])
  | .proof ty => if a.plain && ty.known then ask ans (.proves p a ty) p else (some p, [])
  | .unknown _ => (some p, [])
  | _ => checkSame ans p a b
termination_by (sizeOf a, 1)
/-- The comparison where the rebuilt term is not a gap. -/
def checkSame (ans : Ask → Bool) (p : List Nat) (a b : Term) : CheckOut :=
  match a, b with
  | .bvar i, .bvar j => (if i = j then none else some p, [])
  | .const c us s, .const c' us' s' =>
    (if c = c' ∧ us = us' ∧ s = s' then none else some p, [])
  | .sort u, .sort v => (if u = v then none else some p, [])
  | .natLit n, .natLit m => (if n = m then none else some p, [])
  | .strLit s, .strLit t => (if s = t then none else some p, [])
  | .proj s i e, .proj s' i' e' =>
    (if s = s' ∧ i = i' ∧ e = e' ∧ e.plain = true then none else some p, [])
  | .pi t x, .pi t' x' =>
    seqV (check ans (0 :: p) t t') fun _ => check ans (1 :: p) x x'
  | .lam t x, .lam t' x' =>
    seqV (check ans (0 :: p) t t') fun _ => check ans (1 :: p) x x'
  | .letE t v x, .letE t' v' x' =>
    seqV (check ans (0 :: p) t t') fun _ =>
      seqV (check ans (1 :: p) v v') fun _ => check ans (2 :: p) x x'
  | .app f as, .app f' bs =>
    match f.asMatch, f'.asMatch with
    | some (c, us, m), some (c', us', m') =>
      if c = c' then
        if as.length = bs.length ∧ us = us' ∧ m = m' then checkArgs ans p 1 as bs
        else (some p, [])
      else if m.discrs = m'.discrs ∧ m.alts = m'.alts ∧ as.length = m.params + 1 + m.rest ∧
          bs.length = m'.params + 1 + m.rest ∧ (as.take (m.params + 1)).plain = true ∧
          (bs.take (m'.params + 1)).known = true then
        seqV (ask ans (.sameMatch p (.app (.const c us (some m)) (as.take (m.params + 1)))
            (.app (.const c' us' (some m')) (bs.take (m'.params + 1)))) p) fun _ =>
          checkArgs ans p (m.params + 2) (as.drop (m.params + 1)) (bs.drop (m'.params + 1))
      else (some p, [])
    | _, _ =>
      if as.length = bs.length then
        if f.isConst ∧ f'.isConst then
          if f = f' then checkArgs ans p 1 as bs else (some p, [])
        else seqV (check ans (0 :: p) f f') fun _ => checkArgs ans p 1 as bs
      else (some p, [])
  | _, _ => (some p, [])
termination_by (sizeOf a, 0)
decreasing_by
  all_goals
    apply Prod.Lex.left
    simp_wf
    (try (refine Nat.lt_of_le_of_lt (Args.sizeOf_drop_le _ _) ?_))
    omega
/-- The arguments from place `i` on. -/
def checkArgs (ans : Ask → Bool) (p : List Nat) (i : Nat) (as bs : Args) : CheckOut :=
  match as, bs with
  | .nil, .nil => (none, [])
  | .cons w a as, .cons w' b bs =>
    if w = w' then
      seqV (if w then check ans (i :: p) a b
            else if !(a.plain && b.known) then (some p, [])
            else if a = b then (none, []) else ask ans (.same (i :: p) a b) p) fun _ =>
        checkArgs ans p (i + 1) as bs
    else (some p, [])
  | _, _ => (some p, [])
termination_by (sizeOf as, 0)
end

/-! ## Soundness -/


/-- Lean's answers to the questions put by a verdict hold. -/
def Answered (O : Judge) (ans : Ask → Bool) (qs : List Ask) : Prop :=
  ∀ q ∈ qs, ans q = true → q.Holds O

theorem Answered.left {O : Judge} {ans : Ask → Bool} {a b : List Ask} (h : Answered O ans (a ++ b)) :
    Answered O ans a := fun q hq => h q (List.mem_append_left _ hq)

theorem Answered.right {O : Judge} {ans : Ask → Bool} {a b : List Ask} (h : Answered O ans (a ++ b)) :
    Answered O ans b := fun q hq => h q (List.mem_append_right _ hq)

theorem seqV_parts {O : Judge} {ans : Ask → Bool} {r : CheckOut} {k : Unit → CheckOut}
    (h : (seqV r k).1 = none) (ha : Answered O ans (seqV r k).2) :
    (r.1 = none ∧ Answered O ans r.2) ∧ ((k ()).1 = none ∧ Answered O ans (k ()).2) := by
  revert h ha
  unfold seqV
  split
  · intro h; cases h
  · next hr => intro h ha; exact ⟨⟨hr, ha.left⟩, ⟨h, ha.right⟩⟩

theorem ask_holds {O : Judge} {ans : Ask → Bool} {q : Ask} {d : List Nat}
    (h : (ask ans q d).1 = none) (ha : Answered O ans (ask ans q d).2) : q.Holds O := by
  unfold ask at h ha
  by_cases hq : ans q = true
  · exact ha q (List.mem_singleton_self q) hq
  · simp [hq] at h

/-- 題名: 照合が違いを見つけず、照合が Lean に任せた問いの答えが正しければ、組み立て直した項は元の命題に対応する

**The comparison is sound**: if it finds no difference and Lean's answers to its questions
hold, the rebuilt term corresponds to the original. -/
theorem check_sound (O : Judge) (ans : Ask → Bool) (p : List Nat) (a b : Term)
    (h : (check ans p a b).1 = none) (ha : Answered O ans (check ans p a b).2) :
    Corresponds O p a b := by
  revert h ha
  refine check.induct
    (motive1 := fun p a b => (check ans p a b).1 = none → Answered O ans (check ans p a b).2 →
      Corresponds O p a b)
    (motive2 := fun p a b => (checkSame ans p a b).1 = none → Answered O ans (checkSame ans p a b).2 →
      Corresponds O p a b)
    (motive3 := fun p i as bs => (checkArgs ans p i as bs).1 = none →
      Answered O ans (checkArgs ans p i as bs).2 → ArgsCorrespond O p i as bs)
    ?leaf ?proof ?proofNo ?unknown ?other ?bvar ?const ?sort ?nat ?str ?proj ?pi ?lam ?letE
    ?same ?sameNo ?rename ?renameNo ?constApp ?constAppNo ?app ?appNo ?none ?nil ?cons ?consNo ?argsNo
    p a b
  case leaf =>
    intro p a s t h _; rw [check] at h
    by_cases g : (leafWhole s && a.plain && decide (a = t)) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at g
      obtain ⟨⟨g1, g2⟩, rfl⟩ := g
      exact .leaf g1 g2
    · simp only [g, Bool.false_eq_true, ↓reduceIte] at h; cases h
  case proof =>
    intro p a ty g h ha; rw [check] at h ha; simp only [g, ↓reduceIte] at h ha
    simp only [Bool.and_eq_true] at g
    exact .proof g.1 g.2 (ask_holds h ha)
  case proofNo => intro p a ty g h; rw [check] at h; simp only [g, Bool.false_eq_true, ↓reduceIte] at h; cases h
  case unknown => intro p a w h; rw [check] at h; cases h
  case other =>
    intro p a b n1 n2 n3 ih h ha
    have e : check ans p a b = checkSame ans p a b := by
      rw [check.eq_def]; split
      · exact (n1 _ _ rfl).elim
      · exact (n2 _ rfl).elim
      · exact (n3 _ rfl).elim
      · rfl
    rw [e] at h ha; exact ih h ha
  case bvar =>
    intro p i j h _; rw [checkSame] at h
    by_cases e : i = j
    · subst e; exact .bvar
    · simp [e] at h
  case const =>
    intro p c us s c' us' s' h _; rw [checkSame] at h
    by_cases e : c = c' ∧ us = us' ∧ s = s'
    · obtain ⟨rfl, rfl, rfl⟩ := e; exact .const
    · simp only [e, ↓reduceIte] at h; cases h
  case sort =>
    intro p u v h _; rw [checkSame] at h
    by_cases e : u = v
    · subst e; exact .sort
    · simp [e] at h
  case nat =>
    intro p n m h _; rw [checkSame] at h
    by_cases e : n = m
    · subst e; exact .natLit
    · simp [e] at h
  case str =>
    intro p s t h _; rw [checkSame] at h
    by_cases e : s = t
    · subst e; exact .strLit
    · simp [e] at h
  case proj =>
    intro p s i e s' i' e' h _; rw [checkSame] at h
    by_cases c : s = s' ∧ i = i' ∧ e = e' ∧ e.plain = true
    · obtain ⟨rfl, rfl, rfl, hp⟩ := c; exact .proj hp
    · simp only [c, ↓reduceIte] at h; cases h
  case pi =>
    intro p t x t' x' i1 i2 h ha; rw [checkSame] at h ha
    have ⟨⟨h1, a1⟩, ⟨h2, a2⟩⟩ := seqV_parts h ha
    exact .pi (i1 h1 a1) (i2 h2 a2)
  case lam =>
    intro p t x t' x' i1 i2 h ha; rw [checkSame] at h ha
    have ⟨⟨h1, a1⟩, ⟨h2, a2⟩⟩ := seqV_parts h ha
    exact .lam (i1 h1 a1) (i2 h2 a2)
  case letE =>
    intro p t v x t' v' x' i0 i1 i2 h ha; rw [checkSame] at h ha
    have ⟨⟨h1, a1⟩, ⟨h2, a2⟩⟩ := seqV_parts h ha
    have ⟨⟨h3, a3⟩, ⟨h4, a4⟩⟩ := seqV_parts h2 a2
    exact .letE (i0 h1 a1) (i1 h3 a3) (i2 h4 a4)
  case same =>
    intro p f as f' bs us m c' us' m' hf' g hf ih h ha
    rw [checkSame, hf, hf'] at h ha
    simp only [↓reduceIte, g] at h ha
    obtain ⟨_, rfl, rfl⟩ := g
    rw [Term.asMatch_eq hf, Term.asMatch_eq hf']
    exact .app .const (ih h ha)
  case sameNo =>
    intro p f as f' bs us m c' us' m' hf' g hf h
    rw [checkSame, hf, hf'] at h
    simp only [↓reduceIte, g] at h; cases h
  case rename =>
    intro p f as f' bs c us m c' us' m' hf' hf e g ih h ha
    rw [checkSame, hf, hf'] at h ha
    simp only [e, g, and_self, ↓reduceIte] at h ha
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := g
    have ⟨⟨h1, a1⟩, ⟨h2, a2⟩⟩ := seqV_parts h ha
    rw [Term.asMatch_eq hf, Term.asMatch_eq hf']
    exact .matchRename e g1 g2 g3 g4 g5 g6 (ask_holds h1 a1) (ih h2 a2)
  case renameNo =>
    intro p f as f' bs c us m c' us' m' hf' hf e g h
    rw [checkSame, hf, hf'] at h
    simp only [e, g, ↓reduceIte] at h; cases h
  case constApp =>
    intro p as f' bs g c nm ih h ha
    have e : checkSame ans p (.app f' as) (.app f' bs) = checkArgs ans p 1 as bs := by
      rw [checkSame]
      split
      · next hf hf' => exact (nm _ _ _ _ _ _ hf hf').elim
      · simp [g, c]
    rw [e] at h ha
    have hc : Corresponds O (0 :: p) f' f' := by
      cases f' <;> simp [Term.isConst] at c
      exact .const
    exact .app hc (ih h ha)
  case constAppNo =>
    intro p f as f' bs g c ne nm h
    rw [checkSame] at h
    split at h
    · next hf hf' => exact (nm _ _ _ _ _ _ hf hf').elim
    · simp [g, c, ne] at h
  case app =>
    intro p f as f' bs g c nm i1 i2 h ha
    have e : checkSame ans p (.app f as) (.app f' bs) =
        seqV (check ans (0 :: p) f f') fun _ => checkArgs ans p 1 as bs := by
      rw [checkSame]
      split
      · next hf hf' => exact (nm _ _ _ _ _ _ hf hf').elim
      · simp [g, c]
    rw [e] at h ha
    have ⟨⟨h1, a1⟩, ⟨h2, a2⟩⟩ := seqV_parts h ha
    exact .app (i1 h1 a1) (i2 h2 a2)
  case appNo =>
    intro p f as f' bs g nm h
    rw [checkSame] at h
    split at h
    · next hf hf' => exact (nm _ _ _ _ _ _ hf hf').elim
    · simp [g] at h
  case none =>
    intro p a b n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 h
    rw [checkSame] at h <;> first | assumption | simp at h
  case nil => intro p i _ _; exact .nil
  case cons =>
    intro p i a as w b bs i1 i2 h ha
    rw [checkArgs] at h ha
    simp only [↓reduceIte] at h ha
    have ⟨⟨h1, a1⟩, ⟨h2, a2⟩⟩ := seqV_parts h ha
    have rest := i2 h2 a2
    cases w
    · simp only [Bool.false_eq_true, ↓reduceIte] at h1 a1
      by_cases k : (a.plain && b.known) = true
      · simp only [k, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1 a1
        simp only [Bool.and_eq_true] at k
        by_cases g : a = b
        · exact .hidden k.1 k.2 (.inl g) rest
        · simp only [g, ↓reduceIte] at h1 a1
          exact .hidden k.1 k.2 (.inr (ask_holds h1 a1)) rest
      · simp only [k, Bool.not_false, ↓reduceIte] at h1; cases h1
    · simp only [↓reduceIte] at h1 a1
      exact .shown (i1 h1 a1) rest
  case consNo =>
    intro p i w a as w' b bs e h
    rw [checkArgs] at h; simp [e] at h
  case argsNo =>
    intro p i as bs n1 n2 h
    rw [checkArgs] at h <;> first | assumption | simp at h

/-! ## What corresponding terms have in common

`written` keeps of a term what is written in Lean and in a reading — the constants, the bound
variables, the binders with the types of their variables (the range of a ∀ or an ∃, the premise
of an implication, the type of a `fun` or a `let`), the explicit arguments, the values looked
at and the branches of a case distinction — and puts a blank (`unknown`) where Lean infers
something: an implicit argument or instance, the matching function with its fixed arguments.
It is defined for one term, without any comparison. `resolved` replaces, in a rebuilt term,
every part shown in Lean's notation by the term Lean read from its characters. -/

/-- The number of leading arguments of a case distinction that belong to its matching
function, if `f` applied to `as` is one. -/
def matchForm? (f : Term) (as : Args) : Option Nat :=
  match f.asMatch with
  | some (_, _, m) => if as.length = m.params + 1 + m.rest then some (m.params + 1) else none
  | none => none

mutual
/-- 意味: 項のうち、書かれる部分。Lean が推論する部分（書かれない引数、照合関数）を空欄にした
もの。束縛の型（∀ と ∃ の範囲、ならばの前提、`fun` と `let` の型）は残す。 -/
def Term.written : Term → Term
  | .app f as =>
    match matchForm? f as with
    | some k => .app (.unknown "match") (as.drop k).written
    | none => .app f.written as.written
  | .pi t x => .pi t.written x.written
  | .lam t x => .lam t.written x.written
  | .letE t v x => .letE t.written v.written x.written
  | t => t
termination_by t => sizeOf t
decreasing_by
  all_goals
    simp_wf
    (try (refine Nat.lt_of_le_of_lt (Args.sizeOf_drop_le _ _) ?_))
    omega
def Args.written : Args → Args
  | .nil => .nil
  | .cons true t r => .cons true t.written r.written
  | .cons false _ r => .cons false (.unknown "hidden") r.written
termination_by as => sizeOf as
end

mutual
/-- Whether a term has no part in Lean's notation and no unwritten proof. -/
def Term.gapless : Term → Bool
  | .leaf _ _ | .proof _ => false
  | .app f as => f.gapless && as.gapless
  | .pi t x | .lam t x => t.gapless && x.gapless
  | .letE t v x => t.gapless && v.gapless && x.gapless
  | .proj _ _ e => e.gapless
  | _ => true
def Args.gapless : Args → Bool
  | .nil => true
  | .cons _ t r => t.gapless && r.gapless
end

mutual
/-- Whether a term has no unwritten proof. -/
def Term.proofless : Term → Bool
  | .proof _ => false
  | .app f as => f.proofless && as.proofless
  | .pi t x | .lam t x => t.proofless && x.proofless
  | .letE t v x => t.proofless && v.proofless && x.proofless
  | _ => true
def Args.proofless : Args → Bool
  | .nil => true
  | .cons _ t r => t.proofless && r.proofless
end

mutual
/-- 意味: 組み立てた項の、Lean の原文で示した部分を、その文字を Lean が読んだ項に置き換えたもの。 -/
def Term.resolved : Term → Term
  | .leaf _ t => t
  | .app f as => .app f.resolved as.resolved
  | .pi t x => .pi t.resolved x.resolved
  | .lam t x => .lam t.resolved x.resolved
  | .letE t v x => .letE t.resolved v.resolved x.resolved
  | t => t
def Args.resolved : Args → Args
  | .nil => .nil
  | .cons w t r => .cons w t.resolved r.resolved
end

theorem Args.length_resolved : ∀ (as : Args), as.resolved.length = as.length
  | .nil => rfl
  | .cons _ _ r => by simp [Args.resolved, Args.length, Args.length_resolved r]

theorem Args.drop_resolved : ∀ (k : Nat) (as : Args), (as.drop k).resolved = as.resolved.drop k
  | 0, as => by cases as <;> rfl
  | _ + 1, .nil => rfl
  | k + 1, .cons _ _ r => by simp [Args.drop, Args.resolved, Args.drop_resolved k r]

theorem Args.drop_proofless : ∀ (k : Nat) (as : Args), as.proofless = true → (as.drop k).proofless = true
  | 0, as, h => by cases as <;> simpa [Args.drop] using h
  | _ + 1, .nil, _ => rfl
  | k + 1, .cons _ _ r, h => by
    simp only [Args.proofless, Bool.and_eq_true] at h
    exact Args.drop_proofless k r h.2

theorem ArgsCorrespond.length {O : Judge} {p : List Nat} {i : Nat} :
    ∀ {as bs : Args}, ArgsCorrespond O p i as bs → as.length = bs.length
  | _, _, .nil => rfl
  | _, _, .shown _ h => by simp [Args.length, h.length]
  | _, _, .hidden _ _ _ h => by simp [Args.length, h.length]

theorem matchForm?_length {f : Term} {as bs : Args} (h : as.length = bs.length) :
    matchForm? f as = matchForm? f bs := by
  unfold matchForm?; rw [h]

/-- The arguments from place `0` on are the arguments. -/
theorem Args.drop_zero (as : Args) : as.drop 0 = as := by cases as <;> rfl

/-- A part that corresponds to another and whose written form has no gap is the same term,
or neither is the function of a case distinction. -/
theorem corresponds_head {O : Judge} {p : List Nat} {f f' : Term} (h : Corresponds O p f f')
    (g : f'.written.gapless = true) : f = f' ∨ (f.asMatch = none ∧ f'.asMatch = none) := by
  cases h with
  | leaf => simp [Term.written, Term.gapless] at g
  | proof => simp [Term.written, Term.gapless] at g
  | bvar | const | sort | natLit | strLit => exact .inl rfl
  | proj => exact .inl rfl
  | pi | lam | letE | app | matchRename => exact .inr ⟨rfl, rfl⟩

/-- What `written_eq_and` states of a correspondence. -/
def WrittenSame (O : Judge) (p : List Nat) (a b : Term) (_ : Corresponds O p a b) : Prop :=
  b.written.gapless = true → a.written = b.written

/-- What `written_eq_and` states of arguments. -/
def ArgsWrittenSame (O : Judge) (p : List Nat) (i : Nat) (as bs : Args)
    (_ : ArgsCorrespond O p i as bs) : Prop :=
  ∀ k, (bs.drop k).written.gapless = true → (as.drop k).written = (bs.drop k).written

/-- **Corresponding terms agree in everything that is written**: where the rebuilt term shows
no part in Lean's notation and no unwritten proof, its written form equals that of the
original — the same constants, bound variables, binders with the types of their variables
(ranges of ∀ and ∃, premises of implications, types of `fun` and `let`), written arguments and
branches. Also for arguments, from any place on (the second part). -/
theorem written_eq_and {O : Judge} :
    (∀ {p a b} (h : Corresponds O p a b), WrittenSame O p a b h) ∧
    (∀ {p i as bs} (h : ArgsCorrespond O p i as bs), ArgsWrittenSame O p i as bs h) := by
  refine ⟨@Corresponds.rec O (WrittenSame O) (ArgsWrittenSame O)
      ?leaf ?proof ?bvar ?const ?sort ?nat ?str ?proj ?pi ?lam ?letE ?app ?rename
      ?nil ?shown ?hidden,
    @ArgsCorrespond.rec O (WrittenSame O) (ArgsWrittenSame O)
      ?leaf ?proof ?bvar ?const ?sort ?nat ?str ?proj ?pi ?lam ?letE ?app ?rename
      ?nil ?shown ?hidden⟩
  case leaf => intro _ _ _ _ _ g; simp [Term.written, Term.gapless] at g
  case proof => intro _ _ _ _ _ _ g; simp [Term.written, Term.gapless] at g
  case bvar => intro _ _ _; rfl
  case const => intro _ _ _ _ _; rfl
  case sort => intro _ _ _; rfl
  case nat => intro _ _ _; rfl
  case str => intro _ _ _; rfl
  case proj => intro _ _ _ _ _ _; rfl
  case pi | lam =>
    intro _ _ _ _ _ _ _ iht ihx g
    simp only [Term.written, Term.gapless, Bool.and_eq_true] at g ⊢
    rw [iht g.1, ihx g.2]
  case letE =>
    intro _ _ _ _ _ _ _ _ _ _ iht ihv ihx g
    simp only [Term.written, Term.gapless, Bool.and_eq_true] at g ⊢
    rw [iht g.1.1, ihv g.1.2, ihx g.2]
  case app =>
    intro p f as f' bs hf has ihf ihas g
    have len := has.length
    have z := ihas 0
    simp only [Args.drop_zero] at z
    have hg := g
    unfold Term.written at hg ⊢
    rcases hm : matchForm? f' bs with _ | k
    · rw [hm] at hg
      simp only [Term.gapless, Bool.and_eq_true] at hg
      rcases corresponds_head hf hg.1 with rfl | ⟨n, n'⟩
      · rw [matchForm?_length len, hm]; simp only
        rw [ihf hg.1, z hg.2]
      · have : matchForm? f as = none := by simp [matchForm?, n]
        rw [this]; simp only
        rw [ihf hg.1, z hg.2]
    · rw [hm] at hg
      simp only [Term.gapless, Bool.true_and] at hg
      have hf' : f'.asMatch ≠ none := by intro n; simp [matchForm?, n] at hm
      rcases corresponds_head hf (by
          cases hc : f'.asMatch with
          | none => exact absurd hc hf'
          | some x =>
            obtain ⟨c, us, m⟩ := x
            rw [Term.asMatch_eq hc]; simp [Term.written, Term.gapless]) with rfl | ⟨_, n'⟩
      · rw [matchForm?_length len, hm]; simp only
        rw [ihas k hg]
      · exact absurd n' hf'
  case rename =>
    intro p c us m as c' us' m' bs _ hd ha hla hlb _ _ _ _ ihas g
    have r : m'.rest = m.rest := by simp [MatchShape.rest, hd, ha]
    have e1 : matchForm? (.const c us (some m)) as = some (m.params + 1) := by
      simp [matchForm?, Term.asMatch, hla]
    have e2 : matchForm? (.const c' us' (some m')) bs = some (m'.params + 1) := by
      simp [matchForm?, Term.asMatch, hlb, r]
    have hg := g
    unfold Term.written at hg ⊢
    rw [e1, e2]
    rw [e2] at hg
    simp only [Term.gapless, Bool.true_and] at hg
    simp only
    have := ihas 0
    simp only [Args.drop_zero] at this
    rw [this hg]
  case nil => intro _ _ k _; cases k <;> rfl
  case shown =>
    intro _ _ _ _ _ _ _ _ iha ihs k g
    cases k with
    | zero =>
      simp only [Args.drop, Args.written, Args.gapless, Bool.and_eq_true] at g ⊢
      have := ihs 0
      simp only [Args.drop_zero] at this
      rw [iha g.1, this g.2]
    | succ k => exact ihs k g
  case hidden =>
    intro _ _ _ _ _ _ _ _ _ _ ihs k g
    cases k with
    | zero =>
      simp only [Args.drop, Args.written, Args.gapless, Bool.and_eq_true] at g ⊢
      have := ihs 0
      simp only [Args.drop_zero] at this
      rw [this g.2]
    | succ k => exact ihs k g

/-- 題名: 対応する 2 つの項は、組み立てた側に空欄が無ければ、書かれる部分がすべて一致する

**Corresponding terms agree in everything that is written** (`written_eq_and`). -/
theorem written_eq {O : Judge} {p : List Nat} {a b : Term} (h : Corresponds O p a b)
    (g : b.written.gapless = true) : a.written = b.written := written_eq_and.1 h g

/-! ### With parts in Lean's notation -/

/-- The function of a corresponding application: the same term once the parts in Lean's
notation are read, or neither is the function of a case distinction. -/
theorem corresponds_head_resolved {O : Judge} {p : List Nat} {f f' : Term}
    (h : Corresponds O p f f') (g : f'.proofless = true) :
    f = f'.resolved ∨ (f.asMatch = none ∧ f'.resolved.asMatch = none) := by
  cases h with
  | leaf => exact .inl rfl
  | proof => simp [Term.proofless] at g
  | bvar | const | sort | natLit | strLit => exact .inl rfl
  | proj => exact .inl rfl
  | pi | lam | letE | app | matchRename => exact .inr ⟨rfl, rfl⟩

/-- What `written_resolved_and` states of a correspondence. -/
def ResolvedSame (O : Judge) (p : List Nat) (a b : Term) (_ : Corresponds O p a b) : Prop :=
  b.proofless = true → a.written = b.resolved.written

/-- What `written_resolved_and` states of arguments. -/
def ArgsResolvedSame (O : Judge) (p : List Nat) (i : Nat) (as bs : Args)
    (_ : ArgsCorrespond O p i as bs) : Prop :=
  ∀ k, (bs.drop k).proofless = true → (as.drop k).written = (bs.resolved.drop k).written

/-- **A corresponding original is written as the rebuilt term reads**: where the rebuilt term
has no unwritten proof, the written form of the original equals the written form of the rebuilt
term in which every part shown in Lean's notation is replaced by what Lean read from its
characters. Also for arguments, from any place on (the second part). -/
theorem written_resolved_and {O : Judge} :
    (∀ {p a b} (h : Corresponds O p a b), ResolvedSame O p a b h) ∧
    (∀ {p i as bs} (h : ArgsCorrespond O p i as bs), ArgsResolvedSame O p i as bs h) := by
  refine ⟨@Corresponds.rec O (ResolvedSame O) (ArgsResolvedSame O)
      ?leaf ?proof ?bvar ?const ?sort ?nat ?str ?proj ?pi ?lam ?letE ?app ?rename
      ?nil ?shown ?hidden,
    @ArgsCorrespond.rec O (ResolvedSame O) (ArgsResolvedSame O)
      ?leaf ?proof ?bvar ?const ?sort ?nat ?str ?proj ?pi ?lam ?letE ?app ?rename
      ?nil ?shown ?hidden⟩
  case leaf => intro _ _ _ _ _ _; rfl
  case proof => intro _ _ _ _ _ _ g; simp [Term.proofless] at g
  case bvar => intro _ _ _; rfl
  case const => intro _ _ _ _ _; rfl
  case sort => intro _ _ _; rfl
  case nat => intro _ _ _; rfl
  case str => intro _ _ _; rfl
  case proj => intro _ _ _ _ _ _; rfl
  case pi | lam =>
    intro _ _ _ _ _ _ _ iht ihx g
    simp only [Term.proofless, Bool.and_eq_true] at g
    simp only [Term.resolved, Term.written]
    rw [iht g.1, ihx g.2]
  case letE =>
    intro _ _ _ _ _ _ _ _ _ _ iht ihv ihx g
    simp only [Term.proofless, Bool.and_eq_true] at g
    simp only [Term.resolved, Term.written]
    rw [iht g.1.1, ihv g.1.2, ihx g.2]
  case app =>
    intro p f as f' bs hf has ihf ihas g
    have len : as.length = bs.resolved.length := by rw [has.length, Args.length_resolved]
    simp only [Term.proofless, Bool.and_eq_true] at g
    have z0 := ihas 0 (by simpa only [Args.drop_zero] using g.2)
    simp only [Args.drop_zero] at z0
    simp only [Term.resolved]
    unfold Term.written
    rcases corresponds_head_resolved hf g.1 with e | ⟨n, n'⟩
    · rw [matchForm?_length len, ← e]
      rcases hk : matchForm? f bs.resolved with _ | k
      · simp only; rw [ihf g.1, ← e, z0]
      · simp only
        rw [ihas k (Args.drop_proofless k bs g.2)]
    · have h1 : matchForm? f as = none := by simp [matchForm?, n]
      have h2 : matchForm? f'.resolved bs.resolved = none := by simp [matchForm?, n']
      rw [h1, h2]; simp only; rw [ihf g.1, z0]
  case rename =>
    intro p c us m as c' us' m' bs _ hd ha hla hlb _ _ _ _ ihas g
    have r : m'.rest = m.rest := by simp [MatchShape.rest, hd, ha]
    have e1 : matchForm? (.const c us (some m)) as = some (m.params + 1) := by
      simp [matchForm?, Term.asMatch, hla]
    have e2 : matchForm? (.const c' us' (some m')) bs.resolved = some (m'.params + 1) := by
      simp [matchForm?, Term.asMatch, Args.length_resolved, hlb, r]
    simp only [Term.proofless, Bool.true_and] at g
    have z := ihas 0 (by simpa only [Args.drop_zero] using Args.drop_proofless _ _ g)
    simp only [Args.drop_zero] at z
    simp only [Term.resolved]
    unfold Term.written
    rw [e1, e2]; simp only
    rw [z, Args.drop_resolved]
  case nil => intro _ _ k _; cases k <;> rfl
  case shown =>
    intro _ _ _ _ _ _ _ _ iha ihs k g
    cases k with
    | zero =>
      simp only [Args.drop_zero, Args.proofless, Bool.and_eq_true] at g
      simp only [Args.drop_zero, Args.resolved, Args.written]
      have := ihs 0 (by simpa only [Args.drop_zero] using g.2)
      simp only [Args.drop_zero] at this
      rw [iha g.1, this]
    | succ k => simpa [Args.drop, Args.resolved] using ihs k (by simpa [Args.drop] using g)
  case hidden =>
    intro _ _ _ _ _ _ _ _ _ _ ihs k g
    cases k with
    | zero =>
      simp only [Args.drop_zero, Args.proofless, Bool.and_eq_true] at g
      simp only [Args.drop_zero, Args.resolved, Args.written]
      have := ihs 0 (by simpa only [Args.drop_zero] using g.2)
      simp only [Args.drop_zero] at this
      rw [this]
    | succ k => simpa [Args.drop, Args.resolved] using ihs k (by simpa [Args.drop] using g)

/-- 題名: 書かれない証明を含まない組み立てた項に対応する元の命題の書かれる部分は、原文の部分を Lean が読んだ項に置き換えた組み立てた項の書かれる部分に等しい

**A corresponding original is written as the rebuilt term reads**, when the rebuilt term has
no unwritten proof (`proofless`; `written_resolved_and`). -/
theorem written_resolved {O : Judge} {p : List Nat} {a b : Term} (h : Corresponds O p a b)
    (g : b.proofless = true) : a.written = b.resolved.written := written_resolved_and.1 h g

/-- 題名: 書かれない証明を含まない同じ組み立てた項に対応する 2 つの命題は、書かれる部分がすべて等しい

**Two propositions that correspond to the same rebuilt term, one without an unwritten proof
(`proofless`), are written the same.** The term
rebuilt from the characters of a reading — a function of the characters — determines, where it
has no unwritten proof, the written form of every original that corresponds to it. Two originals
that differ in a written part (a constant with its universe levels, a bound variable, a binder,
the type of its variable, a written argument, a branch), also inside a part shown in Lean's
notation, never both correspond to the same rebuilt term. What may still differ is only what
Lean infers — an argument it does not write and a matching function — where Lean found each of
the two the same as the rebuilt term, and proofs. -/
theorem corresponds_determined {O : Judge} {p : List Nat} {a a' b : Term}
    (h : Corresponds O p a b) (h' : Corresponds O p a' b) (g : b.proofless = true) :
    a.written = a'.written := by
  rw [written_resolved h g, written_resolved h' g]

/-- 題名: 何かに対応する元の命題には Lean の表記のままの部分・書かれない証明・不明な部分が無く、何かに対応する組み立てた項には不明な部分が無い

**A gap corresponds to nothing**: an original that corresponds to something has no gap
(no part in Lean's notation, no unwritten proof, nothing unknown), and a rebuilt term that
corresponds to something has nothing unknown — also inside arguments Lean does not write, the
types of variables and the fixed arguments of a matching function. -/
theorem corresponds_gapfree {O : Judge} :
    (∀ {p a b}, Corresponds O p a b → a.plain = true ∧ b.known = true) ∧
    (∀ {p i as bs}, ArgsCorrespond O p i as bs → as.plain = true ∧ bs.known = true) := by
  refine ⟨@Corresponds.rec O (fun _ a b _ => a.plain = true ∧ b.known = true)
      (fun _ _ as bs _ => as.plain = true ∧ bs.known = true)
      ?leaf ?proof ?bvar ?const ?sort ?nat ?str ?proj ?pi ?lam ?letE ?app ?rename
      ?nil ?shown ?hidden,
    @ArgsCorrespond.rec O (fun _ a b _ => a.plain = true ∧ b.known = true)
      (fun _ _ as bs _ => as.plain = true ∧ bs.known = true)
      ?leaf ?proof ?bvar ?const ?sort ?nat ?str ?proj ?pi ?lam ?letE ?app ?rename
      ?nil ?shown ?hidden⟩
  case leaf => intro _ _ _ _ hp; exact ⟨hp, rfl⟩
  case proof => intro _ _ _ hp hk _; exact ⟨hp, by simp [Term.known, hk]⟩
  case bvar | const | sort | nat | str => intros; exact ⟨rfl, rfl⟩
  case proj => intro _ _ _ _ he; exact ⟨by simp [Term.plain, he], by simp [Term.known, Term.known_of_plain he]⟩
  case pi | lam =>
    intro _ _ _ _ _ _ _ iht ihx
    exact ⟨by simp [Term.plain, iht.1, ihx.1], by simp [Term.known, iht.2, ihx.2]⟩
  case letE =>
    intro _ _ _ _ _ _ _ _ _ _ iht ihv ihx
    exact ⟨by simp [Term.plain, iht.1, ihv.1, ihx.1], by simp [Term.known, iht.2, ihv.2, ihx.2]⟩
  case app =>
    intro _ _ _ _ _ _ _ ihf ihas
    exact ⟨by simp [Term.plain, ihf.1, ihas.1], by simp [Term.known, ihf.2, ihas.2]⟩
  case rename =>
    intro _ c us m as c' us' m' bs _ _ _ _ _ ht hk _ _ ihas
    refine ⟨?_, ?_⟩
    · simp only [Term.plain, Bool.true_and]
      rw [Args.plain_split (m.params + 1) as, ht, ihas.1]; rfl
    · simp only [Term.known, Bool.true_and]
      rw [Args.known_split (m'.params + 1) bs, hk, ihas.2]; rfl
  case nil => intros; exact ⟨rfl, rfl⟩
  case shown =>
    intro _ _ _ _ _ _ _ _ iha ihs
    exact ⟨by simp [Args.plain, iha.1, ihs.1], by simp [Args.known, iha.2, ihs.2]⟩
  case hidden =>
    intro _ _ _ _ _ _ hp hk _ _ ihs
    exact ⟨by simp [Args.plain, hp, ihs.1], by simp [Args.known, hk, ihs.2]⟩

/-! ## The whole check of a reading -/

/-- 題名: 読み下しの文字列が文法だけから読み戻され、照合が違いを見つけず Lean の答えが正しければ、読み戻した構造はただ 1 つで、それから組み立てた項は元の命題に対応する

**What the check of a reading guarantees.** The characters `text` of a reading were read
back, with the grammar of the catalog alone, to the logic `l`; `meaning l` is the term the
dictionary makes of it (the generator's elaboration, trusted: it defines what the words
stand for); the comparison with the original found no difference, and Lean's answers to its
questions hold. Then (1) no other structure of the grammar has these characters, and every
such structure states this logic; (2) the term recovered from the text corresponds to the
original proposition. -/
theorem readback_sound {G : Grammar} {ix : Index G} {text : Txt} {l : Logic}
    {meaning : Logic → Term} {orig : Term} {ans : Ask → Bool} (O : Judge)
    (hu : understand ix text = some l)
    (hc : (check ans [] orig (meaning l)).1 = none)
    (ha : Answered O ans (check ans [] orig (meaning l)).2) :
    (∀ (bs : Blocks) (l' : Logic), bs.Ok G → bs.text = text → bs.logic = some l' → l' = l) ∧
    Corresponds O [] orig (meaning l) :=
  ⟨fun _ _ hok ht hl => understand_unique hu hok ht hl, check_sound O ans [] orig (meaning l) hc ha⟩

end Flowtract.Reading
