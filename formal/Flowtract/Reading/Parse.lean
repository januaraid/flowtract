import Std.Data.HashMap
import Flowtract.Reading.Grammar

/-!
# Flowtract.Reading.Parse — from the characters back to the structure

`parse` looks for the structures whose words are exactly a given text. Its result says one
of three things, and what each says is part of its type (`Spec`):

* `none` — no structure of the grammar has this text;
* `one t` — `t` has this text, **and no other structure of the grammar has it**;
* `unsure` — nothing is claimed (two were found, or the search was given up).

So the statement "this text can be read in one way only" is not a property a person has to
believe about the grammar: it is established for every single text, by a search that is
proved to leave nothing out. The search tries every rule and every way to split the text;
a table keeps what was found for a part, together with its proof.
-/

namespace Flowtract.Reading

/-- 意味: 構文解析の結果。`one` は「ほかには無い」ことを含む。`unsure` は何も主張しない。 -/
inductive Res (α : Type) where
  | none
  | one (a : α)
  | unsure
  deriving Inhabited

/-- What a result says about the candidates `P`. -/
def Res.Says {α : Type} (P : α → Prop) : Res α → Prop
  | .none => ∀ a, ¬ P a
  | .one a => P a ∧ ∀ b, P b → b = a
  | .unsure => True

theorem Res.Says.congr {α : Type} {P Q : α → Prop} {r : Res α} (h : r.Says P) (e : ∀ a, P a ↔ Q a) :
    r.Says Q := by
  have : P = Q := funext fun a => propext (e a)
  exact this ▸ h

/-- The results for two groups of candidates put together. -/
def Res.or {α : Type} : Res α → Res α → Res α
  | .none, r => r
  | .one a, .none => .one a
  | _, _ => .unsure

theorem Res.or_says {α : Type} {P Q R : α → Prop} {r s : Res α} (hr : r.Says P) (hs : s.Says Q)
    (h : ∀ a, R a ↔ P a ∨ Q a) : (r.or s).Says R := by
  cases r with
  | none =>
    cases s with
    | none => intro a ha; exact ((h a).1 ha).elim (hr a) (hs a)
    | one b =>
      refine ⟨(h b).2 (.inr hs.1), fun c hc => ?_⟩
      exact ((h c).1 hc).elim (fun hp => absurd hp (hr c)) (hs.2 c)
    | unsure => trivial
  | one a =>
    cases s with
    | none =>
      refine ⟨(h a).2 (.inl hr.1), fun c hc => ?_⟩
      exact ((h c).1 hc).elim (hr.2 c) (fun hq => absurd hq (hs c))
    | one _ => trivial
    | unsure => trivial
  | unsure => trivial

/-- A tree of the kind `c` whose words are `cs`. -/
def Cand (G : Grammar) (scope : List Txt) (c : Cat) (cs : Txt) (t : Tree) : Prop :=
  t.Ok G scope c ∧ t.text = cs

/-- Trees for the places `hs` whose words, with the fixed words between them, are `cs`. -/
def CandK (G : Grammar) (scope : List Txt) (hs : List (Cat × Txt)) (cs : Txt) (ks : Kids) : Prop :=
  ks.Ok G scope hs ∧ ks.fill hs = cs

/-- A result with the proof of what it says. -/
abbrev Found (G : Grammar) (scope : List Txt) (c : Cat) (cs : Txt) :=
  { r : Res Tree // r.Says (Cand G scope c cs) }

structure Entry (G : Grammar) where
  scope : List Txt
  cat : Cat
  text : Txt
  found : Found G scope cat text

/-- Under what an entry is found. -/
structure Key where
  scope : List Txt
  cat : Cat
  text : Txt
  deriving BEq

/-- The parts of a long line are its ends, one a little shorter than the other: they are told apart by their length and
first characters, without going through all of every one of them for its hash. -/
instance : Hashable Key where
  hash k := mixHash (hash k.text.length) (mixHash (hash (k.text.take 16)) (mixHash (hash k.cat) (hash k.scope.length)))

/-- What was found so far, per names in scope, kind and text. An entry carries its own key
and proof, so that nothing has to be known about the table. One table serves a whole reading;
`work` is the work done so far (`workLimit`): the characters of the parts looked at, with a
constant for each part. -/
structure Tab (G : Grammar) where
  map : Std.HashMap Key (Entry G) := {}
  work : Nat := 0

def Tab.insert {G : Grammar} (tab : Tab G) (e : Entry G) : Tab G :=
  { map := tab.map.insert ⟨e.scope, e.cat, e.text⟩ e, work := tab.work + 100 + e.text.length }

/-- How much work one reading may take (`Tab.work`). It keeps one proposition from using up the
time of a whole catalog, whatever its size: a reading that needs more ends in `unsure` and is
not shown, with that reason. The time of a search grows with the characters looked at, not with
the number of the parts alone. -/
def workLimit : Nat := 20000000

def Tab.find? {G : Grammar} (tab : Tab G) (scope : List Txt) (c : Cat) (cs : Txt) :
    Option (Found G scope c cs) :=
  match tab.map[(⟨scope, c, cs⟩ : Key)]? with
  | some ⟨s', c', cs', f⟩ =>
    if h : s' = scope ∧ c' = c ∧ cs' = cs then some (h.1 ▸ h.2.1 ▸ h.2.2 ▸ f) else none
  | none => none

/-! ## Which rules can have written a text -/

theorem fill_last (G : Grammar) : ∀ (hs : List (Cat × Txt)) (ks : Kids) (scope : List Txt) (a p : Txt) (x : Char),
    ks.Ok G scope hs → lastFixed a hs = some x → (p ++ (a ++ ks.fill hs)).getLast? = some x
  | [], ks, scope, a, p, x, hok, h => by
    cases ks with
    | nil => simp [Kids.fill, lastFixed] at h ⊢; simp [h]
    | cons t ks => exact absurd hok (by simp [Kids.Ok])
  | (c, b) :: hs, ks, scope, a, p, x, hok, h => by
    cases ks with
    | nil => exact absurd hok (by simp [Kids.Ok])
    | cons t ks =>
      have := fill_last G hs ks _ b (p ++ (a ++ t.text)) x hok.2 h
      simpa [Kids.fill, List.append_assoc] using this

theorem node_last (G : Grammar) {r : Rule} {ks : Kids} {scope : List Txt} {x : Char}
    (hok : ks.Ok G scope r.holes) (h : r.last = some x) :
    (Tree.node r ks).text.getLast? = some x := by
  simpa [Tree.text] using fill_last G r.holes ks scope r.head [] x hok h

/-- The rules of the kind `c` that can write a text ending with `ch`. -/
def writers (G : Grammar) (c : Cat) (ch : Option Char) : List Rule :=
  G.rules.filter fun r => r.cat == c && (r.last.isNone || r.last == ch)

theorem mem_writers (G : Grammar) {scope : List Txt} {c : Cat} {cs : Txt} {r : Rule} {ks : Kids}
    (h : Cand G scope c cs (.node r ks)) : r ∈ writers G c cs.getLast? := by
  obtain ⟨⟨hr, hc, hk⟩, ht⟩ := h
  simp only [writers, List.mem_filter, hr, hc, true_and, Bool.and_eq_true, beq_self_eq_true]
  cases hl : r.last with
  | none => rfl
  | some x => have := node_last G hk hl; rw [ht] at this; simp [this]

/-! ## Brackets are closed where they were opened -/

theorem depth_append : ∀ (a b : Txt) (d : Nat), depth d (a ++ b) = (depth d a).bind (depth · b)
  | [], _, _ => rfl
  | c :: a, b, d => by
    simp only [List.cons_append, depth]
    split
    · exact depth_append a b _
    · split
      · cases d with
        | zero => rfl
        | succ d => exact depth_append a b d
      · exact depth_append a b d

theorem depth_shift (k : Nat) : ∀ (a : Txt) (d e : Nat), depth d a = some e → depth (d + k) a = some (e + k)
  | [], d, e, h => by simp only [depth, Option.some.injEq] at h ⊢; omega
  | c :: a, d, e, h => by
    simp only [depth] at h ⊢
    split at h
    · next ho => rw [ite_eq_left ho]; have := depth_shift k a _ _ h; rwa [Nat.add_right_comm] at this
    · next ho =>
      rw [ite_eq_right ho]
      split at h
      · next hc =>
        rw [ite_eq_left hc]
        cases d with
        | zero => cases h
        | succ d => rw [Nat.add_right_comm]; exact depth_shift k a d e h
      · next hc => rw [ite_eq_right hc]; exact depth_shift k a d e h

theorem paired_depth {cs : Txt} (h : paired cs = true) (d : Nat) : depth d cs = some d := by
  have := depth_shift d cs 0 0 (by simpa [paired] using h)
  simpa using this

mutual
/-- **The brackets of every part are in pairs.** -/
theorem tree_paired (G : Grammar) : ∀ (t : Tree) (scope : List Txt) (c : Cat), t.Ok G scope c → paired t.text = true
  | .tok k cs, scope, c, h => by
    have := h.2
    simp only [Grammar.tokOk, Bool.and_eq_true] at this
    exact this.1
  | .node r ks, scope, c, h => by
    have hr := List.all_eq_true.1 G.paired r h.1.1
    simp only [Rule.paired, paired, beq_iff_eq] at hr
    rw [depth_append] at hr
    simp only [Tree.text, paired, beq_iff_eq]
    rw [depth_append, ← hr]
    congr 1
    funext d
    exact kids_depth G ks r.holes scope d h.2.2
theorem kids_depth (G : Grammar) : ∀ (ks : Kids) (hs : List (Cat × Txt)) (scope : List Txt) (d : Nat),
    ks.Ok G scope hs → depth d (ks.fill hs) = depth d (hs.flatMap (·.2))
  | .nil, hs, scope, d, h => by
    have h : hs = [] := h
    subst h; rfl
  | .cons t ks, [], scope, d, h => absurd h (by simp [Kids.Ok])
  | .cons t ks, (c, b) :: hs, scope, d, h => by
    have ht := paired_depth (tree_paired G t scope c h.1) d
    simp only [Kids.fill, List.flatMap_cons]
    rw [depth_append, ht, Option.bind_some, depth_append, depth_append]
    congr 1
    funext e
    exact kids_depth G ks hs _ e h.2
end

/-! ## `／` stands between branches only -/

theorem walk_append : ∀ (a b : Txt) (s : Nat × Place), walk s (a ++ b) = (walk s a).bind (walk · b)
  | [], _, _ => rfl
  | c :: a, b, s => by
    simp only [List.cons_append, walk]
    cases step s c with
    | none => rfl
    | some s' => exact walk_append a b s'

theorem step_shift {d e : Nat} {p q : Place} {c : Char} (h : step (d, p) c = some (e, q)) :
    step (d + 1, p) c = some (e + 1, q) := by
  cases p <;> simp only [step] at h ⊢
  case out =>
    repeat' split at h
    all_goals simp_all
  all_goals (repeat' split at h) <;> simp_all

theorem walk_shift : ∀ (a : Txt) {d e : Nat} {p q : Place}, walk (d, p) a = some (e, q) →
    walk (d + 1, p) a = some (e + 1, q)
  | [], _, _, _, _, h => by simp only [walk, Option.some.injEq, Prod.mk.injEq] at h ⊢; exact ⟨by omega, h.2⟩
  | c :: a, d, e, p, q, h => by
    simp only [walk, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨⟨d', p'⟩, h1, h2⟩ := h
    exact ⟨_, step_shift h1, walk_shift a h2⟩

theorem walkHoles_shift : ∀ (hs : List (Cat × Txt)) {d e : Nat} {p q : Place}, walkHoles (d, p) hs = some (e, q) →
    walkHoles (d + 1, p) hs = some (e + 1, q)
  | [], _, _, _, _, h => by simp only [walkHoles, Option.some.injEq, Prod.mk.injEq] at h ⊢; exact ⟨by omega, h.2⟩
  | (c, a) :: hs, d, e, p, q, h => by
    simp only [walkHoles] at h ⊢
    split at h
    next hc =>
      rw [ite_eq_left ⟨hc.1, fun _ => Nat.succ_pos _⟩]
      simp only [Option.bind_eq_some_iff] at h ⊢
      obtain ⟨⟨d', p'⟩, h1, h2⟩ := h
      exact ⟨_, walk_shift a h1, walkHoles_shift hs h2⟩
    next => cases h

theorem rule_walk {r : Rule} (h : r.apart = true) (d : Nat) (hd : r.cat = .branches → 0 < d) :
    (walk (d, .out) r.head).bind (walkHoles · r.holes) = some (d, .out) := by
  have up : ∀ e, (walk (e, .out) r.head).bind (walkHoles · r.holes) = some (e, .out) →
      (walk (e + 1, .out) r.head).bind (walkHoles · r.holes) = some (e + 1, .out) := by
    intro e he
    simp only [Option.bind_eq_some_iff] at he ⊢
    obtain ⟨⟨d', p'⟩, h1, h2⟩ := he
    exact ⟨_, walk_shift _ h1, walkHoles_shift _ h2⟩
  simp only [Rule.apart, beq_iff_eq] at h
  split at h
  next hc =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt (hd hc)
    rw [Nat.zero_add]
    induction k with
    | zero => exact h
    | succ k ih => exact up _ (ih (fun _ => Nat.succ_pos _))
  next =>
    clear hd
    induction d with
    | zero => exact h
    | succ k ih => exact up _ ih

theorem name_walk (d : Nat) : ∀ {cs : Txt}, cs.all nameChar = true → walk (d, .out) cs = some (d, .out)
  | [], _ => rfl
  | c :: cs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have no : ∀ x, nameChar x = false → c ≠ x := fun x hx e => by rw [← e, h.1] at hx; cases hx
    have ho : opensPair c = false := by
      simp only [opensPair, List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨no _ (by decide), no _ (by decide), no _ (by decide), no _ (by decide), no _ (by decide), no _ (by decide), rfl⟩
    have hc : closesPair c = false := by
      simp only [closesPair, List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨no _ (by decide), no _ (by decide), no _ (by decide), no _ (by decide), no _ (by decide), no _ (by decide), rfl⟩
    have hs : step (d, .out) c = some (d, .out) := by
      simp [step, no '"' (by decide), no '‹' (by decide), no '／' (by decide), ho, hc]
    simp only [walk, hs, Option.bind_some]
    exact name_walk d h.2

theorem str_walk (d : Nat) : ∀ {cs : Txt}, strRest cs = true → walk (d, .str) cs = some (d, .out) := by
  intro cs
  fun_induction strRest cs with
  | case1 => intro h; cases h
  | case2 => intro _; simp [walk, step]
  | case3 c cs ih =>
    intro h
    simp only [Bool.and_eq_true] at h
    simp [walk, step, ih h.2]
  | case4 c cs h1 h2 ih =>
    intro h
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    have hb : c ≠ '\\' := by
      rintro rfl
      cases cs with
      | nil => simp [strRest] at h
      | cons x xs => exact h2 x xs rfl rfl
    simp [walk, step, h.1.1, hb, ih h.2]

theorem lean_walk (d : Nat) : ∀ {cs : Txt}, leanRest cs = true → walk (d, .lean) cs = some (d, .out) := by
  intro cs
  fun_induction leanRest cs with
  | case1 => intro h; cases h
  | case2 => intro _; simp [walk, step]
  | case3 c cs h1 ih =>
    intro h
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    simp [walk, step, h.1.1.1, ih h.2]

theorem tok_walk (G : Grammar) {scope : List Txt} {k : Tok} {cs : Txt} (h : G.tokOk scope k cs = true) (d : Nat) :
    walk (d, .out) cs = some (d, .out) := by
  simp only [Grammar.tokOk, Bool.and_eq_true] at h
  replace h := h.2
  have name {cs : Txt} (h : nameOk cs = true) : walk (d, .out) cs = some (d, .out) := by
    simp only [nameOk, Bool.and_eq_true] at h
    exact name_walk d h.1.1.2
  cases k with
  | var => simp only [Grammar.tokOk.kindOk, Bool.and_eq_true] at h; exact name h.2
  | const => simp only [Grammar.tokOk.kindOk, Bool.and_eq_true] at h; exact name h.1.2
  | field => simp only [Grammar.tokOk.kindOk, Bool.and_eq_true] at h; exact name h.2
  | name => exact name h
  | num =>
    simp only [Grammar.tokOk.kindOk, numOk, Bool.and_eq_true, List.all_eq_true] at h
    refine name_walk d (List.all_eq_true.2 fun c hc => ?_)
    simp [nameChar, Char.isAlphanum, h.1.2 c hc]
  | str =>
    simp only [Grammar.tokOk.kindOk] at h
    unfold strOk at h
    split at h
    · simp only [walk, step, ite_true, Option.bind_some]; exact str_walk d h
    · cases h
  | lean =>
    simp only [Grammar.tokOk.kindOk] at h
    unfold leanOk at h
    split at h
    · have : step (d, .out) '‹' = some (d, .lean) := by simp [step]
      simp only [walk, this, Option.bind_some]; exact lean_walk d h
    · cases h

mutual
/-- **Only a list of branches has a `／` outside of brackets, quotation marks and Lean's notation**, if
the words of the rules keep to that. -/
theorem tree_walk (G : Grammar) (hG : G.apart.1 = true) : ∀ (t : Tree) (scope : List Txt) (c : Cat), t.Ok G scope c →
    ∀ d, (c = .branches → 0 < d) → walk (d, .out) t.text = some (d, .out)
  | .tok k cs, scope, c, h, d, _ => tok_walk G h.2 d
  | .node r ks, scope, c, h, d, hd => by
    have hr := rule_walk (List.all_eq_true.1 (G.apart.2 hG) r h.1.1) d (fun e => hd (h.2.1 ▸ e))
    simp only [Option.bind_eq_some_iff] at hr
    obtain ⟨s, h1, h2⟩ := hr
    simp only [Tree.text]
    rw [walk_append, h1, Option.bind_some]
    exact kids_walk G hG ks r.holes scope s _ h.2.2 h2
theorem kids_walk (G : Grammar) (hG : G.apart.1 = true) : ∀ (ks : Kids) (hs : List (Cat × Txt)) (scope : List Txt)
    (s s' : Nat × Place), ks.Ok G scope hs → walkHoles s hs = some s' → walk s (ks.fill hs) = some s'
  | .nil, hs, scope, s, s', h, hw => by
    have h : hs = [] := h
    subst h; exact hw
  | .cons t ks, [], scope, s, s', h, _ => absurd h (by simp [Kids.Ok])
  | .cons t ks, (c, b) :: hs, scope, (d, p), s', h, hw => by
    simp only [walkHoles] at hw
    split at hw
    next hc =>
      obtain ⟨hp, hd⟩ := hc
      subst hp
      simp only [Option.bind_eq_some_iff] at hw
      obtain ⟨u, h1, h2⟩ := hw
      simp only [Kids.fill]
      rw [walk_append, tree_walk G hG t scope c h.1 d hd, Option.bind_some, walk_append, h1, Option.bind_some]
      exact kids_walk G hG ks hs _ u s' h.2 h2
    next => cases hw
end

/-! ## Whether the fixed words of a rule stand in a text

Most rules are ruled out by their words alone. `fits` looks for them once, in their order, without
asking what stands between them; a rule whose words do not stand there writes no such text
(`fill_fits`). Only there for speed. -/

/-- What follows the first place where the words `w` stand. -/
def dropTo (w : Txt) : Txt → Option Txt
  | [] => if w.isPrefixOf [] then some [] else none
  | c :: cs => if w.isPrefixOf (c :: cs) then some ((c :: cs).drop w.length) else dropTo w cs

def fits : List (Cat × Txt) → Txt → Bool
  | [], _ => true
  | (_, a) :: hs, cs => match dropTo a cs with
    | none => false
    | some r => fits hs r

theorem dropTo_spec {w : Txt} : ∀ {cs r : Txt}, dropTo w cs = some r → ∃ u, cs = u ++ (w ++ r)
  | [], r, h => by
    simp only [dropTo] at h
    split at h
    next hp =>
      cases h
      have : w = [] := by simpa using List.isPrefixOf_iff_prefix.1 hp
      exact ⟨[], by simp [this]⟩
    next => cases h
  | c :: cs, r, h => by
    simp only [dropTo] at h
    split at h
    next hp =>
      cases h
      obtain ⟨v, hv⟩ := List.isPrefixOf_iff_prefix.1 hp
      exact ⟨[], by rw [← hv]; simp⟩
    next =>
      obtain ⟨u, hu⟩ := dropTo_spec h
      exact ⟨c :: u, by rw [hu]; rfl⟩

theorem dropTo_append {w : Txt} (r : Txt) : ∀ p : Txt, ∃ q, dropTo w (p ++ (w ++ r)) = some (q ++ r)
  | [] => by
    refine ⟨[], ?_⟩
    have hp : w.isPrefixOf (w ++ r) = true := List.isPrefixOf_iff_prefix.2 (List.prefix_append _ _)
    cases hc : w ++ r with
    | nil => simp at hc; simp [dropTo, hc]
    | cons c cs =>
      rw [hc] at hp
      simp only [List.nil_append, dropTo, hp, ite_true]
      rw [← hc]; simp
  | x :: p => by
    simp only [List.cons_append, dropTo]
    split
    next =>
      refine ⟨(x :: (p ++ w)).drop w.length, ?_⟩
      have e : x :: (p ++ (w ++ r)) = (x :: (p ++ w)) ++ r := by simp
      rw [e, List.drop_append_of_le_length (by simp; omega)]
    next => exact dropTo_append r p

theorem fits_more : ∀ (hs : List (Cat × Txt)) (p r : Txt), fits hs r = true → fits hs (p ++ r) = true
  | [], _, _, _ => rfl
  | (_, a) :: hs, p, r, h => by
    simp only [fits] at h ⊢
    cases hd : dropTo a r with
    | none => simp [hd] at h
    | some r' =>
      simp only [hd] at h
      obtain ⟨u, hu⟩ := dropTo_spec hd
      obtain ⟨q, hq⟩ := dropTo_append (w := a) r' (p ++ u)
      rw [hu, ← List.append_assoc, hq]
      exact fits_more hs q r' h

/-- The words of a rule stand, in their order, in every text it writes. -/
theorem fill_fits (G : Grammar) : ∀ (ks : Kids) (scope : List Txt) (hs : List (Cat × Txt)),
    ks.Ok G scope hs → fits hs (ks.fill hs) = true
  | .nil, _, [], _ => rfl
  | .nil, _, _ :: _, h => by simp [Kids.Ok] at h
  | .cons _ _, _, [], h => by simp [Kids.Ok] at h
  | .cons t ks, scope, (c, a) :: hs, h => by
    simp only [Kids.fill, fits]
    obtain ⟨q, hq⟩ := dropTo_append (w := a) (ks.fill hs) t.text
    rw [hq]
    exact fits_more hs q _ (fill_fits G ks _ hs h.2)

/-! Most rules do not fit a text because a word of theirs does not stand in it at all, and `fits` finds that out only
at the end of the text, for every rule again. So the pairs of neighbouring characters of the text are noted once, and
a rule with a pair the text does not have is left out before (`wordsIn`). -/

/-- The pairs of neighbouring characters. -/
def pairs : Txt → List (Char × Char)
  | x :: y :: cs => (x, y) :: pairs (y :: cs)
  | _ => []

theorem pairs_append_right : ∀ (a b : Txt), ∀ q ∈ pairs b, q ∈ pairs (a ++ b)
  | [], _, _, h => h
  | [_], [], _, h => by simp [pairs] at h
  | [x], y :: b, q, h => by simp only [List.cons_append, List.nil_append, pairs]; exact .tail _ h
  | x :: y :: a, b, q, h => by
    simp only [List.cons_append, pairs]
    exact .tail _ (pairs_append_right (y :: a) b q h)

theorem pairs_append_left : ∀ (a b : Txt), ∀ q ∈ pairs a, q ∈ pairs (a ++ b)
  | [], _, _, h => by simp [pairs] at h
  | [_], _, _, h => by simp [pairs] at h
  | x :: y :: a, b, q, h => by
    simp only [List.cons_append, pairs, List.mem_cons] at h ⊢
    exact h.imp id fun h => pairs_append_left (y :: a) b q h

/-- Whether `has` knows every pair of the words between the places. -/
def wordsIn (has : Char × Char → Bool) (hs : List (Cat × Txt)) : Bool := hs.all fun p => (pairs p.2).all has

/-- A rule that fits a text has no pair of characters which the text has not. -/
theorem fits_wordsIn {has : Char × Char → Bool} : ∀ {hs : List (Cat × Txt)} {cs : Txt},
    (∀ q ∈ pairs cs, has q = true) → fits hs cs = true → wordsIn has hs = true
  | [], _, _, _ => rfl
  | (_, a) :: hs, cs, hh, h => by
    simp only [fits] at h
    cases hd : dropTo a cs with
    | none => simp [hd] at h
    | some r =>
      simp only [hd] at h
      obtain ⟨u, rfl⟩ := dropTo_spec hd
      have ih := fits_wordsIn (fun q hq => hh q (pairs_append_right u _ q (pairs_append_right a r q hq))) h
      simp only [wordsIn, List.all_cons, Bool.and_eq_true, List.all_eq_true] at ih ⊢
      exact ⟨fun q hq => hh q (pairs_append_right u _ q (pairs_append_left a r q hq)), ih⟩

structure WritersEntry (G : Grammar) where
  cat : Cat
  last : Option Char
  rules : { l : List Rule // l = writers G cat last }

/-- A table of `writers`, only there for speed: an entry carries its key and proof. -/
structure Index (G : Grammar) where
  map : Std.HashMap (Cat × Option Char) (WritersEntry G) := {}
  /-- The characters a rule can end with. -/
  lasts : { s : Std.HashSet Char // ∀ r ∈ G.rules, ∀ x, r.last = some x → s.contains x = true }

/-- A character no rule ends with leaves the rules whose last character is open. -/
theorem writers_other {G : Grammar} (c : Cat) {x : Char} (h : ∀ r ∈ G.rules, r.last ≠ some x) :
    writers G c none = writers G c (some x) := by
  refine List.filter_congr fun r hr => ?_
  have := h r hr
  cases hl : r.last <;> simp_all

def Index.entry {G : Grammar} (ix : Index G) (c : Cat) (ch : Option Char) :
    { l : List Rule // l = writers G c ch } :=
  match ix.map[(c, ch)]? with
  | some ⟨c', ch', l⟩ =>
    if h : c' = c ∧ ch' = ch then ⟨l.1, by rw [← h.1, ← h.2]; exact l.2⟩ else ⟨_, rfl⟩
  | none => ⟨_, rfl⟩

/-- The rules of a kind that can write a text ending with `ch`. For a character no rule ends with (most digits and
letters) the table has no entry of its own: without `writers_other` all rules would be gone through every time. -/
def Index.get {G : Grammar} (ix : Index G) (c : Cat) (ch : Option Char) :
    { l : List Rule // l = writers G c ch } :=
  if h : ch.all ix.lasts.1.contains = true then ix.entry c ch else
    ⟨(ix.entry c none).1, by
      rw [(ix.entry c none).2]
      cases ch with
      | none => rfl
      | some x => exact writers_other c fun r hr e => h (ix.lasts.2 r hr x e)⟩

def Index.build (G : Grammar) : Index G :=
  let cats := [Cat.line, .clause, .phrase, .phrases, .binders, .binder, .changes, .change, .field, .branches, .branch]
  let lasts := G.rules.filterMap Rule.last
  { map := cats.foldl (init := {}) fun ix c =>
      (none :: lasts.eraseDups.map some).foldl (init := ix) fun ix ch => ix.insert (c, ch) ⟨c, ch, ⟨_, rfl⟩⟩
    lasts := ⟨Std.HashSet.ofList lasts, fun r hr x hx => by
      rw [Std.HashSet.contains_ofList, List.contains_iff_mem]; exact List.mem_filterMap.2 ⟨r, hr, hx⟩⟩ }

/-! ## The search -/

/-- The search for the parts of a smaller text. -/
abbrev Rec (G : Grammar) :=
  (scope : List Txt) → (c : Cat) → (cs : Txt) → Tab G → Found G scope c cs × Tab G

/-- The search for the trees in the places `hs`. -/
abbrev RecK (G : Grammar) (hs : List (Cat × Txt)) :=
  (scope : List Txt) → (cs : Txt) → Tab G →
    { r : Res Kids // r.Says (CandK G scope hs cs) } × Tab G

/-- Candidates for the first place whose words have at least `i` characters. -/
def From (G : Grammar) (scope : List Txt) (c : Cat) (after : Txt) (hs : List (Cat × Txt)) (cs : Txt)
    (i : Nat) (ks : Kids) : Prop :=
  CandK G scope ((c, after) :: hs) cs ks ∧ ∃ t rest, ks = .cons t rest ∧ i ≤ t.text.length

/-- Candidates for the first place whose words are the first `i` characters. -/
def At (G : Grammar) (scope : List Txt) (c : Cat) (after : Txt) (hs : List (Cat × Txt)) (cs : Txt)
    (i : Nat) (ks : Kids) : Prop :=
  CandK G scope ((c, after) :: hs) cs ks ∧ ∃ t rest, ks = .cons t rest ∧ i = t.text.length

theorem from_iff {G : Grammar} {scope : List Txt} {c : Cat} {after : Txt} {hs : List (Cat × Txt)}
    {cs : Txt} {i : Nat} (ks : Kids) :
    From G scope c after hs cs i ks ↔ At G scope c after hs cs i ks ∨ From G scope c after hs cs (i + 1) ks := by
  constructor
  · rintro ⟨h, t, rest, rfl, hi⟩
    rcases Nat.eq_or_lt_of_le hi with e | l
    · exact .inl ⟨h, t, rest, rfl, e⟩
    · exact .inr ⟨h, t, rest, rfl, l⟩
  · rintro (⟨h, t, rest, rfl, hi⟩ | ⟨h, t, rest, rfl, hi⟩)
    · exact ⟨h, t, rest, rfl, Nat.le_of_eq hi⟩
    · exact ⟨h, t, rest, rfl, by omega⟩

/-- What a candidate that takes the first `i` characters for its first tree is made of. -/
theorem at_iff {G : Grammar} {scope : List Txt} {c : Cat} {after : Txt} {hs : List (Cat × Txt)}
    {cs : Txt} {i : Nat} (hi : i ≤ cs.length) (t : Tree) (rest : Kids) :
    At G scope c after hs cs i (.cons t rest) ↔
      Cand G scope c (cs.take i) t ∧ after <+: cs.drop i ∧
        CandK G (t.names ++ scope) hs ((cs.drop i).drop after.length) rest := by
  simp only [At, CandK, Cand, Kids.Ok, Kids.fill]
  constructor
  · rintro ⟨⟨⟨ho, hk⟩, hcs⟩, t', r', heq, hl⟩
    injection heq with e1 e2
    subst e1 e2 hl hcs
    simp [ho, hk]
  · rintro ⟨⟨ho, ht⟩, ⟨w, hw⟩, hk, hr⟩
    refine ⟨⟨⟨ho, hk⟩, ?_⟩, t, rest, rfl, ?_⟩
    · rw [ht, hr, ← hw]
      simp only [List.drop_left]
      rw [hw, List.take_append_drop]
    · rw [ht, List.length_take]; omega

variable {G : Grammar}

/-- The first tree takes exactly the first `i` characters. `pr`: whether they can be the words of a tree of
this kind at all, as far as the caller (`splits`) sees it, which looks at each character once for all `i`.
Whether the text ends with the words after the last place is asked without the length of `rest`: `splits` asks it
at every `i`, and `Tab.work` counts a text once, not once for every `i`. -/
def atSplit (rec : Rec G) {hs : List (Cat × Txt)} (recK : RecK G hs) (c : Cat) (after : Txt)
    (scope : List Txt) (cs : Txt) (i : Nat) (hi : i ≤ cs.length) (rest : Txt) (hrest : rest = cs.drop i)
    (pr : Bool) (hpr : ∀ t, Cand G scope c (cs.take i) t → pr = true) (tab : Tab G) :
    { r : Res Kids // r.Says (At G scope c after hs cs i) } × Tab G :=
  if hp : pr = true ∧ after <+: rest ∧ (hs = [] → rest.drop after.length = []) then
    match rec scope c (cs.take i) tab with
    | (⟨.none, h⟩, tab) =>
      (⟨.none, fun ks hk => by
        obtain ⟨t, r, rfl, _⟩ := hk.2
        exact h t ((at_iff hi t r).1 hk).1⟩, tab)
    | (⟨.unsure, _⟩, tab) => (⟨.unsure, trivial⟩, tab)
    | (⟨.one t, h⟩, tab) =>
      let go (f : { r : Res Kids // r.Says (CandK G (t.names ++ scope) hs (rest.drop after.length)) }) :
          { r : Res Kids // r.Says (At G scope c after hs cs i) } :=
        match f with
        | ⟨.none, hr⟩ => ⟨.none, fun ks hk => by
            obtain ⟨t', r', rfl, _⟩ := hk.2
            have hk := (at_iff hi t' r').1 hk
            have e := h.2 t' hk.1
            subst e hrest
            exact hr r' hk.2.2⟩
        | ⟨.unsure, _⟩ => ⟨.unsure, trivial⟩
        | ⟨.one r, hr⟩ => ⟨.one (.cons t r), by
            subst hrest
            refine ⟨(at_iff hi t r).2 ⟨h.1, hp.2.1, hr.1⟩, fun ks hk => ?_⟩
            obtain ⟨t', r', rfl, _⟩ := hk.2
            have hk := (at_iff hi t' r').1 hk
            have e := h.2 t' hk.1
            subst e
            rw [hr.2 r' hk.2.2]⟩
      if hn : t.names = [] then
        let (f, tab) := recK scope (rest.drop after.length) tab
        (go ⟨f.1, by rw [hn]; exact f.2⟩, tab)
      else
        let (f, tab) := recK (t.names ++ scope) (rest.drop after.length) tab
        (go f, tab)
  else
    (⟨.none, fun ks hk => by
      subst hrest
      obtain ⟨t, r, rfl, _⟩ := hk.2
      have hk := (at_iff hi t r).1 hk
      refine hp ⟨hpr t hk.1, hk.2.1, fun he => ?_⟩
      subst he
      obtain ⟨ho, hf⟩ : CandK G _ [] _ r := hk.2.2
      cases r with
      | cons _ _ => simp [Kids.Ok] at ho
      | nil =>
        obtain ⟨w, hw⟩ := hk.2.1
        rw [← hw] at hf ⊢
        simp [Kids.fill] at hf
        simp [← hf]⟩, tab)

/-- Whether the words of a tree of the kind `c` have no `／` outside (`tree_walk`). -/
def plainKind (G : Grammar) (c : Cat) : Bool := G.apart.1 && c != .branches

/-- What is known after the first characters `a` of a text: `d` brackets are open, and `s` where they end,
if the kind has no `／` outside (`look`). -/
def Seen (look : Bool) (a : Txt) (d : Nat) (s : Nat × Place) : Prop :=
  depth 0 a = some d ∧ (look = true → walk (0, .out) a = some s)

/-- One more character. Nothing: no tree of the kind has such a beginning (`next_none`). -/
def next (look : Bool) (d : Nat) (s : Nat × Place) (x : Char) : Option (Nat × (Nat × Place)) :=
  match depth d [x] with
  | none => none
  | some d => if look then (step s x).map (d, ·) else some (d, s)

theorem next_seen {look : Bool} {a : Txt} {d d' : Nat} {s s' : Nat × Place} {x : Char} (h : Seen look a d s)
    (hn : next look d s x = some (d', s')) : Seen look (a ++ [x]) d' s' := by
  simp only [next] at hn
  split at hn
  next => cases hn
  next e he =>
    split at hn
    next hl =>
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hn
      obtain ⟨u, hu, rfl, rfl⟩ := hn
      refine ⟨by rw [depth_append, h.1]; exact he, fun _ => ?_⟩
      rw [walk_append, h.2 hl]; simp [walk, hu]
    next hl =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hn
      obtain ⟨rfl, rfl⟩ := hn
      exact ⟨by rw [depth_append, h.1]; exact he, fun h => absurd h hl⟩

/-- The words of a tree do not begin with `a` and the character after which nothing is possible. -/
theorem next_none {scope : List Txt} {c : Cat} {a b : Txt} {d : Nat} {s : Nat × Place} {x : Char} {t : Tree}
    (h : Seen (plainKind G c) a d s) (hn : next (plainKind G c) d s x = none) (ht : t.Ok G scope c)
    (he : t.text = a ++ [x] ++ b) : False := by
  simp only [next] at hn
  split at hn
  next hd =>
    have := tree_paired G t _ _ ht
    rw [he, List.append_assoc, paired, depth_append, h.1, Option.bind_some, depth_append, hd] at this
    simp at this
  next =>
    split at hn
    next hl =>
      have h2 := h.2 hl
      simp only [plainKind, Bool.and_eq_true, bne_iff_ne, ne_eq] at hl
      have := tree_walk G hl.1 t _ _ ht 0 (fun e => absurd e hl.2)
      simp only [Option.map_eq_none_iff] at hn
      rw [he, List.append_assoc, walk_append, h2, Option.bind_some, walk_append] at this
      simp [walk, hn] at this
    next => cases hn

/-- Whether the characters seen can be the words of a tree. -/
def closed (look : Bool) (d : Nat) (s : Nat × Place) : Bool := d == 0 && (!look || s == (0, .out))

theorem closed_of {scope : List Txt} {c : Cat} {a : Txt} {d : Nat} {s : Nat × Place} (h : Seen (plainKind G c) a d s)
    (t : Tree) (ht : Cand G scope c a t) : closed (plainKind G c) d s = true := by
  obtain ⟨ho, rfl⟩ := ht
  have hp := tree_paired G t _ _ ho
  rw [paired, h.1] at hp
  simp only [closed, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨by simpa using hp, ?_⟩
  cases hl : plainKind G c with
  | false => exact .inl rfl
  | true =>
    have h2 := h.2 hl
    simp only [plainKind, Bool.and_eq_true, bne_iff_ne, ne_eq] at hl
    rw [tree_walk G hl.1 t _ _ ho 0 (fun e => absurd e hl.2)] at h2
    exact .inr (by simpa using (Option.some.inj h2).symm)

theorem take_succ_of {cs rest : Txt} {x : Char} {i : Nat} (hr : x :: rest = cs.drop i) :
    cs.take (i + 1) = cs.take i ++ [x] := by
  rw [List.take_add, ← hr]; rfl

/-- The first tree takes `i` or more characters; `rest` is what follows the first `i`, `d` and `s` say
what was seen in them (`Seen`). The search ends where no tree of the kind can go on: a bracket is closed
that was not opened (`tree_paired`), or, for all kinds but the list of branches, a `／` stands outside
(`tree_walk`). Without the second, a list of `n` branches was looked at as one branch from every branch to
every later one. -/
def splits (rec : Rec G) {hs : List (Cat × Txt)} (recK : RecK G hs) (c : Cat) (after : Txt)
    (scope : List Txt) (cs : Txt) (look : Bool) (hlook : look = plainKind G c) :
    (rest : Txt) → (i : Nat) → i ≤ cs.length → rest = cs.drop i →
    (d : Nat) → (s : Nat × Place) → Seen look (cs.take i) d s → Tab G →
    { r : Res Kids // r.Says (From G scope c after hs cs i) } × Tab G
  | [], i, hi, hr, d, s, hd, tab =>
    let (a, tab) := atSplit rec recK c after scope cs i hi [] hr (closed look d s)
      (by subst hlook; exact closed_of hd) tab
    (⟨a.1, by
      have hlen : cs.length ≤ i := by simpa using hr.symm
      have hno : (Res.none : Res Kids).Says (From G scope c after hs cs (i + 1)) := by
        rintro ks ⟨⟨_, ht⟩, t, r, rfl, hl⟩
        have := congrArg List.length ht
        simp [Kids.fill] at this; omega
      have := Res.or_says a.2 hno (fun ks => from_iff ks)
      revert this; cases a.1 <;> exact id⟩, tab)
  | x :: rest, i, hi, hr, d, s, hd, tab =>
    let (a, tab) := atSplit rec recK c after scope cs i hi (x :: rest) hr (closed look d s)
      (by subst hlook; exact closed_of hd) tab
    have hlt : i + 1 ≤ cs.length := by
      have := congrArg List.length hr; simp at this; omega
    match hx : next look d s x with
    | some (d', s') =>
      let (b, tab) := splits rec recK c after scope cs look hlook rest (i + 1) hlt
        (by rw [← List.drop_drop, ← hr]; rfl) d' s' (by rw [take_succ_of hr]; exact next_seen hd hx) tab
      (⟨a.1.or b.1, Res.or_says a.2 b.2 (fun ks => from_iff ks)⟩, tab)
    | none =>
      (⟨a.1, by
        have hno : (Res.none : Res Kids).Says (From G scope c after hs cs (i + 1)) := by
          rintro ks ⟨⟨ho, ht⟩, t, r, rfl, hl⟩
          subst hlook
          have hcut : t.text.take (i + 1) = cs.take (i + 1) := by
            rw [← ht]; simp only [Kids.fill]; rw [List.take_append_of_le_length hl]
          refine next_none (b := t.text.drop (i + 1)) hd hx ho.1 ?_
          rw [← take_succ_of hr, ← hcut, List.take_append_drop]
        have := Res.or_says a.2 hno (fun ks => from_iff ks)
        revert this; cases a.1 <;> exact id⟩, tab)

/-- The trees in the places of a rule. -/
def places (rec : Rec G) : (hs : List (Cat × Txt)) → RecK G hs
  | [], _, cs, tab =>
    (if h : cs = [] then ⟨.one .nil, ⟨rfl, by rw [h]; rfl⟩, fun ks hk => by
        cases ks with
        | nil => rfl
        | cons _ _ => exact absurd hk.1 (by simp [Kids.Ok])⟩
      else ⟨.none, fun ks hk => by
        cases ks with
        | nil => exact h hk.2.symm
        | cons _ _ => exact absurd hk.1 (by simp [Kids.Ok])⟩, tab)
  | (c, after) :: hs, scope, cs, tab =>
    let (a, tab) := splits rec (places rec hs) c after scope cs _ rfl cs 0 (Nat.zero_le _) rfl 0 (0, .out) ⟨rfl, fun _ => rfl⟩ tab
    (⟨a.1, by
      refine a.2.congr fun ks => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
      cases ks with
      | nil => exact absurd h.1 (by simp [Kids.Ok])
      | cons t r => exact ⟨t, r, rfl, Nat.zero_le _⟩⟩, tab)

/-- The trees that begin with one of the rules `rs`. `has`: the pairs of the text (`wordsIn`), only there for speed. -/
def byRules (rec : Rec G) (scope : List Txt) (c : Cat) (cs : Txt) (has : Char × Char → Bool)
    (hhas : ∀ q ∈ pairs cs, has q = true) :
    (rs : List Rule) → (∀ r ∈ rs, r ∈ G.rules ∧ r.cat = c) → Tab G →
    { r : Res Tree // r.Says (fun t => Cand G scope c cs t ∧ ∃ r ks, t = .node r ks ∧ r ∈ rs) } × Tab G
  | [], _, tab => (⟨.none, by rintro t ⟨_, r, ks, _, h⟩; cases h⟩, tab)
  | r :: rs, hrs, tab =>
    have hr := hrs r (.head _)
    let first : { x : Res Tree // x.Says (fun t => Cand G scope c cs t ∧ ∃ ks, t = .node r ks) } × Tab G :=
      if hp : r.head <+: cs ∧ r.hidden scope = false ∧ wordsIn has r.holes = true ∧ fits r.holes (cs.drop r.head.length) = true then
        let (k, tab) := places rec r.holes scope (cs.drop r.head.length) tab
        have key : ∀ ks, Cand G scope c cs (.node r ks) ↔ CandK G scope r.holes (cs.drop r.head.length) ks := by
          intro ks
          obtain ⟨⟨w, hw⟩, hh, _⟩ := hp
          subst hw
          simp [Cand, CandK, Tree.Ok, Tree.text, hr.1, hr.2, hh]
        (match k with
        | ⟨.none, h⟩ => ⟨.none, by rintro t ⟨ht, ks, rfl⟩; exact h ks ((key ks).1 ht)⟩
        | ⟨.unsure, _⟩ => ⟨.unsure, trivial⟩
        | ⟨.one ks, h⟩ => ⟨.one (.node r ks), ⟨(key ks).2 h.1, ks, rfl⟩, by
            rintro t ⟨ht, ks', rfl⟩; rw [h.2 ks' ((key ks').1 ht)]⟩, tab)
      else (⟨.none, by
        rintro t ⟨⟨ho, ht⟩, ks, rfl⟩
        have hf : fits r.holes (cs.drop r.head.length) = true := by
          rw [← ht]
          simpa [Tree.text] using fill_fits G ks _ _ ho.2.2
        exact hp ⟨⟨_, ht⟩, ho.1.2, fits_wordsIn (fun q hq => hhas q (by
          rw [← List.take_append_drop r.head.length cs]; exact pairs_append_right _ _ q hq)) hf, hf⟩⟩, tab)
    let (a, tab) := first
    let (b, tab) := byRules rec scope c cs has hhas rs (fun r' h' => hrs r' (.tail _ h')) tab
    (⟨a.1.or b.1, Res.or_says a.2 b.2 (fun t => by
      constructor
      · rintro ⟨h, r', ks, rfl, hm⟩
        rcases List.mem_cons.1 hm with rfl | hm
        · exact .inl ⟨h, ks, rfl⟩
        · exact .inr ⟨h, r', ks, rfl, hm⟩
      · rintro (⟨h, ks, rfl⟩ | ⟨h, r', ks, rfl, hm⟩)
        · exact ⟨h, r, ks, rfl, .head _⟩
        · exact ⟨h, r', ks, rfl, .tail _ hm⟩)⟩, tab)

/-- The trees that are one unsplit part of one of the kinds `ks`. -/
def byTokens (G : Grammar) (scope : List Txt) (c : Cat) (cs : Txt) : (ks : List Tok) → (∀ k ∈ ks, k ∈ c.tokens) →
    { r : Res Tree // r.Says (fun t => Cand G scope c cs t ∧ ∃ k, t = .tok k cs ∧ k ∈ ks) }
  | [], _ => ⟨.none, by rintro t ⟨_, k, _, h⟩; cases h⟩
  | k :: ks, hk =>
    let a : { r : Res Tree // r.Says (fun t => Cand G scope c cs t ∧ t = .tok k cs) } :=
      if h : G.tokOk scope k cs = true then
        ⟨.one (.tok k cs), ⟨⟨⟨hk k (.head _), h⟩, rfl⟩, rfl⟩, fun _ hb => hb.2⟩
      else ⟨.none, by rintro t ⟨⟨ho, _⟩, rfl⟩; exact h ho.2⟩
    let b := byTokens G scope c cs ks (fun k' h' => hk k' (.tail _ h'))
    ⟨a.1.or b.1, Res.or_says a.2 b.2 (fun t => by
      constructor
      · rintro ⟨h, k', rfl, hm⟩
        rcases List.mem_cons.1 hm with rfl | hm
        · exact .inl ⟨h, rfl⟩
        · exact .inr ⟨h, k', rfl, hm⟩
      · rintro (⟨h, rfl⟩ | ⟨h, k', rfl, hm⟩)
        · exact ⟨h, k, rfl, .head _⟩
        · exact ⟨h, k', rfl, .tail _ hm⟩)⟩

/-- 意味: 文字の列を、その文字になる構造に戻す。`fuel` は探す深さの上限、`workLimit` は調べる量（部品の文字数の
合計）の上限で、どちらかを超えれば何も主張しない（`unsure`）。 -/
def parse (ix : Index G) : Nat → Rec G
  | 0, _, _, _, tab => (⟨.unsure, trivial⟩, tab)
  | fuel + 1, scope, c, cs, tab =>
    match tab.find? scope c cs with
    | some f => (f, tab)
    | none =>
      if tab.work > workLimit then (⟨.unsure, trivial⟩, tab) else
      let a := byTokens G scope c cs c.tokens (fun _ h => h)
      let rs := ix.get c cs.getLast?
      let ps := Std.HashSet.ofList (pairs cs)
      let (b, tab) := byRules (parse ix fuel) scope c cs ps.contains (fun q hq => by
        simpa [ps, Std.HashSet.contains_ofList] using hq) rs.1 (fun r h => by
        rw [rs.2] at h
        simp only [writers, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at h
        exact ⟨h.1, h.2.1⟩) tab
      let f : Found G scope c cs := ⟨a.1.or b.1, Res.or_says a.2 b.2 (fun t => by
        constructor
        · intro h
          cases t with
          | tok k x =>
            have hx : x = cs := h.2
            subst hx
            exact .inl ⟨h, k, rfl, h.1.1⟩
          | node r ks => exact .inr ⟨h, r, ks, rfl, by rw [rs.2]; exact mem_writers G h⟩
        · rintro (h | h) <;> exact h.1)⟩
      (f, tab.insert ⟨scope, c, cs, f⟩)

end Flowtract.Reading
