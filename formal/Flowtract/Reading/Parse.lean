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

/-- What was found so far, per names in scope, kind and text. An entry carries its own key
and proof, so that nothing has to be known about the table. One table serves a whole reading;
`work` is the work done so far (`workLimit`): the characters of the parts looked at, with a
constant for each part. -/
structure Tab (G : Grammar) where
  map : Std.HashMap (List Txt × Cat × Txt) (Entry G) := {}
  work : Nat := 0

def Tab.insert {G : Grammar} (tab : Tab G) (e : Entry G) : Tab G :=
  { map := tab.map.insert (e.scope, e.cat, e.text) e, work := tab.work + 100 + e.text.length }

/-- How much work one reading may take (`Tab.work`). It keeps one proposition from using up the
time of a whole catalog, whatever its size: a reading that needs more ends in `unsure` and is
not shown, with that reason. The time of a search grows with the characters looked at, not with
the number of the parts alone. -/
def workLimit : Nat := 20000000

def Tab.find? {G : Grammar} (tab : Tab G) (scope : List Txt) (c : Cat) (cs : Txt) :
    Option (Found G scope c cs) :=
  match tab.map[(scope, c, cs)]? with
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

structure WritersEntry (G : Grammar) where
  cat : Cat
  last : Option Char
  rules : { l : List Rule // l = writers G cat last }

/-- A table of `writers`, only there for speed: an entry carries its key and proof. -/
abbrev Index (G : Grammar) := Std.HashMap (Cat × Option Char) (WritersEntry G)

def Index.get {G : Grammar} (ix : Index G) (c : Cat) (ch : Option Char) :
    { l : List Rule // l = writers G c ch } :=
  match ix[(c, ch)]? with
  | some ⟨c', ch', l⟩ =>
    if h : c' = c ∧ ch' = ch then ⟨l.1, by rw [← h.1, ← h.2]; exact l.2⟩ else ⟨_, rfl⟩
  | none => ⟨_, rfl⟩

def Index.build (G : Grammar) : Index G :=
  let cats := [Cat.line, .clause, .phrase, .phrases, .binders, .binder, .changes, .change, .field, .branches, .branch]
  let lasts := (G.rules.filterMap Rule.last).eraseDups
  cats.foldl (init := {}) fun ix c =>
    (none :: lasts.map some).foldl (init := ix) fun ix ch => ix.insert (c, ch) ⟨c, ch, ⟨_, rfl⟩⟩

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

/-- The first tree takes exactly the first `i` characters. `pr`: whether their brackets are in
pairs, known to the caller (`splits`), which counts them once for all `i`. -/
def atSplit (rec : Rec G) {hs : List (Cat × Txt)} (recK : RecK G hs) (c : Cat) (after : Txt)
    (scope : List Txt) (cs : Txt) (i : Nat) (hi : i ≤ cs.length) (rest : Txt) (hrest : rest = cs.drop i)
    (pr : Bool) (hpr : paired (cs.take i) = pr) (tab : Tab G) :
    { r : Res Kids // r.Says (At G scope c after hs cs i) } × Tab G :=
  if hp : pr = true ∧ after <+: rest ∧ (hs = [] → after.length = rest.length) then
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
      refine hp ⟨hpr.symm.trans (hk.1.2 ▸ tree_paired G t _ _ hk.1.1), hk.2.1, fun he => ?_⟩
      subst he
      obtain ⟨ho, hf⟩ : CandK G _ [] _ r := hk.2.2
      cases r with
      | cons _ _ => simp [Kids.Ok] at ho
      | nil =>
        obtain ⟨w, hw⟩ := hk.2.1
        rw [← hw] at hf ⊢
        simp [Kids.fill] at hf
        simp [← hf]⟩, tab)

/-- How many brackets are open after one more character. -/
theorem depth_take_succ {cs rest : Txt} {x : Char} {i d : Nat} (hr : x :: rest = cs.drop i)
    (hd : depth 0 (cs.take i) = some d) : depth 0 (cs.take (i + 1)) = depth d [x] := by
  have ht : cs.take (i + 1) = cs.take i ++ [x] := by
    rw [List.take_add, ← hr]; rfl
  rw [ht, depth_append, hd]; rfl

/-- Once a bracket is closed that was not opened, no longer beginning has its brackets in pairs. -/
theorem depth_none_take {cs : Txt} {i j : Nat} (h : depth 0 (cs.take i) = none) (hij : i ≤ j) :
    depth 0 (cs.take j) = none := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [List.take_add, depth_append, h]; rfl

/-- The first tree takes `i` or more characters; `rest` is what follows the first `i`, `d` the
number of brackets open after them. The search ends where a bracket is closed that was not
opened: no tree has such a beginning (`tree_paired`). -/
def splits (rec : Rec G) {hs : List (Cat × Txt)} (recK : RecK G hs) (c : Cat) (after : Txt)
    (scope : List Txt) (cs : Txt) : (rest : Txt) → (i : Nat) → i ≤ cs.length → rest = cs.drop i →
    (d : Nat) → depth 0 (cs.take i) = some d → Tab G → { r : Res Kids // r.Says (From G scope c after hs cs i) } × Tab G
  | [], i, hi, hr, d, hd, tab =>
    let (a, tab) := atSplit rec recK c after scope cs i hi [] hr (d == 0) (by simp [paired, hd]) tab
    (⟨a.1, by
      have hlen : cs.length ≤ i := by simpa using hr.symm
      have hno : (Res.none : Res Kids).Says (From G scope c after hs cs (i + 1)) := by
        rintro ks ⟨⟨_, ht⟩, t, r, rfl, hl⟩
        have := congrArg List.length ht
        simp [Kids.fill] at this; omega
      have := Res.or_says a.2 hno (fun ks => from_iff ks)
      revert this; cases a.1 <;> exact id⟩, tab)
  | x :: rest, i, hi, hr, d, hd, tab =>
    let (a, tab) := atSplit rec recK c after scope cs i hi (x :: rest) hr (d == 0) (by simp [paired, hd]) tab
    have hlt : i + 1 ≤ cs.length := by
      have := congrArg List.length hr; simp at this; omega
    match hx : depth d [x] with
    | some d' =>
      let (b, tab) := splits rec recK c after scope cs rest (i + 1) hlt
        (by rw [← List.drop_drop, ← hr]; rfl) d' ((depth_take_succ hr hd).trans hx) tab
      (⟨a.1.or b.1, Res.or_says a.2 b.2 (fun ks => from_iff ks)⟩, tab)
    | none =>
      (⟨a.1, by
        have hno : (Res.none : Res Kids).Says (From G scope c after hs cs (i + 1)) := by
          rintro ks ⟨⟨ho, ht⟩, t, r, rfl, hl⟩
          have hp := tree_paired G t _ _ ho.1
          have hcut : cs.take t.text.length = t.text := by
            rw [← ht]; simp [Kids.fill]
          have := depth_none_take ((depth_take_succ hr hd).trans hx) hl
          rw [hcut] at this
          simp [paired, this] at hp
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
    let (a, tab) := splits rec (places rec hs) c after scope cs cs 0 (Nat.zero_le _) rfl 0 rfl tab
    (⟨a.1, by
      refine a.2.congr fun ks => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
      cases ks with
      | nil => exact absurd h.1 (by simp [Kids.Ok])
      | cons t r => exact ⟨t, r, rfl, Nat.zero_le _⟩⟩, tab)

/-- The trees that begin with one of the rules `rs`. -/
def byRules (rec : Rec G) (scope : List Txt) (c : Cat) (cs : Txt) :
    (rs : List Rule) → (∀ r ∈ rs, r ∈ G.rules ∧ r.cat = c) → Tab G →
    { r : Res Tree // r.Says (fun t => Cand G scope c cs t ∧ ∃ r ks, t = .node r ks ∧ r ∈ rs) } × Tab G
  | [], _, tab => (⟨.none, by rintro t ⟨_, r, ks, _, h⟩; cases h⟩, tab)
  | r :: rs, hrs, tab =>
    have hr := hrs r (.head _)
    let first : { x : Res Tree // x.Says (fun t => Cand G scope c cs t ∧ ∃ ks, t = .node r ks) } × Tab G :=
      if hp : r.head <+: cs ∧ r.hidden scope = false ∧ fits r.holes (cs.drop r.head.length) = true then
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
        refine hp ⟨⟨_, ht⟩, ho.1.2, ?_⟩
        rw [← ht]
        simpa [Tree.text] using fill_fits G ks _ _ ho.2.2⟩, tab)
    let (a, tab) := first
    let (b, tab) := byRules rec scope c cs rs (fun r' h' => hrs r' (.tail _ h')) tab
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
      let (b, tab) := byRules (parse ix fuel) scope c cs rs.1 (fun r h => by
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
