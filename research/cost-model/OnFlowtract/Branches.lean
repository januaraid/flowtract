import OnFlowtract.Splits
import OnFlowtract.ParseWork
import Flowtract.Reading.Ja

/-!
# A list of branches, over all its levels

`branches_two` is one step. Here the text gets shorter with every step and the parts do not overlap, so the whole list is
bounded in the length of its text (`list_linear`), for `Flowtract.Reading.parse` as the product runs it.
-/

namespace OnFlowtract
open Flowtract.Reading

variable {G : Grammar}

/-- What the search for a part of the kind `c` adds to `μ`, by the length of its text. -/
def Adds (μ : Tab G → Nat) (c : Cat) (W : Nat → Nat) (rec : Rec G) : Prop :=
  ∀ scope cs tab, μ (rec scope c cs tab).2 ≤ μ tab + W cs.length

def AddsK (μ : Tab G → Nat) (K : Nat → Nat) {hs : List (Cat × Txt)} (recK : RecK G hs) : Prop :=
  ∀ scope cs tab, μ (recK scope cs tab).2 ≤ μ tab + K cs.length

/-- Whether the text has no `／` outside of everything, going on from `d` and `s`. -/
def through : Txt → Nat → Nat × Place → Bool
  | [], _, _ => true
  | x :: rest, d, s => match next true d s x with
    | none => false
    | some (d', s') => through rest d' s'

section
variable {μ : Tab G → Nat} {rec : Rec G} {scope : List Txt} {cs : Txt} {c : Cat} {look : Bool} {hlook : look = plainKind G c} {W K : Nat → Nat}

theorem atSplit_adds_at {hs : List (Cat × Txt)} {recK : RecK G hs} {after : Txt} {i : Nat} {hi : i ≤ cs.length} {rest : Txt}
    {hr : rest = cs.drop i} {pr : Bool} {hpr : ∀ t, Cand G scope c (cs.take i) t → pr = true} {tab : Tab G}
    (hW : Adds μ c W rec) (hK : AddsK μ K recK) :
    μ (atSplit rec recK c after scope cs i hi rest hr pr hpr tab).2 ≤ μ tab + W i + K (rest.drop after.length).length := by
  refine atSplit_ind (P := fun t => μ t ≤ μ tab) (Q := fun t => μ t ≤ μ tab + W i)
    (R := fun t => μ t ≤ μ tab + W i + K (rest.drop after.length).length)
    (fun _ => ?_) (fun s t h => ?_) (fun _ h => by omega) (fun _ h => by omega) (Nat.le_refl _)
  · have := hW scope (cs.take i) tab
    rwa [List.length_take, Nat.min_eq_left hi] at this
  · have := hK s (rest.drop after.length) t; omega

/-- The last place of a rule is tried with the whole text. -/
theorem last_at {recK : RecK G []} (hW : Adds μ c W rec) (hK : AddsK μ (fun _ => 0) recK) :
    ∀ (rest : Txt) (i : Nat) (hi : i ≤ cs.length) (hr : rest = cs.drop i) (d : Nat) (s : Nat × Place) (hs' : Seen look (cs.take i) d s)
      (tab : Tab G), μ (splits rec recK c [] scope cs look hlook rest i hi hr d s hs' tab).2 ≤ μ tab + W cs.length
  | [], i, hi, hr, d, s, hs', tab => by
    obtain ⟨hpr, h⟩ := splits_end (rec := rec) (recK := recK) (after := []) (scope := scope)
      (hlook := hlook) (hi := hi) (hr := hr) (hs' := hs') (tab := tab)
    obtain rfl : i = cs.length := by have := congrArg List.length hr; simp at this; omega
    rw [h]
    exact atSplit_adds_at hW hK
  | x :: rest, i, hi, hr, d, s, hs', tab => by
    obtain ⟨hpr, ⟨-, h⟩ | ⟨d', s', h1, h2, h3, -, h⟩⟩ := splits_step (rec := rec) (recK := recK) (after := []) (scope := scope)
      (hlook := hlook) (hi := hi) (hr := hr) (hs' := hs') (tab := tab) <;> rw [h, atSplit_skips (by simp [Tried])]
    · exact Nat.le_add_right _ _
    · exact last_at hW hK rest _ _ _ _ _ _ tab

/-- It is not tried at all if a `／` stands before it. -/
theorem last_none {recK : RecK G []} (hc : plainKind G c = true) :
    ∀ (rest : Txt) (i : Nat) (hi : i ≤ cs.length) (hr : rest = cs.drop i) (d : Nat) (s : Nat × Place) (hs' : Seen look (cs.take i) d s)
      (tab : Tab G), through rest d s = false → (splits rec recK c [] scope cs look hlook rest i hi hr d s hs' tab).2 = tab
  | [], _, _, _, _, _, _, _, ht => by cases ht
  | x :: rest, i, hi, hr, d, s, hs', tab, ht => by
    obtain ⟨hpr, ⟨-, h⟩ | ⟨d', s', h1, h2, h3, hn, h⟩⟩ := splits_step (rec := rec) (recK := recK) (after := []) (scope := scope)
      (hlook := hlook) (hi := hi) (hr := hr) (hs' := hs') (tab := tab) <;> rw [h, atSplit_skips (by simp [Tried])]
    have hn : next true d s x = some (d', s') := by rw [← hn, hlook, hc]
    exact last_none hc rest _ _ _ _ _ _ tab (by simpa [through, hn] using ht)

/-- Where a place is tried before a `／`, the search ends. -/
theorem tried_stops {hs : List (Cat × Txt)} {more rest : Txt} {x : Char} {d : Nat} {s : Nat × Place} (hl : look = true)
    (h : Tried hs ('／' :: more) (x :: rest) (closed look d s)) : next true d s x = none := by
  obtain ⟨hcl, hx, -⟩ := h
  obtain rfl : '／' = x := (List.cons_prefix_cons.1 hx).1
  subst hl
  simp only [closed, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hcl
  obtain ⟨rfl, rfl⟩ := hcl
  decide

/-- A text without `／` outside is not searched for one. -/
theorem before_none {hs : List (Cat × Txt)} {recK : RecK G hs} {more : Txt} (hc : plainKind G c = true) :
    ∀ (rest : Txt) (i : Nat) (hi : i ≤ cs.length) (hr : rest = cs.drop i) (d : Nat) (s : Nat × Place) (hs' : Seen look (cs.take i) d s)
      (tab : Tab G), through rest d s = true → (splits rec recK c ('／' :: more) scope cs look hlook rest i hi hr d s hs' tab).2 = tab
  | [], i, hi, hr, d, s, hs', tab, _ => by
    obtain ⟨hpr, h⟩ := splits_end (rec := rec) (recK := recK) (after := '／' :: more) (scope := scope)
      (hlook := hlook) (hi := hi) (hr := hr) (hs' := hs') (tab := tab)
    rw [h, atSplit_skips (by simp [Tried])]
  | x :: rest, i, hi, hr, d, s, hs', tab, ht => by
    have hno : ¬ Tried hs ('／' :: more) (x :: rest) (closed look d s) := fun h => by
      simp [through, tried_stops (hlook.trans hc) h] at ht
    obtain ⟨hpr, ⟨-, h⟩ | ⟨d', s', h1, h2, h3, hn, h⟩⟩ := splits_step (rec := rec) (recK := recK) (after := '／' :: more) (scope := scope)
      (hlook := hlook) (hi := hi) (hr := hr) (hs' := hs') (tab := tab) <;> rw [h, atSplit_skips hno]
    have hn : next true d s x = some (d', s') := by rw [← hn, hlook, hc]
    exact before_none hc rest _ _ _ _ _ _ tab (by simpa [through, hn] using ht)

/-- Otherwise it is cut once, into two texts that do not overlap. -/
theorem before_at {hs : List (Cat × Txt)} {recK : RecK G hs} (hc : plainKind G c = true) (hW : Adds μ c W rec) (hK : AddsK μ K recK) {M : Nat}
    (hM : ∀ i j, i + 1 + j = cs.length → W i + K j ≤ M) :
    ∀ (rest : Txt) (i : Nat) (hi : i ≤ cs.length) (hr : rest = cs.drop i) (d : Nat) (s : Nat × Place) (hs' : Seen look (cs.take i) d s)
      (tab : Tab G), μ (splits rec recK c ['／'] scope cs look hlook rest i hi hr d s hs' tab).2 ≤ μ tab + M
  | [], i, hi, hr, d, s, hs', tab => by
    obtain ⟨hpr, h⟩ := splits_end (rec := rec) (recK := recK) (after := ['／']) (scope := scope)
      (hlook := hlook) (hi := hi) (hr := hr) (hs' := hs') (tab := tab)
    rw [h, atSplit_skips (by simp [Tried])]
    exact Nat.le_add_right _ _
  | x :: rest, i, hi, hr, d, s, hs', tab => by
    have hlen : i + 1 + rest.length = cs.length := by have := congrArg List.length hr; simp at this; omega
    obtain ⟨hpr, h⟩ := splits_step (rec := rec) (recK := recK) (after := ['／']) (scope := scope)
      (hlook := hlook) (hi := hi) (hr := hr) (hs' := hs') (tab := tab)
    by_cases ht : Tried hs ['／'] (x :: rest) (closed look d s)
    · have hs := tried_stops (hlook.trans hc) ht
      rcases h with ⟨-, h⟩ | ⟨d', s', h1, h2, h3, hn, h⟩
      · rw [h]
        refine Nat.le_trans (atSplit_adds_at hW hK) ?_
        have := hM _ _ hlen
        simp only [List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero]; omega
      · rw [hlook, hc, hs] at hn; cases hn
    · rcases h with ⟨-, h⟩ | ⟨d', s', h1, h2, h3, hn, h⟩ <;> rw [h, atSplit_skips ht]
      · exact Nat.le_add_right _ _
      · exact before_at hc hW hK hM rest _ _ _ _ _ _ tab
end

theorem byRules_adds {μ : Tab G → Nat} {rec : Rec G} {scope : List Txt} {c : Cat} {cs : Txt} {r : Rule} {rs : List Rule} {has} {hhas} {hrs} {k m : Nat} (tab : Tab G)
    (h1 : ∀ tab, μ (places rec r.holes scope (cs.drop r.head.length) tab).2 ≤ μ tab + k)
    (h2 : ∀ hrs tab, μ (byRules rec scope c cs has hhas rs hrs tab).2 ≤ μ tab + m) :
    μ (byRules rec scope c cs has hhas (r :: rs) hrs tab).2 ≤ μ tab + (k + m) := by
  unfold byRules
  refine Nat.le_trans (h2 _ _) ?_
  split
  · exact Nat.le_trans (Nat.add_le_add_right (h1 tab) m) (Nat.le_of_eq (Nat.add_assoc ..))
  · dsimp only; omega

/-- **A whole list of branches costs no more than one branch as long as the list, and one part for every character.** `μ` is any measure of the table that
an entry raises by one at most (`parts` below: the number of parts held). `B` bounds the search for one branch by the length
of its text, and grows at least as its text does. The hypotheses on the rules are those of the product (`listRules`). -/
theorem list_linear (ix : Index G) {μ : Tab G → Nat} {B : Nat → Nat} {one more : Rule} (hG : G.apart.1 = true)
    (hrules : G.rules.filter (·.cat == .branches) = [one, more])
    (h1 : one.head = [] ∧ one.holes = [(.branch, [])]) (h2 : more.head = [] ∧ more.holes = [(.branch, ['／']), (.branches, [])])
    (hins : ∀ tab e, μ (tab.insert e) ≤ μ tab + 1) (hB : ∀ i j, B i + B j ≤ B (i + j + 1)) :
    ∀ fuel, (∀ f, f < fuel → Adds μ .branch B (parse ix f)) → Adds μ .branches (fun n => B n + n + 1) (parse ix fuel)
  | 0, _, _, _, _ => Nat.le_add_right _ _
  | fuel + 1, hb, scope, cs, tab => by
    have ih := list_linear ix hG hrules h1 h2 hins hB fuel fun f h => hb f (Nat.lt_succ_of_lt h)
    have hW := hb fuel (Nat.lt_succ_self _)
    have hc : plainKind G .branch = true := by simp [plainKind, hG]
    have hnil : AddsK μ (fun _ => 0) (places (parse ix fuel) []) := fun _ _ _ => Nat.le_refl _
    -- What the two rules cost: never both.
    have c1 : ∀ tab, μ (places (parse ix fuel) one.holes scope (cs.drop one.head.length) tab).2 ≤
        μ tab + if through cs 0 (0, .out) then B cs.length + cs.length else 0 := by
      intro tab
      rw [h1.1, h1.2]
      split
      · exact Nat.le_trans (last_at (c := .branch) hW hnil _ _ _ _ _ _ _ _) (by simp)
      next h => exact Nat.le_of_eq (congrArg μ (last_none (c := .branch) hc _ _ _ _ _ _ _ _ (by simpa using h)))
    have c2 : ∀ tab, μ (places (parse ix fuel) more.holes scope (cs.drop more.head.length) tab).2 ≤
        μ tab + if through cs 0 (0, .out) then 0 else B cs.length + cs.length := by
      intro tab
      rw [h2.1, h2.2]
      split
      next h => exact Nat.le_of_eq (congrArg μ (before_none (c := .branch) hc _ _ _ _ _ _ _ _ (by simpa using h)))
      · refine before_at (c := .branch) hc hW (K := fun n => B n + n + 1) (fun s x t => last_at (c := .branches) ih hnil _ _ _ _ _ _ _ _) ?_ _ _ _ _ _ _ _ _
        intro i j h
        have := hB i j
        rw [show i + j + 1 = cs.length by simp at h; omega] at this
        simp at h ⊢; omega
    rcases parse_table ix fuel scope .branches cs tab with e | ⟨-, has, hhas, rs, hrs, f, e, hsub⟩ <;> rw [e]
    · exact Nat.le_add_right _ _
    refine Nat.le_trans (hins _ _) ?_
    rw [hrules] at hsub
    suffices h : μ (byRules (parse ix fuel) scope .branches cs has hhas rs hrs tab).2 ≤ μ tab + (B cs.length + cs.length) by simp only; omega
    have tail : ∀ {rs}, rs.Sublist [more] → ∀ hrs tab, μ (byRules (parse ix fuel) scope .branches cs has hhas rs hrs tab).2 ≤
        μ tab + if through cs 0 (0, .out) then 0 else B cs.length + cs.length := by
      intro rs h hrs tab
      cases h with
      | cons _ h => cases h; exact Nat.le_add_right _ _
      | cons_cons _ h => cases h; exact byRules_adds (m := 0) tab c2 fun _ _ => Nat.le_refl _
    cases hsub with
    | cons _ h => exact Nat.le_trans (tail h _ _) (by split <;> omega)
    | cons_cons _ h => exact Nat.le_trans (byRules_adds tab c1 (tail h)) (by split <;> omega)

/-- The measure `list_linear` is made for: the parts held in the table. -/
theorem parts_insert (tab : Tab G) (e : Entry G) : (tab.insert e).map.size ≤ tab.map.size + 1 := Std.HashMap.size_insert_le

/-- **How many parts the reading of a list of branches holds**, by the length of its text, if `B` bounds it for one branch. -/
theorem list_parts (ix : Index G) {B : Nat → Nat} {one more : Rule} (hG : G.apart.1 = true)
    (hrules : G.rules.filter (·.cat == .branches) = [one, more])
    (h1 : one.head = [] ∧ one.holes = [(.branch, [])]) (h2 : more.head = [] ∧ more.holes = [(.branch, ['／']), (.branches, [])])
    (hB : ∀ i j, B i + B j ≤ B (i + j + 1)) (fuel : Nat) (hb : ∀ f, f < fuel → Adds (·.map.size) .branch B (parse ix f)) (scope : List Txt) (cs : Txt) :
    (parse ix fuel scope .branches cs {}).2.map.size ≤ B cs.length + cs.length + 1 := by
  have := list_linear ix hG hrules h1 h2 parts_insert hB fuel hb scope cs {}
  simpa using this

/-- The rules `list_linear` asks for. -/
def listRules (rules : List Rule) : Bool := match rules.filter (·.cat == .branches) with
  | [one, more] => one.head == [] && one.holes == [(.branch, [])] && more.head == [] && more.holes == [(.branch, ['／']), (.branches, [])]
  | _ => false

-- Checked by running, not by proof: the kernel takes half a minute to read the rules from their texts. That the rules are `apart` is
-- checked in the same way beside them in the product; a grammar with the words of a user is asked when it is made.
#guard listRules Ja.rules

end OnFlowtract
