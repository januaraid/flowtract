import Cost.Runs
import Flowtract.Reading.Parse

/-!
# The search for the place where a part of a reading ends

Theorems about the function of the product itself, `Flowtract.Reading.splits`. It takes the search for a smaller
part (`rec`) and the search for the places behind it (`recK`) as arguments and hands the table `Tab` from one to the
next. So any measure `μ` of the table that every such call raises by a bounded amount bounds the calls, whatever
these functions are: the calls need not be written down a second time, and nothing is added to the program.
-/

namespace OnFlowtract
open Flowtract.Reading

variable {G : Grammar}

/-- One step of `splits`, seen from the table: the place `i` is tried, and then either the search ends or it goes on
with the next place. (Lean derives no equations for `splits`, so this is proved from its definition.) -/
theorem splits_step {rec : Rec G} {hs : List (Cat × Txt)} {recK : RecK G hs} {c : Cat} {after : Txt}
    {scope : List Txt} {cs : Txt} {look : Bool} {hlook : look = plainKind G c} {x : Char} {rest : Txt} {i : Nat}
    {hi : i ≤ cs.length} {hr : x :: rest = cs.drop i} {d : Nat} {s : Nat × Place} {hs' : Seen look (cs.take i) d s} {tab : Tab G} :
    ∃ hpr, let tab1 := (atSplit rec recK c after scope cs i hi (x :: rest) hr (closed look d s) hpr tab).2
      let r := (splits rec recK c after scope cs look hlook (x :: rest) i hi hr d s hs' tab).2
      (next look d s x = none ∧ r = tab1) ∨
      ∃ d' s' h1 h2 h3, next look d s x = some (d', s') ∧
        r = (splits rec recK c after scope cs look hlook rest (i + 1) h1 h2 d' s' h3 tab1).2 := by
  refine ⟨by subst hlook; exact closed_of hs', ?_⟩
  intro tab1 r
  have hf : ∃ b, r = (splits._f rec recK c after scope cs look hlook (x :: rest) b i hi hr d s hs' tab).2 ∧
     ∀ i h1 h2 d s h3 tab, (b.1 i h1 h2 d s h3 tab) = splits rec recK c after scope cs look hlook rest i h1 h2 d s h3 tab := by
    refine ⟨(List.brecOn.go (x :: rest) (splits._f rec recK c after scope cs look hlook)).2, by simp only [r]; delta splits; rfl, ?_⟩
    intros; delta splits; rfl
  obtain ⟨b, hb, he⟩ := hf
  rw [hb]
  delta splits._f
  dsimp only
  split
  · next d' s' h =>
    refine .inr ⟨d', s', ?_, ?_, ?_, h, congrArg Prod.snd (he ..)⟩
    · have := congrArg List.length hr; simp at this; omega
    · rw [← List.drop_drop, ← hr]; rfl
    · rw [take_succ_of hr]; exact next_seen hs' h
  · next h => exact .inl ⟨h, rfl⟩

/-- At the end of the text the last place is tried. -/
theorem splits_end {rec : Rec G} {hs : List (Cat × Txt)} {recK : RecK G hs} {c : Cat} {after : Txt}
    {scope : List Txt} {cs : Txt} {look : Bool} {hlook : look = plainKind G c} {i : Nat}
    {hi : i ≤ cs.length} {hr : [] = cs.drop i} {d : Nat} {s : Nat × Place} {hs' : Seen look (cs.take i) d s} {tab : Tab G} :
    ∃ hpr, (splits rec recK c after scope cs look hlook [] i hi hr d s hs' tab).2 =
      (atSplit rec recK c after scope cs i hi [] hr (closed look d s) hpr tab).2 :=
  ⟨by subst hlook; exact closed_of hs', by delta splits; rfl⟩

/-- `W` bounds what one search for a part adds to `μ`, if its text has at most `n` characters. -/
def RecAdds (μ : Tab G → Nat) (n W : Nat) (rec : Rec G) : Prop :=
  ∀ scope c cs tab, cs.length ≤ n → μ (rec scope c cs tab).2 ≤ μ tab + W

def RecKAdds (μ : Tab G → Nat) (n K : Nat) {hs : List (Cat × Txt)} (recK : RecK G hs) : Prop :=
  ∀ scope cs tab, cs.length ≤ n → μ (recK scope cs tab).2 ≤ μ tab + K

/-- When a place is tried at all. -/
def Tried (hs : List (Cat × Txt)) (after rest : Txt) (pr : Bool) : Prop :=
  pr = true ∧ after <+: rest ∧ (hs = [] → rest.drop after.length = [])

section
variable {rec : Rec G} {hs : List (Cat × Txt)} {recK : RecK G hs} {c : Cat} {after : Txt} {scope : List Txt} {cs : Txt}
  {i : Nat} {hi : i ≤ cs.length} {rest : Txt} {hr : rest = cs.drop i} {pr : Bool} {hpr : ∀ t, Cand G scope c (cs.take i) t → pr = true}
  {tab : Tab G}

theorem atSplit_skips (h : ¬ Tried hs after rest pr) : (atSplit rec recK c after scope cs i hi rest hr pr hpr tab).2 = tab := by
  unfold atSplit
  split
  next h' => exact absurd h' h
  next => rfl

/-- Two facts of the table that one place keeps: what the search for the part gives, and what the search behind it gives. -/
theorem atSplit_ind {P Q R : Tab G → Prop} (h1 : P tab → Q (rec scope c (cs.take i) tab).2)
    (h2 : ∀ scope tab, Q tab → R (recK scope (rest.drop after.length) tab).2) (h3 : ∀ tab, Q tab → R tab) (h4 : ∀ tab, P tab → R tab)
    (h : P tab) : R (atSplit rec recK c after scope cs i hi rest hr pr hpr tab).2 := by
  have h1 := h1 h
  unfold atSplit
  split
  · split
    next he => rw [he] at h1; exact h3 _ h1
    next he => rw [he] at h1; exact h3 _ h1
    next t _ tab' he =>
      rw [he] at h1
      dsimp only at h1 ⊢
      split
      · exact h2 scope tab' h1
      · exact h2 (t.names ++ scope) tab' h1
  · exact h4 _ h

/-- **One place costs one search for the part and one for what is behind it.** -/
theorem atSplit_adds {μ : Tab G → Nat} {W K : Nat} (hW : RecAdds μ cs.length W rec) (hK : RecKAdds μ cs.length K recK) :
    μ (atSplit rec recK c after scope cs i hi rest hr pr hpr tab).2 ≤ μ tab + W + K := by
  have hl : (rest.drop after.length).length ≤ cs.length := by subst hr; rw [List.length_drop, List.length_drop]; omega
  refine atSplit_ind (P := fun t => μ t ≤ μ tab) (Q := fun t => μ t ≤ μ tab + W) (R := fun t => μ t ≤ μ tab + W + K)
    (fun _ => hW scope c _ tab (by rw [List.length_take]; omega)) (fun s t h => ?_) (fun _ h => by omega) (fun _ h => by omega) (Nat.le_refl _)
  have := hK s _ t hl; omega
end

section
variable {μ : Tab G → Nat} {rec : Rec G} {scope : List Txt} {cs : Txt} {c : Cat} {look : Bool} {hlook : look = plainKind G c} {W K : Nat}

/-- **Before a `／` one place is tried, however many `／` follow**: the search of a kind that has no `／` outside of
brackets adds at most one search for the part and one for what is behind it. The length of the text does not occur. -/
theorem splits_once {hs : List (Cat × Txt)} {recK : RecK G hs} {more : Txt} (hc : plainKind G c = true)
    (hW : RecAdds μ cs.length W rec) (hK : RecKAdds μ cs.length K recK) :
    ∀ (rest : Txt) (i : Nat) (hi : i ≤ cs.length) (hr : rest = cs.drop i) (d : Nat) (s : Nat × Place) (hs' : Seen look (cs.take i) d s)
      (tab : Tab G), μ (splits rec recK c ('／' :: more) scope cs look hlook rest i hi hr d s hs' tab).2 ≤ μ tab + W + K
  | [], i, hi, hr, d, s, hs', tab => by
    obtain ⟨hpr, h⟩ := splits_end (rec := rec) (recK := recK) (after := '／' :: more) (scope := scope)
      (hlook := hlook) (hi := hi) (hr := hr) (hs' := hs') (tab := tab)
    rw [h]
    exact atSplit_adds hW hK
  | x :: rest, i, hi, hr, d, s, hs', tab => by
    obtain ⟨hpr, ⟨-, h⟩ | ⟨d', s', h1, h2, h3, hn, h⟩⟩ := splits_step (rec := rec) (recK := recK) (after := '／' :: more) (scope := scope)
      (hlook := hlook) (hi := hi) (hr := hr) (hs' := hs') (tab := tab) <;> rw [h]
    · exact atSplit_adds hW hK
    · have ht : ¬ Tried hs ('／' :: more) (x :: rest) (closed look d s) := by
        rintro ⟨hcl, hx, -⟩
        obtain rfl : '／' = x := (List.cons_prefix_cons.1 hx).1
        obtain rfl : look = true := hlook.trans hc
        simp only [closed, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hcl
        obtain ⟨rfl, rfl⟩ := hcl
        rw [show next true 0 (0, .out) '／' = none by decide] at hn
        cases hn
      rw [atSplit_skips ht]
      exact splits_once hc hW hK rest _ _ _ _ _ _ tab

/-- **The last place of a rule that ends with it is tried once**: it takes the whole rest. -/
theorem splits_last {recK : RecK G []} (hW : RecAdds μ cs.length W rec) (hK : RecKAdds μ cs.length K recK) :
    ∀ (rest : Txt) (i : Nat) (hi : i ≤ cs.length) (hr : rest = cs.drop i) (d : Nat) (s : Nat × Place) (hs' : Seen look (cs.take i) d s)
      (tab : Tab G), μ (splits rec recK c [] scope cs look hlook rest i hi hr d s hs' tab).2 ≤ μ tab + W + K
  | [], i, hi, hr, d, s, hs', tab => by
    obtain ⟨hpr, h⟩ := splits_end (rec := rec) (recK := recK) (after := []) (scope := scope)
      (hlook := hlook) (hi := hi) (hr := hr) (hs' := hs') (tab := tab)
    rw [h]
    exact atSplit_adds hW hK
  | x :: rest, i, hi, hr, d, s, hs', tab => by
    obtain ⟨hpr, ⟨-, h⟩ | ⟨d', s', h1, h2, h3, -, h⟩⟩ := splits_step (rec := rec) (recK := recK) (after := []) (scope := scope)
      (hlook := hlook) (hi := hi) (hr := hr) (hs' := hs') (tab := tab) <;> rw [h]
    · exact atSplit_adds hW hK
    · rw [atSplit_skips (by simp [Tried])]
      exact splits_last hW hK rest _ _ _ _ _ _ tab
end

/-- **One step over a list of branches searches for two parts**: the branch, and the branches behind it. This is the function of the
product on the holes of the rule `moreBranches`. It bounds one step, not the search: `W` is the same for both parts, so used
level by level it would give `2 ^ k` for `k` branches. The whole list is bounded in `OnFlowtract.Branches`. -/
theorem branches_two {μ : Tab G → Nat} {rec : Rec G} {n W : Nat} (hG : G.apart.1 = true) (hW : RecAdds μ n W rec) :
    RecKAdds μ n (W + W) (places rec [(.branch, ['／']), (.branches, [])]) := by
  intro scope cs tab hn
  have hK : RecKAdds μ cs.length W (places rec [(.branches, [])]) := by
    intro scope cs' tab hn'
    have := splits_last (K := 0) (recK := places rec []) (c := .branches) (scope := scope) (cs := cs') (hlook := rfl)
      (fun s c x t h => hW s c x t (Nat.le_trans h (Nat.le_trans hn' hn))) (fun _ _ _ _ => Nat.le_refl _)
      cs' 0 (Nat.zero_le _) rfl 0 (0, .out) ⟨rfl, fun _ => rfl⟩ tab
    exact this
  have := splits_once (c := .branch) (scope := scope) (hlook := rfl) (more := []) (by simp [plainKind, hG])
    (fun s c x t h => hW s c x t (Nat.le_trans h hn)) hK cs 0 (Nat.zero_le _) rfl 0 (0, .out) ⟨rfl, fun _ => rfl⟩ tab
  exact Nat.add_assoc .. ▸ this

#runs Flowtract.Reading.splits Flowtract.Reading.atSplit Flowtract.Reading.places

end OnFlowtract
