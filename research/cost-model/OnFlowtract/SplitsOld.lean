import Flowtract.Reading.Parse

/-!
# The search as it was, and that no bound like `OnFlowtract.splits_once` holds for it

`atSplit` and `splits` are the text of commit 47e71acb, unchanged. Kept as the counterexample of this study only: the
product has those of `Flowtract.Reading`. The theorems are about one step and a search for parts that never decides (`asked`): enough to show that
no bound independent of the text holds, and not a statement about a whole reading of that time.
-/

namespace OnFlowtract.Old
open Flowtract.Reading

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

/-- A search that finds nothing certain and counts how often it is asked. -/
def asked : Rec G := fun _ _ _ tab => (⟨.unsure, trivial⟩, { tab with work := tab.work + 1 })

/-- `n` branches of one letter, each with `／` behind it. -/
def branches : Nat → Txt
  | 0 => []
  | n + 1 => 'A' :: '／' :: branches n

/-- One step, for a character that opens and closes nothing (like `OnFlowtract.splits_step`). -/
theorem splits_step {rec : Rec G} {hs : List (Cat × Txt)} {recK : RecK G hs} {c : Cat} {after : Txt}
    {scope : List Txt} {cs : Txt} {x : Char} {rest : Txt} {i : Nat} {hi : i ≤ cs.length} {hr : x :: rest = cs.drop i}
    {hd : depth 0 (cs.take i) = some 0} {tab : Tab G} (hx : depth 0 [x] = some 0) :
    ∃ hpr h1 h2 h3, (splits rec recK c after scope cs (x :: rest) i hi hr 0 hd tab).2 =
      (splits rec recK c after scope cs rest (i + 1) h1 h2 0 h3
        (atSplit rec recK c after scope cs i hi (x :: rest) hr true hpr tab).2).2 := by
  have h1 : i + 1 ≤ cs.length := by have := congrArg List.length hr; simp at this; omega
  have h2 : rest = cs.drop (i + 1) := by rw [← List.drop_drop, ← hr]; rfl
  refine ⟨by simp [paired, hd], h1, h2, (depth_take_succ hr hd).trans hx, ?_⟩
  delta splits
  show (splits._f rec recK c after scope cs (x :: rest) (List.brecOn.go (x :: rest) (splits._f rec recK c after scope cs)).2
    i hi hr 0 hd tab).2 = _
  delta splits._f
  dsimp only
  split
  next d' h => rw [hx] at h; cases h; rfl
  next h => rw [hx] at h; cases h

/-- **Before the repair the first branch was tried up to every `／`**: with `n` of them, `n` searches where
`OnFlowtract.splits_once` allows one. -/
theorem splits_every {hs : List (Cat × Txt)} {recK : RecK G hs} (hne : hs ≠ []) {scope : List Txt} {cs : Txt} :
    ∀ (n i : Nat) (hi : i ≤ cs.length) (hr : branches n = cs.drop i) (hd : depth 0 (cs.take i) = some 0) (tab : Tab G),
      (splits asked recK .branch ['／'] scope cs (branches n) i hi hr 0 hd tab).2.work = tab.work + n
  | 0, i, hi, hr, hd, tab => by
    have e : (splits asked recK .branch ['／'] scope cs (branches 0) i hi hr 0 hd tab).2 =
        (atSplit asked recK .branch ['／'] scope cs i hi [] hr true (by simp [paired, hd]) tab).2 := by delta splits; rfl
    rw [e]
    simp [atSplit]
  | n + 1, i, hi, hr, hd, tab => by
    obtain ⟨p, h1, h2, h3, e⟩ := splits_step (rec := asked) (recK := recK) (c := .branch) (after := ['／']) (scope := scope) (hi := hi)
      (hr := hr) (hd := hd) (tab := tab) (by decide)
    obtain ⟨p', h1', h2', h3', e'⟩ := splits_step (rec := asked) (recK := recK) (c := .branch) (after := ['／']) (scope := scope) (hi := h1)
      (hr := h2) (hd := h3) (tab := (atSplit asked recK .branch ['／'] scope cs i hi _ hr true p tab).2) (by decide)
    refine (congrArg Tab.work (e.trans e')).trans ?_
    rw [splits_every hne n]
    simp [atSplit, asked, hne, branches]
    omega

/-- No bound that is independent of the text holds for the search as it was. -/
theorem splits_unbounded (hs : List (Cat × Txt)) (hne : hs ≠ []) (recK : RecK G hs) (B : Nat) :
    ∃ (cs : Txt) (tab : Tab G), tab.work + B < (splits asked recK .branch ['／'] [] cs cs 0 (Nat.zero_le _) rfl 0 rfl tab).2.work :=
  ⟨branches (B + 1), {}, Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) (splits_every hne (B + 1) 0 (Nat.zero_le _) rfl rfl {}).symm⟩

end OnFlowtract.Old
