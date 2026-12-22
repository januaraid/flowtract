import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas

/-!
# Flowtract.Assess.Lookup — the searches of a diagnosis, by tables

A project has hundreds of nodes, and a diagnosis looks at the dependency closure of each. The
definitions of the specification search lists. Those here give the same answers from hash tables,
and every one is **proved equal** to the search it stands for: nothing is decided differently.
-/

namespace Flowtract.Assess.Lookup

/-- 意味: 名前で引く表。同じ名前が複数あれば、並びで最初のもの。 -/
def byName {α : Type} (name : α → String) (xs : List α) : Std.HashMap String α :=
  xs.foldr (fun x m => m.insert (name x) x) ∅

/-- 題名: 名前で引く表の結果は、並びを先頭から探した結果と同じである -/
theorem byName_get {α : Type} (name : α → String) (xs : List α) (k : String) :
    (byName name xs)[k]? = xs.find? (name · == k) := by
  induction xs with
  | nil => simp [byName]
  | cons x rest ih =>
    have h : byName name (x :: rest) = (byName name rest).insert (name x) x := rfl
    rw [h, Std.HashMap.getElem?_insert, List.find?_cons, ih]
    cases h' : name x == k <;> simp

/-- 意味: 名前の集まり。 -/
def setOf (xs : List String) : Std.HashSet String := Std.HashSet.ofList xs

theorem setOf_contains (xs : List String) (x : String) : (setOf xs).contains x = xs.contains x := by
  simp [setOf]

/-! ## Places in a list -/

/-- 意味: 並びの中で、それぞれの名前が最初に現れる位置を引く表。 -/
def places (xs : List String) : Std.HashMap String Nat :=
  (xs.zipIdx).foldr (fun x m => m.insert x.1 x.2) ∅

private theorem places_go (xs : List String) (i : Nat) (k : String) :
    ((xs.zipIdx i).foldr (fun x m => m.insert x.1 x.2) (∅ : Std.HashMap String Nat))[k]? =
      if xs.contains k then some (i + xs.idxOf k) else none := by
  induction xs generalizing i with
  | nil => simp
  | cons x rest ih =>
    rw [List.zipIdx_cons, List.foldr_cons, Std.HashMap.getElem?_insert, ih, List.idxOf_cons, List.contains_cons]
    by_cases h : x = k
    · subst h; simp
    · have h' : (k == x) = false := by simpa using fun e => h e.symm
      have h'' : (x == k) = false := by simpa using h
      simp only [h', h'', Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      split
      · congr 1; omega
      · rfl

theorem places_get (xs : List String) (k : String) :
    (places xs)[k]? = if xs.contains k then some (xs.idxOf k) else none := by
  have h := places_go xs 0 k
  simpa [places] using h

/-- 意味: 並びに同じ名前が 2 度無いか。どの名前も、最初に現れる位置にあること。 -/
def distinct (xs : List String) : Bool :=
  let at_ := places xs
  xs.zipIdx.all fun x => at_[x.1]? == some x.2

theorem distinct_eq (xs : List String) : distinct xs = decide xs.Nodup := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  unfold distinct
  simp only [List.all_eq_true, beq_iff_eq, places_get]
  constructor
  · intro h
    refine List.pairwise_iff_getElem.2 ?_
    intro i j hi hj hij he
    have h1 := h (xs[i], i) (by rw [List.mem_zipIdx_iff_getElem?]; exact List.getElem?_eq_getElem hi)
    have h2 := h (xs[j], j) (by rw [List.mem_zipIdx_iff_getElem?]; exact List.getElem?_eq_getElem hj)
    rw [he] at h1
    rw [h1] at h2
    injection h2 with h2
    omega
  · intro h x hx
    rw [List.mem_zipIdx_iff_getElem?] at hx
    obtain ⟨hl, hx⟩ := List.getElem?_eq_some_iff.1 hx
    have hm : xs.contains x.1 = true := by
      rw [List.contains_iff_mem, ← hx]; exact List.getElem_mem hl
    rw [ite_eq_left hm, ← hx, h.idxOf_getElem]

/-! ## The dependency closure -/

section Closure
variable (deps : String → List String)

/-- 意味: 並び `S` を後ろからたどり、対象自身か、既に選んだノードの依存先であるものを選ぶ。選んだ名前と、
対象と選んだノードの依存先の全体を持つ。 -/
def neededStep (s : List String × Std.HashSet String) (n : String) : List String × Std.HashSet String :=
  if s.2.contains n then (n :: s.1, (deps n).foldl (·.insert ·) s.2) else s

/-- 意味: 依存の順 `S` の中の、対象 `target` の依存閉包（`S` の順のまま）。 -/
def closure (target : String) (S : List String) : List String :=
  let needed := setOf (S.reverse.foldl (neededStep deps) ([], (∅ : Std.HashSet String).insert target)).1
  S.filter needed.contains

private theorem insert_all (ds : List String) (s : Std.HashSet String) (x : String) :
    (ds.foldl (·.insert ·) s).contains x = (ds.contains x || s.contains x) := by
  induction ds generalizing s with
  | nil => simp
  | cons d rest ih =>
    rw [List.foldl_cons, ih, Std.HashSet.contains_insert, List.contains_cons, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro (h | h | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h.symm)
      · exact Or.inr h
    · rintro ((h | h) | h)
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

theorem closure_eq (target : String) (S : List String) :
    closure deps target S =
      S.filter (S.reverse.foldl (fun acc n =>
        if n == target || acc.any (fun m => (deps m).contains n) then acc ++ [n] else acc) []).contains := by
  have key : ∀ (l acc : List String) (s : List String × Std.HashSet String),
      (∀ x, s.1.contains x = acc.contains x) →
      (∀ x, s.2.contains x = (x == target || acc.any fun m => (deps m).contains x)) →
      ∀ x, (l.foldl (neededStep deps) s).1.contains x = (l.foldl (fun acc n =>
        if n == target || acc.any (fun m => (deps m).contains n) then acc ++ [n] else acc) acc).contains x := by
    intro l
    induction l with
    | nil => intro acc s h _ x; exact h x
    | cons n rest ih =>
      intro acc s h1 h2 x
      rw [List.foldl_cons, List.foldl_cons]
      apply ih
      · intro y
        unfold neededStep
        rw [h2 n]
        split
        · have := h1 y
          simp only [List.contains_cons, List.contains_append, List.contains_nil, Bool.or_false, this]
          exact Bool.or_comm _ _
        · exact h1 y
      · intro y
        unfold neededStep
        rw [h2 n]
        split
        · simp only [insert_all, h2 y, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
          rw [Bool.or_comm, Bool.or_assoc]
        · exact h2 y
  unfold closure
  apply List.filter_congr
  intro x _
  rw [setOf_contains]
  exact key S.reverse [] _ (fun _ => rfl)
    (fun y => by
      rw [Std.HashSet.contains_insert]
      simp only [Std.HashSet.contains_empty, List.any_nil, Bool.or_false]
      exact Bool.beq_comm) x

/-- 意味: 並び `C` が対象 `target` の依存閉包として正しいかの検査（`Adapter.closureOk`）を、表で行うもの。 -/
def closureOk (node external : String → Bool) (target : String) (C : List String) : Bool :=
  let at_ := places C
  let used := setOf (C.flatMap deps)
  (C.zipIdx.all fun x => at_[x.1]? == some x.2) && at_.contains target &&
    C.zipIdx.all (fun x => node x.1 && (deps x.1).all fun d =>
      (match at_[d]? with | some i => decide (i < x.2) | none => false) || external d) &&
    C.all (fun n => n == target || used.contains n)

theorem closureOk_eq (node external : String → Bool) (target : String) (C : List String) :
    closureOk deps node external target C =
      (decide C.Nodup && C.contains target &&
        C.all (fun n => node n && (deps n).all fun d =>
          (C.contains d && decide (C.idxOf d < C.idxOf n)) || external d) &&
        C.all (fun n => n == target || C.any fun m => (deps m).contains n)) := by
  have hd := distinct_eq C
  unfold distinct at hd
  dsimp only at hd
  unfold closureOk
  dsimp only
  rw [hd]
  by_cases hn : C.Nodup
  · have h1 : (places C).contains target = C.contains target := by
      rw [Std.HashMap.contains_eq_isSome_getElem?, places_get]
      split <;> simp_all
    have h2 : ∀ n, (setOf (C.flatMap deps)).contains n = C.any fun m => (deps m).contains n := by
      intro n
      rw [setOf_contains, Bool.eq_iff_iff]
      simp [List.mem_flatMap]
    have h3 : ∀ f : String × Nat → Bool, ∀ g : String → Bool,
        (∀ n ∈ C, f (n, C.idxOf n) = g n) → C.zipIdx.all f = C.all g := by
      intro f g h
      rw [Bool.eq_iff_iff]
      simp only [List.all_eq_true]
      constructor
      · intro hf n hm
        rw [← h n hm]
        refine hf _ ?_
        rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem (List.idxOf_lt_length_iff.2 hm)]
        simp
      · intro hg x hx
        rw [List.mem_zipIdx_iff_getElem?] at hx
        obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.1 hx
        have hm : x.1 ∈ C := by rw [← he]; exact List.getElem_mem hl
        have hi : C.idxOf x.1 = x.2 := by rw [← he]; exact hn.idxOf_getElem _ _
        have := h x.1 hm
        rw [hi] at this
        rw [show x = (x.1, x.2) from rfl, this]
        exact hg _ hm
    rw [h1]
    congr 1
    · congr 1
      apply h3
      intro n _
      congr 1
      apply List.all_congr rfl
      intro d
      rw [places_get]
      cases hc : C.contains d <;> simp
    · apply List.all_congr rfl
      intro n
      rw [h2]
  · simp [hn]

end Closure

end Flowtract.Assess.Lookup
