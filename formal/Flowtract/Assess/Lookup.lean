import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas
import Flowtract.Dependency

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

/-! ## The check of a closure against the dependency graph -/

section Check
open Flowtract.Dependency (Node Graph)

/-- 意味: それぞれの名前（と別名）を持つノードの名前の一覧を引く表。 -/
def bearers (nodes : List (String × List String)) : Std.HashMap String (List String) :=
  nodes.foldr (fun n m => ((n.1 :: n.2).map fun k => (k, n.1 :: m.getD k [])).foldl (fun m x => m.insert x.1 x.2) m) ∅

private theorem insert_pairs {κ α : Type} [BEq κ] [LawfulBEq κ] [Hashable κ] (x : α) (g : κ → List α) (d : List α) (ks : List κ) (m : Std.HashMap κ (List α)) (k : κ) :
    ((ks.map fun k => (k, x :: g k)).foldl (fun m x => m.insert x.1 x.2) m).getD k d =
      if ks.contains k then x :: g k else m.getD k d := by
  induction ks generalizing m with
  | nil => simp
  | cons a ks ih =>
    rw [List.map_cons, List.foldl_cons, ih, List.contains_cons]
    by_cases h : ks.contains k = true
    · simp only [h, Bool.or_true, ↓reduceIte]
    · simp only [h, Bool.or_false, Std.HashMap.getD_insert, beq_iff_eq]
      by_cases e : a = k
      · subst e; simp
      · have h' : k ∉ ks := fun hm => h (List.contains_iff_mem.2 hm)
        simp [e, Ne.symm e, h']

/-- **A list, sorted by keys once.** An element without known keys belongs to every key.

意味: 鍵ごとの要素の並び `table` と、表に無い鍵の並び `rest`。 -/
structure Grouped (κ α : Type) [BEq κ] [Hashable κ] where
  table : Std.HashMap κ (List α)
  rest : List α

section Group
variable {κ α : Type} [BEq κ] [Hashable κ]

/-- 意味: 鍵 `k` の並び。 -/
def Grouped.find (g : Grouped κ α) (k : κ) : List α := g.table.getD k g.rest

/-- 意味: 要素の並びを、鍵ごとに分けたもの。`keys` が「なし」の要素は、どの鍵の並びにも入る。並びの順は保つ。 -/
def grouped (keys : α → Option (List κ)) (xs : List α) : Grouped κ α := xs.foldr (fun x g => match keys x with
  | none => ⟨g.table.map fun _ l => x :: l, x :: g.rest⟩
  | some ks => let new := ks.map fun k => (k, x :: g.find k); ⟨new.foldl (fun m x => m.insert x.1 x.2) g.table, g.rest⟩) ⟨∅, []⟩

/-- 題名: 鍵ごとに分けた並びから引いたものは、もとの並びを、その鍵を持つ要素に絞ったものと同じである -/
theorem grouped_find [LawfulBEq κ] (keys : α → Option (List κ)) (xs : List α) (k : κ) : (grouped keys xs).find k = xs.filter fun x => (keys x).all (·.contains k) := by
  induction xs with
  | nil => simp [grouped, Grouped.find]
  | cons x xs ih =>
    rw [List.filter_cons, ← ih]
    show Grouped.find (match keys x with
      | none => _
      | some ks => _) k = _
    cases keys x with
    | none => simp [Grouped.find, Std.HashMap.getD_eq_getD_getElem?, grouped]
    | some ks => exact insert_pairs x _ _ ks _ k

/-- 意味: 重複を除いた並び。どの要素も、最初に現れた所に残る。 -/
def once (l : List κ) : List κ :=
  (l.foldl (fun (s : List κ × Std.HashSet κ) x => if s.2.contains x then s else (x :: s.1, s.2.insert x)) ([], ∅)).1.reverse

theorem mem_once [LawfulBEq κ] {l : List κ} {x : κ} : x ∈ once l ↔ x ∈ l := by
  have key : ∀ (l : List κ) (s : List κ × Std.HashSet κ), (∀ y, s.2.contains y = true ↔ y ∈ s.1) →
      (x ∈ (l.foldl (fun (s : List κ × Std.HashSet κ) x => if s.2.contains x then s else (x :: s.1, s.2.insert x)) s).1 ↔ x ∈ s.1 ∨ x ∈ l) := by
    intro l
    induction l with
    | nil => intro s _; simp
    | cons z l ih =>
      intro s hs
      rw [List.foldl_cons]
      split
      · rename_i h
        rw [ih s hs, List.mem_cons]
        exact ⟨fun h1 => h1.imp_right .inr, fun h1 => h1.elim .inl fun h1 => h1.elim (fun e => .inl (e ▸ (hs z).1 h)) .inr⟩
      · rw [ih _ (fun y => by rw [Std.HashSet.contains_insert, Bool.or_eq_true, hs, beq_iff_eq, List.mem_cons]; exact or_congr_left eq_comm)]
        simp only [List.mem_cons, or_assoc, or_left_comm]
  simpa [once] using key l ([], ∅) (by simp)

end Group

theorem bearers_get (nodes : List (String × List String)) (k : String) :
    (bearers nodes).getD k [] = (nodes.filter fun n => n.1 == k || n.2.contains k).map (·.1) := by
  induction nodes with
  | nil => simp [bearers]
  | cons n rest ih =>
    have h : bearers (n :: rest) =
      ((n.1 :: n.2).map fun k => (k, n.1 :: (bearers rest).getD k [])).foldl (fun m x => m.insert x.1 x.2) (bearers rest) := rfl
    rw [h, insert_pairs n.1 (fun k => (bearers rest).getD k []) [], List.filter_cons, List.contains_cons, ih, Bool.beq_comm (a := k)]
    split <;> rfl

/-- What of a dependency graph does not depend on the statements: the names, the aliases and the sources.

意味: 依存グラフのうち、SQL によらない部分の表。参照が指す相手、名前が外部入力か、ノードの名前に重複が無いか、外部入力の名前がノードの
名前と重ならないか。 -/
structure Names where
  resolve : String → Option String
  isSource : String → Bool
  oneEach : Bool
  apart : Bool

def Names.of (nodes : List (String × List String)) (sources : List String) : Names :=
  let named := bearers nodes
  let single := setOf sources
  let ids := nodes.map (·.1)
  let isNode := setOf ids
  { resolve := fun r => match named.getD r [] ++ (if single.contains r then sources.filter (· == r) else []) with | [x] => some x | _ => none
    isSource := single.contains
    oneEach := distinct ids
    apart := sources.all fun s => !isNode.contains s }

/-- 意味: 名前の表が、グラフ `g` のものであること。 -/
structure Names.For (t : Names) (g : Graph) : Prop where
  resolve : t.resolve = g.resolve
  isSource : t.isSource = g.sources.contains
  oneEach : t.oneEach = decide (g.nodes.map (·.name)).Nodup
  apart : t.apart = g.sources.all fun s => g.nodes.all fun nd => nd.name != s

theorem Names.of_for (g : Graph) : (Names.of (g.nodes.map fun n => (n.name, n.aliases)) g.sources).For g := by
  refine ⟨funext fun r => ?_, funext fun r => setOf_contains _ r, ?_, ?_⟩
  · have h1 : (if (setOf g.sources).contains r then g.sources.filter (· == r) else []) = g.sources.filter (· == r) := by
      rw [setOf_contains]
      split
      · rfl
      · rename_i h
        symm
        rw [List.filter_eq_nil_iff]
        intro x hx e
        rw [beq_iff_eq] at e
        subst e
        exact h (List.contains_iff_mem.2 hx)
    unfold Names.of Graph.resolve Graph.candidates
    dsimp only
    rw [h1, bearers_get, List.filter_map, List.map_map]
    rfl
  · unfold Names.of
    dsimp only
    rw [distinct_eq, List.map_map]
    rfl
  · unfold Names.of
    dsimp only
    apply List.all_congr rfl
    intro s
    rw [setOf_contains, List.map_map, Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.mem_map, List.all_eq_true, bne_iff_ne]
    exact ⟨fun h nd hn e => h ⟨nd, hn, e⟩, fun h ⟨nd, hn, e⟩ => h nd hn e⟩

/-- `Dependency.nodeOk`, by tables. `at_` gives the place of a name in the closure. -/
def nodeOk (t : Names) (find : String → Option Node) (at_ : Std.HashMap String Nat) (n : String) : Bool :=
  match find n with
  | none => false
  | some node =>
    node.sqlRefs.all (fun r =>
      match t.resolve r with
      | some x => x != n && node.declaredDeps.contains x
      | none => false) &&
    (match node.incrementalRefs with
     | none => node.kind != .incremental
     | some refs => node.kind == .incremental && refs.all (fun r =>
        match t.resolve r with
        | some x => x == n || node.declaredDeps.contains x
        | none => false)) &&
    node.declaredDeps.all (fun d => t.isSource d || (match at_[d]?, at_[n]? with | some i, some j => decide (i < j) | _, _ => false))

/-- 意味: `Dependency.checkClosure` と同じ検査を、表で行うもの（`checkClosure_eq`）。`find` は、名前からグラフのノードを引く。 -/
def checkClosure (t : Names) (find : String → Option Node) (root : String) (S : List String) : Bool :=
  let at_ := places S
  let used := setOf (S.flatMap fun m => ((find m).map (·.declaredDeps)).getD [])
  t.oneEach && distinct S && at_.contains root && t.apart && S.all (nodeOk t find at_) && S.all fun n => n == root || used.contains n

theorem checkClosure_eq {t : Names} {g : Graph} (ht : t.For g) {find : String → Option Node}
    (hf : ∀ n, find n = (g.find? n).map fun x => { x with sqlDigest := "" }) (root : String) (S : List String) :
    checkClosure t find root S = Dependency.checkClosure g root S := by
  unfold checkClosure Dependency.checkClosure
  dsimp only
  rw [ht.oneEach, ht.apart, distinct_eq]
  have h1 : (places S).contains root = S.contains root := by
    rw [Std.HashMap.contains_eq_isSome_getElem?, places_get]
    split <;> simp_all
  have h2 : S.all (nodeOk t find (places S)) = S.all (Dependency.nodeOk g S) := by
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    refine forall_congr' fun n => forall_congr' fun hn => ?_
    rw [← Bool.eq_iff_iff]
    have hn' : S.contains n = true := List.contains_iff_mem.2 hn
    unfold nodeOk Dependency.nodeOk
    rw [hf n, ht.resolve, ht.isSource]
    cases g.find? n with
    | none => rfl
    | some node =>
      dsimp only [Option.map]
      congr 1
      apply List.all_congr rfl
      intro d
      congr 1
      rw [places_get, places_get, ite_eq_left hn']
      cases S.contains d <;> rfl
  have h3 : (S.all fun n => n == root || (setOf (S.flatMap fun m => ((find m).map (·.declaredDeps)).getD [])).contains n) =
      S.all (Dependency.neededIn g root S) := by
    apply List.all_congr rfl
    intro n
    unfold Dependency.neededIn
    congr 1
    rw [setOf_contains, Bool.eq_iff_iff]
    simp only [List.contains_iff_mem, List.mem_flatMap, List.any_eq_true]
    refine exists_congr fun m => and_congr_right fun _ => ?_
    rw [hf m]
    cases g.find? m <;> simp
  rw [h1, h2, h3]

end Check

end Flowtract.Assess.Lookup
