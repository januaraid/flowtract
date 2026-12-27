import Flowtract.Identity
import Std.Data.HashSet.Lemmas

/-!
# Flowtract.Reach — following dependencies to the end

One traversal of the dependencies of Lean texts, used wherever dependencies matter: by
the comparison of the requirement catalog (`Flowtract.Catalog`) and by the work packages
for external AI (`Flowtract.Assist`).

`reach deps limit roots []` gives everything reachable from the roots, each entry with
its direct dependencies — or `none`. `none` means that the dependencies **cannot be
determined**: the dependencies of something reachable are not available, or the bound
was reached. It never means "no dependencies": a caller has to treat it as missing
information (`reach_covers` says what `some` gives).

An entry that was already visited is not visited again. Cyclic dependencies therefore do
not by themselves prevent the traversal from finishing: a cycle whose members all have
available dependencies is traversed once and reported like any other entry. There is no
separate detection of cycles, and none is needed for what `reach_covers` states.
-/

namespace Flowtract.Reach

open Flowtract

/-- Everything reachable from `work` along the dependencies, each entry with its
dependencies. `none`: the dependencies of something reachable are **not available**, or
the bound was reached. An entry already in `acc` is skipped, so a cycle is traversed
once.

意味: 出発点の一覧から依存関係をたどって届くものすべてを、それぞれの直接の依存先と一緒に求める。届く範囲のどこかで依存の情報が入手できないとき、または歩数の上限に達したときは「決定できない」とし、「依存なし」とは扱わない。一度訪れたものは再び訪れない。

例: 命題の文から出発し、文、それが使う定義 `totalAmount`、さらにその先の型 `Order` までを、各々の依存先つきで得る。 -/
def reach (deps : Digest → Option (List Digest)) :
    Nat → List Digest → List (Digest × List Digest) → Option (List (Digest × List Digest))
  | _, [], acc => some acc
  | 0, _ :: _, _ => none
  | n + 1, d :: rest, acc =>
    if acc.any (fun x => decide (x.1 = d)) then reach deps n rest acc
    else
      match deps d with
      | none => none
      | some ds => reach deps n (ds ++ rest) (acc ++ [(d, ds)])

theorem reach_spec (deps : Digest → Option (List Digest)) :
    ∀ (n : Nat) (work : List Digest) (acc r : List (Digest × List Digest)),
      reach deps n work acc = some r →
      (∀ x ∈ acc, x ∈ r) ∧ (∀ w ∈ work, ∃ z ∈ r, z.1 = w) ∧
      ((∀ x ∈ acc, deps x.1 = some x.2) → ∀ x ∈ r, deps x.1 = some x.2) ∧
      ((∀ x ∈ acc, ∀ y ∈ x.2, y ∈ work ∨ ∃ z ∈ acc, z.1 = y) →
        ∀ x ∈ r, ∀ y ∈ x.2, ∃ z ∈ r, z.1 = y) := by
  intro n
  induction n with
  | zero =>
    intro work acc r h
    cases work with
    | nil =>
      simp only [reach, Option.some.injEq] at h
      subst h
      exact ⟨fun _ hx => hx, by simp, fun h => h, fun h x hx y hy => by simpa using h x hx y hy⟩
    | cons d rest => simp [reach] at h
  | succ n ih =>
    intro work acc r h
    cases work with
    | nil =>
      simp only [reach, Option.some.injEq] at h
      subst h
      exact ⟨fun _ hx => hx, by simp, fun h => h, fun h x hx y hy => by simpa using h x hx y hy⟩
    | cons d rest =>
      simp only [reach] at h
      by_cases hv : acc.any (fun x => decide (x.1 = d)) = true
      · simp only [hv, ite_true] at h
        obtain ⟨hA, hB, hC, hD⟩ := ih rest acc r h
        obtain ⟨v, hvm, hvd⟩ : ∃ v ∈ acc, v.1 = d := by simpa using hv
        refine ⟨hA, fun w hw => ?_, hC, fun hcl => hD fun x hx y hy => ?_⟩
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact ⟨v, hA v hvm, hvd⟩
          · exact hB w hw
        · rcases hcl x hx y hy with hw | hz
          · rcases List.mem_cons.1 hw with rfl | hw
            · exact Or.inr ⟨v, hvm, hvd⟩
            · exact Or.inl hw
          · exact Or.inr hz
      · simp only [hv, Bool.false_eq_true, ite_false] at h
        cases hd : deps d with
        | none => simp [hd] at h
        | some ds =>
          simp only [hd] at h
          obtain ⟨hA, hB, hC, hD⟩ := ih (ds ++ rest) (acc ++ [(d, ds)]) r h
          refine ⟨fun x hx => hA x (List.mem_append_left _ hx), fun w hw => ?_,
            fun hs => hC fun x hx => ?_, fun hcl => hD fun x hx y hy => ?_⟩
          · rcases List.mem_cons.1 hw with rfl | hw
            · exact ⟨(w, ds), hA _ (by simp), rfl⟩
            · exact hB w (List.mem_append_right _ hw)
          · rcases List.mem_append.1 hx with hx | hx
            · exact hs x hx
            · simp only [List.mem_singleton] at hx
              subst hx
              exact hd
          · rcases List.mem_append.1 hx with hx | hx
            · rcases hcl x hx y hy with hw | ⟨z, hz, hzy⟩
              · rcases List.mem_cons.1 hw with rfl | hw
                · exact Or.inr ⟨(y, ds), by simp, rfl⟩
                · exact Or.inl (List.mem_append_right _ hw)
              · exact Or.inr ⟨z, List.mem_append_left _ hz, hzy⟩
            · simp only [List.mem_singleton] at hx
              subst hx
              exact Or.inl (List.mem_append_left _ hy)

/-- What `reach` gives is the dependency graph below the roots: it contains the roots,
every entry carries its dependencies, and it is closed under dependencies.

意味: 一覧 `r` が、出発点 `roots` から下の依存関係の全体であること。出発点をすべて含み、各項目に付いた依存先は実際の依存先と一致し、依存先もまた一覧に含まれる。

例: 文、定義 `totalAmount`、型 `Order` と各々の依存先からなる一覧が、その文から下の依存関係の全体である。 -/
structure Covers (deps : Digest → Option (List Digest)) (roots : List Digest)
    (r : List (Digest × List Digest)) : Prop where
  roots : ∀ w ∈ roots, ∃ z ∈ r, z.1 = w
  edges : ∀ x ∈ r, deps x.1 = some x.2
  closed : ∀ x ∈ r, ∀ y ∈ x.2, ∃ z ∈ r, z.1 = y

/-- 題名: 依存の探索が結果を返したなら、それは出発点を含み、各項目の依存先が正しく、依存先について閉じた依存関係の全体である -/
theorem reach_covers (deps : Digest → Option (List Digest)) (n : Nat) (roots : List Digest)
    (r : List (Digest × List Digest)) (h : reach deps n roots [] = some r) :
    Covers deps roots r := by
  obtain ⟨_, hB, hC, hD⟩ := reach_spec deps n roots [] r h
  exact ⟨hB, hC (by simp), hD (by simp)⟩

/-! ## Execution

`reach` looks through the list of what it has seen at every step. That is easy to read
and slow to run. The compiled program runs `reachImpl`, which remembers what it has seen
in a hash set — **proved equal** to `reach` (`reach_eq_impl`), so nothing depends on
trusting it. -/

def reachFast (deps : Digest → Option (List Digest)) :
    Nat → List Digest → Std.HashSet Digest → List (Digest × List Digest) →
    Option (List (Digest × List Digest))
  | _, [], _, accR => some accR.reverse
  | 0, _ :: _, _, _ => none
  | n + 1, d :: rest, seen, accR =>
    if seen.contains d then reachFast deps n rest seen accR
    else
      match deps d with
      | none => none
      | some ds => reachFast deps n (ds ++ rest) (seen.insert d) ((d, ds) :: accR)

theorem reachFast_eq (deps : Digest → Option (List Digest)) :
    ∀ (n : Nat) (work : List Digest) (seen : Std.HashSet Digest)
      (accR : List (Digest × List Digest)),
      (∀ d, seen.contains d = accR.any (fun x => decide (x.1 = d))) →
      reachFast deps n work seen accR = reach deps n work accR.reverse := by
  intro n
  induction n with
  | zero => intro work seen accR _; cases work <;> simp [reachFast, reach]
  | succ n ih =>
    intro work seen accR h
    cases work with
    | nil => simp [reachFast, reach]
    | cons d rest =>
      simp only [reachFast, reach, h d, List.any_reverse]
      split
      · exact ih rest seen accR h
      · cases hd : deps d with
        | none => rfl
        | some ds =>
          simp only []
          rw [ih (ds ++ rest) (seen.insert d) ((d, ds) :: accR), List.reverse_cons]
          intro e
          rw [Std.HashSet.contains_insert, h e, List.any_cons]
          by_cases hde : d = e <;> simp [hde]

def reachImpl (deps : Digest → Option (List Digest)) (n : Nat) (work : List Digest)
    (acc : List (Digest × List Digest)) : Option (List (Digest × List Digest)) :=
  reachFast deps n work (Std.HashSet.ofList (acc.map (·.1))) acc.reverse

/-- 題名: 実行される高速な依存の探索は、定義どおりの探索と等しい

**The program that runs is the definition**: `reach` is compiled as `reachImpl`. -/
@[csimp] theorem reach_eq_impl : @reach = @reachImpl := by
  funext deps n work acc
  rw [reachImpl, reachFast_eq, List.reverse_reverse]
  intro d
  rw [Std.HashSet.contains_ofList, List.any_reverse]
  induction acc with
  | nil => rfl
  | cons a acc ih =>
    simp only [List.map_cons, List.contains_cons, List.any_cons, ih]
    by_cases had : a.1 = d
    · simp [had]
    · have h' : ¬ d = a.1 := fun h => had h.symm
      simp [had, h']

end Flowtract.Reach
