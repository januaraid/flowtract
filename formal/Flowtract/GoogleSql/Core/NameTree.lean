import Flowtract.GoogleSql.Core.NameEq
import Flowtract.GoogleSql.Core.Groups

/-!
# Flowtract.GoogleSql.Core.NameTree — finding a name among many, cheap for the kernel

Whether the names of a pipeline are distinct, and which table a name means, was asked by going through a list for every name: the work
grew with the square of the names, and one script with 160 statements took more than 13 gigabytes. A `NameTree` finds a name by
comparing it with a few others. The names of one pipeline are alike and numbered in order, so the tree goes by the remainder of their
numbers (`nameCode`), which is as good as unordered. How it goes affects the cost only: the laws hold for every tree (`find_insert`).
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 名前を数（`nameCode`）で持つ探索木。 -/
inductive NameTree (α : Type) where
  | leaf
  | node (code : Nat) (value : α) (l r : NameTree α)

namespace NameTree
variable {α : Type}

/-- 意味: 木を左へ進むか。費用だけに影響する。 -/
def turn (c k : Nat) : Bool := Nat.blt (c % 2305843009213693951) (k % 2305843009213693951)

def findCode (c : Nat) : NameTree α → Option α
  | leaf => none
  | node k v l r => bif Nat.beq c k then some v else bif turn c k then findCode c l else findCode c r

def insertCode (c : Nat) (v : α) : NameTree α → NameTree α
  | leaf => node c v leaf leaf
  | node k w l r => bif Nat.beq c k then node k v l r else bif turn c k then node k w (insertCode c v l) r else node k w l (insertCode c v r)

theorem findCode_insertCode (c d : Nat) (v : α) : ∀ t : NameTree α, (t.insertCode c v).findCode d = if d = c then some v else t.findCode d
  | leaf => by simp only [insertCode, findCode, Nat.beq_eq, cond_eq_ite]; split <;> simp
  | node k w l r => by
    have hl := findCode_insertCode c d v l
    have hr := findCode_insertCode c d v r
    have e (a b : Nat) : (Nat.beq a b = true) = (a = b) := by simp
    simp only [insertCode, cond_eq_ite, e]
    by_cases h1 : c = k
    · subst h1; simp only [ite_true, findCode, cond_eq_ite, e]; by_cases h : d = c <;> simp [h]
    · simp only [h1, ite_false]
      by_cases h2 : d = c
      · subst h2; split <;> rename_i ht <;> simp [findCode, cond_eq_ite, h1, ht, hl, hr]
      · split <;> simp only [findCode, cond_eq_ite, e, hl, hr, h2, ite_false]

/-- 意味: 名前 `n` に結びついたもの。無ければ「なし」。 -/
def find (t : NameTree α) (n : String) : Option α := t.findCode (nameCode n)

/-- 意味: 名前 `n` に `v` を結びつけた木。前に結びついていたものは、置き換わる。 -/
def insert (t : NameTree α) (n : String) (v : α) : NameTree α := t.insertCode (nameCode n) v

/-- 題名: 名前を加えた木から引くと、その名前には加えたものが、ほかの名前には前と同じものが結びついている -/
theorem find_insert (t : NameTree α) (n m : String) (v : α) : (t.insert n v).find m = if m = n then some v else t.find m := by
  unfold insert find
  rw [findCode_insertCode]
  by_cases h : m = n
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right fun e => h (nameCode_inj e)]

@[simp] theorem find_leaf (n : String) : (leaf : NameTree α).find n = none := rfl

/-- 意味: 一覧の、名前と値の組を、すべて加えた木。同じ名前が 2 度あれば、先のものが残る。 -/
def ofList (l : List (String × α)) : NameTree α := l.foldr (fun x t => t.insert x.1 x.2) leaf

theorem find_ofList (l : List (String × α)) (n : String) : (ofList l).find n = (l.find? (·.1 = n)).map (·.2) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [show ofList (x :: l) = (ofList l).insert x.1 x.2 from rfl, find_insert, ih, List.find?_cons]
    by_cases h : x.1 = n
    · simp [h]
    · simp [h, Ne.symm h]

/-- 意味: 一覧の名前を、値を `v` としてすべて加えた木。 -/
def insertAll (v : α) : NameTree α → List String → NameTree α
  | t, [] => t
  | t, n :: rest => insertAll v (t.insert n v) rest

theorem find_insertAll (v : α) (m : String) : ∀ (l : List String) (t : NameTree α), ((t.insertAll v l).find m).isNone = ((t.find m).isNone && decide (m ∉ l))
  | [], t => by simp [insertAll]
  | n :: l, t => by
    rw [insertAll, find_insertAll v m l, find_insert]
    by_cases h : m = n <;> simp [h]

/-- 意味: 一覧の名前が互いに異なり、どれも木に無いこと。 -/
def fresh (v : α) : NameTree α → List String → Bool
  | _, [] => true
  | t, n :: rest => (t.find n).isNone && (t.insert n v).fresh v rest

theorem fresh_iff (v : α) : ∀ (l : List String) (t : NameTree α), t.fresh v l = true ↔ l.Nodup ∧ ∀ n ∈ l, (t.find n).isNone = true
  | [], t => by simp [fresh]
  | n :: l, t => by
    rw [fresh, Bool.and_eq_true, fresh_iff v l, List.nodup_cons]
    simp only [find_insert, List.forall_mem_cons]
    refine ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨fun hm => by simpa using h3 n hm, h2⟩, h1, fun m hm => ?_⟩, fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨h3, h2, fun m hm => ?_⟩⟩
    · have := h3 m hm; split at this
      · cases this
      · exact this
    · rw [ite_eq_right (fun e : m = n => h1 (e ▸ hm))]; exact h4 m hm

/-- 意味: どのまとまりの名前も、前のまとまりにも木にも無いこと。1 つのまとまりの中では、同じ名前が何度あってもよい。 -/
def apart (v : α) : NameTree α → List (List String) → Bool
  | _, [] => true
  | t, g :: rest => g.all (fun n => (t.find n).isNone) && (t.insertAll v g).apart v rest

theorem apart_iff (v : α) : ∀ (gs : List (List String)) (t : NameTree α), t.apart v gs = true ↔
    (gs.flatMap List.eraseDups).Nodup ∧ ∀ n ∈ gs.flatMap List.eraseDups, (t.find n).isNone = true
  | [], t => by simp [apart]
  | g :: gs, t => by
    rw [apart, Bool.and_eq_true, apart_iff v gs, List.flatMap_cons, List.nodup_append]
    simp only [find_insertAll, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_append, List.mem_eraseDups]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨nodup_eraseDups _ g (Nat.le_refl _), h2, fun a ha b hb e => (h3 b hb).2 (e ▸ ha)⟩, fun n hn => hn.elim (h1 n) fun h => (h3 n h).1⟩
    · rintro ⟨⟨-, h2, h3⟩, h4⟩
      exact ⟨fun n hn => h4 n (.inl hn), h2, fun n hn => ⟨h4 n (.inr hn), fun hg => h3 n hg n hn rfl⟩⟩

end NameTree

end Flowtract.GoogleSql.Core
