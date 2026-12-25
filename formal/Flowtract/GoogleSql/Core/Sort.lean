import Flowtract.GoogleSql.Core.Fn

/-!
# Flowtract.GoogleSql.Core.Sort — order of values, and a sort the kernel can run

GoogleSQL orders NULL before every value (ascending), FALSE before TRUE, texts by code points,
NaN before every other FLOAT64. ARRAY, STRUCT, JSON and GEOGRAPHY are not orderable; here they are put
after everything else and are equal to one another, so that the relation is total. The
conversion refuses them as order keys.
-/

namespace Flowtract.GoogleSql.Core

/-- A number that orders FLOAT64: NaN before everything, `0` and `-0` alike. -/
def floatKey (x : Float.Model) : Int :=
  if x.isNaN then -36893488147419103232
  else if x.toBits.toNat < 9223372036854775808 then x.toBits.toNat
  else -((x.toBits.toNat : Int) - 9223372036854775808)

/-- Bytes as a text of the characters 0 to 255: the order of texts is the order of the bytes. -/
def bytesKey (bs : List UInt8) : String := String.ofList (bs.map fun b => Char.ofNat b.toNat)

/-- The bounds of a range in one number: no beginning is before every beginning, no end after every end. The numbers of
the three types lie within 2⁵⁹ on both sides. -/
def rangeKey (start stop : Option Int) : Int :=
  (match start with | none => 0 | some a => a + 576460752303423489) * 2305843009213693952 +
    (match stop with | none => 2305843009213693951 | some b => b + 576460752303423488)

/-- A key that orders the values: kind, number, text. -/
def Value.key : Value → Nat × Int × String
  | none => (0, 0, "")
  | some (.bool b) => (1, if b then 1 else 0, "")
  | some (.int i) => (2, i, "")
  | some (.date d) => (3, d, "")
  | some (.str s) => (4, 0, s)
  | some (.timestamp t) => (5, t, "")
  | some (.float x) => (6, floatKey x, "")
  | some (.numeric n) => (8, n, "")
  | some (.bignumeric n) => (9, n, "")
  | some (.bytes bs) => (10, 0, bytesKey bs)
  | some (.time t) => (11, t, "")
  | some (.datetime t) => (12, t, "")
  | some (.interval m d u) => (13, intervalMicros m d u, "")
  | some (.range a b) => (14, rangeKey a b, "")
  | some (.arr _) | some (.struct _) | some (.json _) | some (.geography _) => (7, 0, "")

/-- 意味: 値が NaN であること。 -/
def Value.isNaN : Value → Bool
  | some (.float x) => x.isNaN
  | _ => false

/-- **The value that stands for all values equal to it where values are grouped.** All NaN values are one, `0` and `-0` are one ("Grouping
with floating point types", data-types), and two INTERVAL values are one if they are as long. Every other value stands for itself.

意味: 重複を除くときに、等しい値を代表する値。NaN どうし、`0` と `-0`、長さの等しい INTERVAL どうしは、同じ代表を持つ。ほかの値の代表は、その値自身。 -/
def Value.standard : Value → Value
  | some (.float x) => some (.float (if x.isNaN then .nan else if x.beq (.ofInt 0) then .ofInt 0 else x))
  | some (.interval m d u) => some (.interval 0 0 (intervalMicros m d u))
  | v => v

theorem Value.standard_isSome (v : Value) : v.standard.isSome = v.isSome := by
  cases v with
  | none => rfl
  | some d => cases d <;> rfl

/-- 意味: 列ごとに、値を代表する値にした行。 -/
def Row.standard (r : Row) : Row := r.map Value.standard

/-- 意味: 等しい行を 1 つずつにした並び。等しいものの中では、最初に出てきたものを残す。 -/
def distinctRows (rows : List Row) : List Row := rows.eraseDupsBy fun a b => decide (a.standard = b.standard)

theorem distinctRows_cons (r : Row) (rows : List Row) :
    distinctRows (r :: rows) = r :: distinctRows (rows.filter fun a => !decide (a.standard = r.standard)) := by
  unfold distinctRows
  rw [List.eraseDupsBy_cons]
  simp

/-- What is left are the rows without repetition, up to the choice among equal ones. -/
theorem distinctRows_standard : ∀ (n : Nat) (rows : List Row), rows.length ≤ n → (distinctRows rows).map Row.standard = (rows.map Row.standard).eraseDups
  | _, [], _ => by simp [distinctRows]
  | n + 1, r :: rows, h => by
    rw [distinctRows_cons, List.map_cons, List.map_cons, List.eraseDups_cons,
      distinctRows_standard n _ (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ h)), List.filter_map]
    refine congrArg _ (congrArg _ (congrArg _ (List.filter_congr fun a _ => ?_)))
    by_cases e : a.standard = r.standard <;> simp [e]

theorem distinctRows_mem : ∀ (n : Nat) (rows : List Row), rows.length ≤ n → ∀ r ∈ distinctRows rows, r ∈ rows
  | _, [], _, _, h => by simp [distinctRows] at h
  | n + 1, r :: rows, h, a, ha => by
    rw [distinctRows_cons] at ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact .head _
    · exact .tail _ (List.mem_filter.1 (distinctRows_mem n _ (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ h)) a ha)).1

/-- `a ≤ b` in ascending order, NULL first. -/
def Value.le (a b : Value) : Bool :=
  let (k, i, s) := a.key
  let (k', i', s') := b.key
  decide (k < k') || (decide (k = k') && (decide (i < i') || (decide (i = i') && decide (s ≤ s'))))

theorem Value.le_total (a b : Value) : a.le b = true ∨ b.le a = true := by
  simp only [Value.le, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  have : a.key.2.2 ≤ b.key.2.2 ∨ b.key.2.2 ≤ a.key.2.2 := Std.le_total
  grind

theorem Value.le_trans {a b c : Value} (h : a.le b = true) (h' : b.le c = true) : a.le c = true := by
  simp only [Value.le, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at *
  have : a.key.2.2 ≤ b.key.2.2 → b.key.2.2 ≤ c.key.2.2 → a.key.2.2 ≤ c.key.2.2 := Std.le_trans
  grind

/-- 意味: 並べ替えのキー 1 つの向き。`desc` は降順。NULL の位置は、昇順なら先頭、降順なら末尾で、`farNulls` ならその反対
（昇順の `NULLS LAST`、降順の `NULLS FIRST`）。 -/
structure Dir where
  desc : Bool
  farNulls : Bool := false
  deriving DecidableEq, Repr

/-- `farNulls` exchanges NULL and the values, and leaves the order of the values. -/
def keyLe (d : Dir) (a b : Value) : Bool :=
  if d.farNulls && (a.isNone != b.isNone) then b.isNone != d.desc
  else if d.desc then b.le a else a.le b

/-- Lexicographic order of key lists; keys that are equal in the order go on to the next. -/
def keysLe : List Dir → List Value → List Value → Bool
  | d :: ds, a :: as, b :: bs => keyLe d a b && (!keyLe d b a || keysLe ds as bs)
  | _, _, _ => true

theorem keyLe_total (d : Dir) (a b : Value) : keyLe d a b = true ∨ keyLe d b a = true := by
  unfold keyLe
  have h1 := Value.le_total b a
  have h2 := Value.le_total a b
  rcases d with ⟨_ | _, _ | _⟩ <;> cases a <;> cases b <;> simp_all

theorem keyLe_trans {d : Dir} {a b c : Value} (h : keyLe d a b = true) (h' : keyLe d b c = true) :
    keyLe d a c = true := by
  unfold keyLe at *
  have h1 := @Value.le_trans a b c
  have h2 := @Value.le_trans c b a
  have h3 : ∀ a b : Datum, Value.le (some a) none = false ∧ Value.le none (some b) = true := fun a b => by
    cases a <;> cases b <;> simp [Value.le, Value.key]
  have h4 : Value.le none none = true := by decide
  rcases d with ⟨_ | _, _ | _⟩ <;> cases a <;> cases b <;> cases c <;> simp_all

theorem keysLe_total : ∀ (ds : List Dir) (a b : List Value), keysLe ds a b = true ∨ keysLe ds b a = true
  | [], _, _ => by simp [keysLe]
  | _ :: _, [], _ => by simp [keysLe]
  | _ :: _, _ :: _, [] => by simp [keysLe]
  | d :: ds, a :: as, b :: bs => by
    have h1 := keyLe_total d a b
    have h2 := keysLe_total ds as bs
    simp only [keysLe, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    cases h : keyLe d a b <;> cases h' : keyLe d b a <;> simp_all

/-- Transitivity holds for key lists of the length of the directions (the shape a window has). -/
theorem keysLe_trans : ∀ {ds : List Dir} {a b c : List Value},
    a.length = ds.length → b.length = ds.length → c.length = ds.length →
    keysLe ds a b = true → keysLe ds b c = true → keysLe ds a c = true
  | [], _, _, _, _, _, _, _, _ => by simp [keysLe]
  | d :: ds, a :: as, b :: bs, c :: cs, ha, hb, hc, h, h' => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at ha hb hc
    simp only [keysLe, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at *
    refine ⟨keyLe_trans h.1 h'.1, ?_⟩
    by_cases hca : keyLe d c a = true
    · have hba : keyLe d b a = true := keyLe_trans h'.1 hca
      have hcb : keyLe d c b = true := keyLe_trans hca h.1
      right
      refine keysLe_trans ha hb hc ?_ ?_
      · rcases h.2 with h2 | h2
        · rw [hba] at h2; cases h2
        · exact h2
      · rcases h'.2 with h2 | h2
        · rw [hcb] at h2; cases h2
        · exact h2
    · left; simpa using hca

/-! ## Insertion sort (structural recursion: the kernel computes it) -/

variable {α : Type}

def insertBy (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: insertBy le x ys

def sortBy (le : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => insertBy le x (sortBy le xs)

theorem insertBy_perm (le : α → α → Bool) (x : α) : ∀ l, (insertBy le x l).Perm (x :: l)
  | [] => .refl _
  | y :: ys => by
    unfold insertBy; split
    · exact .refl _
    · exact ((insertBy_perm le x ys).cons y).trans (.swap x y ys)

theorem sortBy_perm (le : α → α → Bool) : ∀ l, (sortBy le l).Perm l
  | [] => .refl _
  | x :: xs => (insertBy_perm le x _).trans ((sortBy_perm le xs).cons x)

theorem insertBy_sorted {le : α → α → Bool} (P : α → Prop)
    (total : ∀ a b, le a b = true ∨ le b a = true)
    (trans : ∀ a b c, P a → P b → P c → le a b = true → le b c = true → le a c = true)
    {x : α} (hx : P x) : ∀ {l : List α}, (∀ a ∈ l, P a) → l.Pairwise (fun a b => le a b = true) →
      (insertBy le x l).Pairwise (fun a b => le a b = true)
  | [], _, _ => List.pairwise_singleton _ _
  | y :: ys, hl, hs => by
    have hy := hl y List.mem_cons_self
    have hs' := List.pairwise_cons.1 hs
    unfold insertBy; split
    · rename_i hxy
      refine List.pairwise_cons.2 ⟨fun a ha => ?_, hs⟩
      rcases List.mem_cons.1 ha with rfl | ha
      · exact hxy
      · exact trans _ _ _ hx hy (hl a (List.mem_cons_of_mem _ ha)) hxy (hs'.1 a ha)
    · rename_i hxy
      refine List.pairwise_cons.2 ⟨fun a ha => ?_,
        insertBy_sorted P total trans hx (fun a ha => hl a (List.mem_cons_of_mem _ ha)) hs'.2⟩
      rcases List.mem_cons.1 ((insertBy_perm le x ys).mem_iff.1 ha) with rfl | ha
      · exact (total _ _).resolve_left hxy
      · exact hs'.1 a ha

theorem sortBy_sorted {le : α → α → Bool} (P : α → Prop)
    (total : ∀ a b, le a b = true ∨ le b a = true)
    (trans : ∀ a b c, P a → P b → P c → le a b = true → le b c = true → le a c = true) :
    ∀ {l : List α}, (∀ a ∈ l, P a) → (sortBy le l).Pairwise (fun a b => le a b = true)
  | [], _ => .nil
  | _ :: xs, h =>
    insertBy_sorted P total trans (h _ List.mem_cons_self)
      (fun a ha => h a (List.mem_cons_of_mem _ ((sortBy_perm le xs).mem_iff.1 ha)))
      (sortBy_sorted P total trans fun a ha => h a (List.mem_cons_of_mem _ ha))

end Flowtract.GoogleSql.Core
