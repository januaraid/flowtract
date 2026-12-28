import Flowtract.Adapter.Json
import Std.Data.String.ToNat

/-!
# Flowtract.Adapter.Written — two different JSON values are never written as the same text

An identification that is the SHA-256 of a written value tells values apart only if different values have different texts. `render_injective` says so, for
values whose numbers are natural numbers.
-/

namespace Flowtract.Adapter.Json

mutual
/-- 意味: 値の中の数が、どれも自然数を十進で書いたものであること。 -/
def Counts : Json → Prop
  | .num t => ∃ n : Nat, t = toString n
  | .arr l => CountsItems l
  | .obj l => CountsFields l
  | _ => True
/-- 意味: 配列のどの要素の数も、自然数を十進で書いたものであること。 -/
def CountsItems : List Json → Prop
  | [] => True
  | x :: l => Counts x ∧ CountsItems l
/-- 意味: オブジェクトのどの値の数も、自然数を十進で書いたものであること。 -/
def CountsFields : List (String × Json) → Prop
  | [] => True
  | x :: l => Counts x.2 ∧ CountsFields l
end

/-- The text ends here, or a character follows that ends a value. -/
private def Stop (s : List Char) : Prop := ∀ c r, s = c :: r → c = ',' ∨ c = ']' ∨ c = '}'

private theorem stop_nil : Stop [] := nofun
private theorem stop_comma (r : List Char) : Stop (',' :: r) := fun _ _ h => by cases h; simp
private theorem stop_items (r : List Char) : Stop (']' :: r) := fun _ _ h => by cases h; simp
private theorem stop_fields (r : List Char) : Stop ('}' :: r) := fun _ _ h => by cases h; simp

private theorem hex_inj : ∀ a b : Fin 16, hexDigit a.val = hexDigit b.val → a = b := by decide

private theorem control_inj {a b : Char} (ha : a.toNat < 32) (hb : b.toNat < 32) (h1 : hexDigit (a.toNat / 16) = hexDigit (b.toNat / 16))
    (h2 : hexDigit (a.toNat % 16) = hexDigit (b.toNat % 16)) : a = b := by
  have e1 := congrArg Fin.val (hex_inj ⟨a.toNat / 16, by omega⟩ ⟨b.toNat / 16, by omega⟩ h1)
  have e2 := congrArg Fin.val (hex_inj ⟨a.toNat % 16, by omega⟩ ⟨b.toNat % 16, by omega⟩ h2)
  dsimp only at e1 e2
  have : a.toNat = b.toNat := by omega
  exact Char.ext (UInt32.toNat_inj.1 this)

private theorem quoteChar_split {a b : Char} {s t : List Char} (h : quoteChar a ++ s = quoteChar b ++ t) : a = b ∧ s = t := by
  unfold quoteChar at h
  repeat' split at h
  all_goals simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
  all_goals first
    | (obtain ⟨-, -, -, -, h1, h2, h3⟩ := h; exact ⟨control_inj ‹_› ‹_› h1 h2, h3⟩)
    | grind

private theorem quoteChar_open {a : Char} {s t : List Char} : quoteChar a ++ s ≠ '"' :: t := by
  intro h
  unfold quoteChar at h
  repeat' split at h
  all_goals simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
  all_goals grind

private theorem body_split : ∀ {a b s t : List Char}, a.flatMap quoteChar ++ '"' :: s = b.flatMap quoteChar ++ '"' :: t → a = b ∧ s = t
  | [], [], _, _, h => ⟨rfl, (List.cons.inj h).2⟩
  | [], y :: b, _, _, h => by
    rw [List.flatMap_cons, List.append_assoc] at h
    exact absurd h.symm quoteChar_open
  | x :: a, [], _, _, h => by
    rw [List.flatMap_cons, List.append_assoc] at h
    exact absurd h quoteChar_open
  | x :: a, y :: b, _, _, h => by
    rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc, List.append_assoc] at h
    obtain ⟨h1, h2⟩ := quoteChar_split h
    obtain ⟨h3, h4⟩ := body_split h2
    exact ⟨by rw [h1, h3], h4⟩

private theorem quote_toList (s : String) : (quote s).toList = '"' :: (s.toList.flatMap quoteChar ++ ['"']) := by
  simp [quote, String.toList_append]

private theorem quote_split {a b : String} {s t : List Char} (h : (quote a).toList ++ s = (quote b).toList ++ t) : a = b ∧ s = t := by
  simp only [quote_toList, List.cons_append, List.append_assoc, List.nil_append, List.cons.injEq, true_and] at h
  obtain ⟨h1, h2⟩ := body_split h
  exact ⟨String.toList_inj.1 h1, h2⟩

private theorem digits (n : Nat) : ∀ c ∈ (toString n).toList, c.isDigit = true := by
  intro c hc
  exact Nat.isDigit_of_mem_toDigits (b := 10) (n := n) (by decide) (by decide) (by rwa [Nat.toString_eq_repr, Nat.toList_repr] at hc)

private theorem digits_ne (n : Nat) : (toString n).toList ≠ [] := by
  rw [Nat.toString_eq_repr, Nat.toList_repr]; exact Nat.toDigits_ne_nil

private theorem stop_digit {c : Char} {r : List Char} (h : Stop (c :: r)) : c.isDigit = false := by
  rcases h c r rfl with h | h | h <;> subst h <;> decide

private theorem digits_split : ∀ {a b s t : List Char}, (∀ c ∈ a, c.isDigit = true) → (∀ c ∈ b, c.isDigit = true) → Stop s → Stop t → a ++ s = b ++ t →
    a = b ∧ s = t
  | [], [], _, _, _, _, _, _, h => ⟨rfl, h⟩
  | [], y :: b, s, _, _, hb, hs, _, h => by
    rw [List.nil_append, List.cons_append] at h
    subst h
    simp [stop_digit hs] at hb
  | x :: a, [], _, _, ha, _, _, ht, h => by
    rw [List.nil_append, List.cons_append] at h
    subst h
    simp [stop_digit ht] at ha
  | x :: a, y :: b, _, _, ha, hb, hs, ht, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := digits_split (fun c hc => ha c (.tail _ hc)) (fun c hc => hb c (.tail _ hc)) hs ht h.2
    exact ⟨by rw [h.1, h1], h2⟩

/-- The first character of a written value tells its kind. -/
private def lead : Json → Char → Prop
  | .null, c => c = 'n'
  | .bool b, c => c = if b then 't' else 'f'
  | .num _, c => c.isDigit = true
  | .str _, c => c = '"'
  | .arr _, c => c = '['
  | .obj _, c => c = '{'

private theorem lead_there : ∀ {j : Json}, Counts j → ∃ c r, j.render.toList = c :: r ∧ lead j c
  | .null, _ => ⟨'n', ['u', 'l', 'l'], by simp [render], rfl⟩
  | .bool true, _ => ⟨'t', ['r', 'u', 'e'], by simp [render], rfl⟩
  | .bool false, _ => ⟨'f', ['a', 'l', 's', 'e'], by simp [render], rfl⟩
  | .num t, h => by
    obtain ⟨n, rfl⟩ := h
    cases e : (toString n).toList with
    | nil => exact absurd e (digits_ne n)
    | cons c r => exact ⟨c, r, by rw [render, e], digits n c (by rw [e]; exact .head _)⟩
  | .str s, _ => ⟨'"', _, by rw [render, quote_toList], rfl⟩
  | .arr l, _ => ⟨'[', (renderItems l).toList ++ [']'], by simp [render, String.toList_append], rfl⟩
  | .obj l, _ => ⟨'{', (renderFields l).toList ++ ['}'], by simp [render, String.toList_append], rfl⟩

private theorem items_cons (x : Json) (l : List Json) :
    (renderItems (x :: l)).toList = x.render.toList ++ (if l = [] then [] else ',' :: (renderItems l).toList) := by
  cases l <;> simp [renderItems, String.toList_append]

private theorem fields_cons (x : String × Json) (l : List (String × Json)) :
    (renderFields (x :: l)).toList = (quote x.1).toList ++ ':' :: (x.2.render.toList ++ (if l = [] then [] else ',' :: (renderFields l).toList)) := by
  cases l <;> simp [renderFields, String.toList_append]

private theorem lead_not_close {j : Json} (hj : Counts j) {s t : List Char} {c : Char} (hc : c = ']' ∨ c = '}') : j.render.toList ++ s ≠ c :: t := by
  obtain ⟨d, r, h1, h2⟩ := lead_there hj
  rw [h1, List.cons_append]
  intro h
  have hd := (List.cons.inj h).1
  subst hd
  cases j with
  | bool b => cases b <;> rcases hc with rfl | rfl <;> simp [lead] at h2
  | _ => rcases hc with rfl | rfl <;> revert h2 <;> simp [lead] <;> decide

/-- What follows a member: a comma and the rest, or the end. -/
private theorem tail_stop {α : Type} [DecidableEq (List α)] (l : List α) (r s : List Char) (h : Stop s) : Stop ((if l = [] then [] else ',' :: r) ++ s) := by
  split
  · exact h
  · exact stop_comma _

mutual
private theorem split : ∀ (a b : Json) {s t : List Char}, Counts a → Counts b → Stop s → Stop t → a.render.toList ++ s = b.render.toList ++ t → a = b ∧ s = t
  | a, b, s, t, ha, hb, hs, ht, h => by
    obtain ⟨c, r, a1, a2⟩ := lead_there ha
    obtain ⟨d, q, b1, b2⟩ := lead_there hb
    have hcd : c = d := by
      rw [a1, b1] at h
      exact (List.cons.inj h).1
    subst hcd
    cases a with
    | null => cases b with
      | null => exact ⟨rfl, List.append_cancel_left h⟩
      | bool x => cases x <;> simp_all [lead]
      | num _ => simp only [lead] at a2 b2; subst a2; exact absurd b2 (by decide)
      | _ => simp_all [lead]
    | bool x => cases b with
      | bool y => cases x <;> cases y <;> first | exact ⟨rfl, List.append_cancel_left h⟩ | simp_all [lead]
      | num _ => cases x <;> simp [lead] at a2 b2 <;> subst a2 <;> exact absurd b2 (by decide)
      | _ => cases x <;> simp_all [lead]
    | num x => cases b with
      | num y =>
        obtain ⟨n, rfl⟩ := ha
        obtain ⟨m, rfl⟩ := hb
        rw [render, render] at h
        obtain ⟨h1, h2⟩ := digits_split (digits n) (digits m) hs ht h
        exact ⟨by rw [String.toList_inj.1 h1], h2⟩
      | bool y => cases y <;> simp [lead] at a2 b2 <;> subst b2 <;> exact absurd a2 (by decide)
      | _ => simp only [lead] at a2 b2; subst b2; exact absurd a2 (by decide)
    | str x => cases b with
      | str y =>
        rw [render, render] at h
        obtain ⟨h1, h2⟩ := quote_split h
        exact ⟨by rw [h1], h2⟩
      | bool y => cases y <;> simp_all [lead]
      | num _ => simp only [lead] at a2 b2; subst a2; exact absurd b2 (by decide)
      | _ => simp_all [lead]
    | arr x => cases b with
      | arr y =>
        have h' : (renderItems x).toList ++ ']' :: s = (renderItems y).toList ++ ']' :: t := by simpa [render, String.toList_append] using h
        obtain ⟨h1, h2⟩ := splitItems x y ha hb h'
        exact ⟨by rw [h1], h2⟩
      | bool y => cases y <;> simp_all [lead]
      | num _ => simp only [lead] at a2 b2; subst a2; exact absurd b2 (by decide)
      | _ => simp_all [lead]
    | obj x => cases b with
      | obj y =>
        have h' : (renderFields x).toList ++ '}' :: s = (renderFields y).toList ++ '}' :: t := by simpa [render, String.toList_append] using h
        obtain ⟨h1, h2⟩ := splitFields x y ha hb h'
        exact ⟨by rw [h1], h2⟩
      | bool y => cases y <;> simp_all [lead]
      | num _ => simp only [lead] at a2 b2; subst a2; exact absurd b2 (by decide)
      | _ => simp_all [lead]
private theorem splitItems : ∀ (a b : List Json) {s t : List Char}, CountsItems a → CountsItems b →
    (renderItems a).toList ++ ']' :: s = (renderItems b).toList ++ ']' :: t → a = b ∧ s = t
  | [], [], _, _, _, _, h => ⟨rfl, by simpa [renderItems] using h⟩
  | [], y :: b, _, _, _, hb, h => by
    rw [items_cons, List.append_assoc] at h
    exact absurd h.symm (by simpa [renderItems] using lead_not_close hb.1 (.inl rfl))
  | x :: a, [], _, _, ha, _, h => by
    rw [items_cons, List.append_assoc] at h
    exact absurd h (by simpa [renderItems] using lead_not_close ha.1 (.inl rfl))
  | x :: a, y :: b, s, t, ha, hb, h => by
    rw [items_cons, items_cons, List.append_assoc, List.append_assoc] at h
    obtain ⟨h1, h2⟩ := split x y ha.1 hb.1 (by split <;> first | exact stop_items _ | exact stop_comma _) (by split <;> first | exact stop_items _ | exact stop_comma _) h
    subst h1
    cases a with
    | nil => cases b with
      | nil => exact ⟨rfl, by simpa using h2⟩
      | cons _ _ => simp at h2
    | cons a1 a2 => cases b with
      | nil => simp at h2
      | cons b1 b2 =>
        obtain ⟨h3, h4⟩ := splitItems (a1 :: a2) (b1 :: b2) ha.2 hb.2 (by simpa using h2)
        exact ⟨by rw [h3], h4⟩
private theorem splitFields : ∀ (a b : List (String × Json)) {s t : List Char}, CountsFields a → CountsFields b →
    (renderFields a).toList ++ '}' :: s = (renderFields b).toList ++ '}' :: t → a = b ∧ s = t
  | [], [], _, _, _, _, h => ⟨rfl, by simpa [renderFields] using h⟩
  | [], y :: b, _, _, _, _, h => by
    rw [fields_cons, quote_toList] at h
    simp [renderFields] at h
  | x :: a, [], _, _, _, _, h => by
    rw [fields_cons, quote_toList] at h
    simp [renderFields] at h
  | (k, x) :: a, (l, y) :: b, s, t, ha, hb, h => by
    rw [fields_cons, fields_cons, List.append_assoc, List.append_assoc] at h
    obtain ⟨h0, h⟩ := quote_split h
    simp only [List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
    obtain ⟨h1, h2⟩ := split x y ha.1 hb.1 (by split <;> first | exact stop_fields _ | exact stop_comma _) (by split <;> first | exact stop_fields _ | exact stop_comma _) h
    dsimp only at h0
    subst h0 h1
    cases a with
    | nil => cases b with
      | nil => exact ⟨rfl, by simpa using h2⟩
      | cons _ _ => simp at h2
    | cons a1 a2 => cases b with
      | nil => simp at h2
      | cons b1 b2 =>
        obtain ⟨h3, h4⟩ := splitFields (a1 :: a2) (b1 :: b2) ha.2 hb.2 (by simpa using h2)
        exact ⟨by rw [h3], h4⟩
end

/-- 題名: 数が自然数だけの 2 つの JSON の値は、書いた文字列が同じなら、同じ値である

変数:
* `a`、`b` — 値 -/
theorem render_injective {a b : Json} (ha : Counts a) (hb : Counts b) (h : a.render = b.render) : a = b :=
  (split a b ha hb stop_nil stop_nil (by rw [h])).1

end Flowtract.Adapter.Json
