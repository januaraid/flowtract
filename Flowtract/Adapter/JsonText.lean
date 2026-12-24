import Flowtract.Adapter.Json

/-!
# Flowtract.Adapter.JsonText — which texts are JSON, and that what is written is one

The grammar of RFC 8259 as far as Flowtract writes it, over characters: `Str` for the inside of a string, `Text` for a value.
White space between the parts, fractions and exponents of numbers are left out: they are never written.
-/

namespace Flowtract.Adapter.JsonText

/-- 意味: 16 進数の 1 文字が表す数。 -/
def hexVal (c : Char) : Nat := if c.toNat < 58 then c.toNat - 48 else if c.toNat < 71 then c.toNat - 55 else c.toNat - 87

/-- 意味: 逆斜線のあとの 1 文字と、その 2 文字が表す文字の組（RFC 8259 の 7 節）。 -/
def ESCAPES : List (Char × Char) :=
  [('"', '"'), ('\\', '\\'), ('/', '/'), ('b', '\x08'), ('f', '\x0c'), ('n', '\n'), ('r', '\r'), ('t', '\t')]

/-- 意味: 引用符の間に書かれた文字の並びと、それが表す文字の並びの関係（RFC 8259 の 7 節）。制御文字、引用符、逆斜線は、そのままでは
書けない。

例: `a\u0001` と書いた 7 文字は、`a` と制御文字 U+0001 の 2 文字を表す。 -/
inductive Str : List Char → List Char → Prop
  | nil : Str [] []
  | plain {c w s} : 32 ≤ c.toNat → c ≠ '"' → c ≠ '\\' → Str w s → Str (c :: w) (c :: s)
  | escape {e c w s} : (e, c) ∈ ESCAPES → Str w s → Str ('\\' :: e :: w) (c :: s)
  | code {a b c d w s} : Str w s →
      Str ('\\' :: 'u' :: a :: b :: c :: d :: w) (Char.ofNat (((hexVal a * 16 + hexVal b) * 16 + hexVal c) * 16 + hexVal d) :: s)

/-- 意味: 文字の並びが、JSON の文字列 `s` であること。 -/
def IsString (cs : List Char) (s : String) : Prop := ∃ w, cs = '"' :: w ++ ['"'] ∧ Str w s.toList

mutual
/-- 意味: 値と、それを書いた JSON の文字の並びの関係（RFC 8259 の 2 節から 7 節）。数は、整数の 10 進の書き方だけ。 -/
inductive Text : Json → List Char → Prop
  | null : Text .null "null".toList
  | bool (b : Bool) : Text (.bool b) (if b then "true" else "false").toList
  | num (n : Int) : Text (.num (toString n)) (toString n).toList
  | str {s cs} : IsString cs s → Text (.str s) cs
  | arr {xs cs} : Items xs cs → Text (.arr xs) ('[' :: cs ++ [']'])
  | obj {fs cs} : Members fs cs → Text (.obj fs) ('{' :: cs ++ ['}'])
/-- 意味: 配列の要素の並びと、それを `,` で区切って書いた文字の並びの関係。 -/
inductive Items : List Json → List Char → Prop
  | nil : Items [] []
  | one {x cs} : Text x cs → Items [x] cs
  | cons {x y xs cs ds} : Text x cs → Items (y :: xs) ds → Items (x :: y :: xs) (cs ++ ',' :: ds)
/-- 意味: オブジェクトの組の並びと、それを `,` で区切って書いた文字の並びの関係。 -/
inductive Members : List (String × Json) → List Char → Prop
  | nil : Members [] []
  | one {k v ks cs} : IsString ks k → Text v cs → Members [(k, v)] (ks ++ ':' :: cs)
  | cons {k v ks cs y fs ds} : IsString ks k → Text v cs → Members (y :: fs) ds →
      Members ((k, v) :: y :: fs) (ks ++ ':' :: cs ++ ',' :: ds)
end

theorem hex_digit (n : Nat) (h : n < 16) : hexVal (Json.hexDigit n) = n := by
  have : ∀ n : Fin 16, hexVal (Json.hexDigit n.1) = n.1 := by decide
  exact this ⟨n, h⟩

theorem ofNat_toNat (c : Char) : Char.ofNat c.toNat = c := by simp

theorem quoteChar_str (c : Char) {w s : List Char} (h : Str w s) : Str (Json.quoteChar c ++ w) (c :: s) := by
  unfold Json.quoteChar
  split
  · next e => subst e; exact .escape (by decide) h
  split
  · next e => subst e; exact .escape (by decide) h
  split
  · next e => subst e; exact .escape (by decide) h
  split
  · next e => subst e; exact .escape (by decide) h
  split
  · next e => subst e; exact .escape (by decide) h
  split
  · next hc =>
    have := Str.code (a := '0') (b := '0') (c := Json.hexDigit (c.toNat / 16)) (d := Json.hexDigit (c.toNat % 16)) h
    rw [hex_digit _ (by omega), hex_digit _ (by omega), show ((hexVal '0' * 16 + hexVal '0') * 16 + c.toNat / 16) * 16 + c.toNat % 16 = c.toNat from by
      simp [hexVal]; omega, ofNat_toNat] at this
    exact this
  · next h1 h2 _ _ _ h3 => exact .plain (by omega) h1 h2 h

theorem quote_str (s : List Char) : Str (s.flatMap Json.quoteChar) s := by
  induction s with
  | nil => exact .nil
  | cons c s ih => simpa using quoteChar_str c ih

/-- 題名: どんな文字列も、書いたものは正しい JSON の文字列で、元の文字列を表す

変数:
* `s` — 文字列。制御文字を含んでいてもよい -/
theorem quote_valid (s : String) : IsString (Json.quote s).toList s :=
  ⟨s.toList.flatMap Json.quoteChar, by simp [Json.quote], quote_str s.toList⟩

/-- 題名: JSON の文字列として書かれた文字の並びが表す文字列は、1 つに決まる

変数:
* `w` — 引用符の間に書かれた文字の並び
* `s` — それが表す文字の並び
* `t` — それが表す文字の並びとされる、別のもの -/
theorem str_unique {w s t : List Char} (h : Str w s) (h' : Str w t) : s = t := by
  induction h generalizing t with
  | nil => cases h'; rfl
  | plain h1 h2 h3 _ ih =>
    cases h' with
    | plain _ _ _ h => rw [ih h]
    | escape => exact absurd rfl h3
    | code => exact absurd rfl h3
  | @escape e c w s h1 _ ih =>
    cases h' with
    | plain _ _ h3 _ => exact absurd rfl h3
    | escape h2 h =>
      rw [ih h]; simp only [ESCAPES, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
    | code => simp [ESCAPES] at h1
  | code _ ih =>
    cases h' with
    | plain _ _ h3 _ => exact absurd rfl h3
    | escape h2 _ => simp [ESCAPES] at h2
    | code h => rw [ih h]

mutual
/-- 意味: 値の中の数が、どれも整数の 10 進の書き方であること。 -/
def Whole : Json → Prop
  | .num t => ∃ n : Int, t = toString n
  | .arr xs => WholeItems xs
  | .obj fs => WholeMembers fs
  | _ => True
def WholeItems : List Json → Prop
  | [] => True
  | x :: xs => Whole x ∧ WholeItems xs
def WholeMembers : List (String × Json) → Prop
  | [] => True
  | (_, v) :: fs => Whole v ∧ WholeMembers fs
end

mutual
theorem render_text : ∀ j : Json, Whole j → Text j j.render.toList
  | .null, _ => by simpa [Json.render] using Text.null
  | .bool b, _ => by simpa [Json.render] using Text.bool b
  | .num t, h => by obtain ⟨n, rfl⟩ := h; simpa [Json.render] using Text.num n
  | .str s, _ => by simpa [Json.render] using Text.str (quote_valid s)
  | .arr xs, h => by simpa [Json.render] using Text.arr (render_items xs h)
  | .obj fs, h => by simpa [Json.render] using Text.obj (render_members fs h)
theorem render_items : ∀ xs : List Json, WholeItems xs → Items xs (Json.renderItems xs).toList
  | [], _ => by simpa [Json.renderItems] using Items.nil
  | [x], h => by simpa [Json.renderItems] using Items.one (render_text x h.1)
  | x :: y :: xs, h => by simpa [Json.renderItems] using Items.cons (render_text x h.1) (render_items (y :: xs) h.2)
theorem render_members : ∀ fs : List (String × Json), WholeMembers fs → Members fs (Json.renderFields fs).toList
  | [], _ => by simpa [Json.renderFields] using Members.nil
  | [(k, v)], h => by simpa [Json.renderFields] using Members.one (quote_valid k) (render_text v h.1)
  | (k, v) :: y :: fs, h => by
    simpa [Json.renderFields] using Members.cons (quote_valid k) (render_text v h.1) (render_members (y :: fs) h.2)
end

/-! ## A text is the text of one value -/

theorem str_det {w s w' t r r' : List Char} (h : Str w s) (h' : Str w' t) (e : w ++ '"' :: r = w' ++ '"' :: r') : s = t ∧ r = r' := by
  induction h generalizing w' t with
  | nil =>
    cases h' with
    | nil => simp_all
    | plain _ h2 _ _ => simp only [List.nil_append, List.cons_append, List.cons.injEq] at e; exact absurd e.1.symm h2
    | escape => simp at e
    | code => simp at e
  | plain h1 h2 h3 _ ih =>
    cases h' with
    | nil => simp only [List.nil_append, List.cons_append, List.cons.injEq] at e; exact absurd e.1 h2
    | plain _ _ _ h => simp only [List.cons_append, List.cons.injEq] at e; obtain ⟨rfl, e⟩ := e; obtain ⟨rfl, rfl⟩ := ih h e; exact ⟨rfl, rfl⟩
    | escape => simp only [List.cons_append, List.cons.injEq] at e; exact absurd e.1 h3
    | code => simp only [List.cons_append, List.cons.injEq] at e; exact absurd e.1 h3
  | @escape x c w s h1 _ ih =>
    cases h' with
    | nil => simp at e
    | plain _ _ h3 _ => simp only [List.cons_append, List.cons.injEq] at e; exact absurd e.1.symm h3
    | escape h2 h =>
      simp only [List.cons_append, List.cons.injEq, true_and] at e
      obtain ⟨rfl, e⟩ := e
      obtain ⟨rfl, rfl⟩ := ih h e
      refine ⟨?_, rfl⟩
      have := str_unique (.escape h1 .nil) (.escape h2 .nil)
      simpa using this
    | code => simp only [List.cons_append, List.cons.injEq, true_and] at e; obtain ⟨rfl, _⟩ := e; simp [ESCAPES] at h1
  | code _ ih =>
    cases h' with
    | nil => simp at e
    | plain _ _ h3 _ => simp only [List.cons_append, List.cons.injEq] at e; exact absurd e.1.symm h3
    | escape h2 _ => simp only [List.cons_append, List.cons.injEq, true_and] at e; obtain ⟨rfl, _⟩ := e; simp [ESCAPES] at h2
    | code h =>
      simp only [List.cons_append, List.cons.injEq, true_and] at e
      obtain ⟨rfl, rfl, rfl, rfl, e⟩ := e
      obtain ⟨rfl, rfl⟩ := ih h e
      exact ⟨rfl, rfl⟩

theorem string_det {cs ds r r' : List Char} {s t : String} (h : IsString cs s) (h' : IsString ds t) (e : cs ++ r = ds ++ r') : s = t ∧ r = r' := by
  obtain ⟨w, rfl, h⟩ := h
  obtain ⟨w', rfl, h'⟩ := h'
  have := str_det h h' (r := r) (r' := r') (by simpa using e)
  exact ⟨String.toList_injective this.1, this.2⟩

/-- 意味: 整数の 10 進の書き方に現れる文字。 -/
def isNum (c : Char) : Bool := c.isDigit || c == '-'

theorem num_chars (n : Int) : (∀ c ∈ (toString n).toList, isNum c = true) ∧ (toString n).toList ≠ [] := by
  have nat : ∀ m : Nat, (∀ c ∈ (toString m).toList, isNum c = true) ∧ (toString m).toList ≠ [] := fun m => by
    refine ⟨fun c h => ?_, ?_⟩
    · have : c.isDigit = true := Nat.isDigit_of_mem_toDigits (b := 10) (by decide) (by decide) (by simpa [toString, Nat.repr] using h)
      simp [isNum, this]
    · simp [toString, Nat.repr]
  cases n with
  | ofNat m => exact nat m
  | negSucc m =>
    have e : (toString (Int.negSucc m)).toList = '-' :: (toString (m + 1)).toList := by
      simp [toString, Int.repr]
    rw [e]
    refine ⟨fun c h => ?_, by simp⟩
    rcases List.mem_cons.mp h with rfl | h
    · decide
    · exact (nat (m + 1)).1 c h

/-- 意味: 続きの文字の並びが、数の続きではないこと。 -/
def Ends (r : List Char) : Prop := ∀ c t, r = c :: t → isNum c = false

theorem num_det : ∀ {cs ds r r' : List Char}, (∀ c ∈ cs, isNum c = true) → (∀ c ∈ ds, isNum c = true) → Ends r → Ends r' →
    cs ++ r = ds ++ r' → cs = ds ∧ r = r'
  | [], [], _, _, _, _, _, _, e => ⟨rfl, e⟩
  | [], d :: ds, _, _, _, h, hr, _, e => by
    have := hr d (ds ++ _) (by simpa using e); simp [h d (by simp)] at this
  | c :: cs, [], _, _, h, _, _, hr, e => by
    have := hr c (cs ++ _) (by simpa using e.symm); simp [h c (by simp)] at this
  | c :: cs, d :: ds, _, _, h, h', hr, hr', e => by
    simp only [List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, e⟩ := e
    obtain ⟨rfl, rfl⟩ := num_det (fun x hx => h x (by simp [hx])) (fun x hx => h' x (by simp [hx])) hr hr' e
    exact ⟨rfl, rfl⟩

/-- 意味: 値の書き方の、最初の文字。 -/
def Starts : Json → Char → Prop
  | .null, c => c = 'n'
  | .bool b, c => c = if b then 't' else 'f'
  | .num _, c => isNum c = true
  | .str _, c => c = '"'
  | .arr _, c => c = '['
  | .obj _, c => c = '{'

theorem text_starts {j : Json} {cs : List Char} (h : Text j cs) : ∃ c t, cs = c :: t ∧ Starts j c := by
  cases h with
  | null => exact ⟨_, _, rfl, rfl⟩
  | bool b => cases b <;> exact ⟨_, _, rfl, rfl⟩
  | num n =>
    obtain ⟨h, h'⟩ := num_chars n
    cases e : (toString n).toList with
    | nil => exact absurd e h'
    | cons c t => exact ⟨c, t, rfl, h c (by rw [e]; exact List.mem_cons_self)⟩
  | str h => obtain ⟨w, rfl, _⟩ := h; exact ⟨_, _, rfl, rfl⟩
  | arr => exact ⟨_, _, rfl, rfl⟩
  | obj => exact ⟨_, _, rfl, rfl⟩

theorem starts_not {j : Json} {c : Char} (h : Starts j c) : c ≠ ']' := by
  rintro rfl
  cases j <;> simp only [Starts] at h
  · simp at h
  · split at h <;> simp at h
  · revert h; decide
  all_goals simp at h

theorem ends_cons {c : Char} {r : List Char} (h : isNum c = false) : Ends (c :: r) := by
  intro d t e; cases e; exact h

theorem ends_comma (r : List Char) : Ends (',' :: r) := ends_cons (by decide)
theorem ends_items (r : List Char) : Ends (']' :: r) := ends_cons (by decide)
theorem ends_members (r : List Char) : Ends ('}' :: r) := ends_cons (by decide)

theorem starts_apart {a b : Json} {c : Char} (h : Starts a c) (h' : Starts b c) :
    (a = .null ∧ b = .null) ∨ (∃ x y, a = .bool x ∧ b = .bool y ∧ x = y) ∨ (∃ x y, a = .num x ∧ b = .num y) ∨ (∃ x y, a = .str x ∧ b = .str y) ∨
      (∃ x y, a = .arr x ∧ b = .arr y) ∨ ∃ x y, a = .obj x ∧ b = .obj y := by
  have no : isNum 'n' = false ∧ isNum 't' = false ∧ isNum 'f' = false ∧ isNum '"' = false ∧ isNum '[' = false ∧ isNum '{' = false := by decide
  cases a <;> cases b <;> simp only [Starts] at h h' <;> (try subst h) <;> (try subst h') <;> (try split at h') <;> (try split at h) <;> simp_all

mutual
theorem text_det : ∀ (a b : Json) {cs ds r r' : List Char}, Text a cs → Text b ds → Ends r → Ends r' → cs ++ r = ds ++ r' → a = b ∧ r = r'
  | a, b, cs, ds, r, r', h, h', hr, hr', e => by
    obtain ⟨c, t, rfl, s⟩ := text_starts h
    obtain ⟨c', t', rfl, s'⟩ := text_starts h'
    have hc : c = c' := by simp only [List.cons_append, List.cons.injEq] at e; exact e.1
    subst hc
    match a, b, starts_apart s s' with
    | .null, .null, _ =>
      generalize hx : c :: t = x at h e; generalize hy : c :: t' = y at h' e
      cases h; cases h'; exact ⟨rfl, by simpa using e⟩
    | .bool x, .bool y, o =>
      have : x = y := by simpa using o
      subst this
      generalize hx : c :: t = u at h e; generalize hy : c :: t' = v at h' e
      cases h; cases h'; exact ⟨rfl, by simpa using e⟩
    | .num x, .num y, _ =>
      generalize hx : c :: t = u at h e; generalize hy : c :: t' = v at h' e
      cases h with | num n => cases h' with | num m =>
      have := num_det (num_chars n).1 (num_chars m).1 hr hr' e
      exact ⟨by rw [String.toList_injective this.1], this.2⟩
    | .str x, .str y, _ =>
      generalize hx : c :: t = u at h e; generalize hy : c :: t' = v at h' e
      cases h with | str h => cases h' with | str h' =>
      obtain ⟨rfl, rfl⟩ := string_det h h' e
      exact ⟨rfl, rfl⟩
    | .arr xs, .arr ys, _ =>
      generalize hx : c :: t = u at h e; generalize hy : c :: t' = v at h' e
      cases h with | arr h => cases h' with | arr h' =>
      obtain ⟨rfl, rfl⟩ := items_det xs ys h h' (r := r) (r' := r') (by simpa using e)
      exact ⟨rfl, rfl⟩
    | .obj xs, .obj ys, _ =>
      generalize hx : c :: t = u at h e; generalize hy : c :: t' = v at h' e
      cases h with | obj h => cases h' with | obj h' =>
      obtain ⟨rfl, rfl⟩ := members_det xs ys h h' (r := r) (r' := r') (by simpa using e)
      exact ⟨rfl, rfl⟩
theorem items_det : ∀ (xs ys : List Json) {cs ds r r' : List Char}, Items xs cs → Items ys ds → cs ++ ']' :: r = ds ++ ']' :: r' → xs = ys ∧ r = r'
  | [], ys, _, _, _, _, .nil, h', e => by
    cases h' with
    | nil => simp_all
    | one h => obtain ⟨c, t, rfl, s⟩ := text_starts h; simp at e; exact absurd e.1.symm (starts_not s)
    | cons h => obtain ⟨c, t, rfl, s⟩ := text_starts h; simp at e; exact absurd e.1.symm (starts_not s)
  | [x], ys, _, _, _, _, .one h, h', e => by
    cases h' with
    | nil => obtain ⟨c, t, rfl, s⟩ := text_starts h; simp at e; exact absurd e.1 (starts_not s)
    | one h' => have := text_det x _ h h' (ends_items _) (ends_items _) e; simp_all
    | cons h' _ =>
      have := text_det x _ h h' (ends_items _) (ends_comma _) (by simpa using e)
      simp at this
  | x :: y :: xs, ys, _, _, _, _, .cons h hs, h', e => by
    cases h' with
    | nil => obtain ⟨c, t, rfl, s⟩ := text_starts h; simp at e; exact absurd e.1 (starts_not s)
    | one h' =>
      have := text_det x _ h h' (ends_comma _) (ends_items _) (by simpa using e)
      simp at this
    | cons h' hs' =>
      have := text_det x _ h h' (ends_comma _) (ends_comma _) (by simpa using e)
      obtain ⟨rfl, e⟩ := this
      obtain ⟨e2, rfl⟩ := items_det (y :: xs) _ hs hs' (by simpa using e)
      exact ⟨congrArg (x :: ·) e2, rfl⟩
theorem members_det : ∀ (xs ys : List (String × Json)) {cs ds r r' : List Char}, Members xs cs → Members ys ds → cs ++ '}' :: r = ds ++ '}' :: r' →
    xs = ys ∧ r = r'
  | [], ys, _, _, _, _, .nil, h', e => by
    cases h' with
    | nil => simp_all
    | one h => obtain ⟨w, rfl, _⟩ := h; simp at e
    | cons h => obtain ⟨w, rfl, _⟩ := h; simp at e
  | [(k, v)], ys, _, _, _, _, .one hk h, h', e => by
    cases h' with
    | nil => obtain ⟨w, rfl, _⟩ := hk; simp at e
    | one hk' h' =>
      obtain ⟨rfl, e⟩ := string_det hk hk' (by simpa using e)
      have := text_det v _ h h' (ends_members _) (ends_members _) (by simpa using e)
      simp_all
    | cons hk' h' _ =>
      obtain ⟨rfl, e⟩ := string_det hk hk' (by simpa using e)
      have := text_det v _ h h' (ends_members _) (ends_comma _) (by simpa using e)
      simp at this
  | (k, v) :: y :: xs, ys, _, _, _, _, .cons hk h hs, h', e => by
    cases h' with
    | nil => obtain ⟨w, rfl, _⟩ := hk; simp at e
    | one hk' h' =>
      obtain ⟨rfl, e⟩ := string_det hk hk' (by simpa using e)
      have := text_det v _ h h' (ends_comma _) (ends_members _) (by simpa using e)
      simp at this
    | cons hk' h' hs' =>
      obtain ⟨rfl, e⟩ := string_det hk hk' (by simpa using e)
      obtain ⟨rfl, e⟩ := text_det v _ h h' (ends_comma _) (ends_comma _) (by simpa using e)
      obtain ⟨e2, rfl⟩ := members_det (y :: xs) _ hs hs' (by simpa using e)
      exact ⟨congrArg ((k, v) :: ·) e2, rfl⟩
end

/-- 題名: 値を JSON で書いたものは正しい JSON で、ほかの値の書き方ではない

変数:
* `j` — 書く値。数は整数
* `k` — 同じ文字の並びが表すとされる、別の値 -/
theorem render_reads (j : Json) (h : Whole j) : Text j j.render.toList ∧ ∀ k, Text k j.render.toList → k = j :=
  ⟨render_text j h, fun k h' => (text_det k j h' (render_text j h) (r := []) (r' := []) nofun nofun rfl).1⟩

end Flowtract.Adapter.JsonText
