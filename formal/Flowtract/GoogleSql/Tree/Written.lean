import Flowtract.GoogleSql.Tree.Constant
/-!
# Flowtract.GoogleSql.Tree.Written — constants that are written right are not refused for how they are written

What it is to be written right is said here by the form of a text, from the documentation ("Literals", canonical forms of DATE, DATETIME, TIMESTAMP and RANGE), and not by the rules of the check (`Tree.Constant`). Shared with
the check is how a text is cut into words and quoted texts (`Lex.lex`, `tokensSeen`), and that is not proved to be what the parser does. A date, a time of the day,
a zone that is UTC or an offset, a range of these, or a text that begins with a letter or with nothing are written right. `written_accepted` says that the check accepts each such text, and `constants_complete` that a statement with no other texts in its constants and
their conversions is not refused for its constants.
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg)

/-! ## Forms of a date and a time -/

/-- 意味: 文字の並び `s` が、`n` から `k` 桁の数字であること。 -/
def Digits (n k : Nat) (s : List Char) : Prop := n ≤ s.length ∧ s.length ≤ k ∧ ∀ c ∈ s, c.isDigit = true

/-- 意味: 日付の書き方。年 4 桁、月と日が 1 桁か 2 桁で、`-` で区切ったもの。 -/
inductive DateForm : List Char → Prop
  | mk {y m d} : Digits 4 4 y → Digits 1 2 m → Digits 1 2 d → DateForm (y ++ '-' :: (m ++ '-' :: d))

/-- 意味: 1 日の中の時刻の書き方。時、分、秒を `:` で区切り、秒の小数部は 0 桁から 9 桁である。 -/
inductive ClockForm : List Char → Prop
  | whole {h m s} : Digits 1 2 h → Digits 1 2 m → Digits 1 2 s → ClockForm (h ++ ':' :: (m ++ ':' :: s))
  | parts {h m s f} : Digits 1 2 h → Digits 1 2 m → Digits 1 2 s → Digits 0 9 f → ClockForm (h ++ ':' :: (m ++ ':' :: (s ++ '.' :: f)))

/-- 意味: 時刻に続けるタイムゾーンの書き方のうち、UTC か、UTC との差を書いたもの。何も書かないものも含む。 -/
inductive ZoneForm : List Char → Prop
  | none : ZoneForm []
  | z {c} : c = 'Z' ∨ c = 'z' → ZoneForm [c]
  | utc : ZoneForm [' ', 'U', 'T', 'C']
  | offset {a g h} : a = [] ∨ a = [' '] → g = '+' ∨ g = '-' → Digits 1 2 h → ZoneForm (a ++ g :: h)
  | minutes {a g h m} : a = [] ∨ a = [' '] → g = '+' ∨ g = '-' → Digits 1 2 h → Digits 2 2 m → ZoneForm (a ++ g :: (h ++ ':' :: m))

/-- 意味: 日付か、日付と時刻か、時刻の書き方。日付と時刻の間は、空白 1 つか `T` である。 -/
inductive MomentForm : List Char → Prop
  | date {d} : DateForm d → MomentForm d
  | clock {t} : ClockForm t → MomentForm t
  | both {d c t z} : DateForm d → c = ' ' ∨ c = 'T' ∨ c = 't' → ClockForm t → ZoneForm z → MomentForm (d ++ c :: (t ++ z))

/-- 意味: 範囲の端の書き方。日付や時刻か、端の無いことを表す語である。 -/
inductive EndForm : List Char → Prop
  | moment {d} : MomentForm d → EndForm d
  | unbounded : EndForm "UNBOUNDED".toList
  | null : EndForm "NULL".toList

/-- 意味: 文字列の中身の、正しい書き方。日付や時刻か、その範囲か、何も無いか、英字で始まるものである。 -/
inductive BodyForm : List Char → Prop
  | moment {d} : MomentForm d → BodyForm d
  | range {a b} : EndForm a → EndForm b → BodyForm ('[' :: (a ++ ',' :: ' ' :: (b ++ [')'])))
  | empty : BodyForm []
  | letter {c s} : c.isAlpha = true → BodyForm (c :: s)

/-- 意味: 定数か、値を変換する所の文字列 `s` の、正しい書き方。引用符と注釈は閉じていて、名前の中に `\` は無い。書式の `FORMAT` と `AT TIME ZONE` の語が無い。続けて書いた文字列が無く、どの文字列の中身も正しい書き方である（`BodyForm`）。 -/
structure WellWritten (s : List Char) : Prop where
  closed : ∀ p ∈ Lex.lex s, p.kind ≠ .broken ∧ (p.kind = .name → '\\' ∉ p.chars)
  words : Token.word "FORMAT" ∉ tokensSeen s ∧ Token.word "ZONE" ∉ tokensSeen s
  apart : ∀ i x y, (tokensSeen s)[i]? = some (.quoted x) → (tokensSeen s)[i + 1]? ≠ some (.quoted y)
  bodies : ∀ b, Token.quoted b ∈ tokensSeen s → BodyForm b

example : WellWritten "DATE '2024-01-31'".toList := by
  have e : tokensSeen "DATE '2024-01-31'".toList = [.word "DATE", .quoted "2024-01-31".toList] := by decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, ?_, fun b hb => ?_⟩
  · rw [e]; intro i x y; rcases i with _ | _ | i <;> simp
  · rw [e] at hb
    obtain rfl : b = "2024-01-31".toList := by simpa using hb
    exact .moment (.date (.mk (y := "2024".toList) (m := "01".toList) (d := "31".toList) ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩))

/-! ## They are accepted -/

/-- The characters the check knows, and the words among them. -/
private def Known (c : Char) : Bool := c.isDigit || c.isAlpha || c ∈ [' ', '-', ':', '.', '+', ',', '[', ']', '(', ')']

private def zones : List String := ["T", "Z", "UTC", "UNBOUNDED", "NULL"]

private def Good (s : List Char) : Prop := (∀ c ∈ s, Known c = true) ∧ ∀ n, ∀ w ∈ lettersOf n s, w ∈ zones

/-- Before a text that does not go on with a letter, `x` adds only words that are known. -/
private def Fine (x : List Char) : Prop := ∀ r, (∀ c, r.head? = some c → c.isAlpha = false) → Good r → Good (x ++ r)

private theorem good_nil : Good [] := ⟨nofun, fun n w h => by cases n <;> simp [lettersOf] at h⟩

private theorem good_skip {c : Char} {r : List Char} (hc : c.isAlpha = false) (hk : Known c = true) (h : Good r) : Good (c :: r) := by
  refine ⟨fun x hx => (List.mem_cons.1 hx).elim (· ▸ hk) (h.1 x), fun n w hw => ?_⟩
  cases n with
  | zero => simp [lettersOf] at hw
  | succ n => rw [lettersOf, hc] at hw; exact h.2 n w (by simpa using hw)

private theorem digit_known {c : Char} (h : c.isDigit = true) : c.isAlpha = false ∧ Known c = true := by
  refine ⟨?_, by simp [Known, h]⟩
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt32.le_iff_toNat_le] at h
  simp only [Char.isAlpha, Char.isUpper, Char.isLower, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, UInt32.le_iff_toNat_le]
  have h1 := h.1; have h2 := h.2
  simp at h1 h2 ⊢
  omega

private theorem fine_append {x y : List Char} (hx : ∀ r, Good r → Good (x ++ r)) (hy : Fine y) : Fine (x ++ y) := fun r h1 h2 => by
  rw [List.append_assoc]; exact hx _ (hy r h1 h2)

private theorem fine_nil : Fine [] := fun _ _ h => h

private theorem fine_cons {c : Char} {y : List Char} (hc : c.isAlpha = false) (hk : Known c = true) (hy : Fine y) : Fine (c :: y) :=
  fun r h1 h2 => good_skip hc hk (hy r h1 h2)

private theorem digits_good {n k : Nat} {s : List Char} (h : Digits n k s) : ∀ r, Good r → Good (s ++ r) := by
  replace h := h.2.2
  induction s with
  | nil => exact fun _ h => h
  | cons c s ih =>
    intro r hr
    exact good_skip (digit_known (h c List.mem_cons_self)).1 (digit_known (h c List.mem_cons_self)).2 (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) r hr)

private theorem digits_fine {n k : Nat} {s : List Char} (h : Digits n k s) : Fine s := fun r _ hr => digits_good h r hr

private theorem takeWhile_word {w r : List Char} (hw : ∀ c ∈ w, c.isAlpha = true) (hr : ∀ c, r.head? = some c → c.isAlpha = false) :
    (w ++ r).takeWhile Char.isAlpha = w ∧ (w ++ r).dropWhile Char.isAlpha = r := by
  induction w with
  | nil => cases r with
    | nil => exact ⟨rfl, rfl⟩
    | cons c r => simp [hr c rfl]
  | cons c w ih =>
    have := ih fun x hx => hw x (List.mem_cons_of_mem _ hx)
    simp [hw c List.mem_cons_self, this.1, this.2]

private theorem fine_word {w : List Char} (hne : w ≠ []) (hw : ∀ c ∈ w, c.isAlpha = true) (hz : String.ofList (w.map Char.toUpper) ∈ zones) : Fine w := by
  intro r hr h
  refine ⟨fun c hc => (List.mem_append.1 hc).elim (fun hc => by simp [Known, hw c hc]) (h.1 c), fun n x hx => ?_⟩
  cases w with
  | nil => exact absurd rfl hne
  | cons c w =>
    cases n with
    | zero => simp [lettersOf] at hx
    | succ n =>
      have ha := hw c List.mem_cons_self
      obtain ⟨h1, h2⟩ := takeWhile_word (w := w) (r := r) (fun x hx => hw x (List.mem_cons_of_mem _ hx)) hr
      rw [List.cons_append, lettersOf, ite_eq_left ha, List.takeWhile_cons, ha, h1, h2] at hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hz
      · exact h.2 n x hx

private theorem date_good {d : List Char} (h : DateForm d) : ∀ r, Good r → Good (d ++ r) := by
  obtain ⟨hy, hm, hd⟩ := h
  intro r hr
  simp only [List.append_assoc, List.cons_append]
  exact digits_good hy _ (good_skip rfl rfl (digits_good hm _ (good_skip rfl rfl (digits_good hd r hr))))

private theorem clock_good {t : List Char} (h : ClockForm t) : ∀ r, Good r → Good (t ++ r) := by
  intro r hr
  cases h with
  | whole h1 h2 h3 =>
    simp only [List.append_assoc, List.cons_append]
    exact digits_good h1 _ (good_skip rfl rfl (digits_good h2 _ (good_skip rfl rfl (digits_good h3 r hr))))
  | parts h1 h2 h3 h4 =>
    simp only [List.append_assoc, List.cons_append]
    exact digits_good h1 _ (good_skip rfl rfl (digits_good h2 _ (good_skip rfl rfl (digits_good h3 _ (good_skip rfl rfl (digits_good h4 r hr))))))

private theorem sign_fine {g : Char} (h : g = '+' ∨ g = '-') : g.isAlpha = false ∧ Known g = true := by rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩

private theorem blank_fine {a y : List Char} (h : a = [] ∨ a = [' ']) (hy : Fine y) : Fine (a ++ y) := by
  rcases h with rfl | rfl
  · exact hy
  · exact fine_cons rfl rfl hy

private theorem zone_fine {z : List Char} (h : ZoneForm z) : Fine z := by
  cases h with
  | none => exact fine_nil
  | z h => rcases h with rfl | rfl <;> exact fine_word (by simp) (by decide) (by decide)
  | utc => exact fine_cons rfl rfl (fine_word (by simp) (by decide) (by decide))
  | offset ha hg hh => exact blank_fine ha (fine_cons (sign_fine hg).1 (sign_fine hg).2 (digits_fine hh))
  | minutes ha hg hh hm =>
    exact blank_fine ha (fine_cons (sign_fine hg).1 (sign_fine hg).2 (fine_append (digits_good hh) (fine_cons rfl rfl (digits_fine hm))))

private theorem clock_head {t : List Char} (h : ClockForm t) (r : List Char) : ∀ c, (t ++ r).head? = some c → c.isAlpha = false := by
  have key : ∀ {h r : List Char}, Digits 1 2 h → ∀ c, (h ++ r).head? = some c → c.isAlpha = false := by
    intro h r hd c hc
    cases h with
    | nil => exact absurd hd.1 (by simp)
    | cons x h => cases hc; exact (digit_known (hd.2.2 _ List.mem_cons_self)).1
  intro c hc
  cases h with
  | whole h1 => rw [List.append_assoc] at hc; exact key h1 c hc
  | parts h1 => rw [List.append_assoc] at hc; exact key h1 c hc

private theorem moment_fine {d : List Char} (h : MomentForm d) : Fine d := by
  cases h with
  | date h => exact fun r _ hr => date_good h r hr
  | clock h => exact fun r _ hr => clock_good h r hr
  | both hd hc ht hz =>
    intro r h1 h2
    rw [List.append_assoc]
    refine date_good hd _ ?_
    have hr := clock_good ht _ (zone_fine hz r h1 h2)
    rw [List.cons_append, List.append_assoc]
    rcases hc with rfl | rfl | rfl
    · exact good_skip rfl rfl hr
    · exact fine_word (w := ['T']) (by simp) (by decide) (by decide) _ (clock_head ht _) hr
    · exact fine_word (w := ['t']) (by simp) (by decide) (by decide) _ (clock_head ht _) hr

private theorem end_fine {d : List Char} (h : EndForm d) : Fine d := by
  cases h with
  | moment h => exact moment_fine h
  | unbounded => exact fine_word (by decide) (by decide) (by decide)
  | null => exact fine_word (by decide) (by decide) (by decide)

/-- A text of known characters names no zone that is cut off. -/
private theorem good_zone {b : List Char} (h : Good b) : withoutZone b = b := by
  have hs : '/' ∉ b := fun hm => by have := h.1 _ hm; revert this; decide
  have he : withoutEtc b = b := ite_eq_right fun hc => hs ((List.isSuffixOf_iff_suffix.1 hc).subset (by decide))
  unfold withoutZone
  rw [ite_eq_left he]
  refine ite_eq_right fun hc => hs ?_
  exact (List.isSuffixOf_iff_suffix.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 hc).1).1).subset (by decide)

private theorem good_harmless {b : List Char} (h : Good b) : harmless b = true := by
  unfold harmless
  rw [good_zone h]
  refine Bool.or_eq_true_iff.2 (.inl (Bool.or_eq_true_iff.2 (.inl (Bool.and_eq_true_iff.2 ⟨List.all_eq_true.2 h.1, List.all_eq_true.2 fun w hw => ?_⟩))))
  exact decide_eq_true (h.2 _ w hw)

private theorem letter_plain {c : Char} (h : c.isAlpha = true) : c.isDigit = false ∧ (c.isWhitespace || c ∈ ['-', '+', '[', '(', '\\', '\'', '"']) = false := by
  refine ⟨Bool.eq_false_iff.2 fun hd => by simp [(digit_known hd).1] at h, Bool.eq_false_iff.2 fun hw => ?_⟩
  simp only [Char.isWhitespace, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with (((rfl | rfl) | rfl) | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> exact absurd h (by decide)

/-- 題名: 正しい書き方の文字列の中身は、時刻の決まらない日時ではありえないものとして受け入れられる

変数:
* `b` — 文字列の中身 -/
theorem body_accepted {b : List Char} (h : BodyForm b) : harmless b = true := by
  cases h with
  | moment h => exact good_harmless (by simpa using moment_fine h [] nofun good_nil)
  | range ha hb =>
    refine good_harmless (good_skip rfl rfl (end_fine ha _ (fun c hc => ?_) (good_skip rfl rfl (good_skip rfl rfl (end_fine hb _ (fun c hc => ?_) (good_skip rfl rfl good_nil))))))
    · cases hc; rfl
    · cases hc; rfl
  | empty => decide
  | letter h =>
    unfold harmless
    obtain ⟨h1, h2⟩ := letter_plain h
    refine Bool.or_eq_true_iff.2 (.inr ?_)
    dsimp only
    rw [h1, h2]
    rfl

private theorem joined_same : ∀ {ts : List Token}, (∀ i x y, ts[i]? = some (.quoted x) → ts[i + 1]? ≠ some (.quoted y)) → joinedQuotes ts = ts
  | [], _ => rfl
  | [t], _ => by cases t <;> rfl
  | t :: u :: ts, h => by
    have e := joined_same fun i x y => h (i + 1) x y
    rw [joinedQuotes, e]
    intro a b rest h1 h2
    rw [e] at h2
    cases h1; cases h2
    exact h 0 _ _ rfl rfl

/-- 題名: 定数の検査は、正しい書き方の文字列を、どの型の定数としても受け入れる

正しい書き方（`WellWritten`）は、文書の述べる日付と時刻の書き方から決めてある。文字の並びを語と文字列に区切る定義（`tokensSeen`）だけは、検査と同じものを使う。

変数:
* `dated` — 定数の型に、日付か時刻が入ること
* `s` — 定数か、値を変換する所の文字列 -/
theorem written_accepted {dated : Bool} {s : List Char} (h : WellWritten s) : ConstantText dated s := by
  have ht : tokens s = some (tokensSeen s) := by
    unfold tokens
    refine ite_eq_right fun hc => ?_
    obtain ⟨p, hp, hb⟩ := List.any_eq_true.1 hc
    obtain ⟨h1, h2⟩ := h.closed p hp
    rcases Bool.or_eq_true_iff.1 hb with hb | hb
    · exact h1 (beq_iff_eq.1 hb)
    · obtain ⟨hk, hm⟩ := Bool.and_eq_true_iff.1 hb
      exact h2 (beq_iff_eq.1 hk) (List.contains_iff_mem.1 hm)
  exact ⟨tokensSeen s, by rw [textTokens, ht, Option.map_some, joined_same h.apart], h.words.1, fun _ => ⟨h.words.2, fun b hb => body_accepted (h.bodies b hb)⟩⟩

/-- 題名: 定数と、値を変換する所の文字列が、どれも正しい書き方なら、文を定数の書き方のために断ることは無い

場所の分からない定数は、日付も時刻も入らない型のものか、解析器が補った NULL に限る。値を変換する所の書き方は、型の書かれた定数があるときだけ問う。値そのものを比べる検査（`foldedReasons`）は、これとは別である。

変数:
* `sql` — 解析した文
* `m` — 解析器の答え -/
theorem constants_complete {sql : String} {m : Msg}
    (hl : ∀ l ∈ literals m, (∃ p t, placeOf l = some p ∧ textAt sql p = some t ∧ WellWritten t.toList) ∨
      placeOf l = none ∧ (undatedLiteral l = true ∨ nullLiteral l = true ∧ l.get? "has_explicit_type" ≠ some [.bool true]))
    (hc : (∃ l ∈ literals m ++ structLiterals m, l.get? "has_explicit_type" = some [.bool true]) → ∀ t ∈ castTexts sql m, ∃ s, t = some s ∧ WellWritten s.toList) :
    constantReasons sql m = [] := by
  refine constants_iff.2 ⟨fun l h => ?_, fun l h he t ht => ?_⟩
  · rcases hl l h with ⟨p, t, h1, h2, h3⟩ | ⟨h1, h2 | ⟨h2, h3⟩⟩
    · exact .written h1 h2 (written_accepted h3)
    · refine .supplied h1 h2 (Decidable.or_iff_not_imp_left.2 fun he t ht => ?_)
      obtain ⟨s, h3, h4⟩ := hc ⟨l, List.mem_append_left _ h, Decidable.not_not.1 he⟩ t ht
      exact ⟨s, h3, written_accepted h4⟩
    · exact .null h1 h2 h3
  · have hm : t ∈ castTexts sql m := by
      unfold aroundTexts aroundAmong at ht
      unfold castTexts
      split at ht
      · exact ht
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ht
        exact List.mem_map.2 ⟨q, (List.mem_filter.1 hq).1, rfl⟩
    obtain ⟨s, h3, h4⟩ := hc ⟨l, List.mem_append_right _ h, he⟩ t hm
    exact ⟨s, h3, fun _ => written_accepted h4⟩

end Flowtract.GoogleSql.Tree
