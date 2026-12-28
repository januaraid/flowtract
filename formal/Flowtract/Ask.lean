/-!
# Flowtract.Ask — what somebody has to confirm, once

An outside premise is a list of asks. Its short text (the text report, the list of the catalog) and its full text (the JSON report, a saved
result), in both languages, are built from this one list. So a condition cannot get into one of them only.

意味: 外部で確認することを、1 つずつ並べたもの。短い文と全文を、同じ一覧から、英語でも日本語でも組み立てる。全文は、それに説明を加えたものである。
だから、条件が、どれか 1 つの文だけに書かれることは無い。
-/

namespace Flowtract

/-- **One thing to confirm.** `en` and `ja` state the whole condition; `more` and `moreJa` explain it and ask for nothing.

意味: 外部で確認すること 1 つ。`en`、`ja` は、確認する条件をすべて述べる文。`more`、`moreJa` は、説明であり、条件を加えない。 -/
structure Ask where
  en : String
  ja : String
  more : String := ""
  moreJa : String := ""
  deriving DecidableEq, Repr

/-- 意味: 確認すること 1 つの全文。条件の後に説明が続く。 -/
def Ask.text (a : Ask) : String := if a.more.isEmpty then a.en else a.en ++ " " ++ a.more

/-- 意味: 前提の全文（英語）。確認することを順に、説明とともに書く。 -/
def Ask.full : List Ask → String
  | [] => ""
  | [a] => a.text
  | a :: as => a.text ++ " " ++ Ask.full as

/-! ## Telling two texts apart

A text that is written out is compared character by character. That the kernel takes a text apart by itself (`decide +kernel` on `=` or on `toList` of a long text)
is slow and needs gigabytes. -/

theorem head_text {c : Char} {l : List Char} : (String.ofList (c :: l)).toList.head? = some c := by rw [String.toList_ofList]; rfl

/-- 意味: 2 つの文字の並びに、同じ位置で違う文字があること。 -/
def differ : List Char → List Char → Bool
  | a :: l, b :: m => a != b || differ l m
  | _, _ => false

theorem differ_append : ∀ {l m : List Char} (r s : List Char), differ l m = true → l ++ r ≠ m ++ s
  | a :: l, b :: m, r, s, h, e => by
    simp only [List.cons_append, List.cons.injEq] at e
    simp only [differ, Bool.or_eq_true, bne_iff_ne] at h
    exact h.elim (· e.1) (differ_append r s · e.2)
  | [], _, _, _, h, _ => nomatch h
  | _ :: _, [], _, _, h, _ => nomatch h

/-- The full text begins with the first condition. -/
theorem Ask.full_begins (a : Ask) (as : List Ask) : ∃ r, Ask.full (a :: as) = a.en ++ r := by
  have h : ∃ r, a.text = a.en ++ r := by
    unfold Ask.text
    split
    · exact ⟨"", String.append_empty.symm⟩
    · exact ⟨" " ++ a.more, String.append_assoc⟩
  obtain ⟨r, h⟩ := h
  cases as with
  | nil => exact ⟨r, h⟩
  | cons b bs => exact ⟨r ++ (" " ++ Ask.full (b :: bs)), by rw [Ask.full, h, String.append_assoc, String.append_assoc]; nofun⟩

theorem Ask.full_head {c : Char} {l : List Char} {ja more moreJa : String} {as : List Ask} :
    (Ask.full ({ en := String.ofList (c :: l), ja, more, moreJa } :: as)).toList.head? = some c := by
  obtain ⟨r, h⟩ := Ask.full_begins { en := String.ofList (c :: l), ja, more, moreJa } as
  rw [h, String.toList_append, String.toList_ofList]; rfl

theorem Ask.full_ne {l m : List Char} {ja more moreJa ja' more' moreJa' : String} {as bs : List Ask} (h : differ l m = true) :
    Ask.full ({ en := String.ofList l, ja, more, moreJa } :: as) ≠ Ask.full ({ en := String.ofList m, ja := ja', more := more', moreJa := moreJa' } :: bs) := by
  obtain ⟨r, h1⟩ := Ask.full_begins { en := String.ofList l, ja, more, moreJa } as
  obtain ⟨s, h2⟩ := Ask.full_begins { en := String.ofList m, ja := ja', more := more', moreJa := moreJa' } bs
  intro e
  rw [h1, h2] at e
  have e := congrArg String.toList e
  rw [String.toList_append, String.toList_append, String.toList_ofList, String.toList_ofList] at e
  exact differ_append _ _ h e

/-- The same condition alone with an explanation, and followed by a second condition: the texts differ if the explanation and the second condition do. -/
theorem Ask.full_ne_next {l m : List Char} {en ja moreJa ja' moreJa' ja'' more'' moreJa'' : String} {bs : List Ask} (h : differ l m = true) :
    Ask.full [{ en, ja, more := String.ofList l, moreJa }] ≠ Ask.full ({ en, ja := ja', more := "", moreJa := moreJa' } :: { en := String.ofList m, ja := ja'', more := more'', moreJa := moreJa'' } :: bs) := by
  obtain ⟨s, h2⟩ := Ask.full_begins { en := String.ofList m, ja := ja'', more := more'', moreJa := moreJa'' } bs
  have h1 : (String.ofList l).isEmpty = false := by
    cases l with
    | nil => cases h
    | cons a l => rw [← Bool.not_eq_true, String.isEmpty_iff]; intro e; have := congrArg String.toList e; rw [String.toList_ofList] at this; cases this
  intro e
  have e1 : en ++ " " ++ String.ofList l = en ++ " " ++ (String.ofList m ++ s) := by
    rw [← h2]
    simpa only [Ask.full, Ask.text, h1, Bool.false_eq_true, ↓reduceIte, show "".isEmpty = true from rfl] using e
  have e := congrArg String.toList e1
  rw [String.toList_append, String.toList_append (s := en ++ " ") (t := String.ofList m ++ s)] at e
  have e := List.append_cancel_left e
  rw [String.toList_append, String.toList_ofList, String.toList_ofList, ← List.append_nil l] at e
  exact differ_append _ _ h e

/-- 意味: 前提の全文（日本語）。 -/
def Ask.fullJa (as : List Ask) : String := String.join (as.map fun a => a.ja ++ a.moreJa)

end Flowtract
