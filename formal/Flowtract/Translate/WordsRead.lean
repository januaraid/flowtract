import Flowtract.Translate.HookMade
import Flowtract.Translate.Signature

/-!
# Flowtract.Translate.WordsRead — what the reading of words may not miss

Two readings look at the words of a text and not at an answer of the analyzer: the types that a statement writes for a function (`signature?`), and the functions that a hook makes (`startFunctions`).
Here stands what the texts have to look like, as a grammar of its own (`TypeText`, `ParamsText`, `HeadText`) that no reader is part of, and that what is read is what is written:

* a signature that is read is the one the words write, up to the word behind it; a statement whose result is left open writes no `RETURNS` (`signature_written`);
* no piece of a hook that is read is passed over: every statement either makes a function that is taken, whole, or holds no word with which a function or procedure is made, changed or dropped (`startFunctions_whole`);
* no path of a body is passed over (`wordNames_path`).

What stays trusted is about the language alone: that BigQuery takes a text of this form for a function with these types, that a statement without those words changes no function, and that a body names a stored table by a path of two words or more.
-/

namespace Flowtract.Translate
open Flowtract.GoogleSql (routineParts)
open Flowtract.GoogleSql.Lex (Piece lex solid isOpen)
open Flowtract.GoogleSql.Core (SqlType)
open Flowtract.Adapter (Word Writer wordOf pathAt afterCreateFunction wordsOf)

/-! ## The types that a statement writes -/

mutual
/-- 意味: 語の並びが、型 `t` を書いたものであること。型の書き方の文法。

構成子:
* `plain` — 型の名前 1 語。別名も含む（`plainType?`）
* `array`、`range`、`struct` — `ARRAY<…>`、`RANGE<…>`、`STRUCT<…>` -/
inductive TypeText : SqlType → List Word → Prop
  | plain {s : String} {t : SqlType} (h : plainType? s.toLower = some t) : TypeText t [.word s]
  | array {s : String} {t : SqlType} {ws : List Word} (h : s.toLower = "array") (ht : TypeText t ws) : TypeText (.array t) (.word s :: .sign '<' :: (ws ++ [.sign '>']))
  | range {s : String} {t : GoogleSql.Core.RangeOf} {u : SqlType} {ws : List Word} (h : s.toLower = "range") (hu : (t, u) ∈ [(.date, .date), (.datetime, .datetime), (.timestamp, .timestamp)]) (ht : TypeText u ws) :
      TypeText (.range t) (.word s :: .sign '<' :: (ws ++ [.sign '>']))
  | struct {s : String} {cols : List (String × SqlType)} {ws : List Word} (h : s.toLower = "struct") (hc : ColumnsText cols ws) : TypeText (.struct cols) (.word s :: .sign '<' :: ws)

/-- 意味: 語の並びが、`,` で区切った項目の並びと、閉じる `>` を書いたものであること。項目は、型か、名前と型である。名前の無い項目の名前は、空とする。 -/
inductive ColumnsText : List (String × SqlType) → List Word → Prop
  | last {n : String} {t : SqlType} {name ws : List Word} (hn : NameText n name) (ht : TypeText t ws) : ColumnsText [(n, t)] (name ++ ws ++ [.sign '>'])
  | more {n : String} {t : SqlType} {name ws rest : List Word} {cols : List (String × SqlType)} (hn : NameText n name) (ht : TypeText t ws) (hr : ColumnsText cols rest) :
      ColumnsText ((n, t) :: cols) (name ++ ws ++ .sign ',' :: rest)

/-- 意味: 語の並びが、項目の名前を書いたものか、名前を書かないもの（空の並びで、名前も空）であること。 -/
inductive NameText : String → List Word → Prop
  | none : NameText "" []
  | word (s : String) : NameText s [.word s]
  | name (s : String) : NameText s [.name s]
end

private theorem types_written (n : Nat) :
    (∀ ws t r, typeAt n ws = some (t, r) → ∃ u, ws = u ++ r ∧ TypeText t u) ∧ (∀ ws cols r, columnsAt n ws = some (cols, r) → ∃ u, ws = u ++ r ∧ ColumnsText cols u) := by
  induction n with
  | zero => exact ⟨fun ws t r h => by simp [typeAt] at h, fun ws cols r h => by simp [columnsAt] at h⟩
  | succ n ih =>
    constructor
    · intro ws t r h
      match ws with
      | [] => simp [typeAt] at h
      | .name _ :: _ | .sign _ :: _ | .other :: _ => simp [typeAt] at h
      | .word s :: ws =>
        unfold typeAt at h
        split at h
        · rename_i hs
          split at h
          · rename_i t' r' he
            cases h
            obtain ⟨u, hu, ht⟩ := ih.1 _ _ _ he
            exact ⟨.word s :: .sign '<' :: (u ++ [.sign '>']), by simp [hu], .array hs ht⟩
          · cases h
        · rename_i hs
          split at h
          · rename_i r' he
            cases h
            obtain ⟨u, hu, ht⟩ := ih.1 _ _ _ he
            exact ⟨.word s :: .sign '<' :: (u ++ [.sign '>']), by simp [hu], .range hs (by simp) ht⟩
          · rename_i r' he
            cases h
            obtain ⟨u, hu, ht⟩ := ih.1 _ _ _ he
            exact ⟨.word s :: .sign '<' :: (u ++ [.sign '>']), by simp [hu], .range hs (by simp) ht⟩
          · rename_i r' he
            cases h
            obtain ⟨u, hu, ht⟩ := ih.1 _ _ _ he
            exact ⟨.word s :: .sign '<' :: (u ++ [.sign '>']), by simp [hu], .range hs (by simp) ht⟩
          · cases h
        · rename_i hs
          obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.1 h
          cases he
          obtain ⟨u, hu, hc⟩ := ih.2 _ _ _ hx
          exact ⟨.word s :: .sign '<' :: u, by simp [hu], .struct hs hc⟩
        · obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.1 h
          cases he
          exact ⟨[.word s], rfl, .plain hx⟩
    · intro ws cols r h
      unfold columnsAt at h
      dsimp only at h
      have key : ∀ named : String × List Word, (∃ name, NameText named.1 name ∧ ws = name ++ named.2) →
          (match typeAt n named.2 with
            | some (t, .sign '>' :: r) => some ([(named.1, t)], r)
            | some (t, .sign ',' :: r) => (columnsAt n r).map fun x => ((named.1, t) :: x.1, x.2)
            | _ => none) = some (cols, r) → ∃ u, ws = u ++ r ∧ ColumnsText cols u := by
        rintro ⟨nm, rest⟩ ⟨name, hn, rfl⟩ h
        dsimp only at h
        split at h
        · rename_i t r' he
          cases h
          obtain ⟨u, hu, ht⟩ := ih.1 _ _ _ he
          exact ⟨name ++ u ++ [.sign '>'], by simp [hu], .last hn ht⟩
        · rename_i t r' he
          obtain ⟨x, hx, hc⟩ := Option.map_eq_some_iff.1 h
          cases hc
          obtain ⟨u, hu, ht⟩ := ih.1 _ _ _ he
          obtain ⟨v, hv, hc⟩ := ih.2 _ _ _ hx
          exact ⟨name ++ u ++ .sign ',' :: v, by simp [hu, hv], .more hn ht hc⟩
        · cases h
      refine key _ ?_ h
      split
      · exact ⟨_, .name _, rfl⟩
      · split
        · exact ⟨[], .none, rfl⟩
        · exact ⟨_, .word _, rfl⟩
      · exact ⟨[], .none, rfl⟩

/-- 意味: 語の並びが、引数か結果の型を書いたものであること。型、`ANY TYPE`、列の名前をすべて書いた `TABLE<…>` のどれかである。 -/
inductive WrittenText : WrittenType → List Word → Prop
  | type {t : SqlType} {ws : List Word} (h : TypeText t ws) : WrittenText (.type t) ws
  | any {a b : Word} (ha : a.is "any" = true) (hb : b.is "type" = true) : WrittenText .any [a, b]
  | table {a : Word} {cols : List (String × SqlType)} {ws : List Word} (ha : a.is "table" = true) (hc : ColumnsText cols ws) (hn : ∀ c ∈ cols, c.1 ≠ "") : WrittenText (.table cols) (a :: .sign '<' :: ws)

theorem writtenAt_text {n : Nat} {ws : List Word} {t : WrittenType} {r : List Word} (h : writtenAt n ws = some (t, r)) : ∃ u, ws = u ++ r ∧ WrittenText t u := by
  have plain : ∀ ws, (typeAt n ws).map (fun x => (WrittenType.type x.1, x.2)) = some (t, r) → ∃ u, ws = u ++ r ∧ WrittenText t u := by
    intro ws h
    obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.1 h
    cases he
    obtain ⟨u, hu, ht⟩ := (types_written n).1 _ _ _ hx
    exact ⟨u, hu, .type ht⟩
  unfold writtenAt at h
  split at h
  · rename_i a b r'
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true] at hc
      exact ⟨[a, b], rfl, .any hc.1 hc.2⟩
    · split at h
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨x, hx, he⟩ := Option.bind_eq_some_iff.1 h
        split at he
        · rename_i hall
          cases he
          obtain ⟨u, hu, ht⟩ := (types_written n).2 _ _ _ hx
          exact ⟨a :: .sign '<' :: u, by simp [hu, hc.2], .table hc.1 ht fun c hm => by simpa using List.all_eq_true.1 hall c hm⟩
        · cases he
      · exact plain _ h
  · exact plain _ h

/-- 意味: 語の並びが、`,` で区切った引数（名前、型、書いてあれば `NOT AGGREGATE`）の並びと、閉じる `)` を書いたものであること。 -/
inductive ParamsText : List (String × WrittenType) → List Word → Prop
  | last {s : String} {w : Word} {t : WrittenType} {ws kept : List Word} (hw : w = .word s ∨ w = .name s) (ht : WrittenText t ws) (hk : kept = [] ∨ ∃ a b : Word, a.is "not" = true ∧ b.is "aggregate" = true ∧ kept = [a, b]) :
      ParamsText [(s, t)] (w :: ws ++ kept ++ [.sign ')'])
  | more {s : String} {w : Word} {t : WrittenType} {ws kept rest : List Word} {ps : List (String × WrittenType)} (hw : w = .word s ∨ w = .name s) (ht : WrittenText t ws)
      (hk : kept = [] ∨ ∃ a b : Word, a.is "not" = true ∧ b.is "aggregate" = true ∧ kept = [a, b]) (hr : ParamsText ps rest) : ParamsText ((s, t) :: ps) (w :: ws ++ kept ++ .sign ',' :: rest)

private def past (l : List Word) : List Word := match l with
  | a :: b :: r => if a.is "not" && b.is "aggregate" then r else l
  | r => r

private theorem past_kept (l : List Word) : ∃ kept, (kept = [] ∨ ∃ a b : Word, a.is "not" = true ∧ b.is "aggregate" = true ∧ kept = [a, b]) ∧ l = kept ++ past l := by
  unfold past
  split
  · rename_i a b r
    split
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      exact ⟨[a, b], .inr ⟨a, b, hc.1, hc.2, rfl⟩, rfl⟩
    · exact ⟨[], .inl rfl, rfl⟩
  · exact ⟨[], .inl rfl, rfl⟩

theorem paramsAt_text {n : Nat} : ∀ {ws : List Word} {ps : List (String × WrittenType)} {r : List Word}, paramsAt n ws = some (ps, r) → ∃ u, ws = u ++ r ∧ ParamsText ps u := by
  induction n with
  | zero => intro ws ps r h; simp [paramsAt] at h
  | succ n ih =>
    have key : ∀ (w : Word) (s : String) (rest : List Word), (w = .word s ∨ w = .name s) → ∀ {ps r},
        ((writtenAt n rest).bind fun x =>
          let after := match x.2 with
            | a :: b :: r => if a.is "not" && b.is "aggregate" then r else x.2
            | r => r
          match after with
          | .sign ')' :: r => some ([(s, x.1)], r)
          | .sign ',' :: r => (paramsAt n r).map fun y => ((s, x.1) :: y.1, y.2)
          | _ => none) = some (ps, r) → ∃ u, w :: rest = u ++ r ∧ ParamsText ps u := by
      intro w s rest hw ps r h
      obtain ⟨⟨t, l⟩, hx, h2⟩ := Option.bind_eq_some_iff.1 h
      clear h
      obtain ⟨u, rfl, ht⟩ := writtenAt_text hx
      have h := h2
      clear h2
      obtain ⟨kept, hk, hl⟩ := past_kept l
      change (match past l with
        | .sign ')' :: r => some ([(s, t)], r)
        | .sign ',' :: r => (paramsAt n r).map fun y => ((s, t) :: y.1, y.2)
        | _ => none) = some (ps, r) at h
      generalize past l = after at h hl
      subst hl
      split at h
      · cases h
        exact ⟨w :: u ++ kept ++ [.sign ')'], by simp, .last hw ht hk⟩
      · obtain ⟨y, hy, he⟩ := Option.map_eq_some_iff.1 h
        cases he
        obtain ⟨v, hv, hp⟩ := ih hy
        exact ⟨w :: u ++ kept ++ .sign ',' :: v, by simp [hv], .more hw ht hk hp⟩
      · cases h
    intro ws ps r h
    unfold paramsAt at h
    split at h
    · exact key _ _ _ (.inr rfl) h
    · exact key _ _ _ (.inl rfl) h
    · cases h

/-- 意味: 語の並び `ws` が、引数の後に結果の型 `t` を書いたものか、`t` が「なし」で、`AS` の前のどこにも `RETURNS` と書いていないこと。型の後には、`afterReturns` の語か、終わりだけが続く。 -/
def ReturnsText (t : Option WrittenType) (ws : List Word) : Prop :=
  match t with
  | some t => ∃ w u r, ws = w :: u ++ r ∧ w.is "returns" = true ∧ WrittenText t u ∧ ∀ x ∈ r.head?, ∃ k ∈ afterReturns, x.is k = true
  | none => ∀ w ∈ ws.takeWhile (!·.is "as"), w.is "returns" = false

theorem returnsAt_text {n : Nat} {ws : List Word} {t : Option WrittenType} (h : returnsAt n ws = some t) : ReturnsText t ws := by
  have ends : ∀ r : List Word, (r.head?.all fun w => afterReturns.any w.is) = true → ∀ x ∈ r.head?, ∃ k ∈ afterReturns, x.is k = true := by
    intro r hr x hx
    rw [Option.mem_def.1 hx] at hr
    simpa using hr
  unfold returnsAt at h
  dsimp only at h
  split at h
  · rename_i w r
    split at h
    · rename_i hw
      split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, Bool.not_eq_true] at hc
        exact hc.2
      · cases h
    · rename_i hw
      split at h
      · cases h
      · cases h
      · rename_i t' r' _ he
        split at h
        · rename_i hc
          cases h
          obtain ⟨u, hu, ht⟩ := writtenAt_text he
          exact ⟨w, u, r', by rw [hu]; rfl, by simpa using hw, ht, ends _ hc⟩
        · cases h
  · cases h; intro w hw; cases hw

/-- **A signature that is read is the one that is written.** The reader is `signatureOf`; the grammar it is compared with does not mention it.

題名: 関数を作る文から読み取った引数と結果の型は、文の語がそのとおりに書いたものであり、結果の型を読み取らなかった文は、`AS` の前のどこにも `RETURNS` と書いていない

最初の `(` は、作る関数の名前の直後のものである（`afterCreateFunction`、`pathAt`）。

述べていないこと: BigQuery が、この文法の文を、同じ型の関数を作る文と解釈すること。型の名前の表（`plainType?`）が正しいこと。

変数:
* `text` — 関数を作る文。例: ``CREATE FUNCTION p.d.f(a STRING) RETURNS FLOAT64 LANGUAGE js AS '…'``
* `s` — 読み取った型 -/
theorem signature_written {text : String} {s : WrittenTypes} (h : signature? text = some s) :
    ∃ name path args rest, (afterCreateFunction ["table", "aggregate"] (wordsOf text)).bind pathAt = some (name, .sign '(' :: path) ∧ path = args ++ rest ∧
      (args = [.sign ')'] ∧ s.params = [] ∨ ParamsText s.params args) ∧ ReturnsText s.returns rest ∧ s.varies = variesIn rest := by
  unfold signature? signatureOf at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨ws, hw, h⟩ := h
  split at h
  · rename_i name r hp
    have hh : (afterCreateFunction ["table", "aggregate"] (wordsOf text)).bind pathAt = some (name, .sign '(' :: r) := by rw [hw]; exact hp
    split at h
    · simp only [Option.bind_some, Option.bind_eq_some_iff] at h
      obtain ⟨t, h2, h⟩ := h
      cases h
      exact ⟨name, _, [.sign ')'], _, hh, rfl, .inl ⟨rfl, rfl⟩, returnsAt_text h2, rfl⟩
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨⟨ps, r'⟩, h1, t, h2, h⟩ := h
      cases h
      obtain ⟨u, hu, ht⟩ := paramsAt_text h1
      exact ⟨name, r, u, r', hh, hu, .inr ht, returnsAt_text h2, rfl⟩
  · cases h

/-! ## The names in a body -/

private theorem foldr_parts (l : List Char) : ((l.foldr (fun c l => if c = '.' then [] :: l else match l with | [] => [[c]] | w :: ws => (c :: w) :: ws) [[]]).length) = l.count '.' + 1 := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.foldr_cons, List.count_cons]
    by_cases h : c = '.'
    · simp [h, ih]
    · generalize l.foldr _ _ = x at ih ⊢
      cases x with
      | nil => simp at ih
      | cons a b => simpa [h] using ih

/-- 題名: `.` を含む名前は、2 つ以上の部分に分かれる -/
theorem parts_dotted {name : String} (h : '.' ∈ name.toList) : 1 < (routineParts name).length := by
  have hc : '.' ∈ name.toList.map Char.toLower := List.mem_map.2 ⟨'.', h, rfl⟩
  have hl := foldr_parts (name.toList.map Char.toLower)
  have hp := List.count_pos_iff.2 hc
  have hw : ∀ m : List String, 2 ≤ m.length → 1 < (GoogleSql.grouped m).length := by
    intro m hm
    unfold GoogleSql.grouped
    split
    · simp
    · exact hm
  refine hw _ ?_
  rw [List.length_map]
  exact Nat.le_trans (Nat.succ_le_succ hp) (Nat.le_of_eq hl.symm)

/-- 意味: 語が、名前の部分 `s` であること。逆引用符の名前も含む。 -/
def Named (w : Word) (s : String) : Prop := w = .word s ∨ w = .name s

/-- 意味: 語の並びが、2 つ以上の部分を `.` でつないだ名前 `n` を書いたものであること。最初の部分のほかでも、引用符の無い部分は `-` でつないでよい。逆引用符の 1 つの名前の中に `.` があるものも含む。 -/
inductive PathText : String → List Word → Prop
  | last {w : Word} {s : String} (h : Named w s) : PathText s [w]
  | dot {w : Word} {s n : String} {ws : List Word} (h : Named w s) (hp : PathText n ws) : PathText (s ++ "." ++ n) (w :: .sign '.' :: ws)
  | dash {s n : String} {ws : List Word} (hp : PathText n ws) : PathText (s ++ "-" ++ n) (.word s :: .sign '-' :: ws)

theorem pathAt_text {n : String} {ws rest : List Word} (h : PathText n ws) (hr : ∀ w ∈ rest.head?, w ≠ .sign '.' ∧ w ≠ .sign '-') : pathAt (ws ++ rest) = some (n, rest) := by
  induction h with
  | last h =>
    match rest with
    | [] => rcases h with rfl | rfl <;> simp [pathAt]
    | x :: rest =>
      have := hr x rfl
      rcases h with rfl | rfl <;> (simp only [List.cons_append, List.nil_append]; unfold pathAt; split <;> simp_all)
  | dot h _ ih => rcases h with rfl | rfl <;> simp [pathAt, ih]
  | dash _ ih => simp [pathAt, ih]

private theorem wordNames_cons (b : Bool) (w : Word) (ws : List Word) : ∃ l, wordNames b (w :: ws) = l ++ wordNames (w == .sign '.') ws := ⟨_, wordNames.eq_def b (w :: ws)⟩

private theorem wordNames_mem {x : String × String} {before : List Word} : ∀ {ws : List Word} {b : Bool}, (before = [] → b = false) → (∀ w ∈ before.getLast?, w ≠ .sign '.') → x ∈ wordNames false ws → x ∈ wordNames b (before ++ ws) := by
  induction before with
  | nil => intro ws b hb _ h; rw [hb rfl]; exact h
  | cons w before ih =>
    intro ws b _ hl h
    obtain ⟨l, hc⟩ := wordNames_cons b w (before ++ ws)
    rw [List.cons_append, hc]
    refine List.mem_append_right _ (ih (fun he => ?_) (fun v hv => ?_) h)
    · subst he; simpa using hl w rfl
    · cases before with
      | nil => cases hv
      | cons y ys => exact hl v (by simpa using hv)

/-- **No path of a body is passed over.**

題名: 関数を作る文の本体に書かれた、`.` でつないだ名前は、どれも、本体が読むテーブルか、呼ぶ関数として、読み取った名前の一覧にある

後に `(` が続けば関数、ほかのものはテーブルとする。列の名前もテーブルとみなすので、多く断ることはあるが、見落とすことは無い。名前の後に `.` か `-` が続く書き方は、名前がそこで終わっていないものとして、前提で除く。

述べていないこと: データセットを書かない 1 語の名前。永続する関数の本体は、そのような名前でテーブルを読めない（BigQuery で試した。契約の条件の「限界」を参照）。

変数:
* `before`、`path`、`rest` — 名前の前の語、名前を書いた語、後の語
* `n` — 名前。例: `p.mart.orders`
* `b` — 語の並びの直前が `.` であること -/
theorem wordNames_path {before path rest : List Word} {n : String} (h : PathText n path) (hd : '.' ∈ n.toList) (hb : ∀ w ∈ before.getLast?, w ≠ .sign '.') (hr : ∀ w ∈ rest.head?, w ≠ .sign '.' ∧ w ≠ .sign '-') :
    ("table", n) ∈ wordNames false (before ++ (path ++ rest)) ∨ ("function", n) ∈ wordNames false (before ++ (path ++ rest)) ∧ rest.head? = some (.sign '(') := by
  have hp := pathAt_text h hr
  have hne : ∃ w ws, path ++ rest = w :: ws := by cases h <;> exact ⟨_, _, rfl⟩
  obtain ⟨w, ws, he⟩ := hne
  rw [he] at hp
  have key : ("table", n) ∈ wordNames false (path ++ rest) ∨ ("function", n) ∈ wordNames false (path ++ rest) ∧ rest.head? = some (.sign '(') := by
    rw [he, wordNames.eq_def]
    dsimp only
    rw [hp]
    match rest with
    | [] => left; simp [parts_dotted hd]
    | x :: r =>
      by_cases hx : x = .sign '('
      · subst hx; right; simp
      · left
        refine List.mem_append_left _ (List.mem_append_left _ ?_)
        simp only [Bool.false_eq_true, ite_false]
        split
        · rename_i heq; simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at heq; exact absurd heq.2.1 hx
        · rename_i heq; cases heq; simp [parts_dotted hd]
        · rename_i heq; cases heq
  rcases key with key | ⟨key, hh⟩
  · exact .inl (wordNames_mem (fun _ => rfl) hb key)
  · exact .inr ⟨wordNames_mem (fun _ => rfl) hb key, hh⟩

/-! ## The statements of a hook -/

private theorem solid_stripped (ps : List Piece) : solid (stripped ps) = solid ps := by
  have hd : ∀ l : List Piece, solid (l.dropWhile (·.isGap)) = solid l := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih =>
      by_cases hx : x.isGap = true
      · rw [List.dropWhile_cons_of_pos hx, ih]; simp [solid, hx]
      · rw [List.dropWhile_cons_of_neg hx]
  have hr : ∀ l : List Piece, solid l.reverse = (solid l).reverse := fun l => by simp [solid]
  unfold stripped
  rw [hr, hd, hr, List.reverse_reverse, hd]

/-- 題名: 文字列の部分は、空白と注釈と `;` のほかは、どれも、切り出した文のどれかに、順のとおりにある -/
theorem plainStatements_all (t : String) : (plainStatements t).flatMap solid = (solid (lex t.toList)).filter (!·.is ';') := by
  have hs : ∀ l : List Piece, (l.splitOnP (·.is ';')).flatten = l.filter (!·.is ';') := by
    intro l
    have : ∀ (l acc : List Piece), (List.splitOnPPrepend (·.is ';') l acc).flatten = acc.reverse ++ l.filter (!·.is ';') := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons x l ih =>
        intro acc
        by_cases hx : x.is ';' = true
        · rw [List.splitOnPPrepend_cons_pos (p := fun y : Piece => y.is ';') hx, List.flatten_cons, List.splitOnP_eq_splitOnPPrepend, ih]; simp [hx]
        · rw [List.splitOnPPrepend_cons_neg (p := fun y : Piece => y.is ';') (by simpa using hx), ih]; simp [hx]
    rw [List.splitOnP_eq_splitOnPPrepend, this]; rfl
  have he : ∀ ls : List (List Piece), ((ls.map stripped).filter (!·.isEmpty)).flatMap solid = solid ls.flatten := by
    intro ls
    induction ls with
    | nil => rfl
    | cons a ls ih =>
      have ha : solid (a ++ ls.flatten) = solid a ++ solid ls.flatten := by simp [solid]
      rw [List.map_cons, List.flatten_cons, ha, ← ih, ← solid_stripped a]
      by_cases hx : stripped a = []
      · simp [hx, solid]
      · rw [List.filter_cons_of_pos (by simpa using hx), List.flatMap_cons]
  unfold plainStatements
  rw [he, hs]
  unfold solid
  rw [List.filter_filter, List.filter_filter]
  congr 1; funext p; exact Bool.and_comm _ _

/-- 意味: 関数か手続きを、作るか、変えるか、消す文か、その中でほかの文を動かす文に現れる語。 -/
def changingWords : List String := ["function", "routine", "procedure", "immediate", "call", "begin"]

/-- **Nothing of a hook is passed over.**

題名: フックが作る関数を読み取ったなら、フックの文字列は、注釈と引用符がすべて閉じていて、書かれたどの語も、切り出した文のどれかにあり、どの文も、関数を作る文として全体が読み取られているか、関数や手続きを作る、変える、消す語を 1 つも含まない

述べていないこと: 語 `changingWords` のどれも無い文が、関数も手続きも変えないこと。それは GoogleSQL の文法についてのことである。Jinja を評価した後の文字列が、成果物のものと同じこと。

変数:
* `w` — フック
* `t` — フックの送る SQL の 1 つ -/
theorem startFunctions_whole {w : Writer} (h : startFunctions w ≠ []) : w.first = true ∧ w.hidden = false ∧ ∀ t ∈ w.texts, isOpen (lex t.toList) = false ∧
    (plainStatements t).flatMap solid = (solid (lex t.toList)).filter (!·.is ';') ∧
    ∀ ps ∈ plainStatements t, (∃ f ∈ startFunctions w, f.text = String.ofList (ps.flatMap (·.chars)) ∧ replacedFunction? (pieceWords ps) = some (f.name, f.names)) ∨
      ∀ v ∈ pieceWords ps, ∀ k ∈ changingWords, v.is k = false := by
  have hs := h
  unfold startFunctions at hs
  split at hs
  · exact absurd rfl hs
  · rename_i hc
    have hx := hc
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, List.any_eq_true, not_exists, not_and, Bool.not_eq_true, Bool.not_eq_false, List.all_eq_true] at hx
    obtain ⟨⟨h1, h2⟩, h3⟩ := hx
    refine ⟨h1, h2, fun t ht => ?_⟩
    have h4 := h3 t ht
    refine ⟨h4.1, plainStatements_all t, fun ps hp => ?_⟩
    rcases h4.2 ps hp with h5 | h5
    · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h5
      refine .inl ⟨⟨x.1, String.ofList (ps.flatMap (·.chars)), x.2, w.name⟩, ?_, rfl, hx⟩
      unfold startFunctions
      rw [ite_eq_right hc]
      exact List.mem_flatMap.2 ⟨t, ht, List.mem_filterMap.2 ⟨ps, hp, by rw [hx]; rfl⟩⟩
    · refine .inr fun v hv k hk => ?_
      unfold harmless at h5
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at h5
      exact Bool.not_eq_true _ ▸ fun hx => h5.2 v hv (List.any_eq_true.2 ⟨k, hk, hx⟩)

end Flowtract.Translate
