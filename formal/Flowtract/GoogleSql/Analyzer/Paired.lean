import Flowtract.GoogleSql.Analyzer.Request
import Flowtract.GoogleSql.Tree.Marks

/-!
# Flowtract.GoogleSql.Analyzer.Paired — a statement is analysed and parsed together

What a statement means comes from `ft_analyze`; what is written where comes from `ft_parse_script`, for the same text (`Tree.Marks`). The two are one question and one
answer here, so that no answer about the meaning can be read without the syntax tree of its own text: the bytes of a request to `.analyze` are a pair, and so are those
of its answer. `Entry.decode` puts what the checks ask of the tree beside the analysis (`Tree.withSyntax`). Only the program that talks to the module takes a pair apart (`split`, `joined`).

`Translate.encodeAnalysis` makes both requests from one text, and `Translate.joined` puts the two answers together; what is proved of the way is `Translate.encodeAnalysis_ok`, `Translate.calls_pair`
and `Translate.joined_from`.

Trusted: that the module answers both requests about the text they hold, and that the answer the shell gives under an identifier is the one to the request of that identifier.
-/

namespace Flowtract.GoogleSql.Analyzer

open Flowtract.Proto (Msg Val Descriptors DecodeError)

/-- 意味: 数を、下の桁からの 8 バイトで書いたもの。 -/
def eight (n : Nat) : List UInt8 := (List.range 8).map fun i => UInt8.ofNat (n / 256 ^ i)

def ofEight : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * ofEight bs

/-- 意味: 2 つのバイト列を 1 つにしたもの。1 つ目の長さ（8 バイト）、1 つ目、2 つ目。 -/
def pack (a b : ByteArray) : ByteArray := ⟨(eight a.size).toArray ++ a.data ++ b.data⟩

/-- 意味: `pack` で 1 つにしたバイト列を、2 つに戻したもの。長さが合わなければ「なし」。 -/
def unpack (p : ByteArray) : Option (ByteArray × ByteArray) :=
  let n := ofEight (p.data.extract 0 8).toList
  if 8 + n ≤ p.size then some (⟨p.data.extract 8 (8 + n)⟩, ⟨p.data.extract (8 + n) p.size⟩) else none

theorem ofEight_eight {n : Nat} (h : n < 256 ^ 8) : ofEight (eight n) = n := by
  simp only [eight, List.range, List.range.loop, List.map_cons, List.map_nil, ofEight, UInt8.toNat_ofNat']
  omega

/-- 題名: 1 つにしたバイト列は、もとの 2 つに戻る

変数:
* `a`、`b` — 2 つのバイト列 -/
theorem unpack_pack {a b : ByteArray} (h : a.size < 256 ^ 8) : unpack (pack a b) = some (a, b) := by
  have h8 : (eight a.size).toArray.size = 8 := rfl
  have hs : (pack a b).size = 8 + a.size + b.size := by
    show (((eight a.size).toArray ++ a.data ++ b.data) : Array UInt8).size = _
    rw [Array.size_append, Array.size_append, h8]; rfl
  have h1 : ((pack a b).data.extract 0 8).toList = eight a.size := by
    have e : (pack a b).data = (eight a.size).toArray ++ (a.data ++ b.data) := by simp only [pack, Array.append_assoc]
    rw [e, Array.toList_extract, Array.toList_append]
    simp [List.extract, List.take_append_of_le_length (show 8 ≤ (eight a.size).length from Nat.le_refl 8), List.take_of_length_le (show (eight a.size).length ≤ 8 from Nat.le_refl 8)]
  have ha : (pack a b).data.extract 8 (8 + a.size) = a.data := by
    apply Array.ext_getElem?
    intro i
    have : a.data.size = a.size := rfl
    simp only [pack, Array.getElem?_extract, Array.getElem?_append, Array.size_append, h8, this]
    by_cases hi : i < a.size
    · simp [hi, this]; omega
    · simp [hi, this]
  have hb : (pack a b).data.extract (8 + a.size) (pack a b).size = b.data := by
    apply Array.ext_getElem?
    intro i
    have h2 : a.data.size = a.size := rfl
    have h3 : b.data.size = b.size := rfl
    rw [hs]
    simp only [pack, Array.getElem?_extract, Array.getElem?_append, Array.size_append, h8, h2]
    by_cases hi : i < b.size
    · simp [hi, h3]; omega
    · simp [hi, h3]
  rw [unpack]
  simp only [h1, ofEight_eight h]
  rw [ite_eq_left (by omega), ha, hb]

/-! ## Requests and answers of the module -/

/-- A bound of its own: the tree of the text is deeper than that of the meaning, which `Proto.maxDepth` bounds. A derived table takes six levels here and two there; a cast of a cast takes two
here and may take none there. Its size: the module gave no answer deeper than about 4,600 levels (nested casts and derived tables; beyond that its own stack ends), so no answer is refused for this
bound, and the reader went through 12,000 levels in a thread of 8 MB. Both were measured (2026-12-28, Windows), not proved. A deeper tree is refused like any other that is nested too deeply.

意味: 構文木を読むときの、入れ子の深さの上限。 -/
def syntaxDepth : Nat := 8192

/-- 意味: 入口 `e` の答えのバイト列を、メッセージに読む。解析（`.analyze`）の答えは、解析の答えと、同じ文字列の構文木の対で、構文木から検査が見るもの（`Tree.marksOf`）を添えたもの（`Tree.withSyntax`）になる。 -/
def Entry.decode (ds : Descriptors) (e : Entry) (payload : ByteArray) : Except DecodeError Msg := match e with
  | .analyze => match unpack payload with
    | none => .error ⟨.malformedWire, [], "the answer about a statement has no syntax tree beside it"⟩
    | some (a, s) => match Proto.decode ds Entry.analyze.responseType a with
      | .error x => .error x
      | .ok m => match Proto.decodeWith syntaxDepth ds Entry.parseScript.responseType s with
        | .error x => .error x
        | .ok t => .ok (Tree.withSyntax m t)
  | e => Proto.decode ds e.responseType payload

/-- 題名: 解析の答えとして読めたものには、対のもう一方から読んだ構文木から検査が見るものが添えてある

変数:
* `ds` — メッセージの型の一覧
* `p` — 答えのバイト列
* `x` — 読んだ答え -/
theorem decode_paired {ds : Descriptors} {p : ByteArray} {x : Msg} (h : Entry.analyze.decode ds p = .ok x) :
    ∃ a s m t, unpack p = some (a, s) ∧ Proto.decode ds Entry.analyze.responseType a = .ok m ∧ Proto.decodeWith syntaxDepth ds Entry.parseScript.responseType s = .ok t ∧ x = Tree.withSyntax m t := by
  unfold Entry.decode at h
  dsimp only at h
  split at h
  · cases h
  · rename_i a s hp
    split at h
    · cases h
    · rename_i m hm
      split at h
      · cases h
      · rename_i t ht
        cases h
        exact ⟨a, s, m, t, hp, hm, ht, rfl⟩

end Flowtract.GoogleSql.Analyzer
