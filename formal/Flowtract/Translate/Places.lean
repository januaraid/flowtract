import Flowtract.Adapter.Sent
import Flowtract.GoogleSql.Tree.Script.Items

/-!
# Flowtract.Translate.Places — the places in the messages of the analyzer

The analyzer names a place as `[at line:column]` in the text it was given. That is seldom a text the author has: Flowtract writes the creating statement around
a query, cuts a script into statements, and puts expressions into statements of its own. Here, and nowhere else, such a place is written anew: as a place in the
text of the author, or, where it lies in words of Flowtract, by saying so. It is for a reader only; nothing is decided from it.
-/

namespace Flowtract.Translate

open Flowtract.Adapter (RawNode)
open Flowtract.GoogleSql.Tree (JobTexts Spot lineColumn lineSpot)

/-- The analyzer ends a line at `\n`, `\r` and `\r\n`, counts characters, and lets a tab end at the next multiple of 8 (observed 2026-12-26).

意味: 解析器の数え方で、行 `l` の `c` 番目の位置が、文字列の始めから何文字目か（0 から数える）。続く 3 つの数は、残りの文字列の始まりの、行、位置、それまでの文字の数。文字列の外なら「なし」。 -/
def offsetAt (l c : Nat) : Nat → Nat → Nat → List Char → Option Nat
  | l0, c0, n, [] => if l0 == l && c ≤ c0 then some n else none
  | l0, c0, n, x :: cs =>
    if l0 == l && c ≤ c0 then some n
    else if x == '\n' || x == '\r' && cs.head? != some '\n' then if l0 == l then some n else offsetAt l c (l0 + 1) 1 (n + 1) cs
    else offsetAt l c l0 (if x == '\t' then c0 + 8 - (c0 - 1) % 8 else c0 + 1) (n + 1) cs

#guard offsetAt 2 9 1 1 0 "ab\r\n\tx".toList == some 5
#guard offsetAt 3 1 1 1 0 "ab\r\n\tx".toList == none

/-- 意味: 文字の並びの始まりが `行:位置]` なら、その 2 つの数と、残り。 -/
def markAt? (cs : List Char) : Option (Nat × Nat × List Char) :=
  let l := cs.takeWhile Char.isDigit
  match cs.drop l.length with
  | ':' :: cs =>
    let c := cs.takeWhile Char.isDigit
    match (String.ofList l).toNat?, (String.ofList c).toNat?, cs.drop c.length with
    | some l, some c, ']' :: cs => some (l, c, cs)
    | _, _, _ => none
  | _ => none

/-- 意味: 解析器の文 `text` の中のどの `[at 行:位置]` も、`say` が答える言葉に書き直したもの。 -/
def rewritten (say : Nat → Nat → String) (text : String) : String :=
  match text.splitOn "[at " with
  | [] => text
  | t :: ts => String.join (t :: ts.map fun s => match markAt? s.toList with
    | some (l, c, rest) => "[" ++ say l c ++ "]" ++ String.ofList rest
    | none => "[at " ++ s)

/-- 意味: 場所を、行と文字の位置で書いたもの。`of` は、どの文字列の中かを述べる言葉。 -/
def atText (p : Nat × Nat) (of : String) : String := "at " ++ toString p.1 ++ ":" ++ toString p.2 ++ of

/-- 意味: 文字列 `sql` の、始めから `p` 文字目が、作者の書いた問い合わせのどれか（`queries`。文字列と、その呼び名）の中なら、その問い合わせの中の場所。 -/
def inQuery? (queries : List (String × String)) (sql : String) (p : Nat) : Option String :=
  queries.findSome? fun q => match if q.1 == "" then [] else sql.splitOn q.1 with
    | before :: _ :: _ =>
      if before.length ≤ p && p ≤ before.length + q.1.length then some (atText (lineColumn (q.1.toList.take (p - before.length))) q.2) else none
    | _ => none

/-- 意味: ノード `n` の、作者の書いた問い合わせと、その呼び名。長いものが先に並ぶ。増分の問い合わせが、作成の問い合わせで始まることがあるからである。 -/
def authored (n : RawNode) : List (String × String) :=
  let all := (n.compiledSql.map (·, " of the query")).toList ++ ((n.incremental.bind (·.query)).map (·, " of the incremental query")).toList ++
    ((n.incremental.bind (·.refresh)).map (·, " of the query of a full refresh")).toList
  (all.map fun q => (Adapter.bareStatement q.1, q.2)).mergeSort fun a b => b.1.length ≤ a.1.length

/-- 意味: 1 つの問い合わせ `q` だけを送るノード `n` の、テーブルを作る文（`RawNode.wholeText`）についての解析器の文 `text` を、`q` の中の場所で書き直したもの。 -/
def queryPlaces (n : RawNode) (q text : String) : String :=
  let sql := n.wholeText q
  rewritten (fun l c => ((offsetAt l c 1 1 0 sql.toList).bind (inQuery? [(q, "")] sql)).getD
    "in the text that Flowtract writes around the query, from the settings of the node") text

/-- 意味: スクリプトの文 `it` についての解析器の文 `text` を、作者の書いた文字列の中の場所で書き直したもの。`queries` は、作者の書いた問い合わせ（`authored`）。Flowtract が、作者の文の
一部から書いた文では、作者の文の始まりを書く。文の後ろの場所は、Flowtract がそこに置いた、関数の本体の中である。 -/
def itemPlaces (queries : List (String × String)) (it : GoogleSql.Tree.Script.Item) (text : String) : String :=
  let sql := it.sql.toList
  rewritten (fun l c => match offsetAt l c 1 1 0 sql, it.spot with
    | none, _ => "in the body of a function that the statement calls"
    | some p, some ⟨name, some (l0, c0)⟩ =>
      if sql.isPrefixOf it.whole.toList then
        let (l, c) := lineColumn (sql.take p)
        atText (l0 + l - 1, if l = 1 then c0 + c - 1 else c) (" of " ++ name)
      else "in the statement " ++ atText (l0, c0) (" of " ++ name)
    | some p, some ⟨name, none⟩ => (inQuery? queries it.sql p).getD ("in " ++ name)
    | some p, none => atText (lineColumn (sql.take p)) " of the statement") text

/-- 意味: ジョブの文字列 `job` の全体についての解析器の文 `text` を、もとの文字列 `w` の中の場所で書き直したもの。 -/
def jobPlacesIn (queries : List (String × String)) (w : JobTexts) (job text : String) : String :=
  rewritten (fun l c => match offsetAt l c 1 1 0 job.toList with
    | none => "at the end of the script"
    | some p => match lineSpot w job (String.ofList (job.toList.take p)).utf8ByteSize with
      | some ⟨name, some x⟩ => atText x (" of " ++ name)
      | some ⟨name, none⟩ => (inQuery? queries job p).getD ("in " ++ name)
      | none => "in the script") text

end Flowtract.Translate
