import Flowtract.GoogleSql.Tree.Script.Said.Marks
import Flowtract.GoogleSql.Tree.Script.Said.Plain
import Flowtract.Translate.Said.Candidate
import Flowtract.Translate.Said.Kinds
import Flowtract.Translate.Scripts

/-!
# Flowtract.Translate.Said.Shape — the test that a script has the shape `Told`, in a run

`Desk.shapes` reads the jobs of a node once more, puts the written script together from what was read (`candidate`, of which nothing is proved) and compares it with the syntax tree and with what was read (`Reference.follow`). It answers the scripts with what is
left to show of each (`Reference.Owed`), or the reason why there is none.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree
open Flowtract.GoogleSql.Tree.Reference (Code Owed Seen FunTest follow need orElse isDone mark marks)
open Flowtract.GoogleSql.Tree.Control (Flow Prog)

/-- 意味: ジョブの文字列から読んだスクリプト。繰り返しには、計算した回数が付いている（`withRounds`）。読めなければ「なし」。 -/
def Desk.progOf (t : Desk) (j : Nat) (text : String) : Option (Prog Part) :=
  match t.parse j text with
  | .error _ => none
  | .ok r => match answerOf t.ds t.responses t.node r with
    | .ok (some (m, _)) => match scriptFlow m with
      | .ok q => match withRounds text q [] with
        | .ok p => some p
        | .error _ => none
      | .error _ => none
    | _ => none

/-- 意味: 文 `its` を順に読んだときの、FOR の問い合わせ。文ごとに 1 つで、FOR の問い合わせでない文では「なし」。最後の文の後に見えるものも返す。 -/
def Desk.listedOf (t : Desk) (j : Nat) : Nat → Scope → List GoogleSql.Tree.Script.Item → Option (List (Option Stmt) × Scope)
  | _, s, [] => some ([], s)
  | k, s, it :: its =>
    match t.statement j k s it with
    | .error _ => none
    | .ok r => match answerOf t.ds t.responses t.node r with
      | .ok (some (m, _)) => match t.reads s it m with
        | .ok (_, s') =>
          let q := if it.kind.lists then (match (widened s it).raw t.env s (t.view it m) with | .ok (.query q, _) => some q | _ => none) else none
          (t.listedOf j (k + 1) s' its).map fun y => (q :: y.1, y.2)
        | _ => none
      | _ => none

/-- 意味: ジョブごとの、FOR の場所と、その問い合わせ。 -/
def Desk.queriesOf (t : Desk) : Nat → Scope → List String → Option (List (List (Part × Stmt)))
  | _, _, [] => some []
  | j, s, text :: texts =>
    match t.parse j text with
    | .error _ => none
    | .ok r => match answerOf t.ds t.responses t.node r with
      | .ok (some (m, _)) => match GoogleSql.Tree.Script.grouped t.served (t.joined j) text m with
        | .error _ => none
        | .ok (ops, gs) =>
          let its := gs.map List.flatten
          match t.listedOf j 0 s its.flatten with
          | none => none
          | some (qs, s') => (t.queriesOf (j + 1) s'.nextJob texts).map fun rest => ((ops.zip (GoogleSql.Tree.chunks (its.map (·.length)) qs)).filterMap fun x => match x.1 with
              | .run _ a => (x.2.findSome? id).map (a, ·)
              | _ => none) :: rest
      | _ => none

/-- 意味: ジョブ `j` の検査。`s` は、ジョブの前に見えるもの、`P` は、Flowtract がスクリプトの中に作るテーブルの名前であること。返すのは、書かれたスクリプト、後に見えるもの、別に示すこと。 -/
def shapeOf (j : Nat) (P : String → Bool) (s : Seen) (p : Prog Part) (x : ReadJob Part) (qs : List (Part × Stmt)) : Except String (Code × Seen × List (Owed)) := do
  let (r, rest) ← orElse "what was read is not in the order of the script" (GoogleSql.Tree.readFlow (mark 0) false p.unroll (withMeanings (marks x.2.flatten.length) x.2))
  need rest.isEmpty "more was read than the script has places" <| do
    let code ← candidate (varTableOf j) (fun a => qs.lookup a) p r
    let (s', p', r', os) ← follow FunTest.plain P (partKind j) 4096 code s false p.unroll r
    need (isDone p' && isDone r') "a part of the script is left over" (.ok (code, s', os))

/-- 意味: `P` の名前と、`used` にある名前。 -/
def jobNames (P : String → Bool) (used : List String) (n : String) : Bool := P n || used.contains n

/-- 意味: 検査を通ったジョブ 1 つ。

* `code` — 書かれたスクリプト
* `used` — 前のジョブとともに終わったテーブルの名前。このジョブは作らない
* `owed` — 別に示すこと -/
structure ShapedJob where
  code : Code
  used : List String
  owed : List Owed

/-- 意味: ジョブを順に検査したもの（`shapeOf`）。`lasts` は、名前がジョブの後に残ること、`used` は、前のジョブとともに終わったテーブルの名前。それらと同じ名前のテーブルを作るジョブと、RETURN の残るスクリプトは、通さない。 -/
def shapesOf (P lasts : String → Bool) : List String → Nat → Seen → List (Prog Part) → List (ReadJob Part) → List (List (Part × Stmt)) → Except String (List ShapedJob)
  | _, _, _, [], [], _ => .ok []
  | used, j, s, p :: ps, x :: js, qs => do
    let (c, s', os) ← shapeOf j (jobNames P used) s p x (qs.headD [])
    need (c.plain && !c.returns) "a part of the script calls another text, or returns" do
      let rest ← shapesOf P lasts (used ++ c.marks.filter (!lasts ·)) (j + 1) { vars := [], funs := s'.funs.filter (lasts ·.1) } ps js qs.tail
      .ok (⟨c, used, os⟩ :: rest)
  | _, _, _, _, _, _ => .error "the jobs that were read are not the jobs of the node"

/-- 意味: 名前 `n` の関数かテーブルが、ジョブの後にも残ること。名前の部分が 3 つあるものである。例: `shop.mart.orders`。 -/
def staysAfter (n : String) : Bool := (lastingParts? n).isSome

end Flowtract.Translate
