import Flowtract.GoogleSql.Tree.Script.Said.Marks
import Flowtract.GoogleSql.Tree.Script.Said.Plain
import Flowtract.Translate.Said.Candidate
import Flowtract.Translate.Said.Kinds
import Flowtract.Translate.ReadJobs
import Flowtract.Translate.Readings

/-!
# Flowtract.Translate.Said.Shape — the test that a script has the shape `Told`, in a run

`Desk.shapes` reads the jobs of a node once more, puts the written script together from what was read (`candidate`, of which nothing is proved) and compares it with the syntax tree and with what was read (`Reference.follow`). It answers the scripts with what is
left to show of each (`Reference.Owed`), or the reason why there is none.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree
open Flowtract.GoogleSql.Tree.Reference (Code Owed Seen FunTest follow need orElse isDone mark marks Effects)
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

/-- 意味: 文 `its` を順に読んだときの、FOR の問い合わせと、作られた関数と、列を変える ALTER（`Fact`）。文ごとに 1 つで、どれでもない文では「なし」。最後の文の後に見えるものも返す。 -/
def Desk.factsIn (t : Desk) (j : Nat) : Nat → Scope → List GoogleSql.Tree.Script.Item → Option (List (Option Fact) × Scope)
  | _, s, [] => some ([], s)
  | k, s, it :: its =>
    match t.statement j k s it with
    | .error _ => none
    | .ok r => match answerOf t.ds t.responses t.node r with
      | .ok (some (m, _)) => match t.reads s it m with
        | .ok (_, s') =>
          let q : Option Fact := match (widened s it).raw t.env s (t.view it m) with
            | .ok (.query q, _) => if it.kind.lists then some (.query q) else none
            | .ok (.alter _ (_, as, _), _) => if as.any (·.reshapes) then some .altered else none
            | .ok (.function _, _) => match ownedDefs t.env s'.funs with
              | x :: ds => if ds.length = (ownedDefs t.env s.funs).length then some (.made x.1 x.2) else none
              | [] => none
            | .ok _ => none
            | .error _ => some .unread
          (t.factsIn j (k + 1) s' its).map fun y => (q :: y.1, y.2)
        | _ => none
      | _ => none

/-- 意味: ジョブごとの、FOR か CREATE FUNCTION の場所と、その問い合わせか関数。 -/
def Desk.factsOf (t : Desk) : Nat → Scope → List String → Option (List (List (Part × Fact)))
  | _, _, [] => some []
  | j, s, text :: texts =>
    match t.parse j text with
    | .error _ => none
    | .ok r => match answerOf t.ds t.responses t.node r with
      | .ok (some (m, _)) => match GoogleSql.Tree.Script.grouped t.served (t.joined j) text m with
        | .error _ => none
        | .ok (ops, gs) =>
          let its := gs.map List.flatten
          match t.factsIn j 0 s its.flatten with
          | none => none
          | some (qs, s') => (t.factsOf (j + 1) s'.nextJob texts).map fun rest => ((ops.zip (GoogleSql.Tree.chunks (its.map (·.length)) qs)).filterMap fun x => match x.1 with
              | .run _ a => (x.2.findSome? id).map (a, ·)
              | _ => none) :: rest
      | _ => none

/-- 意味: ジョブ `j` の検査。`E` は、外の処理について契約の述べる効果、`s` は、ジョブの前に見えるもの、`P` は、Flowtract がスクリプトの中に作るテーブルの名前であること。返すのは、書かれたスクリプト、後に見えるもの、別に示すこと。 -/
def shapeOf (E : Nat → Part → Option Effects) (j : Nat) (P : String → Bool) (s : Seen) (p : Prog Part) (x : ReadJob Part) (qs : List (Part × Fact)) : Except String (Code × Seen × List (Owed)) := do
  let (r, rest) ← orElse "what was read is not in the order of the script" (GoogleSql.Tree.readFlow (mark 0) false p.unroll (withMeanings (marks x.2.flatten.length) x.2))
  need rest.isEmpty "more was read than the script has places" <| do
    let code ← candidate (varTableOf j) (E j) (fun a => qs.lookup a) p r
    let (s', p', r', os) ← follow FunTest.called P (partKind E j) 4096 code s false p.unroll r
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

/-- 意味: ジョブを順に検査したもの（`shapeOf`）。`E` は、外の処理について契約の述べる効果、`lasts` は、名前がジョブの後に残ること、`used` は、前のジョブとともに終わったテーブルと、Flowtract が結果を入れておくテーブルの名前。それらと同じ名前のテーブルを作るジョブと、RETURN の残るスクリプトは、通さない。 -/
def shapesOf (E : Nat → Part → Option Effects) (P lasts : String → Bool) : List String → Nat → Seen → List (Prog Part) → List (ReadJob Part) → List (List (Part × Fact)) → Except String (List ShapedJob)
  | _, _, _, [], [], _ => .ok []
  | used, j, s, p :: ps, x :: js, qs => do
    let (c, s', os) ← shapeOf E j (jobNames P used) s p x (qs.headD [])
    need (c.plain && !c.returns) "a part of the script calls another text, or returns" do
      let rest ← shapesOf E P lasts (used ++ c.marks.filter (!lasts ·)) (j + 1) { vars := [], funs := s'.funs.filter (lasts ·.1) } ps js qs.tail
      .ok (⟨c, used, os⟩ :: rest)
  | _, _, _, _, _, _ => .error "the jobs that were read are not the jobs of the node"

/-- 意味: ジョブの文字列のそれぞれから読んだスクリプト（`Desk.progOf`）。 -/
def Desk.progsOf (t : Desk) : Nat → List String → Option (List (Prog Part))
  | _, [] => some []
  | j, text :: texts => (t.progOf j text).bind fun p => (t.progsOf (j + 1) texts).map (p :: ·)

/-- 意味: 名前 `n` のテーブルか関数が、ジョブの後にも残ること。名前の部分が 3 つあるもの（`staysAfter`）と、宣言された入力と、ノード自身のテーブルである。例: 入力 `p.d.INFORMATION_SCHEMA.TABLES` は、部分が 4 つだが、残る。 -/
def Desk.stays (t : Desk) (before : Scope) (n : String) : Bool := staysAfter n || (before.target :: t.tables.map (·.table)).contains n

/-- 意味: 外の処理の結果を、書く前に入れておくために Flowtract が作る一時テーブルの名前（`flowtract_into_` で始まるもの）。`lasts` の名前は除く。 -/
def keptFor (lasts : String → Bool) (js : List (ReadJob Part)) : List String :=
  js.flatMap fun x => x.2.flatten.filterMap fun e => match e.stmt with
    | .other (.create n ..) => if "flowtract_into_".toList.isPrefixOf n.toList && !lasts n then some n else none
    | _ => none

theorem keptFor_ends {lasts : String → Bool} {js : List (ReadJob Part)} : ∀ n ∈ keptFor lasts js, lasts n = false := by
  intro n hn
  obtain ⟨x, _, hn⟩ := List.mem_flatMap.1 hn
  obtain ⟨e, _, h⟩ := List.mem_filterMap.1 hn
  split at h
  · split at h
    · rename_i hc; cases h; simpa using (Bool.and_eq_true_iff.1 hc).2
    · cases h
  · cases h

/-- 意味: ノードのジョブ `texts` の全体の検査。書かれたスクリプトを組み立て直し、構文木と、読んだ文に比べる。返すのは、ジョブごとの、書かれたスクリプトと、別に示すこと。通らなければ、その理由。`before` は、最初のジョブの前に見えるもの。 -/
def Desk.shapes (t : Desk) (before : Scope) (texts : List String) : Except String (List ShapedJob) := do
  let js ← orElse "the statements could not be read once more" (t.readJobs 0 before texts)
  let ps ← orElse "the script could not be read once more" (t.progsOf 0 texts)
  let qs ← orElse "the queries of the loops and the functions could not be read once more" (t.factsOf 0 before texts)
  shapesOf (t.effectsAt texts) isScriptVar (t.stays before) (keptFor (t.stays before) js) 0 { vars := [], funs := ownedDefs t.env before.funs } ps js qs

/-- 意味: ノードのジョブ `texts` の全体が、検査（`Desk.shapes`）を通ること。 -/
def Desk.shaped (t : Desk) (before : Scope) (texts : List String) : Bool := match t.shapes before texts with
  | .ok _ => true
  | .error _ => false

theorem Desk.shaped_ok {t : Desk} {before : Scope} {texts : List String} (h : t.shaped before texts = true) : ∃ ys, t.shapes before texts = .ok ys := by
  unfold Desk.shaped at h
  split at h
  · exact ⟨_, by assumption⟩
  · cases h

theorem Desk.shaped_of {t : Desk} {before : Scope} {texts : List String} {ys : List ShapedJob} (h : t.shapes before texts = .ok ys) : t.shaped before texts = true := by
  unfold Desk.shaped; rw [h]

end Flowtract.Translate
