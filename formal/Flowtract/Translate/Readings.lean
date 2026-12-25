import Flowtract.Translate.ReadNames
import Flowtract.GoogleSql.Tree.Readers
import Flowtract.GoogleSql.Tree.Past

/-!
# Flowtract.Translate.Readings — the readers of a pipeline, and the names of their readings

`ReadNames` names the readings of one input. This module finds the statements that read it, in every case and through views, and writes the
answer as the `Readers` of `Tree.Readers`. Nothing here has to be believed: what is found is checked (`Readers.ok`), and the conversion ends
without a result where the check fails.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql (Tree.Stages Tree.Stage Tree.Node Tree.Stmt Tree.Reader Tree.Readers)

/-- 意味: 問い合わせが、ビューを通してでも、読む名前。`vs` は、それまでのビューの読む名前。 -/
def reachOf (vs : List (String × List String)) (s : Tree.Stmt) : List String :=
  (s.scan.mentions.flatMap fun m => m :: (vs.lookup m).getD []).eraseDups

/-- 意味: パイプラインのビューの、読む名前。 -/
def viewReach (es : Tree.Stages) : List (String × List String) :=
  es.foldl (fun vs e => match e.2.query? with | some s => (e.1, reachOf vs s) :: vs | none => vs) []

/-- 意味: ノードの場合の呼び名。 -/
def caseWord : Nat → String
  | 0 => "creation"
  | 1 => "update"
  | _ => "full refresh"

/-- 意味: 文の名前のうち、1 つの SQL の文に共通の部分。MERGE は、`#` の後だけが違う 3 つの文になる。 -/
def statementOf (k : String) : String := (k.splitOn "#").headD k

/-- **The table a statement writes, as a person knows it.** The conversion gives every version of a table a name of its own: `n@after`, `n@3/tmp`.

意味: ノード `n` の文 `x` の書くテーブルか変数の、人の知る名前。ASSERT では `assert`。 -/
def writtenTable (n : String) (x : Tree.Node) : String :=
  let k := statementOf x.name
  if x.stmt.output.map (·.1) == ["guard"] then "assert"
  else if !k.startsWith (n ++ "@") then k
  else match k.splitOn "/" with
    | _ :: t :: ts => let t := "/".intercalate (t :: ts); if t.startsWith "@" then ":".intercalate ((t.splitOn ":").drop 1) else t
    | _ => n

/-- 意味: 文 1 つと、その読む名前。 -/
structure Reading where
  stage : String
  branch : Nat
  /-- The place among the statements of the case that make a table, from 0; the queries of one MERGE have one place. -/
  place : Nat
  node : Tree.Node
  reach : List String

/-- 意味: パイプラインの、テーブルを作る文のすべて。どの場合のものも。 -/
def allReadings (es : Tree.Stages) : List Reading :=
  let vs := viewReach es
  es.flatMap fun e => (e.2.branches e.1).flatMap fun b => 
    let ks := (b.2.map fun x => statementOf x.name).eraseDups
    b.2.map fun x => ⟨e.1, b.1, ks.idxOf (statementOf x.name), x, reachOf vs x.stmt⟩

/-- 意味: テーブルかビュー `t` を読む文を、ノードごとにまとめたもの。`lines` は、ノードと場合とテーブルについての、そのテーブルを書く文の最初の行の並び。数が合わなければ
使わない。 -/
def nodeReads (lines : String → Nat → String → List String) (es : Tree.Stages) (all : List Reading) (t : String) : List NodeReads :=
  es.filterMap fun e =>
    let r : NodeReads := ⟨e.1, (e.2.branches e.1).map fun b => (caseWord b.1, (all.filter fun x => x.stage == e.1 && x.branch == b.1 && x.reach.contains t).map fun x =>
      let w := writtenTable e.1 x.node
      let places := ((all.filter fun y => y.stage == e.1 && y.branch == b.1 && writtenTable e.1 y.node == w).map (·.place)).eraseDups
      let ls := lines e.1 b.1 w
      ⟨w, x.place + 1, if ls.length = places.length then (ls[places.idxOf x.place]?).getD "" else ""⟩)⟩
    if r.reads then some r else none

/-- **What may be another content for every statement**: an input, unless it is a version of a table at one fixed moment.

意味: 入力 `inputs` のうち、文ごとに内容が違いうるもの。1 つに決まった過去の時点の版（`t@past:<n>`）の内容は、どの文にも同じである。 -/
def varies (inputs : List String) (m : String) : Bool :=
  inputs.contains m && !((m.splitOn "@past:").length > 1)

/-- 意味: 文 `x` の、`t` の読み取りの名前の、`@` の後の部分。 -/
def labelOf (rs : List NodeReads) (x : Reading) : Option String :=
  (rs.flatMap (·.labelled)).findSome? fun y =>
    if y.2.node == x.stage && y.2.case == x.branch && y.2.statement.number == x.place + 1 then some y.1 else none

/-- **The readers of a pipeline.** `long`: the copies of the views get names that are longer and never the same for two statements.

意味: パイプラインの文ごとの、読むものと、その新しい名前。1 つの文しか読まない入力の名前は変えない。新しい名前で読む入力を通るビューは、写しを読む。対象のビューを
実行の後に読む文（`Tree.readerName`）は、もとの名前で読む。 -/
def namedReaders (inputs : List String) (es : Tree.Stages) (long : Bool) : Tree.Readers :=
  let all := allReadings es
  let vs := viewReach es
  let several := ((all.flatMap (·.reach)).eraseDups.filter (varies inputs)).filterMap fun t =>
    let rs := nodeReads (fun _ _ _ => []) es all t
    if single rs then none else some (t, rs)
  let views := vs.filterMap fun v => if v.2.any fun m => several.any (·.1 == m) then some (v.1, nodeReads (fun _ _ _ => []) es all v.1) else none
  all.map fun x =>
    { stage := x.stage, branch := x.branch, stmt := x.node.name, reach := (GoogleSql.Core.workName :: x.reach).eraseDups
      names := if x.stage == GoogleSql.Tree.readerName then [] else
        ((several.filter (x.reach.contains ·.1)).filterMap fun t => (labelOf t.2 x).map fun l => (t.1, t.1 ++ "@" ++ l)) ++
        (views.filter (x.reach.contains ·.1)).filterMap fun v =>
          if long then some (v.1, v.1 ++ "@" ++ x.node.name ++ "#" ++ toString x.branch) else (labelOf v.2 x).map fun l => (v.1, v.1 ++ "@" ++ l) }

/-- 意味: 入力のそれぞれの、読み取りの名前と、それが指す文。対象 `target` のビューを読む文の読み取りは、もとの名前である。 -/
def namesOf (lines : String → Nat → String → List String) (inputs : List String) (es : Tree.Stages) (target : String) : List InputNames :=
  let es := es.withReader target
  let all := allReadings es
  inputs.map fun t =>
    if !varies inputs t then ⟨t, [t], []⟩
    else
      let x := inputNames t (nodeReads lines es all t)
      let own := t ++ "@" ++ GoogleSql.Tree.readerName
      if x.names.contains own then
        ⟨t, t :: x.names.filter (· != own), (t, "whoever reads " ++ target ++ " after the run") :: x.standsFor.filter (·.1 != own)⟩
      else x

/-- 意味: 確かめた読み取りの名前。確かめられなければ「なし」。 -/
def readers? (inputs : List String) (es : Tree.Stages) (target : String) : Option Tree.Readers :=
  let short := namedReaders inputs (es.withReader target) false
  if short.ok (varies inputs) (es.withReader target) && es.settled short target then some short
  else
    let long := namedReaders inputs (es.withReader target) true
    if long.ok (varies inputs) (es.withReader target) && es.settled long target then some long else none

/-- 題名: 渡された読み取りの名前は、確かめたものである -/
theorem readers?_good {inputs : List String} {es : Tree.Stages} {target : String} {rs : Tree.Readers} (h : readers? inputs es target = some rs) :
    rs.Good (varies inputs) (es.withReader target) ∧ es.settled rs target = true := by
  unfold readers? at h
  dsimp only at h
  split at h
  · rename_i h1; cases h; rw [Bool.and_eq_true] at h1; exact ⟨GoogleSql.Tree.Readers.ok_good h1.1, h1.2⟩
  · split at h
    · rename_i h1; cases h; rw [Bool.and_eq_true] at h1; exact ⟨GoogleSql.Tree.Readers.ok_good h1.1, h1.2⟩
    · cases h

end Flowtract.Translate
