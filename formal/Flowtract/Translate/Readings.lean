import Flowtract.Translate.ReadNames
import Flowtract.GoogleSql.Tree.Readers
import Flowtract.GoogleSql.Tree.Past
import Flowtract.GoogleSql.Tree.Script.Apart
import Flowtract.GoogleSql.Tree.Script.Shared
import Flowtract.GoogleSql.Tree.Script.Lossy

/-!
# Flowtract.Translate.Readings — the readers of a pipeline, and the names of their readings

`ReadNames` names the readings of one input. This module finds the statements that read it, in every case and through views, and writes the
answer as the `Readers` of `Tree.Readers`. Nothing here has to be believed: what is found is checked (`Readers.ok`), and the conversion ends
without a result where the check fails.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql (Tree.Stages Tree.Stage Tree.Node Tree.Stmt Tree.Reader Tree.Readers Tree.statementOf)

/-- 意味: 問い合わせが、ビューを通してでも、読む名前。`vs` は、それまでのビューの読む名前。 -/
def reachOf (vs : List (String × List String)) (s : Tree.Stmt) : List String :=
  (s.scan.mentions.flatMap fun m => m :: (vs.lookup m).getD []).eraseDups

/-- 意味: スクリプトの文 `x` に書かれている、読む名前。文に条件があれば、条件の値と、文の直前の版の名前も含む。条件が成り立つかどうかにはよらない。

例: `IF n > 0 THEN TRUNCATE TABLE t; END IF` の TRUNCATE は何も読まないが、`n > 0` の値と `t` の直前の版を含む。 -/
def namedIn (x : Tree.Node) : List String := x.readsBy (·.scan.mentions)

/-- 意味: パイプラインのビューの、読む名前。 -/
def viewReach (es : Tree.Stages) : List (String × List String) :=
  es.foldl (fun vs e => match e.2.query? with | some s => (e.1, reachOf vs s) :: vs | none => vs) []

/-- 意味: ノードの場合の呼び名。 -/
def caseWord : Nat → String
  | 0 => "creation"
  | 1 => "update"
  | 3 => "full refresh of a table that is there"
  | _ => "full refresh"

/-- **The table a statement writes, as a person knows it.** The conversion gives every version of a table a name of its own: `n@after`, `n@3/tmp`.

意味: ノード `n` の文の並び `xs` の中の、文 `x` の書くテーブルか変数の、人の知る名前。ASSERT（`Tree.Node.asksIn`）では `assert`。 -/
def writtenTable (n : String) (xs : List Tree.Node) (x : Tree.Node) : String :=
  let k := Tree.statementOf x.name
  if x.asksIn xs then "assert"
  else if !k.startsWith (n ++ "@") then k
  else match k.splitOn "/" with
    | _ :: t :: ts => let t := "/".intercalate (t :: ts); if t.startsWith "@" then ":".intercalate ((t.splitOn ":").drop 1) else t
    | _ => n

/-- 意味: 名前 `w` が、ほかの要素も書くテーブルの行を変えるための写し（`GoogleSql.Tree.copyName`）なら、もとのテーブルの名前。ほかの名前なら、そのもの。人には、もとの名前で示す。 -/
def copiedFrom (w : String) : String :=
  let mark := (GoogleSql.Tree.copyName "").toList
  if mark.isSuffixOf w.toList then String.ofList (w.toList.take (w.toList.length - mark.length)) else w

example : copiedFrom (GoogleSql.Tree.copyName "p.log.runs") = "p.log.runs" ∧ copiedFrom "p.log.runs" = "p.log.runs" := by decide +kernel

/-- 意味: ノード `n` の文の並び `xs` の中の、文 `x` が、ほかの要素も書くテーブルの行を変える文のために、その行を写し取るだけのもの。SQL の文としては、次の文と 1 つである。 -/
def makesCopy (n : String) (xs : List Tree.Node) (x : Tree.Node) : Bool :=
  let w := writtenTable n xs x
  copiedFrom w != w && (namedIn x).contains (copiedFrom w)

/-- 意味: 文 `x` が、テーブル `w` に行を加えるだけのもので、加える行を求めるのに `w` を読まないこと。`own` は、`w` とその版の名前。INSERT の翻訳の形で見る。 -/
def appends (own : List String) (x : Tree.Node) : Bool :=
  match x.stmt.scan with
  | .setOp _ "UNION_ALL" [(.table _ t _ _, _), (rows, _)] => own.contains t && !rows.mentions.any own.contains && (x.gate.all fun g => !own.contains g.flag)
  | _ => false

/-- 意味: ノード `n` の処理 `s` の文が残す、テーブル `w` の版の名前。 -/
def versionsLeft (n : String) (s : Tree.Stage) (w : String) : List String := (s.sequences n).flatMap fun xs => (xs.filter fun x => writtenTable n xs x == w).map (·.name)

/-- 意味: 文の並び `xs` のうち、テーブル `w` を書く最初のものより前に、期限のために Flowtract が書き加えた文（`Tree.Stmt.isLoss`）が残す、`w` の版の名前。その内容は、文の前からある行のうち、消えうるもののいくつかを除いたものである。 -/
def openings (n : String) (xs : List Tree.Node) (w : String) : List String :=
  ((xs.filter fun x => writtenTable n xs x == w).takeWhile fun x => x.stmt.isLoss).map (·.name)

/-- **What the additions for an expiration do is no reading of the node.** They read the table and write it, but they never fail, and what they leave matters only where a
statement of the node reads it. So a table that is only appended to stays one on which nothing relies. Before the first write of the node, the version they leave has the rows
that were there: one statement that reads them finds any rows, as without an expiration. Two such statements are taken to find the same rows (less those that go), which is so
only where nobody else writes.

意味: ノード `n` の処理 `s` のどれかの文が、テーブル `w` を、同じノードの文が書いた後に読むこと。または、書く前の内容を、2 つ以上の文が、期限で消えうる行のほかは同じものとして読むこと（`openings`）。
読んだ行によらない行を加えるだけの文と、期限のために書き加えた文は、読むものに数えない。 -/
def readsBack (n : String) (s : Tree.Stage) (w : String) : Bool :=
  (s.branches n).any fun b =>
    let own := (b.2.filter fun x => writtenTable n b.2 x == w).map (·.name)
    let first := openings n b.2 w
    let readers := b.2.filter fun x => !x.stmt.isLoss && !(writtenTable n b.2 x == w && appends (w :: own) x)
    (readers.any fun x => (namedIn x).any fun v => own.contains v && !first.contains v) ||
      ((readers.filter fun x => (namedIn x).any first.contains).map fun x => Tree.statementOf x.name).eraseDups.length > 1

/-- 意味: ノード `n` の処理 `s` に、条件が成り立たなければテーブル `w` の前の内容を残す文と、`w` を読むほかの SQL の文があること。例: `IF NOT EXISTS (SELECT … FROM w) THEN INSERT INTO w … END IF`。 -/
def keepsAsRead (n : String) (s : Tree.Stage) (w : String) : Bool :=
  (s.branches n).any fun b => b.2.any fun x => (x.gate.any fun g => g.reads.contains w) && b.2.any fun y => !y.stmt.isLoss && Tree.statementOf y.name != Tree.statementOf x.name && (namedIn y).contains w

/-- **Where a node relies on nobody else writing a table meanwhile.** Its statements are then taken to find one and the same content before the first write, and what the node left after it.

意味: ノード `n` の処理 `s` の翻訳が、テーブル `w` を実行の間にほかの誰も書かないことによること。書いた後の内容を読む（`readsBack`）か、条件の付いた文が、ほかの文の読んだ内容を残す（`keepsAsRead`）。 -/
def relies (n : String) (s : Tree.Stage) (w : String) : Bool := readsBack n s w || keepsAsRead n s w

/-- 意味: 処理が、文の並びであること。作成、更新、全件更新で違う並びでもよい。 -/
def ofStatements : GoogleSql.Tree.Stage → Bool
  | .script .. | .update .. => true
  | .single .. | .cached .. => false

/-- 意味: 文 1 つと、その読む名前。文に条件があれば、条件の値と、文の直前の版の名前も含む。 -/
structure Reading where
  stage : String
  branch : Nat
  /-- The place among the statements of the case that make a table, from 0; the queries of one SQL statement have one place, that of a copy it works on
  included (`makesCopy`). -/
  place : Nat
  node : Tree.Node
  /-- `writtenTable` of the statement. -/
  writes : String
  reach : List String

/-- 意味: パイプラインの、テーブルを作る文のすべて。どの場合のものも。 -/
def allReadings (es : Tree.Stages) : List Reading :=
  let vs := viewReach es
  es.flatMap fun e => (e.2.branches e.1).flatMap fun b => 
    let copies := ((b.2.filter (makesCopy e.1 b.2)).map fun x => Tree.statementOf x.name).eraseDups
    let ks := (b.2.map fun x => Tree.statementOf x.name).eraseDups
    b.2.map fun x => ⟨e.1, b.1, ((ks.takeWhile (· != Tree.statementOf x.name)).filter (!copies.contains ·)).length, x, writtenTable e.1 b.2 x, (x.readsBy (reachOf vs)).eraseDups⟩

/-- **The word for a node in the name of a reading.** Whoever reads a target that is a view, after the run, has the name of the target: a requirement
speaks about the rows this reader finds, for a logical view and for a materialized one. The statement that computes a materialized target gets a longer name.

意味: ノード `n` の、読み取りの名前に書く名前。`es` は、対象のビューを実行の後に読む者を加えたパイプライン。読む者には、対象の名前を使う。マテリアライズドビューである
対象を計算する文には、後ろに `/refresh` を付ける。ほかはノードの名前。

例: 対象が `mart.mv` なら、読む者の読み取りは `raw.orders@mart.mv`、計算する文の読み取りは `raw.orders@mart.mv/refresh`。 -/
def wordOf (es : Tree.Stages) (target n : String) : String :=
  if n == GoogleSql.Tree.readerName then target
  else if n == target && es.any (·.1 == GoogleSql.Tree.readerName) then target ++ "/refresh" else n

/-- 意味: ノード `n` の処理 `s` のどれかの文が、テーブル `t` か、その写しを変えること。`t` が過去の版の名前なら、もとのテーブルについて言う。 -/
def changesTable (n : String) (s : Tree.Stage) (t : String) : Bool := (s.sequences n).any fun xs => xs.any fun x => copiedFrom (writtenTable n xs x) == GoogleSql.Tree.current t

/-- **What a pipeline is told about a run besides its statements.** It only explains readings.

意味: 読み取りを説明するのに使う、文の並びのほかの事実。`waits` は、ノードが待つ、閉包のほかのノード。`lines` は、ノードと場合とテーブルについての、そのテーブルを書く文の最初の行の並び。
`outside` は、ノードとテーブルについての、閉包の外の要素で、そのテーブルを書くもののうち、ノードより先に動くものと、先かどうかが分からないもの（`Adapter.writersBeside`）。`unseen` は、実行するもののすべては成果物から分からず、先に書いたかもしれないもの。`others` は、閉包のノードが書くテーブルを、ほかに書くか、書くのとは区別できない所で名指しする要素。 -/
structure ReadContext where
  waits : String → List String := fun _ => []
  lines : String → Nat → String → List String := fun _ _ _ => []
  outside : String → String → List String × List String := fun _ _ => ([], [])
  unseen : String → String → List String := fun _ _ => []
  others : String → List String := fun _ => []

/-- 意味: ノード `n` が `t` を読むとき、同じ実行で、その前に `t` に書いているほかのノードと、それより先かどうかが分からないまま書くもの。`around` にある、閉包の外の要素も数える。対象のビューを実行の後に
読む者（`Tree.readerName`）は、すべてのノードを待つ。 -/
def writtenByOthers (around : ReadContext) (es : Tree.Stages) (n t : String) : List String × List String :=
  let ws := (es.filter fun e => e.1 != n && changesTable e.1 e.2 t).map (·.1)
  let out := around.outside n (GoogleSql.Tree.current t)
  if n == GoogleSql.Tree.readerName then ((ws ++ out.1).eraseDups, out.2) else
    ((ws.filter (around.waits n).contains ++ out.1).eraseDups, ((ws.filter fun w => !(around.waits n).contains w && !(around.waits w).contains n) ++ out.2).eraseDups)

/-- 意味: テーブルかビュー `t` を読む文を、ノードごとにまとめたもの。対象 `target` を実行の後に読む者も、1 つのノードに数える。その読み取りは、ノードの SQL の文ではないので、番号は 0。`around` にある、テーブルを書く文の最初の行の並びは、数が合わなければ
使わない。1 つの SQL の文がいくつかの問い合わせになっていても、読み取りは 1 つである。 -/
def nodeReads (around : ReadContext) (es : Tree.Stages) (target : String) (all : List Reading) (t : String) : List NodeReads :=
  es.filterMap fun e =>
    let others := writtenByOthers around es e.1 t
    let unseen := if e.1 == GoogleSql.Tree.readerName then [] else around.unseen e.1 (GoogleSql.Tree.current t)
    let r : NodeReads := ⟨wordOf es target e.1, (e.2.branches e.1).map fun b => (caseWord b.1, ((all.filter fun x => x.stage == e.1 && x.branch == b.1 && x.reach.contains t).map fun x =>
      if e.1 == GoogleSql.Tree.readerName then ⟨target, 0, "", ⟨false, others.1, others.2, []⟩⟩ else
      let w := copiedFrom x.writes
      let placesOf (w : String) := ((all.filter fun y => y.stage == e.1 && y.branch == b.1 && copiedFrom y.writes == w).map (·.place)).eraseDups
      let places := placesOf w
      let ls := around.lines e.1 b.1 w
      ⟨w, x.place + 1, if ls.length = places.length then (ls[places.idxOf x.place]?).getD "" else "", ⟨(placesOf (GoogleSql.Tree.current t)).any (· < x.place), others.1, others.2, unseen⟩⟩).eraseDups)⟩
    if r.reads then some r else none

/-- **What may be another content for every statement**: an input, unless it is a version of a table at one fixed moment.

意味: 入力 `inputs` のうち、文ごとに内容が違いうるもの。1 つに決まった過去の時点の版（`t@past:<n>`）の内容は、どの文にも同じである。`steady` のテーブルも、そうである。実行の間に、書いたノードのほかに誰も書かないことが、
外部で確認する前提になっている（`relies`、`aloneText`）。 -/
def varies (steady inputs : List String) (m : String) : Bool :=
  !steady.contains m && inputs.contains m && !((m.splitOn "@past:").length > 1)

/-- 意味: 文 `x` の、`t` の読み取りの名前の、`@` の後の部分。 -/
def labelOf (es : Tree.Stages) (target : String) (rs : List NodeReads) (x : Reading) : Option String :=
  (rs.flatMap (·.labelled)).findSome? fun y =>
    if y.2.node == wordOf es target x.stage && y.2.case == x.branch && y.2.statement.number == (if x.stage == GoogleSql.Tree.readerName then 0 else x.place + 1) then some y.1 else none

/-- **The readers of a pipeline.** `long`: the copies of the views get names that are longer and never the same for two statements.

意味: パイプラインの文ごとの、読むものと、その新しい名前。1 つの文しか読まない入力の名前は変えない。新しい名前で読む入力を通るビューは、写しを読む。対象のビューを
実行の後に読む文（`Tree.readerName`）の読み取りにも、名前を付ける。 -/
def namedReaders (steady inputs : List String) (es : Tree.Stages) (target : String) (long : Bool) : Tree.Readers :=
  let all := allReadings es
  let vs := viewReach es
  let several := ((all.flatMap (·.reach)).eraseDups.filter (varies steady inputs)).filterMap fun t =>
    let rs := nodeReads {} es target all t
    if single rs then none else some (t, rs)
  let views := vs.filterMap fun v => if v.2.any fun m => several.any (·.1 == m) then some (v.1, nodeReads {} es target all v.1) else none
  all.map fun x =>
    { stage := x.stage, branch := x.branch, stmt := x.node.name, reach := (GoogleSql.Core.workName :: x.reach).eraseDups
      names := ((several.filter (x.reach.contains ·.1)).filterMap fun t => (labelOf es target t.2 x).map fun l => (t.1, t.1 ++ "@" ++ l)) ++
        (views.filter (x.reach.contains ·.1)).filterMap fun v =>
          if long then some (v.1, v.1 ++ "@" ++ Tree.statementOf x.node.name ++ "#" ++ toString x.branch) else (labelOf es target v.2 x).map fun l => (v.1, v.1 ++ "@" ++ l) }

/-- 意味: 入力のそれぞれの、読み取りの名前と、それが指す文。対象 `target` がビューなら、それを実行の後に読む者の読み取りも並べる。
`steady` の入力には名前を付けないが、その内容（ノード自身が書く前のもの）を、ほかの要素が同じ実行で先に書いたかもしれないことは、`written` に残す。 -/
def namesOf (around : ReadContext) (steady inputs : List String) (es : Tree.Stages) (target : String) : List InputNames :=
  let es := es.withReader target
  let all := allReadings es
  inputs.map fun t =>
    if varies steady inputs t then { inputNames t (nodeReads around es target all t) with others := around.others t } else
      ⟨t, [t], [], [], if steady.contains t then (inputNames t (nodeReads around es target all t)).written.map fun x => (t, x.2.1, { x.2.2 with own := false }) else [], []⟩

/-- 意味: 変換の入力 `t` を読む文を、ノードごとにまとめたもの。対象がビューなら、それを実行の後に読む者も 1 つに数える。 -/
def inputReaders (around : ReadContext) (es : Tree.Stages) (target t : String) : List NodeReads :=
  nodeReads around (es.withReader target) target (allReadings (es.withReader target)) t

/-- The word for a reading keeps what the others have written before the node that reads. -/
theorem nodeReads_written {around : ReadContext} {es : Tree.Stages} {target t : String} {all : List Reading} {y : String × ReadPlace} (h : y ∈ namedReadings t (nodeReads around es target all t)) :
    ∃ e ∈ es, y.2.node = wordOf es target e.1 ∧ y.2.statement.written.earlier = (writtenByOthers around es e.1 t).1 ∧ y.2.statement.written.perhaps = (writtenByOthers around es e.1 t).2 := by
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
  obtain ⟨r, hr, hz⟩ := List.mem_flatMap.1 hz
  obtain ⟨e, he, hr⟩ := List.mem_filterMap.1 hr
  obtain ⟨-, hr⟩ := Option.ite_none_right_eq_some.1 hr
  cases Option.some.inj hr
  obtain ⟨⟨b, k⟩, hb, hz⟩ := List.mem_flatMap.1 hz
  obtain ⟨⟨s, j⟩, hs, rfl⟩ := List.mem_map.1 hz
  refine ⟨e, he, rfl, ?_⟩
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 (List.fst_mem_of_mem_zipIdx hb)
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 (List.fst_mem_of_mem_zipIdx hs))
  dsimp only
  split <;> exact ⟨rfl, rfl⟩

/-- What the list of names keeps of a reading that is looked at. -/
theorem namesOf_written {around : ReadContext} {steady inputs : List String} {es : Tree.Stages} {target t : String} (ht : t ∈ inputs) (hv : varies steady inputs t = true ∨ steady.contains t = true)
    {y : String × ReadPlace} (hy : y ∈ namedReadings t (inputReaders around es target t)) {n : String} (hn : n = t ∨ (varies steady inputs t = true ∧ y.1 = n)) {kept : List (String × WrittenInRun)}
    (h : ∀ w ∈ rowsBefore (namesOf around steady inputs es target) kept n, w.untouched = true) :
    y.2.statement.written.writers = [] ∧ (varies steady inputs t = true → y.2.statement.written.own = false) := by
  have hx := List.mem_map_of_mem (f := fun t => if varies steady inputs t then { inputNames t (inputReaders around es target t) with others := around.others t } else
      (⟨t, [t], [], [], if steady.contains t then (inputNames t (inputReaders around es target t)).written.map fun x => (t, x.2.1, { x.2.2 with own := false }) else [], []⟩ : InputNames)) ht
  have hx : _ ∈ namesOf around steady inputs es target := hx
  have hm := List.mem_map_of_mem (f := fun x : String × ReadPlace => (x.1, readerText (inputReaders around es target t) x.2, x.2.statement.written)) hy
  have found : ∀ {x : InputNames} {a b} {w : WrittenInRun}, x ∈ namesOf around steady inputs es target → (a, b, w) ∈ x.written → x.table = n ∨ a = n → w.untouched = true := by
    intro x a b w hx hw e
    refine h w (List.mem_append_left _ (List.mem_map.2 ⟨(b, w), List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨x, hx, ?_⟩), rfl⟩))
    split
    · exact List.mem_map.2 ⟨_, hw, rfl⟩
    · rename_i hne
      exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hw, beq_iff_eq.2 (e.resolve_left fun e => hne (beq_iff_eq.2 e))⟩, rfl⟩
  have both : ∀ {w : WrittenInRun}, w.untouched = true → w.writers = [] ∧ w.own = false := fun {w} h => by
    simp only [WrittenInRun.untouched, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at h
    exact h.symm
  cases hc : varies steady inputs t with
  | true =>
    rw [ite_eq_left hc] at hx
    obtain ⟨h1, h2⟩ := both (found hx hm (hn.imp Eq.symm And.right))
    exact ⟨h1, fun _ => h2⟩
  | false =>
    rw [ite_eq_right (by rw [hc]; decide), ite_eq_left (hv.resolve_left (by rw [hc]; decide))] at hx
    refine ⟨?_, nofun⟩
    exact (both (found (a := t) (w := { y.2.statement.written with own := false }) hx (List.mem_map.2 ⟨_, hm, rfl⟩) (.inl (hn.resolve_right (by rw [hc]; exact nofun)).symm))).1

/-- 題名: 渡される読み取りの名前の一覧では、複数の文が読む入力のテーブル名だけの名前は、どの読み取りの名前でもない。対象のビューを実行の後に読む者の読み取りも、文の読み取りに数える

変数:
* `around` — 読み取りを説明するのに使う、文の並びのほかの事実
* `steady` — 書いたノードのほかに誰も書かないことが前提になっているテーブル
* `inputs` — 外部の入力テーブルの名前
* `es`、`target` — パイプラインと対象
* `x` — 一覧の 1 つの入力。`hv`: 文ごとに内容が違いうる入力。`h`: 読む文が 1 つでない -/
theorem namesOf_plain {around : ReadContext} {steady inputs : List String} {es : Tree.Stages} {target : String} {x : InputNames}
    (hx : x ∈ namesOf around steady inputs es target) (hv : varies steady inputs x.table = true) (h : single (inputReaders around es target x.table) = false) :
    x.names = readNames x.table (inputReaders around es target x.table) ∧ x.table ∉ x.names := by
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
  split at hv
  · rename_i ht
    rw [ite_eq_left ht] at h ⊢
    exact ⟨rfl, plain_no_reading h⟩
  · rename_i ht; exact absurd hv ht

/-- **The table of a variable of the script itself** (`Scope.varTable`). The versions of the variables of a script are nodes with a name behind a `/`, so a variable of an earlier script of the
pipeline has no such name.

意味: 名前 `n` が、スクリプトの中で変数を指す名前であること。変数のテーブルの名前（`isVariable`）で、`/` を含まない。 -/
def isScriptVar (n : String) : Bool := GoogleSql.Core.isVariable n && !n.toList.contains '/'

/-- **No name is taken for a variable of a script.** A read of a variable has fewer possible outcomes than a subquery over an input (`Core.Rel.ofVariable`).

意味: 入力、ノード、操作が後のノードへ残すテーブル、読み取り、ビューの写しの名前が、どれも、スクリプトの変数のテーブルの名前でないこと。スクリプトの途中のものを含めて、ノードの処理が使うどの名前も、スクリプトの中で
変数を指す名前（`isScriptVar`）でないこと。 -/
def noVariables (inputs : List String) (es : Tree.Stages) (rs : Tree.Readers) : Bool :=
  (inputs ++ es.map (·.1) ++ es.leaves ++ rs.added.map (·.2)).all (fun n => !GoogleSql.Core.isVariable n) && es.names.all (!isScriptVar ·)

/-- 意味: 確かめた読み取りの名前。確かめられなければ「なし」。 -/
def readers? (steady inputs : List String) (es : Tree.Stages) (target : String) : Option Tree.Readers :=
  let short := namedReaders steady inputs (es.withReader target) target false
  if short.ok (varies steady inputs) (es.withReader target) && es.settled short target && noVariables inputs es short then some short
  else
    let long := namedReaders steady inputs (es.withReader target) target true
    if long.ok (varies steady inputs) (es.withReader target) && es.settled long target && noVariables inputs es long then some long else none

/-- 題名: 渡された読み取りの名前は、確かめたものである -/
theorem readers?_good {steady inputs : List String} {es : Tree.Stages} {target : String} {rs : Tree.Readers} (h : readers? steady inputs es target = some rs) :
    rs.Good (varies steady inputs) (es.withReader target) ∧ es.settled rs target = true ∧ noVariables inputs es rs = true := by
  unfold readers? at h
  dsimp only at h
  split at h
  · rename_i h1; cases h; rw [Bool.and_eq_true, Bool.and_eq_true] at h1; exact ⟨GoogleSql.Tree.Readers.ok_good h1.1.1, h1.1.2, h1.2⟩
  · split at h
    · rename_i h1; cases h; rw [Bool.and_eq_true, Bool.and_eq_true] at h1; exact ⟨GoogleSql.Tree.Readers.ok_good h1.1.1, h1.1.2, h1.2⟩
    · cases h

end Flowtract.Translate
