import Flowtract.Adapter.Library

/-!
# Flowtract.Adapter.Logs — tables that a node writes beside its own

A statement before or after the query of a node can write a table that belongs to no node, for example `INSERT INTO p.log.audit …` in a
hook. It is a statement like any other: it can fail, it reads, and later statements of the node see what it wrote. So the table is
made known to the conversion as one that the statements of the node may write (`RawNode.beside`). What it holds before the run is an input: the table is
added to the dependencies of the node and to the external inputs, and its columns come from the declaration in the Lean project. Where
the statements make the table anew before anything else writes it (`CREATE OR REPLACE TABLE`), nothing before the run counts and nothing is added.

**What is found here in the text.** The conversion refuses a statement that writes any other table, and it refuses a table that another
node of the closure reads (`Translate.besideFault?`). So a name overlooked in a node of the closure leads to a refusal. **Who else writes the table** is looked for in the
texts of every entry of the artifact (`Writer`), of the closure or not, read as a node or not. If somebody does (`RawNode.shared`), every reading of the table finds any rows
of the declared columns (`GoogleSql.Tree.onCopies`). If nobody is found, the node finds what it left itself, and that nobody else writes is a premise to confirm outside, which
names the entries that cannot be seen completely (`RawNode.unseen`).
-/

namespace Flowtract.Adapter

/-- 意味: 語の並びの先頭に `ks` の予約語（小文字）が続くとき、その後。 -/
def afterWords : List String → List Word → Option (List Word)
  | [], ws => some ws
  | k :: ks, w :: ws => if w.is k then afterWords ks ws else none
  | _ :: _, [] => none

/-- 意味: 文の初めの語。その後にテーブルの名前が続く。真なら、テーブルを新しい内容で作り直す文。長いものが先。 -/
def writingWords : List (List String × Bool) :=
  [(["create", "or", "replace", "table"], true), (["create", "table", "if", "not", "exists"], false), (["create", "table"], false),
    (["drop", "table", "if", "exists"], false), (["drop", "table"], false), (["truncate", "table"], false), (["insert", "into"], false), (["insert"], false),
    (["delete", "from"], false), (["delete"], false), (["merge", "into"], false), (["merge"], false), (["update"], false)]

/-- 意味: 文の初めの語の並びが述べる、書くテーブルの名前と、作り直すかどうか。書く文でなければ「なし」。 -/
def writtenAt? (ws : List Word) : Option (String × Bool) :=
  writingWords.findSome? fun k => ((afterWords k.1 ws).bind pathAt).map fun p => (p.1, k.2)

/-- 意味: `writingWords` のほかに、名前の挙がるテーブルの行、列、種類を変えるか、その名前のものを作る文の初めの語。ノード自身の文としては読まず、ほかの要素がそのテーブルを
書くかを調べるときにだけ見る（`Writer.writes`）。 -/
def otherWritingWords : List (List String) :=
  let made := [["view"], ["materialized", "view"], ["external", "table"], ["snapshot", "table"]]
  [["load", "data", "into"], ["load", "data", "overwrite"], ["alter", "table", "if", "exists"], ["alter", "table"], ["undrop", "table", "if", "not", "exists"], ["undrop", "table"]] ++
    made.flatMap fun k => [["create", "or", "replace"] ++ k, ["create"] ++ k ++ ["if", "not", "exists"], ["create"] ++ k, ["drop"] ++ k ++ ["if", "exists"], ["drop"] ++ k]

/-- 意味: 文の初めになる場所の、直前の語。`;` と、分岐や繰り返しの本体の始まり。 -/
def Word.opens (w : Word) : Bool := w == .sign ';' || ["begin", "then", "else", "do", "loop"].any (w.is ·)

/-- 意味: 語の並びの中の文が書くテーブルの名前と、作り直すかどうか。書かれた順。`start` は、文の初めにいるか。 -/
def writtenIn : (start : Bool) → List Word → List (String × Bool)
  | _, [] => []
  | start, w :: ws => (if start then (writtenAt? (w :: ws)).toList else []) ++ writtenIn w.opens ws

/-- 意味: 語の並びの中の、文の初めのそれぞれについて、`f` の答えを、書かれた順に並べたもの。 -/
def atStarts {α : Type} (f : List Word → List α) : (start : Bool) → List Word → List α
  | _, [] => []
  | start, w :: ws => (if start then f (w :: ws) else []) ++ atStarts f w.opens ws

/-- 意味: 名前が `project.dataset.table` の形であること。 -/
def threeParts (s : String) : Bool := let l := s.toList.splitOnP (· == '.'); l.length == 3 && l.all (!·.isEmpty)

example : (writtenIn true (wordsOf "INSERT INTO `p.log.audit` (a) VALUES (1); begin update p.log.b set x = 1 where true; end")) = [("p.log.audit", false), ("p.log.b", false)] ∧
    writtenIn true (wordsOf "create or replace table p.log.a as select 1 as x; INSERT p.log.a SELECT 2") = [("p.log.a", true), ("p.log.a", false)] ∧
    (writtenIn true (wordsOf "MERGE p.m.t USING s ON a = b WHEN MATCHED THEN UPDATE SET x = 1 WHEN NOT MATCHED THEN INSERT ROW")).filter (threeParts ·.1) = [("p.m.t", false)] := by
  decide +kernel

/-- 意味: ノードの、本体の文のほかの SQL が、実行の種類 `path` で書くテーブル。送る順。関数を定義する操作の SQL は除く。 -/
def RawNode.writesOn (n : RawNode) (path : RunPath) : List (String × Bool) :=
  ((n.runs.on path).flatten.flatMap fun
    | .sql .library _ | .main => []
    | .sql _ text => writtenIn true (wordsOf text)).filter fun x => threeParts x.1 && !sameName x.1 n.name

/-- 意味: ノードの前後の文が、ノードのテーブルのほかに書くテーブルと、その前の内容が要るかどうか。どの実行の種類でも、作り直してから書くものは、要らない。 -/
def RawNode.writesBeside (n : RawNode) : List (String × Bool) :=
  if n.runs.onlyMain || n.kind == .operation || n.kind.computed || !supportedNodeKind n.kind then [] else
  let runs := [RunPath.create, .refresh, .incremental].map n.writesOn
  (runs.flatten.map (·.1)).eraseDups.map fun t => (t, runs.any fun ws => (ws.find? (·.1 == t)).any (!·.2))

/-- 意味: 文の初めの語の並びが DROP SCHEMA で、CASCADE が付くとき、消すデータセットの名前。中のテーブルも消える。CASCADE の無い文は、テーブルが残っていれば失敗する。 -/
def droppedSchema? (ws : List Word) : Option String :=
  ([["drop", "schema", "if", "exists"], ["drop", "schema"]].findSome? fun k => (afterWords k ws).bind pathAt).bind fun p =>
    if (p.2.takeWhile (· != .sign ';')).any (·.is "cascade") then some p.1 else none

/-- 意味: テーブルの名前 `w` の、データセットまでの部分。例: `p.log.runs` の `p.log`。 -/
def schemaOf (w : String) : String := String.ofList ((w.toList.reverse.dropWhile (· != '.')).drop 1).reverse

/-- 意味: 要素の SQL の文字列に、テーブル `w` を書く文があること。そのデータセットを、中のテーブルごと消す文も、書く文に数える。名前は、プロジェクトを省いたものと、大文字と小文字の違うものも、同じとみなす。 -/
def Writer.writes (x : Writer) (w : String) : Bool :=
  x.texts.any fun t => ((writtenIn true (wordsOf t)).map (·.1) ++
    atStarts (fun ws => (otherWritingWords.findSome? fun k => (afterWords k ws).bind pathAt).toList.map (·.1)) true (wordsOf t)).any (fun y => GoogleSql.mayName y.toLower w.toLower) ||
    (atStarts (fun ws => (droppedSchema? ws).toList) true (wordsOf t)).any fun y => GoogleSql.mayName (y ++ ".t").toLower (schemaOf w ++ ".t").toLower

/-- 意味: 要素の実行するもののすべては、文字列から分からないこと。成果物に文が無いもの（`hidden`）のほか、手続きを呼ぶもの、実行時に文を作るもの、テーブルの名前を変えるもの。 -/
def Writer.unclear (x : Writer) : Bool :=
  x.hidden || x.texts.any fun t =>
    (atStarts (fun ws => if (afterWords ["call"] ws).isSome || (afterWords ["execute", "immediate"] ws).isSome then [()] else []) true (wordsOf t)).length != 0 ||
      (suffixes (wordsOf t)).any fun ws => (afterWords ["rename", "to"] ws).isSome

/-- 意味: `CREATE OR REPLACE TABLE` の名前の後の語から、列の一覧を除いて、`OPTIONS`、`AS`、文の終わりまでの部分。分割とクラスタ化の句か、LIKE、COPY、CLONE の句である。小文字にそろえる。 -/
def layoutWords (ws : List Word) : List String :=
  let start := ws.dropWhile fun w => !["partition", "cluster", "like", "copy", "clone", "options", "as"].any (w.is ·) && w != .sign ';'
  let rec upTo : Nat → List Word → List Word
    | _, [] => []
    | d, w :: ws =>
      if d = 0 && (w == .sign ';' || w.is "options" || w.is "as") then []
      else w :: upTo (if w == .sign '(' then d + 1 else if w == .sign ')' then d - 1 else d) ws
  (upTo 0 (match ws with
    | .sign '(' :: _ => (dropGroup 0 ws).dropWhile fun w => !(["partition", "cluster", "options", "as"].any (w.is ·)) && w != .sign ';'
    | _ => start)).map fun
    | .word s | .name s => s.toLower
    | .sign c => c.toString
    | .other => "''"
where
  /-- 意味: 語の並びの先頭の、括弧で囲んだ部分の後。 -/
  dropGroup : Nat → List Word → List Word
  | _, [] => []
  | d, w :: ws =>
    if w == .sign '(' then dropGroup (d + 1) ws
    else if w == .sign ')' then (if d ≤ 1 then ws else dropGroup (d - 1) ws)
    else dropGroup d ws

/-- 意味: 要素の SQL の文字列の、`CREATE OR REPLACE TABLE` でテーブル `w` を作り直す文が書く、分割とクラスタ化の句（`layoutWords`）。書かれた順。 -/
def Writer.layouts (x : Writer) (w : String) : List (List String) :=
  x.texts.flatMap fun t => (suffixes (wordsOf t)).filterMap fun ws =>
    (((afterWords ["create", "or", "replace", "table"] ws).bind pathAt).filter fun p => GoogleSql.mayName p.1.toLower w.toLower).map fun p => layoutWords p.2

example : let x : Writer := { name := "m", texts := ["create or replace table p.l.a (x int64, d date) Partition by DATE_TRUNC(d, MONTH) options (labels = []) as select 1", "CREATE OR REPLACE TABLE `p.l.a` AS SELECT 1 AS x"] }
    x.layouts "p.l.a" = [["partition", "by", "date_trunc", "(", "d", ",", "month", ")"], []] ∧ x.writes "p.l.a" = true ∧ x.writes "p.l.b" = false := by
  decide +kernel

example : let x : Writer := { name := "m", texts := ["LOAD DATA INTO p.l.a FROM FILES (format = 'CSV')", "select 1; create or replace view `p.l.b` as select 1 as x", "ALTER TABLE p.l.c ADD COLUMN x INT64"] }
    ["p.l.a", "p.l.b", "p.l.c", "p.l.d"].map x.writes = [true, true, true, false] ∧ x.unclear = false ∧
      ["call p.l.f(1)", "begin execute immediate 'select 1'; end", "alter table p.l.c rename to d"].all fun t => { x with texts := [t] }.unclear := by
  decide +kernel

example : ["drop schema if exists p.log cascade", "select 1; DROP SCHEMA `p.log` CASCADE", "drop schema log cascade"].all (fun t => { name := "m", texts := [t] : Writer }.writes "p.log.a") ∧
    ["drop schema p.other cascade", "drop schema p.log; select 1 as cascade"].all fun t => !{ name := "m", texts := [t] : Writer }.writes "p.log.a" := by
  decide +kernel

/-- 意味: 書くテーブル `t` の名前が、紛らわしくないこと。`taken` は、プロジェクトのノードと、ツールの途中のテーブルと、ツールが読み込むファイルのテーブルの名前、`others` は、
宣言されたソースと、ほかのノードの書くテーブルの名前。`others` にある名前と同じなら、大文字と小文字まで同じであること。 -/
def clearName (taken others : List String) (t : String) : Bool :=
  !taken.any (sameName t) && others.all fun s => !sameName t s || s == t

/-- **The nodes, with the tables that their statements write beside their own.**

意味: ノードのそれぞれに、前後の文が書くほかのテーブル（`RawNode.beside`）を加えたもの。前の内容が要るものは、依存先にも加える。`files` は、ツールが読み込む
ファイルのテーブル、`sources` は、宣言されたソース、`writers` は、成果物のすべての要素が送る SQL。名前が紛らわしいものは加えないので、変換が断る。 -/
def besideNodes (files sources : List String) (writers : List Writer) (nodes : List RawNode) : List RawNode :=
  let written := nodes.map fun n => (n, n.writesBeside)
  if written.all (·.2.isEmpty) then nodes else
  let taken := nodes.flatMap (fun n => n.name :: n.aliases ++ n.helpers) ++ files
  let others := sources ++ (written.flatMap fun x => x.2.map (·.1)).eraseDups
  written.map fun x =>
    let clear := x.2.filter fun t => clearName taken others t.1
    let rest := writers.filter fun y => y.name != x.1.name
    { x.1 with
      beside := clear.map (·.1), declaredDeps := (x.1.declaredDeps ++ (clear.filter (·.2)).map (·.1)).eraseDups
      shared := (clear.map (·.1)).filter fun w => rest.any (·.writes w)
      unlike := (clear.map (·.1)).filter fun w => (writers.filter fun y => y.name == x.1.name).any fun y => rest.any fun z => (y.layouts w).any fun l => (z.layouts w).any (l != ·)
      unseen := if clear.isEmpty then [] else ((rest.filter (·.unclear)).map (·.name)).eraseDups }

/-- 意味: `besideNodes` が依存先に加えたテーブルのうち、ソースに無いものを、外部の入力に加えたもの。 -/
def besideSources (sources : List String) (nodes : List RawNode) : List String :=
  (sources ++ nodes.flatMap fun n => n.beside.filter n.declaredDeps.contains).eraseDups

/-- 題名: 前後の文がほかのテーブルを書かないプロジェクトでは、どのノードも変わらない -/
theorem besideNodes_none {files sources : List String} {writers : List Writer} {nodes : List RawNode} (h : ∀ n ∈ nodes, n.writesBeside = []) : besideNodes files sources writers nodes = nodes := by
  unfold besideNodes
  dsimp only
  rw [ite_eq_left (List.all_eq_true.2 fun x hx => ?_)]
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx
  simp [h n hn]

/-- 題名: ノードのものとして読むほかのテーブルは、プロジェクトのどのノードのテーブルとも、大文字と小文字の違いを除いても、違う名前を持つ

変数:
* `files` — ツールが読み込むファイルのテーブル
* `sources` — 宣言されたソース
* `writers` — 成果物の要素が送る SQL
* `nodes` — プロジェクトのノード。どの `beside` も、まだ空である
* `n` — 読んだノード
* `t` — 前後の文が書くほかのテーブル。例: `p.log.audit`
* `m` — プロジェクトのノード -/
theorem beside_no_node {files sources : List String} {writers : List Writer} {nodes : List RawNode} (h : ∀ n ∈ nodes, n.beside = []) {n : RawNode} (hn : n ∈ besideNodes files sources writers nodes)
    {t : String} (ht : t ∈ n.beside) {m : RawNode} (hm : m ∈ nodes) : t.toLower ≠ m.name.toLower := by
  unfold besideNodes at hn
  dsimp only at hn
  split at hn
  · rw [h n hn] at ht; cases ht
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hn
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht
    have h1 := (Bool.and_eq_true_iff.1 (List.mem_filter.1 hy).2).1
    intro e
    refine absurd h1 ?_
    rw [Bool.not_eq_true, Bool.not_eq_false']
    exact List.any_eq_true.2 ⟨m.name, List.mem_append_left _ (List.mem_flatMap.2 ⟨m, hm, by simp⟩), beq_iff_eq.2 e⟩

/-- 意味: `n` の、前後の文が書くほかのテーブルについて、成果物のすべての要素が送る SQL `writers` から分かることが、`n` に書かれているとおりであること。

* 1 つ目 — `shared` に無いテーブルを書く文は、ほかのどの要素の SQL の文字列にも無い
* 2 つ目 — `unlike` に無いテーブルでは、このノードの CREATE OR REPLACE TABLE と、ほかの要素のものが、同じ分割とクラスタ化の句を書く
* 3 つ目 — 実行するもののすべては成果物から分からない、ほかの要素は、どれも `unseen` にある -/
def RawNode.Looked (writers : List Writer) (n : RawNode) : Prop :=
  ∀ w ∈ n.beside,
    (w ∉ n.shared → ∀ x ∈ writers, x.name ≠ n.name → x.writes w = false) ∧
    (w ∉ n.unlike → ∀ x ∈ writers, x.name = n.name → ∀ y ∈ writers, y.name ≠ n.name → ∀ l ∈ x.layouts w, ∀ l' ∈ y.layouts w, l = l') ∧
    ∀ x ∈ writers, x.name ≠ n.name → x.unclear = true → x.name ∈ n.unseen

/-- **Every entry of the artifact was looked at**, also those of which no node is read.

題名: 前後の文が書くほかのテーブルを、プロジェクトのほかにだれが書くかは、成果物のすべての要素の SQL の文字列を調べたとおりに、ノードに書かれている

述べていないこと: 文字列から見つけられない書き込み（EXECUTE IMMEDIATE、手続きの中の文）が無いこと。成果物の要素のすべてが `writers` にあること。

変数:
* `files`、`sources` — ツールが読み込むファイルのテーブルと、宣言されたソース
* `writers` — 成果物の要素が送る SQL
* `nodes` — プロジェクトのノード。どの `beside` も、まだ空である
* `n` — 読んだノード -/
theorem besideNodes_looked {files sources : List String} {writers : List Writer} {nodes : List RawNode} (h : ∀ n ∈ nodes, n.beside = []) {n : RawNode}
    (hn : n ∈ besideNodes files sources writers nodes) : n.Looked writers := by
  unfold besideNodes at hn
  dsimp only at hn
  split at hn
  · intro w hw; rw [h n hn] at hw; cases hw
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hn
    intro w hw
    refine ⟨fun hs y hy hne => ?_, fun hs y hy he z hz hne l hl l' hl' => ?_, fun y hy hne hh => ?_⟩
    · refine Bool.eq_false_iff.2 fun e => hs (List.mem_filter.2 ⟨hw, List.any_eq_true.2 ⟨y, List.mem_filter.2 ⟨hy, by simpa using hne⟩, e⟩⟩)
    · refine Classical.byContradiction fun e => hs (List.mem_filter.2 ⟨hw, ?_⟩)
      exact List.any_eq_true.2 ⟨y, List.mem_filter.2 ⟨hy, by simpa using he⟩, List.any_eq_true.2 ⟨z, List.mem_filter.2 ⟨hz, by simpa using hne⟩,
        List.any_eq_true.2 ⟨l, hl, List.any_eq_true.2 ⟨l', hl', by simpa using e⟩⟩⟩⟩
    · dsimp only at hw ⊢
      rw [ite_eq_right (fun e => by rw [List.isEmpty_iff.1 e] at hw; cases hw)]
      exact List.mem_eraseDups.2 (List.mem_map.2 ⟨y, List.mem_filter.2 ⟨List.mem_filter.2 ⟨hy, by simpa using hne⟩, hh⟩, rfl⟩)

end Flowtract.Adapter
