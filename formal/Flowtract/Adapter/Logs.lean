import Flowtract.Adapter.Library

/-!
# Flowtract.Adapter.Logs — tables that a node writes beside its own

A statement before or after the query of a node can write a table that belongs to no node, for example `INSERT INTO p.log.audit …` in a
hook. It is a statement like any other: it can fail, it reads, and later statements of the node see what it wrote. So the table is
made known to the conversion as one that the statements of the node may write (`RawNode.beside`). What it holds before the run is an input: the table is
added to the dependencies of the node and to the external inputs, and its columns come from the declaration in the Lean project. Where
the statements make the table anew before anything else writes it (`CREATE OR REPLACE TABLE`), nothing before the run counts and nothing is added.

**What is found here in the text is never relied on alone.** The conversion refuses a statement that writes any other table, and it refuses a table that another
node of the closure reads (`Translate.besideFault?`). A name overlooked here leads to a refusal.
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

/-- 意味: 文の初めになる場所の、直前の語。`;` と、分岐や繰り返しの本体の始まり。 -/
def Word.opens (w : Word) : Bool := w == .sign ';' || ["begin", "then", "else", "do", "loop"].any (w.is ·)

/-- 意味: 語の並びの中の文が書くテーブルの名前と、作り直すかどうか。書かれた順。`start` は、文の初めにいるか。 -/
def writtenIn : (start : Bool) → List Word → List (String × Bool)
  | _, [] => []
  | start, w :: ws => (if start then (writtenAt? (w :: ws)).toList else []) ++ writtenIn w.opens ws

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

/-- 意味: ノードの SQL の文字列に、テーブル `w` を書く文があること。どの種別のノードでも、どの実行の種類の、どの SQL も見る。名前は、プロジェクトを省いたものと、大文字と小文字の
違うものも、同じとみなす。 -/
def RawNode.writesTo (n : RawNode) (w : String) : Bool :=
  [RunPath.create, .refresh, .incremental].any fun p => (n.runs.on p).flatten.any fun
    | .sql _ text => (writtenIn true (wordsOf text)).any fun x => GoogleSql.mayName x.1.toLower w.toLower
    | .main => false

/-- 意味: 書くテーブル `t` の名前が、紛らわしくないこと。`taken` は、プロジェクトのノードと、ツールの途中のテーブルと、ツールが読み込むファイルのテーブルの名前、`others` は、
宣言されたソースと、ほかのノードの書くテーブルの名前。`others` にある名前と同じなら、大文字と小文字まで同じであること。 -/
def clearName (taken others : List String) (t : String) : Bool :=
  !taken.any (sameName t) && others.all fun s => !sameName t s || s == t

/-- **The nodes, with the tables that their statements write beside their own.**

意味: ノードのそれぞれに、前後の文が書くほかのテーブル（`RawNode.beside`）を加えたもの。前の内容が要るものは、依存先にも加える。`files` は、ツールが読み込む
ファイルのテーブル、`sources` は、宣言されたソース。名前が紛らわしいものは加えないので、変換が断る。 -/
def besideNodes (files sources : List String) (nodes : List RawNode) : List RawNode :=
  let written := nodes.map fun n => (n, n.writesBeside)
  if written.all (·.2.isEmpty) then nodes else
  let taken := nodes.flatMap (fun n => n.name :: n.aliases ++ n.helpers) ++ files
  let others := sources ++ (written.flatMap fun x => x.2.map (·.1)).eraseDups
  written.map fun x =>
    let clear := x.2.filter fun t => clearName taken others t.1
    { x.1 with beside := clear.map (·.1), declaredDeps := (x.1.declaredDeps ++ (clear.filter (·.2)).map (·.1)).eraseDups }

/-- 意味: `besideNodes` が依存先に加えたテーブルのうち、ソースに無いものを、外部の入力に加えたもの。 -/
def besideSources (sources : List String) (nodes : List RawNode) : List String :=
  (sources ++ nodes.flatMap fun n => n.beside.filter n.declaredDeps.contains).eraseDups

/-- 題名: 前後の文がほかのテーブルを書かないプロジェクトでは、どのノードも変わらない -/
theorem besideNodes_none {files sources : List String} {nodes : List RawNode} (h : ∀ n ∈ nodes, n.writesBeside = []) : besideNodes files sources nodes = nodes := by
  unfold besideNodes
  dsimp only
  rw [ite_eq_left (List.all_eq_true.2 fun x hx => ?_)]
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx
  simp [h n hn]

/-- 題名: ノードのものとして読むほかのテーブルは、プロジェクトのどのノードのテーブルとも、大文字と小文字の違いを除いても、違う名前を持つ

変数:
* `files` — ツールが読み込むファイルのテーブル
* `sources` — 宣言されたソース
* `nodes` — プロジェクトのノード。どの `beside` も、まだ空である
* `n` — 読んだノード
* `t` — 前後の文が書くほかのテーブル。例: `p.log.audit`
* `m` — プロジェクトのノード -/
theorem beside_no_node {files sources : List String} {nodes : List RawNode} (h : ∀ n ∈ nodes, n.beside = []) {n : RawNode} (hn : n ∈ besideNodes files sources nodes)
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

end Flowtract.Adapter
