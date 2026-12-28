import Flowtract.Adapter.Library
import Flowtract.GoogleSql.Roles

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

The statements around a view that write a table are a node of their own (`RawNode.apart`).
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
def Word.opens (w : Word) : Bool := w == .sign ';' || ["begin", "then", "else", "do", "loop", "repeat"].any (w.is ·)

/-- 意味: 語の並びの中の文が書くテーブルの名前と、作り直すかどうか。書かれた順。`start` は、文の初めにいるか。 -/
def writtenIn : (start : Bool) → List Word → List (String × Bool)
  | _, [] => []
  | start, w :: ws => (if start then (writtenAt? (w :: ws)).toList else []) ++ writtenIn w.opens ws

/-- 意味: 名前が `project.dataset.table` の形であること。 -/
def threeParts (s : String) : Bool := let l := s.toList.splitOnP (· == '.'); l.length == 3 && l.all (!·.isEmpty)

example : (writtenIn true (wordsOf "INSERT INTO `p.log.audit` (a) VALUES (1); begin update p.log.b set x = 1 where true; end")) = [("p.log.audit", false), ("p.log.b", false)] ∧
    writtenIn true (wordsOf "create or replace table p.log.a as select 1 as x; INSERT p.log.a SELECT 2") = [("p.log.a", true), ("p.log.a", false)] ∧
    (writtenIn true (wordsOf "MERGE p.m.t USING s ON a = b WHEN MATCHED THEN UPDATE SET x = 1 WHEN NOT MATCHED THEN INSERT ROW")).filter (threeParts ·.1) = [("p.m.t", false)] := by
  repeat rw [wordsOf_text]
  decide +kernel

/-- 意味: ノードの、本体の文のほかの SQL が、実行の種類 `path` で書くテーブル。送る順。関数を定義する操作の SQL は除く。 -/
def RawNode.writesOn (n : RawNode) (path : RunPath) : List (String × Bool) :=
  ((n.runs.on path).flatten.flatMap fun
    | .sql .library _ | .main => []
    | .sql _ text => writtenIn true (wordsOf text)).filter fun x => threeParts x.1 && !sameName x.1 n.name

/-- 意味: 語が書く名前の、`.` で分けた部分。小文字にそろえる。名前でない語では空。例: `` `P.log.audit` `` では `p`、`log`、`audit`。 -/
def Word.parts : Word → List (List Char)
  | .word s => [s.toList.map Char.toLower]
  | .name s => (s.toList.map Char.toLower).splitOnP (· == '.')
  | _ => []

/-- 意味: 逆引用符の名前の中に `\` があり、書かれた文字からは値が分からないこと。 -/
def Word.hides : Word → Bool
  | .name s => s.toList.contains '\\'
  | _ => false

/-- 意味: 名前の最後の部分 `t` が、ワイルドカードテーブルのもの（`*` で終わる）であること。例: `events_*`。 -/
def anyShard (t : List Char) : Bool := t.getLast? == some '*'

/-- **A wildcard table is every table its name covers.** Whoever writes, makes or shows `events_20240101` does so to `events_*`.

意味: 書かれた名前の最後の部分 `u` が、尋ねる名前の最後の部分 `t` と同じか、`t` が `*` で終わり、`u` がその前の部分で始まること。どちらも小文字。

例: `t` が `events_*` なら、`u` が `events_20240101` で真、`orders` で偽。 -/
def sameEnd (t u : List Char) : Bool := u == t || (anyShard t && t.dropLast.isPrefixOf u)

/-- 意味: 語が、名前 `t`（小文字）の最後の部分でありうること（`sameEnd`）。逆引用符の無い名前では、`-` の前までが 1 語になるので、そこまでを比べる。 -/
def Word.mayEnd (t : List Char) (w : Word) : Bool :=
  w.hides || w.parts.getLast?.any (sameEnd t) || match w with | .word s => s.toList.map Char.toLower == t.takeWhile (· != '-') | _ => false

/-! ### Keys that some entry of the project declares

A key stays on a table from one run to the next, and one entry can declare it on a table that another one writes. So the keys are collected over the whole project. They are found in the
text here, statement by statement: in ALTER TABLE and CREATE TABLE, as a list or beside a column, also in a text for EXECUTE IMMEDIATE that is made of constants, and through LIKE, COPY and CLONE of a table of the
project. A statement with a key in another form is named (`Writer.keysUnread`), and leads to a premise (`Translate.strayKeys`). -/

/-- 意味: 語の並びの先頭の `(` から `)` までに、`,` で分けて書かれた名前と、その後。名前だけの一覧でなければ「なし」。 -/
def nameList : List Word → Option (List String × List Word)
  | .sign '(' :: ws => go ws
  | _ => none
where
  go : List Word → Option (List String × List Word)
    | .word s :: .sign ')' :: r | .name s :: .sign ')' :: r => some ([s], r)
    | .word s :: .sign ',' :: r | .name s :: .sign ',' :: r => (go r).map fun x => (s :: x.1, x.2)
    | _ => none

/-- 意味: 文の初めの語の並びが、テーブル（一時テーブルとスナップショットも）を作る文なら、`TABLE` と `IF NOT EXISTS` の後。`kinds` は、`TABLE` の前にあってよい語。 -/
def createdAt? (ws : List Word) (kinds : List String := ["temp", "temporary", "snapshot"]) : Option (List Word) := do
  let r ← afterWords ["create"] ws
  let r := (afterWords ["or", "replace"] r).getD r
  let r ← afterWords ["table"] ((kinds.findSome? fun k => afterWords [k] r).getD r)
  some ((afterWords ["if", "not", "exists"] r).getD r)

/-- 意味: 文の初めの語の並びが、テーブルを作るか変える文なら、そのテーブルの名前。 -/
def shapedAt? (ws : List Word) : Option String :=
  (([["alter", "table", "if", "exists"], ["alter", "table"]].findSome? (afterWords · ws)).or (createdAt? ws)).bind fun r => (pathAt r).map (·.1)

/-- 意味: 語が書く名前。名前でなければ「なし」。 -/
def Word.text? : Word → Option String
  | .word s | .name s => some s
  | _ => none

/-- 意味: 文の途中で、キーを読むのに要ること。

* `table` — いまの文のテーブル
* `start` — 文の初めにいること
* `named` — `CONSTRAINT` の後で、キーの前にいること
* `foreign` — `FOREIGN KEY` の後で、`REFERENCES` の前にいること
* `last` — 直前の語
* `column` — 定義の途中の列の名前
* `begins` — 次の語が、列の名前でありうること
* `inside` — 開いている括弧。`<` は、型のもの -/
structure KeyPlace where
  table : Option String := none
  start : Bool := true
  named : Bool := false
  foreign : Bool := false
  last : Word := .sign ';'
  column : Option String := none
  begins : Bool := false
  inside : List Char := []

/-- 意味: 語 `w` の後の `KeyPlace`。`ws` は、`w` の後の語。 -/
def KeyPlace.after (s : KeyPlace) (w : Word) (ws : List Word) : KeyPlace :=
  let ends := w == .sign ';' || (s.inside.isEmpty && w.opens)
  if ends then { table := s.table, last := w } else
  let typed := ["struct", "array", "range"].any (s.last.is ·)
  let inside := match w with
    | .sign '(' => '(' :: s.inside
    | .sign ')' => (s.inside.dropWhile (· != '(')).drop 1
    | .sign '<' => if typed then '<' :: s.inside else s.inside
    | .sign '>' => if s.inside.head? == some '<' then s.inside.drop 1 else s.inside
    | _ => s.inside
  let key := w.is "primary" || w.is "foreign" || w.is "references"
  { table := s.table, start := false, named := w.is "constraint" || (s.named && !key), foreign := w.is "foreign" || (s.foreign && !w.is "references"), last := w, inside
    column := if s.begins then w.text? else if w.is "column" && s.last.is "add" then (((afterWords ["if", "not", "exists"] ws).getD ws).head?.bind (·.text?)) else s.column
    begins := inside == ['('] && (w == .sign '(' || w == .sign ',') }

/-- 意味: 語の並びの中の文が宣言するキーと、そのテーブル。表の定義の中の一覧の形のものと、列の横に書かれたもの。 -/
def keysIn (s : KeyPlace) : List Word → List (String × GoogleSql.TableKey)
  | [] => []
  | w :: ws =>
    let s := { s with table := if s.start then shapedAt? (w :: ws) else s.table }
    let beside := if s.inside.length ≤ 1 then s.column else none
    let name := some (match s.named, s.last with
      | true, .word n | true, .name n => String.ofList (LetterCase.letterKey n)
      | _, _ => "")
    let key : Option GoogleSql.TableKey :=
      if w.is "primary" then (afterWords ["key"] ws).bind fun r => match nameList r with
        | some x => some ⟨none, x.1, none⟩
        | none => beside.map fun c => ⟨none, [c], none⟩
      else if w.is "foreign" then do
        let x ← (afterWords ["key"] ws).bind nameList
        let y ← (afterWords ["references"] x.2).bind pathAt
        let z ← nameList y.2
        some ⟨name, x.1, some (y.1, z.1)⟩
      else if w.is "references" && !s.foreign then do
        let c ← beside
        let y ← pathAt ws
        let z ← nameList y.2
        some ⟨name, [c], some (y.1, z.1)⟩
      else none
    (s.table.bind fun t => key.map (t, ·)).toList ++ keysIn (s.after w ws) ws

/-- 意味: 契約の、テーブル `table` についての制約の文字列 `s` が宣言するキーと、そのテーブル。 -/
def keysOfText (table : String) (s : String) : List (String × GoogleSql.TableKey) :=
  if (s.toLower.splitOn "key").length < 2 then [] else keysIn { table := some table, start := false } (wordsOf s)

#guard (["INSERT INTO p.l.a SELECT 1; ALTER TABLE `p.m.t` ADD CONSTRAINT IF NOT EXISTS Fk FOREIGN KEY (a, `b`) REFERENCES p.m.u (x, y) NOT ENFORCED, ADD PRIMARY KEY (a) NOT ENFORCED",
      "CREATE TABLE IF NOT EXISTS p.m.t (a STRUCT<x INT64, y ARRAY<STRUCT<z INT64, w INT64>>> NOT NULL, b INT64 DEFAULT (CASE WHEN 1 < 2 THEN 3 ELSE 4 END), c INT64 PRIMARY KEY NOT ENFORCED, d NUMERIC(5, 2) CONSTRAINT Fk REFERENCES p.m.u (x) NOT ENFORCED)",
      "ALTER TABLE p.m.t ADD COLUMN IF NOT EXISTS e INT64 REFERENCES p.m.u(x) NOT ENFORCED"].map fun s => (keysIn {} (wordsOf s)).map (·.2)) =
    [[⟨some "fk", ["a", "b"], some ("p.m.u", ["x", "y"])⟩, ⟨none, ["a"], none⟩], [⟨none, ["c"], none⟩, ⟨some "fk", ["d"], some ("p.m.u", ["x"])⟩], [⟨some "", ["e"], some ("p.m.u", ["x"])⟩]]

/-- 意味: 文の初めの語の並びが、`LIKE`、`COPY`、`CLONE` でテーブルを作る文なら、作るテーブルと、元のテーブル。 -/
def copiedAt? (ws : List Word) : Option (String × String) := do
  let x ← (createdAt? ws).bind pathAt
  let y ← (["like", "copy", "clone"].findSome? fun k => afterWords [k] x.2).bind pathAt
  some (x.1, y.1)

/-- 意味: 語の並びの中の文が、`LIKE`、`COPY`、`CLONE` で作るテーブルと、元のテーブル。`start` は、文の初めにいるか。 -/
def copiesIn : (start : Bool) → List Word → List (String × String)
  | _, [] => []
  | start, w :: ws => (if start then (copiedAt? (w :: ws)).toList else []) ++ copiesIn w.opens ws

/-- 意味: `c` で分けた部分の並びが、どれも 1 つの文字列の定数なら、その値の並び。 -/
def textsApart (c : Char) (ps : List GoogleSql.Lex.Piece) : Option (List (List Char)) :=
  ((ps.splitOnP (·.is c)).filter (!·.isEmpty)).mapM fun
    | [p] => if p.kind == .text && !(p.before.map Char.toUpper).contains 'B' then p.value? else none
    | _ => none

/-- 意味: `FORMAT` の結果。形の文字列は `%s` と `%%` だけを含み、`%s` は `args` と同じ数である。ほかなら「なし」。 -/
def formatted : (format : List Char) → (args : List (List Char)) → Option (List Char)
  | '%' :: 's' :: r, a :: args => (formatted r args).map (a ++ ·)
  | '%' :: '%' :: r, args => (formatted r args).map ('%' :: ·)
  | '%' :: _, _ => none
  | c :: r, args => (formatted r args).map (c :: ·)
  | [], args => if args.isEmpty then some [] else none

/-- 意味: 文字列の定数だけから、`||`、`CONCAT`、`FORMAT` のどれか 1 種類で作る式の値。1 つの定数も含む。ほかの式なら「なし」。 -/
def constantText (ps : List GoogleSql.Lex.Piece) : Option String :=
  let args := if (ps.drop 1).head?.any (·.is '(') && ps.getLast?.any (·.is ')') then textsApart ',' (ps.drop 2).dropLast else none
  (match ps.head?.map GoogleSql.Lex.Piece.upper, args with
    | some "CONCAT", some ts => some ts.flatten
    | some "FORMAT", some (t :: ts) => formatted t ts
    | _, _ => (textsApart '|' ps).map List.flatten).map String.ofList

/-- 意味: 語の並びの先頭の文が、消したテーブルを戻す `UNDROP TABLE` なら、そのテーブルの名前。 -/
def undroppedAt? (ws : List Word) : Option String := do
  let r ← afterWords ["undrop", "table"] ws
  (pathAt ((afterWords ["if", "not", "exists"] r).getD r)).map (·.1)

/-- 意味: 文の、空白と注釈を除いた部分の並びにある、`EXECUTE IMMEDIATE` のそれぞれが実行する文の値。定数だけから分からなければ「なし」（`constantText`）。 -/
def immediateTexts : List GoogleSql.Lex.Piece → List (Option String)
  | a :: b :: r => (if a.upper == "EXECUTE" && b.upper == "IMMEDIATE" then [constantText (r.takeWhile fun p => !["INTO", "USING"].contains p.upper)] else []) ++ immediateTexts (b :: r)
  | _ => []

/-- 意味: 要素の SQL を読むとき、`EXECUTE IMMEDIATE` の定数の文の中の文を、どの深さまで見るか。どの読み方も、同じ深さを使う。 -/
abbrev immediateDepth : Nat := 3

/-- 意味: 文字列 `s` の文。注釈は除き、`;` で分ける。`depth` は、`EXECUTE IMMEDIATE` の定数の文の中の文も加える深さ。文と、その文の中に書かれた文の組。 -/
def keyStatements : (depth : Nat) → String → List (List GoogleSql.Lex.Piece × List (List Word))
  | depth, s => (((GoogleSql.Lex.lex s.toList).filter (·.kind != .comment)).splitOnP (·.is ';')).map fun ps =>
    let solid := GoogleSql.Lex.solid ps
    (ps, solid.filterMap wordOf :: match depth with
      | 0 => []
      | d + 1 => ((immediateTexts solid).filterMap id).flatMap fun t => (keyStatements d t).flatMap (·.2))

/-- 意味: 文を 1 行に書いたもの。空白の続きは 1 つにする。 -/
def shownStatement (ps : List GoogleSql.Lex.Piece) : String :=
  " ".intercalate (((String.ofList (ps.flatMap (·.chars))).splitToList Char.isWhitespace).filter (· != ""))

/-- A name `dataset.table` stands for the table of the default project; where several projects have one, all of them count.

意味: 文に書かれた名前 `t` が表しうるテーブル。プロジェクトまで書かれていれば、それだけ。`dataset.table` なら、`names`（プロジェクトの作るか書くか読むテーブル）のうち、その名前で終わるもの。 -/
def fullNames (names : List String) (t : String) : List String :=
  if threeParts t then [t] else
    let ps := (Word.name t).parts
    if ps.length = 2 then names.filter fun n => threeParts n && (Word.name n).parts.drop 1 == ps else []

/-- No tool sets a default dataset for the statements it sends, and BigQuery refuses a name without one. So only `SET @@dataset_id` gives such a name a table.

意味: 要素の文の中の名前を読むのに要ること。

* `names` — プロジェクトの作るか書くか読むテーブル
* `defaults` — `SET @@dataset_id` が定数で決めるデータセット。定数でないものか、`@@dataset_project_id` を決める文があれば、空
* `temps` — 文の作る一時テーブルの名前。小文字
* `loose` — データセットかプロジェクトを決める文があり、その値が分からないこと -/
structure KeyNames where
  names : List String
  defaults : List String := []
  temps : List String := []
  loose : Bool := false

/-- 意味: 文の部分の並びが `SET @@dataset_id = …` で始まる所のそれぞれの、定数の値。1 つの文字列の定数でなければ「なし」。 -/
def datasetsSet : List GoogleSql.Lex.Piece → List (Option String)
  | [] => []
  | p :: ps => (match p :: ps with
      | a :: b :: c :: d :: e :: r => if a.upper == "SET" && b.is '@' && c.is '@' && d.upper == "DATASET_ID" && e.is '=' then
          [match r with | [v] => if v.kind == .text then v.value?.map String.ofList else none | _ => none] else []
      | _ => []) ++ datasetsSet ps

/-- 意味: 文の初めの語の並びが、一時テーブルを作る文なら、その名前。 -/
def tempAt? (ws : List Word) : Option String :=
  if (createdAt? ws ["snapshot"]).isSome then none else ((createdAt? ws).bind pathAt).map (·.1.toLower)

/-- 意味: 要素の文が、キーか、キーを引き継ぐテーブルの作り方か、行の期限を書いているか、ここでは読めない文を含みうるなら、その文のすべて。 -/
def Writer.statements (w : Writer) : List (List GoogleSql.Lex.Piece × List (List Word)) :=
  if w.texts.any fun t => let s := t.toLower; ["enforced", "like", "copy", "clone", "immediate", "undrop", "expiration", "call", "procedure", "{{", "{%", "{#"].any fun k => (s.splitOn k).length > 1 then w.texts.flatMap (keyStatements immediateDepth) else []

/-- 意味: 文の並び `ss` の中の名前を読むのに要ること。 -/
def keyNames (names : List String) (ss : List (List GoogleSql.Lex.Piece × List (List Word))) : KeyNames :=
  let sets := ss.flatMap fun s => datasetsSet (GoogleSql.Lex.solid s.1)
  let loose := sets.contains none || ss.any fun s => s.1.any (·.upper == "DATASET_PROJECT_ID")
  { names
    loose, defaults := if loose then [] else (sets.filterMap id).eraseDups
    temps := ss.flatMap fun s => s.2.flatMap fun ws => (suffixes ws).filterMap tempAt? }

/-- 意味: 名前 `t` が、一時テーブルのものであること。 -/
def KeyNames.isTemp (k : KeyNames) (t : String) : Bool := k.temps.contains t.toLower || (Word.name t).parts.head? == some "_session".toList

/-- 意味: 名前 `t` が表しうるテーブル。分からないか、一時テーブルなら、空。 -/
def KeyNames.tables (k : KeyNames) (t : String) : List String :=
  if k.isTemp t then [] else if (Word.name t).parts.length = 1 then (k.defaults.flatMap fun d => fullNames k.names (d ++ "." ++ t)).eraseDups else fullNames k.names t

/-- Before the temporary table is made, and after it is dropped, its name stands for a table of the default dataset (observed 2026-12-26).

意味: 一時テーブルの名前 `t` が、`SET @@dataset_id` のデータセットのテーブルも表しうるなら、そのテーブル。どれか分からなければ、空。 -/
def KeyNames.shadowed? (k : KeyNames) (t : String) : Option (List String) :=
  if !k.temps.contains t.toLower || (Word.name t).parts.length != 1 then none else if k.loose then some [] else
    match (k.defaults.flatMap fun d => fullNames k.names (d ++ "." ++ t)).eraseDups with
    | [] => none
    | ts => some ts

/-- BigQuery has no foreign key to a table of another project.

意味: テーブル `child` の外部キーが指すと書かれた名前 `r` の、表しうるテーブル。プロジェクトが書かれていなければ、`child` のプロジェクトのもの。 -/
def KeyNames.parentsOf (k : KeyNames) (child r : String) : List String :=
  if threeParts r then [r] else
    let project := String.ofList (child.toList.takeWhile (· != '.'))
    match (k.tables r).filter fun p => p.startsWith (project ++ ".") with
    | [] => [if (Word.name r).parts.length = 2 then project ++ "." ++ r else r]
    | ps => ps

/-- 意味: 要素の文 `ss` に書かれたキーと、そのテーブルの、書かれたとおりの名前。`LIKE`、`COPY`、`CLONE` が一時テーブルから引き継ぐものも含む。一時テーブルのキーは、要素のすべての文 `all` から探す。 -/
def KeyNames.keysIn (k : KeyNames) (ss all : List (List GoogleSql.Lex.Piece × List (List Word))) : List (String × GoogleSql.TableKey) :=
  let own := all.flatMap fun s => s.2.flatMap (Adapter.keysIn {})
  (ss.flatMap fun s => s.2.flatMap (Adapter.keysIn {})) ++ (ss.flatMap fun s => s.2.flatMap (copiesIn true)).flatMap fun c =>
    if k.isTemp c.2 then (own.filter fun x => (Word.name x.1).parts.getLast? == (Word.name c.2).parts.getLast?).map fun x => (c.1, x.2) else []

/-- 意味: 前の語が `before` の所から、スクリプトの文が始まりうること。`none` は、`;` の後か、文字列の始まり。 -/
def mayBegin (before : Option Word) : Bool := before.all fun w => w == .sign ':' || ["then", "else", "do", "loop", "repeat", "begin"].any (w.is ·)

/-- **Never too few.** A statement can begin only where `mayBegin` says, `IF` as a statement has a `THEN`, `WHILE` and `FOR` a `DO` before the next `;`. A CASE that is an expression ends with END as well.

意味: 前の語 `before` と後の語 `after` に挟まれた語 `w` が、`END` で終わる部分を始めうること。`.` の後の語は、名前である。 -/
def opens (before : Option Word) (w : Word) (after : List Word) : Bool :=
  before != some (.sign '.') && !before.any (·.is "end") && (w.is "begin" || w.is "case" || mayBegin before &&
    (w.is "loop" || w.is "repeat" || w.is "if" && after.any (·.is "then") || (w.is "while" || w.is "for") && after.any (·.is "do")))

/-- 意味: 1 つの文の語の並びの後の、開いたままの、`END` で終わる部分の数。どの語が部分を始めるかは、`starts` が言う。`d` は、並びの前の数、`before` は、直前の語。 -/
def blocksBy (starts : Option Word → Word → List Word → Bool) : (d : Nat) → (before : Option Word) → List Word → Nat
  | d, _, [] => d
  | d, before, w :: ws => blocksBy starts (if w.is "end" && before != some (.sign '.') then d - 1 else if starts before w ws then d + 1 else d) (some w) ws

/-- 意味: `opens` の言う語が部分を始めるとした、`blocksBy`。多く数えることはあっても、少なく数えることは無い（`openBlocks_most`。`BEGIN TRANSACTION` も数える）。 -/
abbrev openBlocks : (d : Nat) → (before : Option Word) → List Word → Nat := blocksBy opens

/-- 題名: `END` で終わる部分を本当に始める語が、どれも `opens` の挙げるものなら、`openBlocks` の数える、開いたままの部分の数は、本当の数より少なくない

述べていないこと: BigQuery で部分を始める語が、どれも `opens` の挙げるものであること。`END` が、部分の終わりにだけ書けること（`.` の後の名前を除く）。文と文の間の、手続きの始まりの見つけ方（`bodyStatements`）。

変数:
* `starts` — 部分を本当に始める語
* `ws` — 1 つの文の語の並び。`before`: その直前の語
* `d`、`e` — 並びの前の、本当の数と、数えた数 -/
theorem openBlocks_most {starts : Option Word → Word → List Word → Bool} (h : ∀ b w a, starts b w a = true → opens b w a = true) :
    ∀ (ws : List Word) (before : Option Word) {d e : Nat}, d ≤ e → blocksBy starts d before ws ≤ openBlocks e before ws
  | [], _, _, _, hd => hd
  | w :: ws, before, d, e, hd => by
    refine openBlocks_most h ws (some w) ?_
    split
    · omega
    · cases hs : starts before w ws with
      | true => simp only [h _ _ _ hs, ite_true]; omega
      | false => simp only [Bool.false_eq_true, ite_false]; split <;> omega

/-- 意味: 語の並びのどこかに、手続きを作る `CREATE PROCEDURE` があること。 -/
def makesProcedure (ws : List Word) : Bool :=
  (suffixes ws).any fun r => ([["create", "procedure"], ["create", "or", "replace", "procedure"]].findSome? (afterWords · r)).isSome

/-- 意味: 文の並びのうち、手続きを作る文と、その本体の中の文。`words` は、文の語の並び（定数の `EXECUTE IMMEDIATE` の中の文のものも続く）。`head` は、手続きを作る文を、どう残すか。`d` は、いま居る本体の、開いたままの
部分の数（`openBlocks`）で、0 なら本体の外。 -/
def bodyStatements {α : Type} (words : α → List (List Word)) (head : α → α) : (d : Nat) → List α → List α
  | _, [] => []
  | 0, s :: r => if (words s).any makesProcedure then head s :: bodyStatements words head (openBlocks 0 none (((words s).headD []).dropWhile (!·.is "begin"))) r else bodyStatements words head 0 r
  | d + 1, s :: r => s :: bodyStatements words head (openBlocks (d + 1) none ((words s).headD [])) r

/-- **What a procedure does is done when somebody calls it.** Its body stands in the text of the entry that makes it, which says nothing about when it runs. The body ends where every part that END closes is closed.
Within a statement these parts are counted never too few (`openBlocks_most`), so that a statement behind the procedure can be taken for one of the body. That no statement of a body is left out also rests on
the words that begin such a part and on finding CREATE PROCEDURE, about which there is no theorem.

意味: 要素の文のうち、手続きを作る文と、その本体の中の文（`bodyStatements`）。 -/
def Writer.deferred (w : Writer) : List (List GoogleSql.Lex.Piece × List (List Word)) :=
  if w.texts.any fun t => (t.toLower.splitOn "procedure").length > 1 then w.texts.flatMap fun t => bodyStatements (·.2) id 0 (keyStatements immediateDepth t) else []

-- The statement behind the procedure is not one of its body; a BEGIN TRANSACTION in the body keeps it open.
#guard (["create or replace procedure d.p() begin if a then select 1; end if; select 2; end; select 3", "create procedure d.p() begin begin transaction; select 1; commit transaction; end; select 3",
    "select 1; create procedure d.p(x int64) language python as 'a'; select 3"].map fun t => ({ name := "m", texts := [t] : Writer }.deferred).length) = [4, 5, 1]

/-- 意味: 要素 `entry` の文が作る手続きを、いつか呼ぶものの名前。どの要素が呼ぶかは、調べない。成果物のどの要素の名前でもないので、順序は、いつも分からない（`Precedes`）。 -/
def callerOf (entry : String) : String := "whatever calls a procedure made by " ++ entry

/-- **A call has no place in the order.** So "let it run after the node" helps for an entry, and not for whoever calls a procedure (`callerOf`).

意味: 要素 `name` の動く順を決めれば済むときの、直し方の文 `way`。手続きを呼ぶものなら、その文を手続きから出すこと。 -/
def orderWay (name way : String) : String :=
  if (callerOf "").toList.isPrefixOf name.toList then "take the statement out of the procedure into an entry of its own, whose place in the order can be declared" else way

/-- 意味: 要素の文のうちの `ss` が宣言するキーのうち、テーブルが分かるもの。`names` は、`KeyNames` のもの。 -/
def Writer.keysFound (names : List String) (w : Writer) (ss : List (List GoogleSql.Lex.Piece × List (List Word)) := w.statements) : List (String × GoogleSql.TableKey) :=
  let k := keyNames names w.statements
  (k.keysIn ss w.statements).flatMap fun x => (k.tables x.1).flatMap fun t =>
    match x.2.refers with
    | none => [(t, x.2)]
    | some r => (k.parentsOf t r.1).map fun p => (t, { x.2 with refers := some (p, r.2) })

/-- 意味: 要素の文のうちの `ss` が、`LIKE`、`COPY`、`CLONE` で作るテーブルと、元のテーブル。どちらも分かるもの。 -/
def Writer.copies (names : List String) (w : Writer) (ss : List (List GoogleSql.Lex.Piece × List (List Word)) := w.statements) : List (String × String) :=
  let k := keyNames names w.statements
  ss.flatMap fun s => (s.2.flatMap (copiesIn true)).flatMap fun x => (k.tables x.1).flatMap fun t => (k.tables x.2).map (t, ·)

/-- 意味: 文の部分の並びに、文字列の定数だけからは分からない文を実行する `EXECUTE IMMEDIATE` があること。`depth` は、`keyStatements` のもの。 -/
def computesText : (depth : Nat) → List GoogleSql.Lex.Piece → Bool
  | depth, ps => (immediateTexts (GoogleSql.Lex.solid (ps.filter (·.kind != .comment)))).any fun
    | none => true
    | some t => match depth with
      | 0 => true
      | d + 1 => computesText d (GoogleSql.Lex.lex t.toList)

/-- 意味: 語の並びの先頭の文が、`opts` のどれかに NULL でない値を決めること。 -/
def setsOption (opts : List String) (ws : List Word) : Bool :=
  (suffixes (ws.takeWhile (· != .sign ';'))).any fun
    | w :: .sign '=' :: v :: _ => opts.any (w.is ·) && !v.is "null"
    | _ => false

/-- 意味: 語の並びの先頭の文が、テーブルの行の期限を決める `ALTER TABLE … SET OPTIONS` なら、そのテーブルの名前。 -/
def expiresAt? (ws : List Word) : Option String := do
  let x ← ([["alter", "table", "if", "exists"], ["alter", "table"]].findSome? (afterWords · ws)).bind pathAt
  let r ← afterWords ["set", "options"] x.2
  if setsOption ["partition_expiration_days", "expiration_timestamp"] r then some x.1 else none

/-- A default expiration holds for every table made in the dataset afterwards.

意味: 語の並びの先頭の文が、データセットに、テーブルの期限の既定の値を決めるか、消したデータセットを戻すなら、そのデータセットの名前。 -/
def schemaAt? (ws : List Word) : Option String :=
  ([["create", "schema", "if", "not", "exists"], ["create", "schema"], ["alter", "schema", "if", "exists"], ["alter", "schema"], ["undrop", "schema"]].findSome? (afterWords · ws)).bind fun r =>
    if ws.head?.any (·.is "undrop") || setsOption ["default_partition_expiration_days", "default_table_expiration_days"] r then (pathAt r).map (·.1) else none

/-- 意味: BigQuery の文書にある、システムの手続き。どれも、キーと期限を変えない。 -/
def systemProcedures : List String := ["bq.abort_session", "bq.jobs.cancel", "bq.cancel_index_alteration", "bq.refresh_external_metadata_cache", "bq.refresh_materialized_view", "bq.show_graph_expand_schema"]

/-- 意味: 語の並びの先頭の文が呼ぶ手続きの名前。`systemProcedures` は除く。 -/
def callAt? (ws : List Word) : Option String :=
  match (afterWords ["call"] ws).bind pathAt with
  | some (p, .sign '(' :: _) => if systemProcedures.contains p.toLower then none else some p
  | _ => none

/-- 意味: 要素の文が作る手続きの名前と、本体が SQL かどうか。 -/
def Writer.procedures (w : Writer) : List (String × Bool) :=
  w.statements.flatMap fun s => s.2.flatMap fun ws => (suffixes ws).filterMap fun r =>
    ([["create", "procedure"], ["create", "or", "replace", "procedure"]].findSome? (afterWords · r)).bind fun r =>
      (pathAt ((afterWords ["if", "not", "exists"] r).getD r)).map fun x => (x.1, !ws.any (·.is "language"))

/-- 意味: 手続きの名前 `p` が、`procs`（名前と、本体を読み切れるか）のどれかを表し、表しうるもののすべてを読み切れること。どちらの名前にもデータセットが書かれているときだけ、同じものとみなす。 -/
def seenProcedure (procs : List (String × Bool)) (p : String) : Bool :=
  let xs := procs.filter fun x =>
    let (a, b) := ((x.1.splitOn ".").reverse, (p.splitOn ".").reverse)
    2 ≤ a.length && 2 ≤ b.length && (a.isPrefixOf b || b.isPrefixOf a)
  !xs.isEmpty && xs.all (·.2)

/-- 意味: 2 つの名前が、後ろの部分から比べて、同じものを表しうること。 -/
def namesAlike (a b : String) : Bool :=
  let (x, y) := ((Word.name a).parts.reverse, (Word.name b).parts.reverse)
  x.isPrefixOf y || y.isPrefixOf x

/-- **What is not read is named.** For the keys this rests on a count for each statement: a key read twice would hide one that is not read. No statement is known where that happens.

意味: 要素の文のうち、キーか行の期限について、読み切れないか、ここで読まないもの。`procs` は、プロジェクトの文が作る手続きと、その本体を読み切れるか（`knownProcedures`）。

* 要素の実行するものが、成果物に無い（`Writer.unseen`）
* 文が、定数だけからは分からない（`computesText`）か、書き出す前の Jinja を含むか、`procs` から読み切れると分からない手続き（`seenProcedure`）を呼ぶ
* `NOT ENFORCED` が、テーブルの分かるキーより多く書かれている
* 一時テーブルの名前に書かれているが、`SET @@dataset_id` のデータセットのテーブルでもありうる
* `LIKE`、`COPY`、`CLONE` の元が、`made`（プロジェクトの作るか書くテーブル）のどれとも分からない。または、消したテーブルを `UNDROP` で戻す。作るテーブルを挙げる
* テーブルの行の期限を決める（`expiresAt?`）。または、`made` のテーブルのあるデータセットに、期限の既定の値を決めるか、そのデータセットを `UNDROP` で戻す（`schemaAt?`） -/
def Writer.keysUnread (names made : List String) (w : Writer) (procs : List (String × Bool) := []) : List UnreadStatement :=
  let ss := w.statements
  let k := keyNames names ss
  let named (u : GoogleSql.Unread) (n : String) : Option (GoogleSql.Unread × List String) :=
    let ts := k.tables n
    if k.isTemp n || (ts.isEmpty && (Word.name n).parts.length != 1) then none else some (if ts.isEmpty then .text else u, ts)
  let entry (u : GoogleSql.Unread) : UnreadStatement := { entry := w.name, always := w.first || w.last, kind := u }
  (w.unseen.map fun x => { entry .hidden with statement := x }) ++ ss.flatMap fun s =>
    let keys := s.2.flatMap (keysIn {})
    let copies := s.2.flatMap (copiesIn true)
    let read := keys.filter fun x => k.isTemp x.1 || !(k.tables x.1).isEmpty
    let text := String.ofList (s.1.flatMap (·.chars))
    let jinja := ["{{", "{%", "{#"].any fun x => (text.splitOn x).length > 1
    -- BigQuery takes no key without NOT ENFORCED, so that these words count the keys
    let written := (s.2.flatMap suffixes).filter fun ws => (afterWords ["not", "enforced"] ws).isSome
    let calls := s.2.any fun ws => (suffixes ws).any fun r => (callAt? r).any fun p => !seenProcedure procs p
    ((if read.length < written.length || jinja || calls || computesText immediateDepth s.1 then [(GoogleSql.Unread.text, [])] else []) ++
      ((keys.map (·.1) ++ copies.map (·.1)).filterMap fun n => (k.shadowed? n).map fun ts => (if ts.isEmpty then GoogleSql.Unread.text else .key, ts)) ++
      (copies.filterMap fun x =>
        let from? := k.tables x.2
        let seen := k.isTemp x.2 && !(ss.any fun s => s.2.any fun ws => (copiesIn true ws).any fun c => (Word.name c.1).parts.getLast? == (Word.name x.2).parts.getLast?)
        if seen || (!from?.isEmpty && from?.all made.contains && !(k.tables x.1).isEmpty) then none else named .taken x.1) ++
      (s.2.flatMap suffixes).flatMap fun ws => ((undroppedAt? ws).bind (named .taken)).toList ++ ((expiresAt? ws).bind (named .expiry)).toList ++
        ((schemaAt? ws).toList.filterMap fun d => match made.filter fun t => namesAlike d (".".intercalate ((t.splitOn ".").dropLast)) with | [] => none | ts => some (.text, ts))).eraseDups.map fun x => { entry x.1 with statement := shownStatement s.1, tables := x.2 }

/-- A statement in the body can belong to an entry of the closure, which the premises do not name. So a call of such a procedure is named itself.

意味: `writers` の文が作る手続きの名前と、本体を読み切れるか。同じ要素のどれかの文が読み切れないか（`Writer.keysUnread`）、ほかの手続きを呼ぶなら、読み切れないとする。 -/
def knownProcedures (names made : List String) (writers : List Writer) : List (String × Bool) :=
  writers.flatMap fun w => match w.procedures with
    | [] => []
    | ps => let read := (w.keysUnread names made).isEmpty; ps.map fun x => (x.1, x.2 && read)

#guard ["CREATE TABLE p.m.t (a INT64 PRIMARY KEY NOT ENFORCED)", "EXECUTE IMMEDIATE 'ALTER TABLE p.m.t ADD PRIMARY KEY (a) NOT\\n ENFORCED'", "SET @@dataset_id = 'm'; ALTER TABLE t ADD PRIMARY KEY (a) NOT ENFORCED",
    "ALTER TABLE `M.t` ADD PRIMARY KEY (a) NOT ENFORCED", "EXECUTE IMMEDIATE FORMAT('ALTER TABLE `%s` ADD PRIMARY KEY (a) NOT %s', 'p.m.t', \"\"\"ENFORCED\"\"\")", "EXECUTE IMMEDIATE CONCAT('ALTER TABLE p.m.t ', 'ADD PRIMARY KEY (a) NOT \\x45NFORCED')",
    "EXECUTE IMMEDIATE 'ALTER TABLE p.m.t ADD PRIMARY KEY (a) NOT EN' || 'FORCED'"].all fun t => let w := { name := "x", texts := [t] : Writer }; w.keysFound ["p.m.t"] == [("p.m.t", ⟨none, ["a"], none⟩)] && w.keysUnread ["p.m.t"] [] == []

#guard { name := "x", texts := ["ALTER TABLE m.t ADD FOREIGN KEY (a) REFERENCES m.u (b) NOT ENFORCED"] : Writer }.keysFound ["p.m.t", "p.m.u", "q.m.t", "q.m.u"] ==
  ["p", "q"].map fun p => (p ++ ".m.t", ⟨some "", ["a"], some (p ++ ".m.u", ["b"])⟩)

#guard ["EXECUTE  IMMEDIATE 'ALTER TABLE p.m.' || x || ' ADD PRIMARY KEY (a) NOT ENFORCED'", "EXECUTE IMMEDIATE (SELECT s FROM p.m.x)", "EXECUTE IMMEDIATE 'EXECUTE IMMEDIATE v'", "ALTER TABLE x.t ADD PRIMARY KEY (a) NOT ENFORCED", "ALTER TABLE t ADD PRIMARY KEY (a) NOT ENFORCED",
    "{{ add_primary_key(ref('t'), ['id']) }}", "SET @@dataset_id = 'm'; ALTER TABLE t ADD PRIMARY KEY (a) NOT ENFORCED; CREATE TEMP TABLE t (a INT64)", "CREATE TABLE m.t LIKE p.raw.u", "UNDROP TABLE p.m.t", "SET @@dataset_id = CONCAT('m', ''); CREATE TABLE t COPY p.m.t",
    "ALTER TABLE p.m.t SET OPTIONS (partition_expiration_days = 1)", "CREATE TEMP TABLE t (a INT64); ALTER TABLE t ADD PRIMARY KEY (a) NOT ENFORCED", "SELECT 1 -- NOT ENFORCED", "CREATE TEMP TABLE t (a INT64 PRIMARY KEY NOT ENFORCED)", "EXECUTE IMMEDIATE 'SELECT 1' INTO x"].map
      (fun t => ({ name := "x", texts := [t] : Writer }.keysUnread ["p.m.t"] ["p.m.t"]).map fun x => (x.kind, x.tables)) =
  [[(.text, [])], [(.text, [])], [(.text, [])], [(.text, [])], [(.text, [])], [(.text, [])], [(.key, ["p.m.t"])], [(.taken, ["p.m.t"])], [(.taken, ["p.m.t"])], [(.text, [])], [(.expiry, ["p.m.t"])], [], [], [], []]

#guard ["CALL p.m.f(1)", "CALL m.g()", "CALL BQ.JOBS.CANCEL('x')", "CALL bq.f()", "CALL x.h()", "CALL m.k()", "CREATE SCHEMA IF NOT EXISTS m OPTIONS (default_partition_expiration_days = 3)", "ALTER SCHEMA `p.m` SET OPTIONS (default_table_expiration_days = NULL)", "ALTER SCHEMA p.n SET OPTIONS (default_table_expiration_days = 3)",
    "UNDROP SCHEMA p.m", "ALTER TABLE p.m.t SET OPTIONS (partition_expiration_days = NULL)"].map (fun t => ({ name := "x", texts := [t] : Writer }.keysUnread ["p.m.t"] ["p.m.t"]
      (knownProcedures ["p.m.t"] ["p.m.t"] (["CREATE OR REPLACE PROCEDURE `p.m.f`(a INT64) BEGIN SELECT 1; END; CREATE PROCEDURE p.m.g() LANGUAGE PYTHON AS 'x'; CREATE PROCEDURE h() BEGIN SELECT 1; END",
        "CREATE PROCEDURE p.m.k(v STRING) BEGIN EXECUTE IMMEDIATE v; END"].map fun s => { name := "y", texts := [s] }))).map fun x => (x.kind, x.tables)) =
  [[], [(.text, [])], [], [(.text, [])], [(.text, [])], [(.text, [])], [(.text, ["p.m.t"])], [], [], [(.text, ["p.m.t"])], []]

/-- 意味: `keys`（要素、テーブル、キーの組）に、`copies`（要素、作るテーブル、元のテーブルの組）が引き継ぐキーを加えたもの。`n` 回まで続けてたどる。 -/
def handedOn (copies : List (String × String × String)) : (n : Nat) → List (String × String × GoogleSql.TableKey) → List (String × String × GoogleSql.TableKey)
  | 0, keys => keys
  | n + 1, keys =>
    let next := (keys ++ copies.flatMap fun c => (keys.filter (·.2.1 == c.2.2)).map fun k => (c.1, c.2.1, k.2.2)).eraseDups
    if next.length = keys.length then keys else handedOn copies n next

/-- 意味: `writers` のどれかの文か、`nodes` のどれかの契約が宣言するキー。要素の名前、テーブル、キーの組。`LIKE`、`COPY`、`CLONE` が引き継ぐものも含む。手続きの本体の宣言は、手続きを作る要素のほかに、呼ぶもの（`callerOf`）の宣言としても挙げる。`names` は、`KeyNames` のもの。 -/
def declaredKeys (names : List String) (writers : List Writer) (nodes : List RawNode) : List (String × String × GoogleSql.TableKey) :=
  let copies := (writers.flatMap fun w => (w.copies names).map (w.name, ·) ++ (w.copies names w.deferred).map (callerOf w.name, ·)).eraseDups
  handedOn copies copies.length ((writers.flatMap fun w => (w.keysFound names).map (w.name, ·) ++ (w.keysFound names w.deferred).map (callerOf w.name, ·)) ++ nodes.flatMap fun n =>
    (n.keys.flatMap (keysOfText n.name) ++ n.foreign.map fun k => (n.name, (⟨some "", k.columns, some (k.to, k.refers)⟩ : GoogleSql.TableKey))).map (n.name, ·)).eraseDups

#guard ["CREATE TEMP TABLE u (a INT64); ALTER TABLE u ADD PRIMARY KEY (a) NOT ENFORCED; CREATE OR REPLACE TABLE p.m.t LIKE u", "CREATE SNAPSHOT TABLE IF NOT EXISTS p.m.t CLONE p.m.u; ALTER TABLE p.m.u ADD PRIMARY KEY (a) NOT ENFORCED"].map
    (fun s => let w := { name := "x", texts := [s] : Writer }; (declaredKeys ["p.m.t", "p.m.u"] [w] []).contains ("x", "p.m.t", ⟨none, ["a"], none⟩) && w.keysUnread ["p.m.t", "p.m.u"] ["p.m.t", "p.m.u"] == []) = [true, true]

/-- An incremental node can keep the table of the node it refers to, and what an operation does is not looked at here: the key is taken as still there then, and the rows are checked.

意味: ノード `m` が、どの実行でも、自分のテーブルを作り直すこと。 -/
def RawNode.remakes (m : RawNode) : Bool := m.kind == .table && m.external.isNone && m.sentFor.isNone

/-- 意味: ノード `n` とその前後の文が書くテーブルに、`keys` のどれかの外部キーがあるとき、それが指すテーブルのうち、`nodes` のどれも作らないもの。ビューと、プログラムが作るテーブルには、確認を置かないので、無い。 -/
def RawNode.refersOutside (n : RawNode) (keys : List (String × GoogleSql.TableKey)) (nodes : List RawNode) : List String :=
  if n.kind.computed || n.external.isSome || n.kind == .operation then [] else
    (keys.filterMap fun k => if k.1 == n.name || n.beside.contains k.1 then k.2.refers.map (·.1) else none).eraseDups.filter fun p =>
      threeParts p && !nodes.any fun m => m.name.toLower == p.toLower

/-! ### The statements around a view

What a view shows is computed where it is read; the statements sent before and after its creation run once. The statements that write a table therefore become **a node of their own**
beside the view, and are treated there exactly like those of a table: the node stands for a table with one row that no project has and no query reads. The view depends on it, so that every
closure with the view has the statements too. This order is the real one for what is sent before the view is made. What is sent afterwards comes earlier than in the run, which nobody can tell: the
statements do not name the view, and a view, or a node, that reads the table they write is refused (`Translate.besideFault?`). -/

/-- 意味: ジョブの、本体の文のほかの SQL が、`project.dataset.table` の形の名前のテーブルを書くこと。 -/
def writesTable (job : List Piece) : Bool := job.any fun
  | .sql .library _ | .main => false
  | .sql _ text => (writtenIn true (wordsOf text)).any (threeParts ·.1)

/-- 意味: 別のノードに移すと意味の変わりうる文にある語。同じジョブに一時関数があるビューは作れず、トランザクションは、ビューの作成にもかかる。何を実行するか分からない文も含む。 -/
def boundWords : List String := ["function", "procedure", "execute", "call", "transaction", "commit", "rollback", "return"]

/-- 意味: 名前の最後の部分である語 `w` の前に書かれた、データセットの名前。書かれていないか、分からなければ「なし」。`before` は、`w` の前の語を、近い順に並べたもの。 -/
def datasetAt (before : List Word) (w : Word) : Option (List Char) :=
  match w.parts.reverse with
  | _ :: d :: _ => some d
  | _ => match before with
    | .sign '.' :: d :: _ => if d.hides then none else d.parts.getLast?
    | _ => none

/-- 意味: 近い順に並べた、名前の前の語から、続く 1 語の名前が、列か変数だと分かること。文が対象として挙げる名前の前には、どれも来ない語である。ここに無い語の後では、分からないとする。 -/
def valueBefore : List Word → Bool
  | .word s :: _ => ["select", "distinct", "where", "and", "or", "not", "by", "having", "when", "as"].contains s.toLower
  | .sign c :: _ => [',', '(', '=', '<', '+', '*', '/'].contains c
  | _ => false

/-- **The view is named, or it may be.** A dataset that is written has to be that of the view; a name without one is that of a column where only a column can stand.

意味: 近い順に並べた前の語 `before` の後の語 `w` が、ビューの名前 `v` でありうること。 -/
def mayName (v : String) (before : List Word) (w : Word) : Bool :=
  let ps := (Word.name v).parts.reverse
  w.mayEnd (ps.headD []) && (w.hides || match datasetAt before w with
    | some d => (ps.drop 1).head?.all (· == d)
    | none => !valueBefore before)

/-- 意味: 語の並びのどれかの語が、その前の語（近い順）と後の語とともに、`f` を満たすこと。 -/
def anyPlace (f : List Word → Word → List Word → Bool) : List Word → List Word → Bool
  | _, [] => false
  | before, w :: ws => f before w ws || anyPlace f (w :: before) ws

/-- 意味: SQL の文字列が、`GRANT`、`REVOKE`、`ALTER VIEW` で始まる文だけからなること。どれも、テーブルの行を読まず、変えない。 -/
def grantsOnly (text : String) : Bool :=
  let stmts := ((wordsOf text).splitOnP (· == .sign ';')).filter (!·.isEmpty)
  !stmts.isEmpty && stmts.all fun
    | a :: b :: _ => a.is "grant" || a.is "revoke" || (a.is "alter" && b.is "view")
    | _ => false

/-- 意味: テーブルを書くジョブの部分のうち、ビューとともに残るもの。ビューを作る文と、権限と設定だけの部分（`grantsOnly`）。 -/
def Piece.stays : Piece → Bool
  | .main => true
  | .sql .library _ => false
  | .sql _ text => grantsOnly text

/-- 意味: ビュー `n` の前後の文のうち、テーブルを書くジョブを、ビューとは別に実行するものとして読めること。同じジョブのビューの作成にかかる文（`boundWords`、システム変数）が無く、ビューから離す部分は、ビュー自身を名前で挙げない。 -/
def RawNode.sendsApart (n : RawNode) : Bool :=
  [RunPath.create, .refresh, .incremental].all fun path => ((n.runs.on path).filter writesTable).all fun job => job.all fun
    | .sql r text => !hasSystem text.toList && (wordsOf text).all (fun w => !boundWords.any (w.is ·)) &&
        ((Piece.sql r text).stays || !anyPlace (fun before w _ => (n.name :: n.aliases).any (mayName · before w)) [] (wordsOf text))
    | .main => true
where
  hasSystem : List Char → Bool
    | '@' :: '@' :: _ => true
    | _ :: cs => hasSystem cs
    | [] => false

/-- 意味: ジョブの並びのうち、ビューのノードに残るもの。テーブルを書くジョブでは、`Piece.stays` の部分だけが残る。 -/
def viewJobs (jobs : List (List Piece)) : List (List Piece) :=
  (jobs.map fun j => if writesTable j then j.filter (·.stays) else j).filter (!·.isEmpty)

/-- 意味: ジョブの並びのうち、文だけのノードに移るもの。テーブルを書くジョブからは、ビューとともに残る部分を除く。関数を定義する SQL のジョブは、そのまま。ビューを作るほかのジョブでは、作る文だけがある。 -/
def sentJobs (jobs : List (List Piece)) : List (List Piece) :=
  (jobs.map fun j => if writesTable j then j.filter fun p => p == .main || !p.stays else if j.all (fun | .sql .library _ => true | _ => false) then j else j.filter (· == .main)).filter (!·.isEmpty)

/-- 意味: ジョブの並びの変え方を、どの実行の種類にも行ったもの。 -/
def Runs.each (f : List (List Piece) → List (List Piece)) (r : Runs) : Runs := ⟨f r.create, f r.refresh, f r.incremental⟩

/-- 意味: ビュー `v` の前後の文だけを持つノードの名前。BigQuery のテーブルの名前には使えない文字を含むので、どのテーブルの名前でもない。 -/
def sentName (v : String) : String := v ++ " (statements)"

/-- 意味: 名前が、ビューの前後の文だけを持つノードの名前（`sentName`）の形であること。 -/
def isSentName (n : String) : Bool := n.endsWith " (statements)"

/-- 意味: ノードの名前の並びを、人に示す形にしたもの。ビューの前後の文だけのノードは、ビューの名前で示し、同じ名前は 1 度だけ挙げる。 -/
def shownNames (ns : List String) : List String :=
  (ns.map fun n => if isSentName n then String.ofList (n.toList.take (n.length - " (statements)".length)) else n).eraseDups

/-- 意味: ビューの前後の文だけのノードの名前 `t` を対象に指定したときに、断る文。 -/
def sentTarget (t : String) : String := "target " ++ t ++ " stands for the statements that are sent before and after a view, and is no table or view: name the view"

/-- 意味: ノード `n` を、前後の文が書くほかのテーブルがあるビューなら、文だけのノードと、それに依存するビューとの 2 つにしたもの。ほかのノードと、対応範囲の外にあるビューは、そのまま。
`deps` は、ビューの宣言された依存先。 -/
def RawNode.apart (deps : List String) (n : RawNode) : List RawNode :=
  if !n.kind.computed || n.beside.isEmpty || !n.unsupported.isEmpty then [n] else
    [{ name := sentName n.name, kind := .table, aliases := [], declaredDeps := n.declaredDeps, compiledSql := some "SELECT 1 AS sent", relation := "`" ++ sentName n.name ++ "`"
       runs := n.runs.each sentJobs, standing := n.standing, beside := n.beside, shared := n.shared, unlike := n.unlike, unseen := n.unseen, sharedBy := n.sharedBy.map fun x => (x.1, x.2.filter (· != n.name))
       sentFor := some n.name, declaredUnsupported := n.declaredUnsupported ++ n.updateUnsupported },
     { n with runs := n.runs.each viewJobs, beside := [], shared := [], unlike := [], unseen := [], sharedBy := []
              declaredDeps := deps ++ [sentName n.name] }]

/-- 題名: ビューの前後の文がほかのテーブルを書くとき、ノードは、もとのままか、その文だけを持つノードか、ビューである。前者は、もとのノードが書くテーブルと、その調べた結果を引き継ぎ、後者は、名前、種別、SQL が同じで、ほかのテーブルを書かない

変数:
* `deps` — ビューの宣言された依存先
* `m` — もとのノード。例: `post_hook` でログに書くビュー
* `n` — 分けてできたノードの 1 つ -/
theorem apart_cases {deps : List String} {m n : RawNode} (h : n ∈ m.apart deps) : n = m ∨ (m.kind.computed = true ∧ n.sentFor = some m.name ∧ n.kind = .table ∧ n.runs = m.runs.each sentJobs ∧
      n.beside = m.beside ∧ n.shared = m.shared ∧ n.unlike = m.unlike ∧ n.unseen = m.unseen) ∨
    (m.kind.computed = true ∧ n.sentFor = m.sentFor ∧ n.name = m.name ∧ n.kind = m.kind ∧ n.compiledSql = m.compiledSql ∧ n.incremental = m.incremental ∧ n.runs = m.runs.each viewJobs ∧ n.beside = [] ∧
      n.unsupported = m.unsupported) := by
  unfold RawNode.apart at h
  split at h
  · exact .inl (List.mem_singleton.1 h)
  · rename_i hc
    have hc : m.kind.computed = true := by cases e : m.kind.computed <;> simp_all
    rcases List.mem_cons.1 h with rfl | h
    · exact .inr (.inl ⟨hc, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    · cases List.mem_singleton.1 h
      exact .inr (.inr ⟨hc, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

/-- 意味: 2 つに分けても、前後の文が書くほかのテーブルは増えないこと。 -/
theorem apart_beside {deps : List String} {m n : RawNode} (h : n ∈ m.apart deps) {t : String} (ht : t ∈ n.beside) : t ∈ m.beside := by
  rcases apart_cases h with rfl | h1 | h1
  · exact ht
  · rw [h1.2.2.2.2.1] at ht; exact ht
  · rw [h1.2.2.2.2.2.2.2.1] at ht; cases ht

/-- 意味: ノードの前後の文が、ノードのテーブルのほかに書くテーブルと、その前の内容が要るかどうか。どの実行の種類でも、作り直してから書くものは、要らない。 -/
def RawNode.writesBeside (n : RawNode) : List (String × Bool) :=
  if n.runs.onlyMain || n.kind == .operation || !supportedNodeKind n.kind || (n.kind.computed && !n.sendsApart) then [] else
  let runs := [RunPath.create, .refresh, .incremental].map n.writesOn
  (runs.flatten.map (·.1)).eraseDups.map fun t => (t, runs.any fun ws => (ws.find? (·.1 == t)).any (!·.2))

/-! ### Does the text of another entry write a table?

Nothing is looked for that would write. **Every place that can name the table counts as a write, unless what stands before it shows that the table is only read there** (or that the name is one of a column):
a kind of statement that is not thought of here, or one inside a loop, a branch or the body of a procedure, is then counted and not missed. What a text does without naming the table is another matter
(`Writer.unclear`). Only the last part of a name and the dataset, where it is written, are compared: a script can set the project and the dataset of the shorter names (`SET @@dataset_id`). -/

/-- 意味: 近い順に並べた語から、名前の前のほうの部分（`p.log.` や、`-` を含むプロジェクトの名前）を除いた残り。 -/
def beforePath : List Word → List Word
  | .sign '.' :: .word _ :: r | .sign '.' :: .name _ :: r | .sign '-' :: .word _ :: r => beforePath r
  | r => r

/-- 意味: 後ろに書いた名前が、読むテーブルか、外部キーの指すテーブルか、列や変数の名前だと分かる語。外部キーを宣言する文は、指すテーブルを変えない。 -/
def readingWords : List String :=
  ["from", "join", "using", "like", "copy", "clone", "select", "distinct", "where", "and", "or", "not", "by", "having", "qualify", "case", "when", "then", "else", "end", "in", "as", "with", "set", "references"]

/-- **A statement names the table it changes after a keyword, or after a hint** (`UPDATE @{…} t`, `UPDATE @5 t`). So nothing that follows another sign is such a name, and no list of operators is needed.
After an identifier there is an alias. What is an identifier and no keyword is told by its place: it is quoted, or it stands after a `.`, a `,` or SELECT.

`-` may belong to the name of a project written without quotes (`my-1.d.t`); it is an operator where a sign stands before it.

意味: 近い順に並べた、名前の前の語から、続く名前が、読むテーブルか、列や変数か、別名だと分かること。記号の後（ヒントの終わりの `}`、文の終わりの `;`、Jinja の始まりの `{` と `%`、名前の途中でありうる `.` と `-` を除く）と、
別の名前の後が、そうである。

例: `a > audit`、`x || audit`、`f(x) audit`、`FROM p.d.t audit`、`SELECT x audit` の `audit` では真。`SELECT 1 - audit` では、分からないので偽。 -/
def readingBefore : List Word → Bool
  | .word s :: r => (readingWords.contains s.toLower && !(s.toLower == "from" && match r with | w :: v :: _ => w.is "delete" || w == .sign '}' || v == .sign '@' | w :: _ => w.is "delete" | [] => false)) ||
      match r with | w :: _ => w == .sign '.' || w == .sign ',' || w.is "select" | [] => false
  | .sign '-' :: r => match r with | .sign c :: _ => !['}', ';', '.', '{', '%'].contains c | _ => false
  | .sign c :: _ => !['}', ';', '.', '{', '%'].contains c
  | .name _ :: _ => true
  | _ => false

/-- **The one form that changes no row and brings none.** With AS, CLONE or COPY, and as an external table, the statement makes a table with rows where there is none; so do LIKE and AS together.

意味: 名前の前の語 `before`（近い順）と後の語 `after` から、`CREATE TABLE IF NOT EXISTS` の文で、名前のすぐ後に列の一覧があり、どこにも `AS`、`CLONE`、`COPY` が無いものだと分かること。もう在るテーブルの行を変えず、
無いときに作るテーブルは空である。外部テーブルを作る文と、列の一覧の無い `LIKE` の文は、数えない。 -/
def keepsRows (before after : List Word) : Bool := match beforePath before with
  | e :: n :: i :: t :: c :: _ => e.is "exists" && n.is "not" && i.is "if" && t.is "table" && (c.is "create" || c.is "temp" || c.is "temporary") && after.head? == some (.sign '(') &&
      !(after.takeWhile (· != .sign ';')).any fun w => w.is "as" || w.is "clone" || w.is "copy"
  | _ => false

/-- 意味: ここに書いた名前のものは、読まれるだけか、列や変数であるか、行を変えない文のものであると、前の語と後の語から分かること。`before` は、前の語を、近い順に並べたもの、`after` は後の語。`DELETE FROM` の後は、
そうでない。後に `.` が続く名前は、列か、もっと長い名前の途中である。権限の文の `ON TABLE` の後と、列の一覧だけで作る `CREATE TABLE IF NOT EXISTS` の後（`keepsRows`）は、在るテーブルの行を変えず、行を加えない。 -/
def onlyRead (before after : List Word) : Bool := after.head? == some (.sign '.') || keepsRows before after || match beforePath before with
  | .word t :: .word o :: r => t.toLower == "table" && o.toLower == "on" || readingBefore (.word t :: .word o :: r)
  | r => readingBefore r

/-- 意味: 語 `w` が、データセット `d` のテーブル `t` の名前の終わりでありえて、読まれるだけとは分からないこと。 -/
def mayChange (d t : List Char) (before : List Word) (w : Word) (after : List Word) : Bool :=
  w.mayEnd t && (w.hides || (datasetAt before w).all (· == d)) && !onlyRead before after

/-- 意味: 語 `w` が `SCHEMA` で、データセット `d` を、中のテーブルごと変える文の一部でありうること。データセットを作る文、設定を変える文、権限を与える文と、CASCADE の無い DROP SCHEMA は、
中のテーブルを変えない。 -/
def mayChangeAll (d : List Char) (before : List Word) (w : Word) (after : List Word) : Bool :=
  w.is "schema" && !(match before with | v :: _ => v.is "create" || v.is "alter" || v.is "on" || (v.is "drop" && !(after.takeWhile (· != .sign ';')).any (·.is "cascade")) | [] => false) &&
    match pathAt (after.dropWhile fun v => v.is "if" || v.is "not" || v.is "exists") with
    | some (n, _) => (Word.name n).mayEnd d
    | none => true

/-- 意味: 語の並び `ws` のどこかで、テーブル `w` に書きうること（`Writer.writes`）。 -/
abbrev writesIn (w : String) (ws : List Word) : Bool :=
  let ps := (Word.name w).parts.reverse
  let t := ps.headD []
  let d := (ps.drop 1).headD []
  anyPlace (fun before v after => mayChange d t before v after || mayChangeAll d before v after) [] ws

/-- 意味: SQL の文字の並びの中の `EXECUTE IMMEDIATE` が実行する、定数だけからできた文。 -/
def immediateIn (cs : List Char) : List String := ((GoogleSql.Lex.solid (GoogleSql.Lex.lex cs)).splitOnP (·.is ';')).flatMap fun ps => (immediateTexts ps).filterMap id

/-- 意味: 文字列の並び `ts` と、その中の `EXECUTE IMMEDIATE` が実行する、定数だけからできた文（`immediateIn`）。`depth` は、その文の中の `EXECUTE IMMEDIATE` も見る深さ。 -/
def withImmediate : (depth : Nat) → List String → List String
  | 0, ts => ts
  | d + 1, ts => ts ++ match ts.flatMap fun t => immediateIn t.toList with
    | [] => []
    | us => withImmediate d us

theorem withImmediate_all : ∀ {d : Nat} {ts : List String}, ts ⊆ withImmediate d ts
  | 0, _ => fun _ h => h
  | _ + 1, _ => List.subset_append_left _ _

/-- 意味: 要素の送る SQL の文字列と、その中の定数の `EXECUTE IMMEDIATE` が実行する文。 -/
def Writer.runs (x : Writer) : List String := withImmediate immediateDepth x.texts

/-- 意味: 要素の SQL の文字列のどこかに、テーブル `w` の名前でありうるものがあり、そこで読まれるだけとは分からないこと。名前は、大文字と小文字、書かれたプロジェクトを区別しない。データセットを省いた名前も
数える。そのデータセットを、中のテーブルごと変えうる文も、定数だけからできた `EXECUTE IMMEDIATE` の文の中の名前も数える（`Writer.runs`）。ほかの、文字列から見つけられない書き込みは、`Writer.unclear` が述べる。 -/
def Writer.writes (x : Writer) (w : String) : Bool := x.runs.any fun text => writesIn w (wordsOf text)

/-- 意味: 注釈を除いた部分の並びを、文字列に戻したもの。どの 2 つの部分の間にも、空白を入れる。続けて書くと、別の語や注釈の始まりになりうるからである（`-` と `-`）。 -/
def spelled : List GoogleSql.Lex.Piece → List Char
  | a :: b :: r => a.chars ++ ' ' :: spelled (b :: r)
  | [a] => a.chars
  | [] => []

/-- 意味: 要素の文が作る手続きを呼ぶものが、送りうる SQL（`Writer.deferred`）。 -/
def Writer.called (x : Writer) : Writer := { name := callerOf x.name, texts := x.deferred.map fun s => String.ofList (spelled s.1) }

/-- 意味: 要素 `writers` の作る手続きを、だれかが呼んで行うもの（`Writer.called`）のうち、文のあるもの。 -/
def callersIn (writers : List Writer) : List Writer := (writers.map (·.called)).filter (!·.texts.isEmpty)

/-- **Whoever may send a statement.** A procedure is called by nobody knows whom, so its calls stand in no order with a node (`turnOf` answers `unknown`), also where the entry that makes it runs later.

意味: 文を送りうるもののすべて。成果物の要素と、要素の作る手続きを、だれかが呼んで行うもの（`callersIn`）。 -/
def senders (writers : List Writer) : List Writer := writers ++ callersIn writers

theorem anyPlace_some {f : List Word → Word → List Word → Bool} : ∀ {ws before : List Word}, anyPlace f before ws = true → ∃ b, ∃ w ∈ ws, ∃ a, f b w a = true
  | [], _, h => by cases h
  | w :: ws, before, h => by
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact ⟨_, w, List.mem_cons_self, _, h⟩
    · obtain ⟨b, v, hv, a, h⟩ := anyPlace_some h
      exact ⟨b, v, List.mem_cons_of_mem _ hv, a, h⟩

/-- **The words of an entry, split once.** Whether it writes a table is asked for many tables, and a text that does not hold the last part of the name is passed over by one look into a table.

意味: 要素 `name` の送る文字列（`Writer.runs`）のそれぞれの、語の並びと、その語の書く名前の最後の部分と、どの名前でもありうる語か、データセットを変えうる文があること。 -/
structure Split where
  name : String
  texts : List (List Word × Std.HashSet (List Char) × Bool)

/-- 意味: 要素の文字列を、語に分けたもの。 -/
def Writer.split (x : Writer) : Split where
  name := x.name
  texts := x.runs.map fun t => let ws := wordsOf t; (ws, Std.HashSet.ofList (ws.filterMap (·.parts.getLast?)), ws.any fun w => w.hides || w.is "schema")

/-- 意味: 要素の分けてある語が、テーブル `w` に書きうること。`t` は、`w` の最後の部分、`short` は、その `-` より前。 -/
def Split.writesTo (w : String) (t short : List Char) (x : Split) : Bool := x.texts.any fun s => (s.2.2 || anyShard t || s.2.1.contains t || s.2.1.contains short) && writesIn w s.1

/-- 意味: 名前の最後の部分。 -/
def lastPart (w : String) : List Char := (Word.name w).parts.reverse.headD []

/-- 意味: `Writer.writes` と同じことを、分けてある語から答えたもの（`split_writes`）。 -/
abbrev Split.writes (x : Split) (w : String) : Bool := x.writesTo w (lastPart w) ((lastPart w).takeWhile (· != '-'))

theorem split_writes (x : Writer) (w : String) : x.split.writes w = x.writes w := by
  unfold Split.writes Split.writesTo Writer.split Writer.writes lastPart
  rw [List.any_map]
  congr 1
  funext text
  simp only [Function.comp]
  refine Bool.eq_iff_iff.2 ⟨fun h => (Bool.and_eq_true_iff.1 h).2, fun h => Bool.and_eq_true_iff.2 ⟨?_, h⟩⟩
  obtain ⟨b, v, hv, a, h⟩ := anyPlace_some h
  have ends : ∀ {c}, v.parts.getLast? = some c → (Std.HashSet.ofList ((wordsOf text).filterMap (·.parts.getLast?))).contains c = true := fun e => by
    rw [Std.HashSet.contains_ofList]; exact List.contains_iff_mem.2 (List.mem_filterMap.2 ⟨v, hv, e⟩)
  rcases Bool.or_eq_true_iff.1 h with h | h
  · have h := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).1).1
    rcases Bool.or_eq_true_iff.1 h with h | h
    · rcases Bool.or_eq_true_iff.1 h with h | h
      · simp only [Bool.or_eq_true]; exact .inl (.inl (.inl (List.any_eq_true.2 ⟨v, hv, by simp [h]⟩)))
      · obtain ⟨u, hu, h⟩ := (Option.any_eq_true _ _).1 h
        simp only [Bool.or_eq_true]
        rcases Bool.or_eq_true_iff.1 h with h | h
        · exact .inl (.inr (ends (hu.trans (congrArg some (beq_iff_eq.1 h)))))
        · exact .inl (.inl (.inr (Bool.and_eq_true_iff.1 h).1))
    · cases v with
      | word s => simp only [Bool.or_eq_true]; exact .inr (ends (by simpa [Word.parts] using h))
      | _ => cases h
  · have h := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).1).1
    simp only [Bool.or_eq_true]; exact .inl (.inl (.inl (List.any_eq_true.2 ⟨v, hv, by simp [h]⟩)))

/-- 意味: 名前が `a` の要素が在って、そのすべてについて `p` が成り立つこと。 -/
def everyNamed (writers : List Writer) (p : Writer → Bool) (a : String) : Bool := writers.any (·.name == a) && writers.all fun x => x.name != a || p x

/-- 意味: 要素 `a` が、別の要素 `b` より先に動くと分かること。`down` は、成果物の述べる順序（`Reading.order`）を、先の要素ごとにまとめたもの（`edges`）。実行では、同じ答えを、引くだけで出す（`Turns.before`、`turns_same`）。 -/
def knownBefore (writers : List Writer) (down : Std.HashMap String (List String)) (a b : String) : Bool :=
  a != b && ((everyNamed writers (·.first) a && !everyNamed writers (·.first) b) || (everyNamed writers (·.last) b && !everyNamed writers (·.last) a) || (reached down (down.size + 1) [a] {}).contains b)

/-- 意味: 成果物から分かる、要素の順序を、引くだけで答えられるようにまとめたもの（`turnsOf`）。

* `first`、`last` — どのモデルよりも先に、または後に動く要素の名前
* `after` — 要素の名前と、待ち合わせの順序をたどって、その後に動くと分かる要素 -/
structure Turns where
  first : Std.HashSet String
  last : Std.HashSet String
  after : Std.HashMap String (Std.HashSet String)

/-- **Once for every name, not for every key and node.** Each walk goes over the whole order.

意味: 要素 `writers` と、成果物の述べる順序（`Reading.order`）を先の要素ごとにまとめたもの `down`（`edges`）から作る `Turns`。後に動くものは、`starts` の要素についてだけ求める。 -/
def turnsOf (writers : List Writer) (down : Std.HashMap String (List String)) (starts : List String) : Turns where
  first := Std.HashSet.ofList ((writers.map (·.name)).filter (everyNamed writers (·.first)))
  last := Std.HashSet.ofList ((writers.map (·.name)).filter (everyNamed writers (·.last)))
  after := starts.eraseDups.foldl (fun m a => m.insert a (reached down (down.size + 1) [a] {})) {}

/-- 意味: 要素 `a` が、別の要素 `b` より先に動くと分かること。 -/
def Turns.before (o : Turns) (a b : String) : Bool :=
  a != b && ((o.first.contains a && !o.first.contains b) || (o.last.contains b && !o.last.contains a) || (o.after[a]?).any (·.contains b))

/-- **An entry whose place is not known counts as one between.** The key then can stand at the first statement, and the rows are checked there.

意味: ノード `n` のテーブルの外部キー `k` が、`n` の始まりには、もう無いと扱えること。指すテーブルは、`n` の依存先で、`remade`（どの実行でも、作るノードが作り直すテーブル）にある。`k` を宣言するほかの要素のどれもが、その作り直しより先に動くか、`n` より後に動くと分かる。指すテーブルを作る要素が自分で宣言するなら、作り直した後でありうるので、「いいえ」。 -/
def renews (byEntry : List (String × String × GoogleSql.TableKey)) (turns : Turns) (remade : List String) (n : RawNode) (k : GoogleSql.TableKey) : Bool :=
  k.refers.any fun r => n.declaredDeps.contains r.1 && remade.contains r.1 &&
    byEntry.all fun x => x.2 != (n.name, k) || x.1 == n.origin || turns.before x.1 r.1 || turns.before n.origin x.1

/-- A key is checked in the node that makes its table, and the check reads the table a foreign key refers to. Where no node makes that table it is an outside input of the node, whether or not its query reads it.

意味: ノード `n` に、`keys`（プロジェクトの宣言するキー）と、ノードの始まりにはもう無いと扱う外部キー（`RawNode.gone`）と、文のどの間にも現れうるキー（`RawNode.anytime`）と、ほかの要素も書くもの（`RawNode.rewritten`）と、読むだけのテーブルの、確かめるキー（`RawNode.readKeys`）を加えたもの。
ノードの書くテーブルの外部キーが指す、どのノードも作らないテーブル（`RawNode.refersOutside`）は、依存先に加える。`byEntry` と `unread` は、`RawNode.keyedBy` と `RawNode.keysUnread` に入れるもの、`writers` は、成果物のすべての要素が送る SQL、`calls` は、それらの作る手続きを呼ぶものが送りうる SQL（`Writer.called`）で、どちらも語に分けたもの、`nodes` は、プロジェクトのノード、`remade` と `turns` は、`renews` のもの、`beside` は、ノードが自分のもののほかに書くテーブルのすべて。 -/
def RawNode.withKeys (byEntry : List (String × String × GoogleSql.TableKey)) (unread : List UnreadStatement) (writers : List Split) (beside : List String) (keys : List (String × GoogleSql.TableKey))
    (calls : List Split) (nodes : List RawNode) (remade : List String) (turns : Turns) (n : RawNode) : RawNode :=
  let made (t : String) : Bool := nodes.any (·.name == t) || beside.contains t
  let reads (t : String) : Bool := n.declaredDeps.contains t && t != n.name && !n.beside.contains t
  { n with
    declaredDeps := (n.declaredDeps ++ n.refersOutside keys nodes).eraseDups
    known := keys, keyedBy := byEntry, keysUnread := unread
    rewritten := ((keys.map (·.1)).filter fun t => t == n.name || n.beside.contains t).eraseDups.filter fun t =>
      let last := lastPart t
      let short := last.takeWhile (· != '-')
      (writers.any fun x => x.name != n.origin && x.writesTo t last short) || calls.any (·.writesTo t last short)
    readKeys := if n.kind.computed || n.external.isSome then [] else keys.filter fun k => reads k.1 && !made k.1 && k.2.refers.any fun r => reads r.1 && made r.1
    gone := (keys.filterMap fun k => if k.1 == n.name then some k.2 else none).eraseDups.filter (renews byEntry turns remade n)
    anytime := ((byEntry.filter fun x => !(x.1 == n.origin || turns.before x.1 n.origin || turns.before n.origin x.1)).map (·.2)) }

/-- 意味: 語の並び `ws` のどこかに、列の一覧だけで作る `CREATE TABLE IF NOT EXISTS`（`keepsRows`）があり、テーブル `w` を作りうること。 -/
def fillsIn (w : String) (ws : List Word) : Bool :=
  let ps := (Word.name w).parts.reverse
  let t := ps.headD []
  let d := (ps.drop 1).headD []
  anyPlace (fun before v after => v.mayEnd t && (v.hides || (datasetAt before v).all (· == d)) && keepsRows before after) [] ws

/-- 意味: 要素の SQL の文字列のどこかに、テーブル `w` を、無ければ行の無いものとして作りうる文があること（`fillsIn`）。`w` が在る間は、何もしない。 -/
def Writer.fills (x : Writer) (w : String) : Bool := x.runs.any fun text => fillsIn w (wordsOf text)

/-- **A first run finds what the entry made.** `CREATE TABLE IF NOT EXISTS` brings no row and takes none, but where the table was missing, the reader finds an empty one: a premise that says that rows are there is
wrong then.

意味: 語の並び `ws` のどこかで、テーブル `w` に書きうるか、`w` を行の無いものとして作りうること。 -/
def touchesIn (w : String) (ws : List Word) : Bool := writesIn w ws || fillsIn w ws

/-- 意味: 要素の SQL の文字列のどこかで、テーブル `w` に書きうるか、`w` を行の無いものとして作りうること（`Writer.writes`、`Writer.fills`）。 -/
def Writer.touches (x : Writer) (w : String) : Bool := x.runs.any fun text => touchesIn w (wordsOf text)

theorem Writer.touches_iff {x : Writer} {w : String} : x.touches w = true ↔ x.writes w = true ∨ x.fills w = true := by
  simp only [Writer.touches, Writer.writes, Writer.fills, touchesIn, List.any_eq_true, Bool.or_eq_true]
  exact ⟨fun ⟨a, h, e⟩ => e.imp (⟨a, h, ·⟩) (⟨a, h, ·⟩), fun h => h.elim (fun ⟨a, h, e⟩ => ⟨a, h, .inl e⟩) fun ⟨a, h, e⟩ => ⟨a, h, .inr e⟩⟩

/-- 意味: 近い順に並べた前の語 `before` のうち、同じ文にあり、名前の前のほうの部分（`beforePath`）でないもの。文の終わりと、文の並びを始める語（`BEGIN`、`THEN` など）で止まる。
名前の部分は、どんな語でもありうる（プロジェクト `acme-loop`、データセット `temp`）ので、先に除く。 -/
def sameStatement (before : List Word) : List Word := (beforePath before).takeWhile fun w => w != .sign ';' && !["begin", "then", "else", "do", "loop", "repeat"].any (w.is ·)

/-- 意味: 語の並び `ws` のどこかで、テーブル `w` に書きうり、その文が、ビュー（マテリアライズドビューを含む）か外部のもの（外部テーブル、外部のデータセット）のものか、消したデータセットを戻すものでありうること。
前の語に `VIEW`、`EXTERNAL`、`UNDROP` のどれかがあれば、数える。 -/
def showsIn (w : String) (ws : List Word) : Bool :=
  let ps := (Word.name w).parts.reverse
  let t := ps.headD []
  let d := (ps.drop 1).headD []
  anyPlace (fun before v after => (mayChange d t before v after || mayChangeAll d before v after) && (sameStatement before).any fun u => u.is "view" || u.is "external" || u.is "undrop") [] ws

/-- **A name that stands for a query, and for no stored rows.** Where an entry makes the name a view or an external table, a later run that reads the name finds what the view shows at that moment, also rows this very
run has written elsewhere. So it does not help that the entry runs after the reading.

意味: 要素の SQL の文字列のどこかで、名前 `w` のものを、読むたびに求めるもの（ビュー、外部テーブル）にしうること（`showsIn`）。

例: `CREATE OR REPLACE VIEW p.raw.log AS SELECT id FROM p.mart.a` は、`p.raw.log` で真。`INSERT INTO p.raw.log …` は偽。 -/
def Writer.shows (x : Writer) (w : String) : Bool := x.runs.any fun text => showsIn w (wordsOf text)

/-- 意味: 要素 `x` と、その送る SQL の文字列のそれぞれの、語の並び。 -/
def Writer.spread (x : Writer) : Writer × List (List Word) := (x, x.runs.map wordsOf)

/-- 意味: ある語が、`ALTER TABLE … RENAME TO` の新しい名前で、変えるテーブルの名前にデータセットが書かれていれば、それが `d` であること。`before` は、その前の語を、近い順に並べたもの。

例: `ALTER TABLE raw.next RENAME TO log` の `log` は、データセット `raw` で真。 -/
def renamesTo (d : List Char) (before : List Word) : Bool := match before with
  | a :: b :: v :: r => a.is "to" && b.is "rename" && (v.hides || (datasetAt r v).all (· == d))
  | _ => false

/-- 意味: 語の並び `ts` のどれかで、名前 `w` のテーブルかビューを、無ければ作りうること。`CREATE TABLE` と `CREATE VIEW`（`IF NOT EXISTS` の付くものも、列の一覧だけのものも）、`LOAD DATA`、`UNDROP`（テーブルも、データセットごとも）、
`ALTER TABLE … RENAME TO w`。最後のものの新しい名前には、データセットを書かないので、変えるテーブルのデータセットを比べる。一時テーブルと、`ON` の後のもの（行アクセスポリシー、索引）は、数えない。 -/
def mayMakeIn (w : String) (ts : List (List Word)) : Bool :=
  let ps := (Word.name w).parts.reverse
  let t := ps.headD []
  let d := (ps.drop 1).headD []
  ts.any fun ws => anyPlace (fun before v after => (mayChangeAll d before v after && (sameStatement before).any (·.is "undrop")) || v.mayEnd t && (v.hides || (datasetAt before v).all (· == d)) && (keepsRows before after || !onlyRead before after) &&
    let s := sameStatement before
    (renamesTo d before || s.any (·.is "load") || s.any (·.is "undrop") || (s.any (·.is "create") && s.any fun u => u.is "table" || u.is "view")) && !s.any fun u => u.is "temp" || u.is "temporary" || u.is "on") [] ws

/-- 意味: 要素の SQL の文字列のどこかで、名前 `w` のテーブルかビューを、無ければ作りうること（`mayMakeIn`）。 -/
def Writer.mayMake (x : Writer) (w : String) : Bool := mayMakeIn w x.spread.2

theorem anyPlace_imp {f g : List Word → Word → List Word → Bool} (h : ∀ b w a, f b w a = true → g b w a = true) : ∀ {ws before : List Word}, anyPlace f before ws = true → anyPlace g before ws = true
  | [], _, h1 => by cases h1
  | _ :: _, _, h1 => by
    simp only [anyPlace, Bool.or_eq_true] at h1 ⊢
    exact h1.imp (h _ _ _) (anyPlace_imp h)

theorem anyPlace_or {f g : List Word → Word → List Word → Bool} : ∀ {ws before : List Word}, anyPlace (fun b w a => f b w a || g b w a) before ws = true → anyPlace f before ws = true ∨ anyPlace g before ws = true
  | [], _, h => by cases h
  | _ :: _, _, h => by
    simp only [anyPlace, Bool.or_eq_true] at h ⊢
    rcases h with (h | h) | h
    · exact .inl (.inl h)
    · exact .inr (.inl h)
    · exact (anyPlace_or h).imp .inr .inr

/-- Whoever may make a table is found by the search for who touches it. -/
theorem Writer.mayMake_touches {x : Writer} {w : String} (h : x.mayMake w = true) : x.touches w = true := by
  obtain ⟨ws, hw, h⟩ := List.any_eq_true.1 h
  obtain ⟨text, ht, rfl⟩ := List.mem_map.1 hw
  refine List.any_eq_true.2 ⟨text, ht, Bool.or_eq_true_iff.2 (anyPlace_or (anyPlace_imp (fun b v a h => ?_) h))⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h ⊢
  rcases h with h | ⟨⟨h1, h2 | h2⟩, -⟩
  · exact .inl (.inr h.1)
  · exact .inr ⟨h1, h2⟩
  · exact .inl (.inl (by simp only [mayChange, Bool.and_eq_true, Bool.or_eq_true]; exact ⟨h1, h2⟩))

#guard
  let x (text : String) : Writer := { name := "x", texts := [text] }
  let same (text : String) := let y := x text; (y.writes "p.l.t", y.fills "p.l.t", y.shows "p.l.t", y.mayMake "p.l.t")
  same "create table if not exists p.l.t (a int64) partition by a" = (false, true, false, true) ∧ same "create table if not exists p.l.t clone p.m.a" = (true, false, false, true) ∧
  same "create table if not exists `p.l.t` like p.m.a as select 1" = (true, false, false, true) ∧ same "create external table if not exists p.l.t (a int64) options (x = 1)" = (true, false, true, true) ∧
  same "insert into l.t select 1; create view p.m.v as select 1" = (true, false, false, false) ∧ same "begin create or replace materialized view my-1.l.t as select 1; end" = (true, false, true, true) ∧
  same "create view p.m.v as select * from l.t" = (false, false, false, false) ∧ same "create temp table t (a int64)" = (true, false, false, false)
-- The parts of a name can be any word; a new name comes into the dataset of the old one; what was dropped comes back.
#guard
  let x (text : String) : Writer := { name := "x", texts := [text] }
  let same (text : String) := let y := x text; (y.writes "p.l.t", y.fills "p.l.t", y.shows "p.l.t", y.mayMake "p.l.t")
  same "create view acme-loop.l.t as select 1" = (true, false, true, true) ∧ same "create view `p`.temp.t as select 1" = (false, false, false, false) ∧
  same "alter table p.l.u rename to t" = (true, false, false, true) ∧ same "alter table p.m.u rename to t" = (true, false, false, false) ∧ same "undrop table l.t" = (true, false, true, true) ∧ same "undrop schema l" = (true, false, true, true)

-- A wildcard table is every table it covers, for every question.
#guard
  let x (text : String) : Writer := { name := "x", texts := [text] }
  let all (text : String) := let y := x text; (y.writes "p.l.ev_*", y.fills "p.l.ev_*", y.shows "p.l.ev_*", y.split.writes "p.l.ev_*")
  all "insert into p.l.ev_20240101 select 1" = (true, false, false, true) ∧ all "create view l.ev_x as select 1" = (true, false, true, true) ∧ all "create table if not exists l.ev_x (a int64)" = (false, true, false, false) ∧
  all "insert into p.l.events select 1; insert into p.m.ev_1 select 1" = (false, false, false, false)
-- The dataset can have the name of any word.
#guard { name := "x", texts := ["create view temp.t as select 1"] : Writer }.mayMake "p.temp.t"

/-- 意味: 要素の SQL の文字列のどこかに、`DROP` か `RENAME` があること。テーブルの無い間がありうる。 -/
def Writer.drops (x : Writer) : Bool := x.runs.any fun t => (wordsOf t).any fun w => w.is "drop" || w.is "rename"

/-- 意味: 要素の実行するもののすべては、文字列から分からないこと。成果物に文が無いもの（`hidden`）のほか、手続きを呼びうるもの、実行時に文を作るもの、テーブルの名前を変えるものと、語に分けられないもの。
`CALL` と `EXECUTE` は、文の初めでなくても数える。 -/
def Writer.unclear (x : Writer) : Bool :=
  x.hidden || x.texts.any fun t =>
    (GoogleSql.Lex.lex t.toList).any (·.kind == .broken) ||
      anyPlace (fun _ v after => v.is "execute" || (v.is "call" && match after with | .word _ :: _ | .name _ :: _ => true | _ => false) || (v.is "rename" && match after with | u :: _ => u.is "to" | [] => false))
        [] (wordsOf t)

theorem anyPlace_at {f : List Word → Word → List Word → Bool} {w : Word} {c : List Word} : ∀ {a b : List Word}, f (a.reverse ++ b) w c = true → anyPlace f b (a ++ w :: c) = true
  | [], b, h => by simp only [List.reverse_nil, List.nil_append] at h; simp [anyPlace, h]
  | v :: a, b, h => by
    simp only [List.cons_append, anyPlace, Bool.or_eq_true]
    exact .inr (anyPlace_at (by simpa using h))

/-- 意味: 語の並び `path` が、テーブル `project.dataset.table` の名前 `w` を書いたものであること。`table`、`dataset.table`、`project.dataset.table` のどれかで、部分ごとに逆引用符で囲んでも、
まとめて囲んでもよい。大文字と小文字は区別しない。プロジェクトは、何でもよい。 -/
def Names (w : String) (path : List Word) : Prop :=
  ∃ p d t : List Char, (Word.name w).parts = [p, d, t] ∧ ∃ v : Word,
    (path = [v] ∧ (v.parts = [t] ∨ v.parts = [d, t] ∨ ∃ q, v.parts = [q, d, t])) ∨
    (v.parts = [t] ∧ ∃ u : Word, (u.parts = [d] ∨ ∃ q, u.parts = [q, d]) ∧
      (path = [u, .sign '.', v] ∨ ∃ q : Word, q.parts ≠ [] ∧ path = [q, .sign '.', u, .sign '.', v]))

/-- **A name of the table in the text is a write, unless what stands before it shows a reading.** No list of the statements that write has to be complete for this.

題名: ほかの要素の SQL のどこかにテーブルの名前が書かれていて、前後の語から、読まれるだけだと分からなければ、その要素は、そのテーブルを書くものに数えられる

繰り返しや分岐の中の文でも、手続きの本体の中の文でも、知らない種類の文でも、同じである。

述べていないこと: `onlyRead` の挙げる語の後の名前が、BigQuery で本当に読まれるだけであること。名前を書かずに行われる変更が見つかること。`\\` を含む名前、`-` を含む逆引用符の無い名前、データセットごと変える文
（`mayChangeAll`）を数えること。閉じていない文字列や注釈のある SQL。語への分け方が BigQuery と同じであること。

変数:
* `x` — 成果物の要素
* `text` — それが送る SQL の文字列か、その中の `EXECUTE IMMEDIATE` が実行する定数の文の 1 つ。例: ``REPEAT UPDATE `p.log.audit` SET v = 1 WHERE TRUE; UNTIL TRUE END REPEAT``
* `a`、`b` — 名前の前と後の語
* `path` — 名前。例: `` `p.log.audit` ``
* `w` — テーブル。例: `p.log.audit`。`ha`: 名前の途中からではない -/
theorem Writer.writes_named {x : Writer} {text : String} (ht : text ∈ x.runs) {a path b : List Word} (h : wordsOf text = a ++ path ++ b) {w : String} (hp : Names w path)
    (ha : a.getLast? ≠ some (.sign '.')) (hr : onlyRead a.reverse b = false) : x.writes w = true := by
  obtain ⟨p, d, t, hw, v, hp⟩ := hp
  refine List.any_eq_true.2 ⟨text, ht, ?_⟩
  simp only [writesIn, hw, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.headD_cons, List.drop_succ_cons, List.drop_zero]
  have key : ∀ pre : List Word, path = pre ++ [v] → (v.parts.getLast? = some t) → (datasetAt (pre.reverse ++ a.reverse) v).all (· == d) = true → beforePath (pre.reverse ++ a.reverse) = beforePath a.reverse →
      anyPlace (fun before v after => mayChange d t before v after || mayChangeAll d before v after) [] (wordsOf text) = true := by
    intro pre e h1 h2 h3
    rw [h, e, show a ++ (pre ++ [v]) ++ b = (a ++ pre) ++ v :: b by simp]
    refine anyPlace_at ?_
    have h4 : onlyRead (pre.reverse ++ a.reverse) b = false := by unfold onlyRead keepsRows at hr ⊢; rw [h3]; exact hr
    simp [mayChange, Word.mayEnd, sameEnd, h1, h2, h4]
  have skip : ∀ (u : Word) (r : List Word), u.parts ≠ [] → beforePath (.sign '.' :: u :: r) = beforePath r := by
    intro u r hu
    cases u with
    | word | name => simp [beforePath]
    | sign | other => exact absurd rfl hu
  rcases hp with ⟨e, hv⟩ | ⟨hv, u, hu, e⟩
  · rcases hv with hv | hv | ⟨q, hv⟩
    · refine key [] e (by simp [hv]) ?_ (by simp)
      have : datasetAt a.reverse v = none := by
        rw [← List.head?_reverse] at ha
        unfold datasetAt
        simp only [hv, List.reverse_cons, List.reverse_nil, List.nil_append]
        split
        · next e' => rw [e'] at ha; exact absurd rfl ha
        · rfl
      simp [this]
    · exact key [] e (by simp [hv]) (by simp [datasetAt, hv]) (by simp)
    · exact key [] e (by simp [hv]) (by simp [datasetAt, hv]) (by simp)
  · have hu' : u.parts ≠ [] := by rcases hu with hu | ⟨q, hu⟩ <;> simp [hu]
    have hset : ∀ r, (datasetAt (.sign '.' :: u :: r) v).all (· == d) = true := by
      intro r
      have : datasetAt (.sign '.' :: u :: r) v = if u.hides then none else u.parts.getLast? := by simp [datasetAt, hv]
      rw [this]
      split
      · rfl
      · rcases hu with hu | ⟨q, hu⟩ <;> simp [hu]
    rcases e with e | ⟨q, hq, e⟩
    · exact key [u, .sign '.'] e (by simp [hv]) (by simpa using hset _) (by simpa using skip u _ hu')
    · exact key [q, .sign '.', u, .sign '.'] e (by simp [hv]) (by simpa using hset _) (by simpa using (skip u _ hu').trans (skip q _ hq))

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
    (((afterWords ["create", "or", "replace", "table"] ws).bind pathAt).filter fun p => GoogleSql.mayName p.1.toLower w.toLower || (!p.1.contains '.' && (Word.name w).parts.getLast? == some (p.1.toList.map Char.toLower))).map fun p => layoutWords p.2

example : let x : Writer := { name := "m", texts := ["create or replace table p.l.a (x int64, d date) Partition by DATE_TRUNC(d, MONTH) options (labels = []) as select 1", "CREATE OR REPLACE TABLE `p.l.a` AS SELECT 1 AS x"] }
    x.layouts "p.l.a" = [["partition", "by", "date_trunc", "(", "d", ",", "month", ")"], []] ∧ x.writes "p.l.a" = true ∧ x.writes "p.l.b" = false := by
  decide +kernel

example : let x : Writer := { name := "m", texts := ["LOAD DATA INTO p.l.a FROM FILES (format = 'CSV')", "select 1; create or replace view `p.l.b` as select 1 as x", "ALTER TABLE p.l.c ADD COLUMN x INT64"] }
    ["p.l.a", "p.l.b", "p.l.c", "p.l.d"].map x.writes = [true, true, true, false] ∧ x.unclear = false ∧
      ["call p.l.f(1)", "begin execute immediate 'select 1'; end", "alter table p.l.c rename to d"].all fun t => { x with texts := [t] }.unclear := by
  decide +kernel

/-- For the examples: the kernel gets the characters of each SQL text (`Flowtract.Ask`, "Telling two texts apart"). -/
private theorem writes_text {n w : String} {l : List Char} : ({ name := n, texts := [String.ofList l] } : Writer).writes w =
    let p := anyPlace (fun before v after => mayChange (((Word.name w).parts.reverse.drop 1).headD []) ((Word.name w).parts.reverse.headD []) before v after ||
      mayChangeAll (((Word.name w).parts.reverse.drop 1).headD []) before v after) []
    (p (wordsIn l) || (match immediateIn l with | [] => [] | us => withImmediate 2 us).any fun t => p (wordsOf t)) := by
  simp only [Writer.writes, Writer.runs, withImmediate, List.flatMap_cons, List.flatMap_nil, List.append_nil, String.toList_ofList, List.cons_append, List.nil_append, List.any_cons, wordsOf_text]

private theorem all_text {p : String → Bool} {q : List Char → Bool} (h : ∀ l, p (String.ofList l) = q l) {l : List Char} {L : List String} (hl : q l = true)
    (hL : L.all p = true) : (String.ofList l :: L).all p = true := by
  rw [List.all_cons, h, hl, hL]; rfl

#guard ["begin execute immediate 'delete from p.log.a where true'; end", "execute immediate \"execute immediate 'insert into log.a (v) values (1)'\"", "execute immediate concat('truncate table ', 'p.log.a')",
    "select 1", "execute immediate 'select v from p.log.a' into x", "execute immediate 'insert into p.log.b (v) values (1)'"].map (fun t => { name := "m", texts := [t] : Writer }.writes "p.log.a") =
  [true, true, true, false, false, false]

-- a long text is one term per character
set_option maxRecDepth 4000 in
example : ["drop schema if exists p.log cascade", "select 1; DROP SCHEMA `p.log` CASCADE", "drop schema log cascade", "UNDROP SCHEMA p.log", "repeat update `p.log.a` set v = -1 where true; until true end repeat",
      "create procedure p.x.f() begin while true do repeat delete p.log.a where true; until true end repeat; end while; end", "set @@dataset_id = 'log'; insert into a (v) values (1)",
      "set @@dataset_project_id = 'p'; merge log.a using p.x.b on true when matched then delete", "delete from `p`.log.`A` where true", "alter table p.log.b rename to a", "delete @{x = 1} from p.log.a where true",
      "some new statement on my-proj-1.log.a", "create table if not exists p.log.a as select 1 as v", "create table p.log.a (v int64)", "create row access policy r on p.log.a grant to ('x') filter using (true)",
      "update @{x = 1} p.log.a set v = 1 where true", "update @5 p.log.a set v = 1 where true", "update my-1-proj.log.a set v = 1 where true", "delete a where true", "begin select 1 as x; update a set v = 1 where true; end",
      "insert into p.x.b with c as (select 1 as v) select v from c; insert p.log.a (v) values (1)"].all (fun t => { name := "m", texts := [t] : Writer }.writes "p.log.a") := by
  repeat (refine all_text (p := fun t => { name := "m", texts := [t] : Writer }.writes "p.log.a") (fun l => writes_text (n := "m") (w := "p.log.a") (l := l)) ?_ ?_; · decide +kernel)
  exact List.all_nil

set_option maxRecDepth 4000 in
example : ["drop schema p.other cascade", "drop schema p.log; select 1 as cascade", "create schema if not exists p.log", "insert into p.log.b select a from p.log.a", "insert into p.other.a (a, b) select x.a, 1 from p.log.a x",
      "insert into p.other.a (b) select 1 -- p.log.a", "insert into p.x.b (c) values ('p.log.a')", "merge p.x.b using p.log.a on true when matched then update set a = 1", "create table if not exists `p.log.a` (v int64, w string) partition by date(w)", "grant `r` on table p.log.a to 'x'",
      "update p.x.b set v = 1 where a.v = 2 and x > a.v", "insert into p.a.b (v) values (1)",
      "insert into p.x.b with a as (select 1 as v) select * from a", "select 1 as v from p.x.b where b.v > a or b.v || a = 'x' or b.v in unnest(a)", "select case when true then a else a end a from `p.x.b` a",
      "select b.v a, f(b.v) a, f(b.v) - a, v a from p.x.b a"].all
        fun t => !{ name := "m", texts := [t] : Writer }.writes "p.log.a" := by
  repeat (refine all_text (p := fun t => !{ name := "m", texts := [t] : Writer }.writes "p.log.a") (fun l => congrArg not (writes_text (n := "m") (w := "p.log.a") (l := l))) ?_ ?_; · decide +kernel)
  exact List.all_nil

example : ["repeat call p.x.f(); until true end repeat", "if true then execute immediate 'x'; end if", "select 'open", "alter table p.l.c rename to d"].all fun t => { name := "m", texts := [t] : Writer }.unclear := by
  decide +kernel

/-- 意味: 書くテーブル `t` の名前が、紛らわしくないこと。`taken` は、プロジェクトのノードと、ツールの途中のテーブルと、ツールが読み込むファイルのテーブルの名前、`others` は、
宣言されたソースと、ほかのノードの書くテーブルの名前。`others` にある名前と同じなら、大文字と小文字まで同じであること。 -/
def clearName (taken others : List String) (t : String) : Bool :=
  !taken.any (sameName t) && others.all fun s => !sameName t s || s == t

/-- 意味: 名前の重なるものを除いた、要素の名前。初めのものを残す。 -/
def namesOnce (ws : List Writer) : List String :=
  (ws.foldl (fun (acc : List String × Std.HashSet String) x => if acc.2.contains x.name then acc else (x.name :: acc.1, acc.2.insert x.name)) ([], {})).1.reverse

/-- **The nodes, with the tables that their statements write beside their own.**

意味: ノードのそれぞれに、前後の文が書くほかのテーブル（`RawNode.beside`）を加えたもの。前の内容が要るものは、依存先にも加える。`files` は、ツールが読み込む
ファイルのテーブル、`sources` は、宣言されたソース、`writers` は、成果物のすべての要素が送る SQL。名前が紛らわしいものは加えないので、変換が断る。 -/
def besideNodes (files sources : List String) (writers : List Writer) (nodes : List RawNode) : List RawNode :=
  let written := nodes.map fun n => (n, n.writesBeside)
  if written.all (·.2.isEmpty) then nodes else
  let taken := nodes.flatMap (fun n => n.name :: n.aliases ++ n.helpers) ++ files
  let beside := (written.flatMap fun x => x.2.map (·.1)).eraseDups
  let others := sources ++ beside
  let calls := callersIn writers
  let who := beside.map fun w => (w, namesOnce ((writers ++ calls).filter fun x => x.writes w || x.fills w))
  let unseen := ((writers.filter (·.unclear)).map (·.name)).eraseDups
  written.flatMap fun x => RawNode.apart x.1.declaredDeps <|
    let clear := x.2.filter fun t => clearName taken others t.1
    let rest := (writers.filter fun y => y.name != x.1.name) ++ calls
    { x.1 with
      beside := clear.map (·.1), declaredDeps := (x.1.declaredDeps ++ (clear.filter (·.2)).map (·.1)).eraseDups
      shared := (clear.map (·.1)).filter fun w => rest.any (·.writes w) || ((writers.filter fun y => y.name == x.1.name).any (·.drops) && rest.any (·.fills w))
      sharedBy := clear.map fun t => (t.1, (who.lookup t.1).getD [])
      unlike := (clear.map (·.1)).filter fun w => ((writers.filter fun y => y.name == x.1.name).flatMap (·.layouts w)).any fun l => rest.any fun z => (z.layouts w).any (l != ·)
      unseen := if clear.isEmpty then [] else unseen.filter (· != x.1.name) }

-- One node makes the table where there is none, another one fills it: only the second one writes, and it does not share the table. A hook before every model that does the first is no other case.
#guard
    let create := "create table if not exists p.l.runs (a int64)"
    let insert := "insert into p.l.runs (a) values (1)"
    let node (n hook : String) : RawNode := { name := n, aliases := [], kind := .table, compiledSql := "", declaredDeps := [], runs := .always [[.main, .sql .after hook]] }
    (besideNodes [] [] [⟨"p.m.a", [create], false, false, false, [], [], []⟩, ⟨"p.m.b", [insert], false, false, false, [], [], []⟩] [node "p.m.a" create, node "p.m.b" insert]).map (·.shared) = [["p.l.runs"], []] ∧
      (besideNodes [] [] [⟨"start", [create], false, true, false, [], [], []⟩, ⟨"p.m.b", [insert], false, false, false, [], [], []⟩] [node "p.m.b" insert]).map (·.shared) = [[]]

/-- 意味: `besideNodes` と `RawNode.withKeys` が依存先に加えたテーブルのうち、ソースに無いものを、外部の入力に加えたもの。 -/
def besideSources (sources : List String) (nodes : List RawNode) : List String :=
  (sources ++ nodes.flatMap fun n => n.beside.filter n.declaredDeps.contains ++ (n.refersOutside n.known nodes).filter n.declaredDeps.contains).eraseDups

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
  · obtain ⟨x, -, hn⟩ := List.mem_flatMap.1 hn
    have ht := apart_beside hn ht
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht
    have h1 := (Bool.and_eq_true_iff.1 (List.mem_filter.1 hy).2).1
    intro e
    refine absurd h1 ?_
    rw [Bool.not_eq_true, Bool.not_eq_false']
    exact List.any_eq_true.2 ⟨m.name, List.mem_append_left _ (List.mem_flatMap.2 ⟨m, hm, by simp⟩), beq_iff_eq.2 e⟩

/-- 意味: 要素 `a` のほかから送られうる SQL。ほかの要素の送るものと、どれかの要素の作る手続きを、だれかが呼んで行うもの（`Writer.called`）。手続きは、`a` が作るものも含む。 -/
def OtherTexts (writers : List Writer) (a : String) : List Writer := writers.filter (·.name != a) ++ writers.map (·.called)

/-- 意味: `n` の、前後の文が書くほかのテーブルについて、成果物のすべての要素が送る SQL `writers` から分かることが、`n` に書かれているとおりであること。

`n` を読み取った要素（`RawNode.origin`）のほかを、ほかの要素と呼ぶ。

* 1 つ目 — `shared` に無いテーブルの名前は、ほかのどの要素の SQL の文字列でも、`n` の要素を含むどの要素の作る手続きの本体（`Writer.called`）でも、読まれるだけの所にしか無い（`Writer.writes`）
* 2 つ目 — `unlike` に無いテーブルでは、このノードの CREATE OR REPLACE TABLE と、ほかの要素か手続きのものが、同じ分割とクラスタ化の句を書く
* 3 つ目 — 実行するもののすべては成果物から分からない、ほかの要素は、どれも `unseen` にある -/
def RawNode.Looked (writers : List Writer) (n : RawNode) : Prop :=
  ∀ w ∈ n.beside,
    (w ∉ n.shared → ∀ x ∈ writers, (x.name ≠ n.origin → x.writes w = false) ∧ x.called.writes w = false) ∧
    (w ∉ n.unlike → ∀ x ∈ writers, x.name = n.origin → ∀ y ∈ OtherTexts writers n.origin, ∀ l ∈ x.layouts w, ∀ l' ∈ y.layouts w, l = l') ∧
    ∀ x ∈ writers, x.name ≠ n.origin → x.unclear = true → x.name ∈ n.unseen

/-- 意味: もとのノードについて調べたとおりであることは、分けたノードについても言えること。 -/
theorem apart_looked {writers : List Writer} {deps : List String} {m n : RawNode} (h : n ∈ m.apart deps) (hs : m.sentFor = none) (hm : m.Looked writers) : n.Looked writers := by
  rcases apart_cases h with rfl | h1 | h1
  · exact hm
  · have ho : n.origin = m.origin := by rw [RawNode.origin, RawNode.origin, h1.2.1, hs]; rfl
    unfold RawNode.Looked at hm ⊢
    rw [ho, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2]
    exact hm
  · intro w hw; rw [h1.2.2.2.2.2.2.2.1] at hw; cases hw

/-- **Every entry of the artifact was looked at**, also those of which no node is read.

題名: 前後の文が書くほかのテーブルを、プロジェクトのほかにだれが書くかは、成果物のすべての要素の SQL の文字列を調べたとおりに、ノードに書かれている

述べていないこと: 文字列から見つけられない書き込み（定数だけからできていない EXECUTE IMMEDIATE、手続きの中の文）が無いこと。成果物の要素のすべてが `writers` にあること。

変数:
* `files`、`sources` — ツールが読み込むファイルのテーブルと、宣言されたソース
* `writers` — 成果物の要素が送る SQL
* `nodes` — プロジェクトのノード。どの `beside` も、まだ空である
* `n` — 読んだノード -/
theorem besideNodes_looked {files sources : List String} {writers : List Writer} {nodes : List RawNode} (h : ∀ n ∈ nodes, n.beside = [] ∧ n.sentFor = none) {n : RawNode}
    (hn : n ∈ besideNodes files sources writers nodes) : n.Looked writers := by
  unfold besideNodes at hn
  dsimp only at hn
  split at hn
  · intro w hw; rw [(h n hn).1] at hw; cases hw
  · obtain ⟨x, hx, hn⟩ := List.mem_flatMap.1 hn
    obtain ⟨n0, h0, rfl⟩ := List.mem_map.1 hx
    refine apart_looked hn (h n0 h0).2 ?_
    intro w hw
    simp only [RawNode.origin, (h n0 h0).2, Option.getD_none]
    have hcall : ∀ {y : Writer}, y ∈ writers → (y.called.writes w = true ∨ y.called.layouts w ≠ []) → y.called ∈ callersIn writers := by
      intro y hy h
      refine List.mem_filter.2 ⟨List.mem_map.2 ⟨y, hy, rfl⟩, ?_⟩
      cases e : y.called.texts with
      | cons => rfl
      | nil =>
        rcases h with h | h
        · simp [Writer.writes, Writer.runs, e, withImmediate] at h
        · simp [Writer.layouts, e] at h
    refine ⟨fun hs y hy => ⟨fun hne => ?_, ?_⟩, fun hs y hy he z hz l hl l' hl' => ?_, fun y hy hne hh => ?_⟩
    · refine Bool.eq_false_iff.2 fun e => hs (List.mem_filter.2 ⟨hw, Bool.or_eq_true_iff.2 (.inl (List.any_eq_true.2 ⟨y, List.mem_append_left _ (List.mem_filter.2 ⟨hy, by simpa using hne⟩), e⟩))⟩)
    · refine Bool.eq_false_iff.2 fun e => hs (List.mem_filter.2 ⟨hw, Bool.or_eq_true_iff.2 (.inl (List.any_eq_true.2 ⟨y.called, List.mem_append_right _ (hcall hy (.inl e)), e⟩))⟩)
    · refine Classical.byContradiction fun e => hs (List.mem_filter.2 ⟨hw, ?_⟩)
      exact List.any_eq_true.2 ⟨l, List.mem_flatMap.2 ⟨y, List.mem_filter.2 ⟨hy, by simpa using he⟩, hl⟩, List.any_eq_true.2 ⟨z, List.mem_append.2 ((List.mem_append.1 hz).imp id fun h => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h; exact hcall hu (.inr (List.ne_nil_of_mem hl'))),
        List.any_eq_true.2 ⟨l', hl', by simpa using e⟩⟩⟩
    · dsimp only at hw ⊢
      rw [ite_eq_right (fun e => by rw [List.isEmpty_iff.1 e] at hw; cases hw)]
      exact List.mem_filter.2 ⟨List.mem_eraseDups.2 (List.mem_map.2 ⟨y, List.mem_filter.2 ⟨hy, hh⟩, rfl⟩), by simpa using hne⟩

end Flowtract.Adapter
