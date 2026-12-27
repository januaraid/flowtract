import Flowtract.Schema.Import

/-!
# Flowtract.Assess.Metadata — schemas of external inputs from metadata files

An assessment runs before anything is formalized, so the schemas of the external input tables
usually have no Lean declaration yet. It therefore also takes files of metadata the user has
obtained from BigQuery before, in one of two forms:

* the table resource (`bq show --format=json <project>:<dataset>.<table>`), one or a list, read
  by the importer that also writes the Lean declarations (`Schema.ofBigQueryTableJson`);
* the rows of `INFORMATION_SCHEMA.COLUMNS` as a JSON array of objects with the members
  `table_catalog`, `table_schema`, `table_name`, `column_name`, `ordinal_position`,
  `is_nullable`, `data_type`, `collation_name`: one query lists all tables and views of a dataset.
  Rows that leave the collation of a text open are used, and the tables are named (`Read.collationUnknown`).

`flowtract import-bq-schema` writes the Lean declarations from the same reading (`declare`); there an entry that
cannot be read, or a collation that is not known, is a refusal.

Nothing here connects to anything. An entry that cannot be read is no end of an assessment:
its reason is kept, and the table counts as one without a schema. That the metadata are those
of the tables the pipeline reads is an outside premise.
-/

namespace Flowtract.Assess.Metadata

open Flowtract.Adapter (Json)
open Flowtract.Schema (ColType Mode Column Table)

/-- 意味: 型の文字を読むときの 1 語。名前・数、または記号。 -/
inductive Tok where
  | word (s : String)
  | sym (c : Char)
  deriving DecidableEq, Repr

def lex : (fuel : Nat) → List Char → List Tok → List Tok
  | 0, _, acc => acc.reverse
  | _, [], acc => acc.reverse
  | fuel + 1, c :: cs, acc =>
    if c == ' ' then lex fuel cs acc
    else if c == '`' then
      lex fuel (cs.dropWhile (· != '`')).tail (.word (String.ofList (cs.takeWhile (· != '`'))) :: acc)
    else
      let part (d : Char) : Bool := !([' ', '<', '>', ',', '(', ')', '`'].contains d)
      if part c then
        lex fuel (cs.dropWhile part) (.word (String.ofList (c :: cs.takeWhile part)) :: acc)
      else lex fuel cs (.sym c :: acc)

/-- 意味: 括弧の中の型の引数（`(10, 2)` の `10`、`2`）と、その後の語の並び。 -/
def params : List Tok → List Nat × List Tok
  | .sym '(' :: ts =>
    ((ts.takeWhile (· != .sym ')')).filterMap fun t =>
        match t with
        | .word w => Schema.natOfText? w
        | _ => none,
      (ts.dropWhile (· != .sym ')')).tail)
  | ts => ([], ts)

/-- A declaration has no place for the parameter of a type inside a STRUCT or a RANGE. For a length or a precision that is a limit less to know; a
TIMESTAMP with more than 6 digits is another set of values.

意味: STRUCT の項目か RANGE の要素の型 `t` に、型の引数 `ps` があるときの、宣言に書く型。マイクロ秒より細かい TIMESTAMP は、知らない型とする。 -/
def inside (t : ColType) (ps : List Nat) : ColType :=
  if t == .timestamp && ps.any (6 < ·) then .other ("TIMESTAMP(" ++ ", ".intercalate (ps.map toString) ++ ")") else t

mutual
/-- 意味: `INFORMATION_SCHEMA` の書き方の型 1 つを読む。型、繰り返しか、型の引数、残りの語。知らない
名前は、書かれたまま `other` にする。 -/
def type? : (fuel : Nat) → List Tok → Option (ColType × Mode × List Nat × List Tok)
  | 0, _ => none
  | fuel + 1, .word "ARRAY" :: .sym '<' :: ts =>
    match type? fuel ts with
    | some (t, .nullable, ps, .sym '>' :: rest) => some (t, .repeated, ps, rest)
    | _ => none
  | fuel + 1, .word "RANGE" :: .sym '<' :: ts =>
    match type? fuel ts with
    | some (t, .nullable, ps, .sym '>' :: rest) => some (.range (inside t ps), .nullable, [], rest)
    | _ => none
  | fuel + 1, .word "STRUCT" :: .sym '<' :: ts =>
    match fields? fuel ts with
    | some (fs, rest) => some (.struct fs, .nullable, [], rest)
    | none => none
  | _ + 1, .word w :: ts =>
    let (ps, rest) := params ts
    some (Schema.typeOfName w, .nullable, ps, rest)
  | _ + 1, _ => none
/-- 意味: STRUCT の項目の並びを、閉じる `>` まで読む。 -/
def fields? : (fuel : Nat) → List Tok → Option (List Schema.Field × List Tok)
  | 0, _ => none
  | fuel + 1, .word n :: ts =>
    match type? fuel ts with
    | some (t, m, ps, .sym '>' :: rest) => some ([.mk n (inside t ps) m], rest)
    | some (t, m, ps, .sym ',' :: rest) =>
      (fields? fuel rest).map fun x => (.mk n (inside t ps) m :: x.1, x.2)
    | _ => none
  | _ + 1, _ => none
end

/-- 意味: `data_type` の文字から、列の型・繰り返しか・型の引数。読めなければ「なし」。

例: `ARRAY<STRUCT<a INT64, b STRING>>` は、`a` と `b` を持つ STRUCT の繰り返し。 -/
def ofTypeText (s : String) : Option (ColType × Mode × List Nat) :=
  let ts := lex (s.toList.length + 1) s.toList []
  match type? (ts.length + 1) ts with
  | some (t, m, ps, []) => some (t, m, ps)
  | _ => none

example : ofTypeText "ARRAY<STRUCT<a INT64, `b c` ARRAY<STRING>, d NUMERIC(10, 2)>>" =
    some (.struct [.mk "a" .int64 .nullable, .mk "b c" .string .repeated, .mk "d" .numeric .nullable],
      .repeated, []) := by decide +kernel

example : ofTypeText "NUMERIC(10, 2)" = some (.numeric, .nullable, [10, 2]) ∧
    ofTypeText "ARRAY<INT64" = none := by decide +kernel

example : ofTypeText "TIMESTAMP(12)" = some (.timestamp, .nullable, [12]) ∧
    ofTypeText "STRUCT<a TIMESTAMP(12), b TIMESTAMP(6)>" =
      some (.struct [.mk "a" (.other "TIMESTAMP(12)") .nullable, .mk "b" .timestamp .nullable], .nullable, []) := by decide +kernel

/-- One row of `INFORMATION_SCHEMA.COLUMNS`. -/
structure Row where
  table : String
  position : Nat
  column : Except String Column
  /-- The type holds texts and the row does not say with which collation. -/
  collationUnknown : Bool

/-- 意味: 型が `ty` である列の行 `j` が、文字の照合順序を述べていないか。項目 `collation_name` が無いか、STRUCT の中に文字があるとき
（`collation_name` は、STRUCT の項目の照合順序を述べない）。型の文字の中の語だけを見るので、述べているのに真になることはある。 -/
def leavesCollationOpen (j : Json) (ty : String) : Bool :=
  let has (w : String) : Bool := decide (1 < (ty.splitOn w).length)
  has "STRING" && ((j.get? "collation_name").isNone || has "STRUCT")

/-- 意味: 取り込み時刻で分割したテーブルの疑似列の名前。 -/
def partitionNames : List String := ["_PARTITIONTIME", "_PARTITIONDATE"]

/-- 意味: `INFORMATION_SCHEMA.COLUMNS` の 1 行を読む。テーブルの名前か列の位置が無ければ、行として
読めない。取り込み時刻で分割したテーブルの疑似列には、位置が無い。ほかのすべての列の後に置き、NULL もあり得るとする。型が読めないときは、そのことを列の代わりに持つ。
照合順序（`collation_name`）は、無ければ、JSON の null か、文字の `NULL` で書かれる。それだけでは分からない場合は、`leavesCollationOpen` が決める。 -/
def row? (j : Json) : Option Row := do
  let c ← j.getStr? "table_catalog"
  let s ← j.getStr? "table_schema"
  let t ← j.getStr? "table_name"
  let n ← j.getStr? "column_name"
  let ty ← j.getStr? "data_type"
  let pseudo := match j.get? "ordinal_position" with | some .null => partitionNames.idxOf? n | _ => none
  let pos ← (pseudo.map (1000000 + ·)).or ((j.get? "ordinal_position").bind Schema.natOfJson?)
  pure
    { table := c ++ "." ++ s ++ "." ++ t
      position := pos
      column :=
        match ofTypeText ty with
        | some (type, mode, ps) =>
          .ok { name := n, type := type, params := ps, pseudo := pseudo.isSome
                mode := if pseudo.isSome then mode else if j.getStr? "is_nullable" = some "NO" ∧ mode = .nullable then .required else mode
                collation := (j.getStr? "collation_name").filter fun s => s != "" && s != "NULL" }
        | none => .error ("the type " ++ ty ++ " of column " ++ n ++ " cannot be read")
      collationUnknown := leavesCollationOpen j ty }

/-- Insertion by position. -/
def insertRow (r : Row) : List Row → List Row
  | [] => [r]
  | x :: xs => if r.position < x.position then r :: x :: xs else x :: insertRow r xs

/-- What was read from the metadata files: the tables, and what could not be read.

意味: メタデータのファイルから読んだもの。テーブルの列と、読めなかったもの（テーブルの名前が
分かれば名前と、理由）。 -/
structure Read where
  tables : List Table := []
  refused : List (String × String) := []
  /-- Tables of which some row does not say the collation of its texts. -/
  collationUnknown : List String := []

/-- 意味: 行 1 つを、そのテーブルの組に加える。組は、新しいものほど前にある（同じテーブルの行は続いて
いることが多いので、先頭で見つかる）。行の順は問わない。 -/
def addRow (groups : List (String × List Row)) (r : Row) : List (String × List Row) :=
  match groups with
  | [] => [(r.table, [r])]
  | (t, rs) :: rest => if t == r.table then (t, r :: rs) :: rest else (t, rs) :: addRow rest r

/-- Rows of one table that follow one another go to the group in front. -/
def groupRows : List Row → List (String × List Row) → List (String × List Row)
  | [], groups => groups.reverse
  | r :: rows, groups =>
    if groups.any (·.1 == r.table) then groupRows rows (addRow groups r)
    else groupRows rows ((r.table, [r]) :: groups)

/-- 意味: 位置の順に並べた行の中で、続けて 2 度現れる位置。無ければ「なし」。 -/
def repeated : List Row → Option Nat
  | a :: b :: rest => if a.position = b.position then some a.position else repeated (b :: rest)
  | _ => none

/-- 意味: 1 つのテーブルの行を、位置の順の列にする。位置は順序だけを述べる。番号が抜けていてもよい。BigQuery は、
列を消したあとも残りの列の番号を詰めないからである。同じ位置が 2 度あれば、別のものが混ざっているので使わない。`INFORMATION_SCHEMA.COLUMNS` は、分割の期限を
述べないので、期限の無い宣言になる。期限があっても、変わるのは証明する内容で、変換できるかどうかは、LIKE、COPY、CLONE の元にするときのほかは変わらない。 -/
def ofGroup (g : String × List Row) : Except String Table :=
  let rows := g.2.foldl (fun acc r => insertRow r acc) []
  match repeated rows with
  | some p => .error ("ordinal_position " ++ toString p ++ " is given twice for this table")
  | none =>
    match rows.mapM (·.column) with
    | .ok cs => .ok (Table.forWildcard { table := g.1, columns := cs })
    | .error e => .error e

/-- 意味: `INFORMATION_SCHEMA.COLUMNS` の行のうち、位置を持たず、`row?` も読まないもの。`_PARTITIONTIME`・`_PARTITIONDATE` のほかの隠れた
列である。`SELECT *` には現れないので、テーブルの列に加えない。 -/
def pseudoColumn (j : Json) : Bool :=
  (j.getStr? "column_name").isSome && (match j.get? "ordinal_position" with | some .null => true | _ => false)

/-- 意味: 1 つのファイルの値を読む。`INFORMATION_SCHEMA.COLUMNS` の行の一覧か、テーブルの資源 1 つか、
その一覧。 -/
def ofJson (j : Json) : Read :=
  let items := match j with
    | .arr xs => xs
    | x => [x]
  let rows := items.filterMap row?
  let others := items.filter fun x => (row? x).isNone && !pseudoColumn x
  let one (r : Read) (x : Except String Table) (name : String) : Read :=
    match x with
    | .ok t => { r with tables := r.tables ++ [t] }
    | .error e => { r with refused := r.refused ++ [(name, e)] }
  let groups := groupRows rows []
  let r := groups.foldl (fun r g => one r (ofGroup g) g.1)
    ({ collationUnknown := (groups.filter fun g => g.2.any (·.collationUnknown)).map (·.1) } : Read)
  others.foldl (fun r x =>
    let ref := (x.get? "tableReference").getD .null
    let part (k : String) : String := (ref.getStr? k).getD "?"
    one r (Schema.ofBigQueryTableJson x)
      (if ref.isObj then part "projectId" ++ "." ++ part "datasetId" ++ "." ++ part "tableId" else "")) r

/-- 意味: メタデータの値から、Lean の宣言にするテーブルの一覧を作る。読み方は、診断の `--metadata` と同じ（`ofJson`）。診断は、読めないものを
除いて続けるが、宣言は、そのまま検証の前提になるので、読めないものか、照合順序の分からないテーブルが 1 つでもあれば、理由を示して断る。 -/
def declare (j : Json) : Except String (List Table) :=
  let r := ofJson j
  match r.refused, r.collationUnknown with
  | (t, e) :: _, _ => .error ((if t = "" then "" else t ++ ": ") ++ e)
  | [], t :: ts => .error ("the rows of INFORMATION_SCHEMA.COLUMNS do not say the collation of every STRING in these tables: " ++
      ", ".intercalate (t :: ts) ++ " (the member collation_name is missing, or the STRING stands inside a STRUCT, of which that member says nothing); a declaration would say that there is none. Give these tables as the output of `bq show --format=json <project>:<dataset>.<table>` instead of their rows; both forms can stand in one JSON array. Where that form is refused as well (a view, a type parameter inside a STRUCT), write the declaration of the table by hand (docs/translate-guide.md, chapter 2), once it is confirmed that no STRING in it has a collation")
  | [], [] => .ok r.tables

/-- 題名: 宣言が作られるのは、メタデータに読めないものも照合順序の分からないテーブルも無いときに限り、その宣言は、診断が同じメタデータから読むテーブルと同じである

**One reading of the metadata for the diagnosis and for the declaration**: what `import-bq-schema` declares is what
`assess --metadata` reads, and nothing is left out of it without a word.

変数:
* `j` — メタデータの値。例: `INFORMATION_SCHEMA.COLUMNS` の行の一覧
* `ts` — 作った宣言 -/
theorem declare_ok (j : Json) (ts : List Table) :
    declare j = .ok ts ↔ (ofJson j).refused = [] ∧ (ofJson j).collationUnknown = [] ∧ ts = (ofJson j).tables := by
  unfold declare
  dsimp only
  split
  · rename_i h
    simp [h]
  · rename_i h h'
    simp [h, h']
  · rename_i h h'
    simp [h, h', eq_comm]

end Flowtract.Assess.Metadata
