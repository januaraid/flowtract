import Flowtract.GoogleSql.Tree.Script.Items

/-!
# Flowtract.GoogleSql.Tree.Script.Body — what the body of a function names

A function that stays and has an external contract is used through that contract; its body gets no meaning. Which tables the body reads still matters: a contract is a premise,
and a premise is never stated about data that the pipeline makes itself. The names come from the tree of the official parser (`bodyNames`), which exists for every body in
SQL, also where the analyzer resolves none (a parameter of `ANY TYPE`, a table function). The code of a function in another language, or behind a connection, has no names here.

Not decided from the names: a table named by one word counts as the `WITH` query or the parameter of that name, if the body has one; that such a word does not mean a
table of a default dataset is trusted, because BigQuery wants the dataset with every table that a stored function reads.
-/

namespace Flowtract.GoogleSql.Tree

/-- 意味: 本体が、言語 `l` の関数か、リモートの関数で、中が見えなければ、その言語。 -/
def languageOf? (ns : BodyNames) : Option String := ns.lookup "language"

/-- 意味: 名前 `t` のうち、分割を選ぶ `$` より前。 -/
def tableBase (t : String) : String := String.ofList (t.toList.takeWhile (· ≠ '$'))

/-- 意味: `FROM` などに書かれた名前 `t` が、本体の中のものを指すこと。1 語なら、`WITH` の付けた名前か、引数。2 語なら、前の語がテーブルの別名か、`WITH` の付けた名前で、配列の列を指す。 -/
def isLocal (ns : BodyNames) (t : String) : Bool :=
  match routineParts t with
  | [a] => ns.any fun x => (x.1 == "with" || x.1 == "parameter") && x.2.toLower == a
  | [a, _] => ns.any fun x => (x.1 == "alias" || x.1 == "with" || x.1 == "parameter") && x.2.toLower == a
  | _ => false

/-- 意味: 本体の問い合わせが、テーブルかビューとして読む名前。本体の中のものも入る。 -/
def bodyTables (ns : BodyNames) : List String := ((ns.filter fun x => x.1 == "path_expr" || x.1 == "table_path").map (·.2)).eraseDups

/-- 意味: 本体が呼ぶ、データセットの中の関数と表関数の名前。`SAFE.` は除く。BigQuery の関数は、名前空間の付いたもの（`NET.HOST` など）も入らない。 -/
def routineNames (ns : BodyNames) : List String :=
  ((ns.filter fun x => x.1 == "function" || x.1 == "name" || x.1 == "function_path").filterMap fun x =>
    let l := x.2.toList
    let n := if (l.take 5).map Char.toUpper == "SAFE.".toList then String.ofList (l.drop 5) else x.2
    match routineParts n with
    | [] | [_] => none
    | d :: _ => if functionSpaces.any (·.toLower == d) then none else some n).eraseDups

/-- 意味: 本体が読むものを、名前だけからは決められない所と、その言葉。無ければ「なし」。1 語のテーブル、データセットの情報（`INFORMATION_SCHEMA` など）、モデル、プロパティグラフ、外部のデータベースへの問い合わせ、読めない名前がある。 -/
def unclear? (ns : BodyNames) : Option String :=
  (ns.findSome? fun x =>
    if x.1 == "unclear" then some x.2
    else if x.1 == "model_path" then some ("the model " ++ x.2)
    else if x.1 == "graph_path" || x.1 == "graph_reference" then some ("the property graph " ++ x.2)
    else if x.1 == "name" && x.2.toUpper == "EXTERNAL_QUERY" then some "EXTERNAL_QUERY"
    else none).or
  ((bodyTables ns).findSome? fun t =>
    if isLocal ns t then none
    else if (t.splitOn ".").any fun p => p.toUpper == "INFORMATION_SCHEMA" || p.startsWith "__" then some ("the metadata " ++ t)
    else match routineParts t with
      | [_, _] => none
      | [p, _, _] => if '.' ∈ p.toList && ':' ∉ p.toList then some ("the name " ++ t ++ ", which has more than three parts") else none
      | _ => some ("the name " ++ t ++ " without a dataset"))

/-- 意味: 本体が読む、本体の外のテーブルかビューの名前。 -/
def outerTables (ns : BodyNames) : List String := (bodyTables ns).filter (!isLocal ns ·)

/-- **The premise of a contract about a function whose body is seen.** Behind a call this text stands in a report only if the pipeline makes none of these tables
(`Translate.bodyFault?`).

意味: 残る関数 `name` を作る文の本体が、テーブルを読むか、データセットの中の関数を呼ぶときに、その契約について、外部で確認する前提の文。 -/
def bodyNote (name tables routines : String) : String :=
  "The body of the function " ++ name ++ " reads the tables [" ++ tables ++ "] and calls the functions [" ++ routines ++
    "]. Flowtract uses the external contract about the function, not the body. Confirm outside that the function gives what the contract says for the content that these tables have in this run, and that no function in the second list whose definition is outside the dependency closure reads a table or a view that this pipeline writes."

/-- 意味: 残る関数 `name` の本体の中が見えないときに、その契約について、外部で確認する前提の文。`language` は、その言語。 -/
def closedBodyNote (name language : String) : String :=
  "The body of the function " ++ name ++ " cannot be looked into (the language " ++ language ++
    "). Confirm outside that the function reads no table or view that this pipeline writes, also not through a connection or another service: what such a function gives would depend on data that the pipeline makes itself, and no external contract may state that."

/-- 意味: 本体を読まずに契約で使う関数 `name` について、本体に書かれた名前 `ns` から述べる前提の並び。本体がテーブルも、データセットの中の関数も名前で挙げなければ、無い。 -/
def bodyNotes (name : String) (ns : BodyNames) : List String :=
  match languageOf? ns with
  | some l => [closedBodyNote name l]
  | none => match outerTables ns, routineNames ns with
    | [], [] => []
    | ts, fs => [bodyNote name (", ".intercalate ts) (", ".intercalate fs)]

#guard outerTables [("with", "a"), ("path_expr", "a"), ("path_expr", "p.raw.orders"), ("alias", "o"), ("path_expr", "o.items"), ("function", "p.f.g")] == ["p.raw.orders"]
#guard routineNames [("function", "SAFE.p.f.g"), ("function", "NET.HOST"), ("function", "upper"), ("name", "f.h")] == ["p.f.g", "f.h"]
#guard (unclear? [("path_expr", "p.raw.INFORMATION_SCHEMA.TABLES")]).isSome && (unclear? [("path_expr", "orders")]).isSome && (unclear? [("path_expr", "raw.orders")]).isNone

end Flowtract.GoogleSql.Tree
