import Flowtract.Translate.Delivered
import Flowtract.GoogleSql.Analyzer.OwnNames
import Flowtract.GoogleSql.Tree.Support
import Flowtract.GoogleSql.Tree.Template
import Flowtract.GoogleSql.Analyzer.Request
import Flowtract.Translate.Made

/-!
# Flowtract.Translate.Declare — the contracts of a project as declarations for the analyzer

The analyzer resolves a call of an external function only if the catalog of the request declares
it. Every declaration is built here from the data of the contracts (`ContractDecl`); nobody writes
one by hand, and nothing of it is taken from elsewhere.

* `names` — a contract is about a function of BigQuery that Flowtract gives no meaning to (`SEARCH`, `ML.F`, `AI.F`), a
  routine `project.dataset.f` or `dataset.f`, or the program that makes a table of the project (`node:project.dataset.table`,
  `Flowtract.Translate.StandIn`), or a temporary JavaScript function a node defines (`temp:project.dataset.table:f`, `Tree.RawStmt.coded`). Every one of the ways to write such a call is one **registration**
  (`Place`): a routine is found as one quoted name and as a path, a program as one quoted name only.
* `isOwn` — a function the analyzer has itself needs no declaration. Its contract is found by the name and the types.
* `refusals` — what cannot be declared, or not without confusing it with something else. A function that has a meaning
  in Flowtract gets no contract.
* `registrations` — one per function and place, each with a number of its own; one per contract as well where the function is no
  table function. The analyzer repeats the number in its answer; name and number together say which contract is meant.
* `externs` — the same list as the conversion uses it.

No contract is taken for a function of GoogleSQL that has a meaning in Flowtract (`meant_no_contract`), a number
stands for one registration (`context_unique`), and a contract that is found for a call is one of
the function whose registration the answer names (`extern_registered`).

## What a declaration says

* Scalar, aggregate and window functions have exactly the declared arguments; none is optional. An argument with a name
  is given by its name, the first one also without it. The analyzer converts an argument where GoogleSQL converts
  implicitly, and the answer shows it.
* A table function has the model first (if it has one), then the tables, then the constant arguments (`VECTOR_SEARCH` has the
  column to search between its two tables). To the analyzer the constant arguments may have any type and may be missing; one
  that is missing arrives as a value that marks it (`Tree.omitted`). The conversion then accepts only a call with exactly the
  ones a contract names, field names included, and with the declared input columns, names and types (`Tree.Decls.tvf?`): the analyzer
  would convert one STRUCT to another by position. So a call that leaves out an argument the contract states is refused.
* The output columns are those of the contract a call fits. The declaration has one case per contract: what the model, the tables
  and the constant arguments of a call are, and the columns such a call has (`caseMsg`); the bridge of the analyzer gives a call the
  columns of the first case it fits. The bridge compares the names of the input columns, not their types. Nothing is trusted in this choice: the conversion finds the contract itself, compares the
  names of its columns with the ones of the answer (`Tree.outputsFit`), and the types when it checks the plan (`Tree.checked`).
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql
open Flowtract.GoogleSql.Core (SqlType Form Callee)
open Flowtract.GoogleSql.Tree.Template (vectorOptions valueOptions queryValue)
open Flowtract.Proto (Msg Val)

/-! ## Names -/

/-- 意味: `GoogleSql.functionSpaces`。 -/
def namespaces : List String := GoogleSql.functionSpaces

/-- 意味: 解析器のカタログの中での、登録の場所 1 つ。`path` はカタログの名前の並び、`name` はその中での名前。 -/
structure Place where
  path : List String
  name : String
  deriving DecidableEq, Repr

/-- A name that needs no quotes: a letter or `_`, then letters, digits, `_`. -/
def isIdent (s : String) : Bool := match s.toList with
  | c :: cs => (c.isAlpha || c = '_') && cs.all fun c => c.isAlphanum || c = '_'
  | [] => false

/-- BigQuery takes letters, marks and numbers of every language, `_` and the like, dashes and spaces for the name of a table (reference page "Introduction to tables"). Between
backquotes, and between single quotes, each of them stands for itself. Of the characters outside ASCII it is not checked which kind they are: a table that is there has a name BigQuery took.

意味: 引用符の間にそのまま書いて、1 つの名前を表す文字列であること。英数字、`_`、`-`、空白と、ASCII の外の、制御文字でない文字だけからなる。例: `日別 売上`、`2024-orders`。 -/
def isWritten (s : String) : Bool := s != "" && s.toList.all fun c => c.isAlphanum || c = '_' || c = '-' || c = ' ' || 0xa0 ≤ c.toNat

/-- The name of a project: letters, digits and `-`. -/
def isProject (s : String) : Bool := match s.toList with
  | c :: cs => c.isAlpha && cs.all fun c => c.isAlphanum || c = '-'
  | [] => false

/-- Equal except for letter case. The analyzer finds names that way. -/
def fold (s : String) : String := s.toLower

/-- 意味: `project.dataset.name` か `dataset.name` の、名前の前の部分と、名前。その形でなければ「なし」。 -/
def routine? (s : String) : Option (List String × String) :=
  if ':' ∈ s.toList then none else
  match s.splitOn "." with
  | [p, d, f] => if isProject p ∧ isIdent d ∧ isIdent f ∧ ':' ∉ f.toList ∧ fold p ∉ namespaces.map fold then some ([p, d], f) else none
  | [d, f] => if isIdent d ∧ isIdent f ∧ ':' ∉ f.toList ∧ fold d ∉ namespaces.map fold then some ([d], f) else none
  | _ => none

/-- The places of a routine, a model: as one quoted name, as a path, and with the project and the dataset between one pair of backquotes. -/
def routinePlaces (s : String) : Option (List Place) := (routine? s).map fun (path, f) =>
  [⟨[], s⟩, ⟨path, f⟩] ++ match path with
    | [p, d] => [⟨[p ++ "." ++ d], f⟩]
    | _ => []

/-- 意味: `project.dataset.table` の形で、どの部分も、引用符の中にそのまま書ける文字だけからなること。 -/
def properTable (s : String) : Bool := match Analyzer.nameParts? s with
  | some (p, d, t) => isProject p && isWritten d && isWritten t
  | none => false

#guard ["p.d.orders", "my-project.d.2024-orders", "p.d.日別 売上"].all properTable && !["d.orders", "p.d.a`b", "p.d.a'b", "p.d.a:b", "p.d.a\\b", "p.d.a.b", "p.d.", "p.d.a\nb"].any properTable

/-- No routine has this form: the name of a project has no colon.

意味: `node:` の後の部分。`node:` で始まらなければ「なし」。例: `node:shop.mart.py_counts` では `shop.mart.py_counts`。 -/
def nodeTable? (fn : String) : Option String := match fn.toList with
  | 'n' :: 'o' :: 'd' :: 'e' :: ':' :: s => some (String.ofList s)
  | _ => none

theorem nodeTable_head {fn s : String} (h : nodeTable? fn = some s) : fn.toList.head? = some 'n' := by
  unfold nodeTable? at h
  split at h
  · rename_i e
    exact (congrArg List.head? e).trans rfl
  · cases h

/-- 意味: ノードのスクリプトが作る JavaScript の一時的な関数の、契約の相手としての名前（`Tree.tempCallee`）であること。例: `temp:shop.mart.orders:clean`。 -/
def isTempFunction (fn : String) : Bool := match fn.splitOn ":" with
  | ["temp", t, f] => properTable t && isWritten f && fn.toList.head? = some 't'
  | _ => false

/-- A name of BigQuery, without letter case: written in capital letters. -/
def isCapital (f : String) : Bool := isIdent f && f.toUpper = f && ':' ∉ f.toList && '.' ∉ f.toList

/-- 意味: 関数の登録の場所。`SEARCH` はカタログの一番上の 1 つ、`ML.PREDICT` は名前空間 `ML` の中の 1 つ、`d.f` は 2 つ、`p.d.f` は 3 つ、テーブルを作るプログラム `node:p.d.t` と、ノードの一時的な関数
`temp:p.d.t:f` は 1 つ。どの形でもなければ「なし」。 -/
def names (fn : String) : Option (List Place) :=
  match fn.splitOn "." with
  | [f] => if isCapital f then some [⟨[], f⟩] else none
  | [ns, f] => if ns ∈ namespaces ∧ isCapital f then some [⟨[ns], f⟩] else routinePlaces fn
  | _ => match nodeTable? fn with
    | some s => if properTable s = true then some [⟨[], fn⟩] else none
    | none => if isTempFunction fn = true then some [⟨[], fn⟩] else routinePlaces fn

/-- 意味: 1 つの関数の別の名前。解析器の答えには、いつも後ろの名前で現れる。 -/
def aliases : List (String × String) :=
  [("CEILING", "ceil"), ("POWER", "pow"), ("SUBSTRING", "substr"), ("CHARACTER_LENGTH", "char_length"), ("OCTET_LENGTH", "byte_length"),
   ("STDDEV", "stddev_samp"), ("VARIANCE", "var_samp"), ("REGEXP_SUBSTR", "regexp_extract")]

/-- The name of a function the analyzer has itself, in its answers. -/
def ownAnswered (fn : String) : String := "GoogleSQL:" ++ (aliases.lookup fn).getD (fold fn)

/-- 意味: 解析器が既に持っていて、Flowtract が意味を与えていない関数。宣言は要らない。 -/
def isOwn (fn : String) : Bool := decide (fn ∈ Analyzer.ownNames ∧ Tree.hasMeaning (ownAnswered fn) = false)

/-- 意味: 呼び出しではなく構文である名前と、結果の値のほかに文の意味を変える関数の名前。契約の相手にならない。 -/
def notCalls : List String :=
  ["AND", "OR", "NOT", "IN", "LIKE", "BETWEEN", "IS", "CASE", "CAST", "SAFE_CAST", "EXTRACT", "EXISTS", "ARRAY", "STRUCT", "INTERVAL", "UNNEST", "NEW", "WITH",
   "GROUPING", "COLLATE", "GRAPH_TABLE", "MATCH_RECOGNIZE", "PIVOT", "UNPIVOT", "TABLESAMPLE"]

/-! ## What cannot be declared -/

/-- 意味: 契約を解析器に宣言できない理由。

* `name` — 相手の名前が、宣言できる形でない。
* `builtin` — Flowtract が意味を与えている GoogleSQL の関数である。契約は、その意味に代わらない。
* `syntax` — 関数の呼び出しでなく構文であるか、照合順序のように結果の値のほかも変える。
* `model` — モデルの名前が `project.dataset.name` か `dataset.name` の形でない。
* `modelOfScalar` — 表関数でない関数の契約に、モデルが書かれている。
* `constsOfScalar` — 表関数でない関数の契約に、定数の引数が書かれている。
* `inputNames` — 表関数の契約の、入力の列の名前と型の数が違う。または、1 つの表に同じ名前の列がある。
* `paramNames` — 表関数でない関数の引数の名前の数が、引数の数と違う。同じ名前があるか、名前の無い引数が、名前のある引数の後にある。
* `optionNames` — 表関数の定数の引数の名前の数が、定数の引数の数と違う。引数の値を表の 1 行として受け取る契約で、名前が、その表の列の名前と違う。同じ名前があるか、名前の無い引数が、名前のある引数の後にある。
* `optionOrder` — 1 つの表関数の契約どうしで、定数の引数の順序が違う。`VECTOR_SEARCH` では、名前と順序が決まっている。
* `outputNames` — 出力の列に、名前が無いか、同じ名前がある。
* `type` — 解析器に見せられない型がある（配列の配列）。
* `callee` — 同じ相手の契約が 2 つある。1 つの関数に 2 つ以上の契約を書くときは、目印（`variant`）で見分ける。
* `twice` — 1 つの関数の 2 つの契約を、呼び出しから見分けられない。引数の数と型と名前、または入力の列と定数の引数が同じである。
* `rowTwice` — 1 つの表関数に 2 つの契約があり、その一方か両方が、引数の値を表の 1 行として受け取る（`takesRow`）。列の名前では見分けない。
* `fixed` — 表関数の契約が述べる、定数の引数の値が、無い引数か、無い項目か、型の違う値である。
* `undecided` — 結果の列か行数を決める定数の引数があるのに、契約がその値を述べていない。例: `ML.GENERATE_TEXT` の `flatten_json_output`。
* `letterCase` — 2 つの契約が、同じ関数かモデルを、大文字と小文字だけが違う名前で書いている。
* `procedure` — 効果の相手の手続きの名前が、1 つの部分だけからなる。既定のデータセットは、成果物から分からない。例: `load`。
* `sameName` — 2 つの契約が、既定のプロジェクトによっては同じ関数、モデル、手続きになる 2 つの名前を書いている。例: `mart.f` と `p.mart.f`。
* `mixed` — 1 つの関数の契約どうしで、形か、モデルの有無か、受け取る表の数が違う。
* `placements` — 1 つの関数の契約どうしで、新しい列の置き場所が違う。
* `placementOfOther` — 行ごとの表関数でないのに、新しい列の置き場所を述べている。効果が無いので、書いた人の思い違いである。
-/
inductive DeclareRefusal where
  | name (fn : String)
  | builtin (fn : String)
  | knownSame (fn : String)
  | knownTwice (fn : String)
  | syntax (fn : String)
  | model (fn model : String)
  | modelOfScalar (fn : String)
  | constsOfScalar (fn : String)
  | inputNames (fn : String)
  | paramNames (fn : String)
  | optionNames (fn : String)
  | optionOrder (fn : String)
  | outputNames (fn : String)
  | type (fn : String)
  | callee (fn : String)
  | twice (fn : String)
  | rowTwice (fn : String)
  | fixed (fn : String)
  | undecided (fn item : String)
  | letterCase (a b : String)
  | procedure (fn name : String)
  | sameName (a b : String)
  | mixed (fn : String)
  | placements (fn : String)
  | placementOfOther (fn : String)
  deriving DecidableEq, Repr

/-- 意味: 契約の書き方の誤りではなく、対応範囲の外であること。 -/
def DeclareRefusal.beyond : DeclareRefusal → Bool
  | .builtin _ | .syntax _ | .knownTwice _ => true
  | _ => false

/-- 意味: 名前空間と同じ名前のデータセットには、プロジェクトの名前が要ることを述べた文。 -/
def namespaceNote : String := ". A dataset with the name of a namespace of BigQuery (" ++ ", ".intercalate namespaces ++ "; letter case ignored) has to be written with its project, in the contract and in the SQL"

def DeclareRefusal.describe : DeclareRefusal → String
  | .name f => "the contract of " ++ f ++ ": the name is neither that of a function of BigQuery in capital letters (SEARCH, ML.NAME, AI.NAME) nor project.dataset.name nor dataset.name, nor node:project.dataset.table for the program that makes a table, nor temp:project.dataset.table:name for the temporary JavaScript function name in the SQL of that table" ++ namespaceNote
  | .builtin f => "the contract of " ++ f ++ ": Flowtract gives this function of GoogleSQL a meaning itself, and a contract cannot replace it; a call the conversion refuses uses it with arguments or options outside the supported range. A contract can add to what Flowtract knows only for a function of one row whose values it leaves open, with the types of its arguments and of its result as BigQuery has them (scalar)"
  | .knownSame f => "the contract of " ++ f ++ ": leave out the clause same: Flowtract already knows on what the value of this function rests, and the contract is about this value"
  | .knownTwice f => "two contracts are about the values of " ++ f ++ ". Flowtract takes one contract for a function of which it knows some facts itself, also where the types of the arguments differ. What to do: keep the contract the proof needs"
  | .syntax f => "the contract of " ++ f ++ ": this is a part of the syntax of GoogleSQL, or it changes more than the value of its result, so that a contract cannot describe it"
  | .model f m => "the contract of " ++ f ++ ": the name of the model, " ++ m ++ ", is not of the form project.dataset.name or dataset.name" ++ namespaceNote
  | .modelOfScalar f => "the contract of " ++ f ++ ": only a table function has a model"
  | .constsOfScalar f => "the contract of " ++ f ++ ": constant arguments are declared for table functions only; they are ordinary parameters of any other function"
  | .inputNames f => "the contract of " ++ f ++ ": the columns of the input table need one name each, all different (inputs)"
  | .paramNames f => "the contract of " ++ f ++ ": inputs names the parameters, one name each, all different, in their order; the parameters without a name (\"\") come first"
  | .optionNames f => "the contract of " ++ f ++ ": options names the constant arguments, one name each, all different; the ones without a name (\"\") come first. For arguments that need not be constant, a contract about a table function of a dataset leaves consts empty, takes the values as the one row of its last input table, and lists the columns of that table in options"
  | .optionOrder f => "the contracts of " ++ f ++ " list their constant arguments (options) in different orders" ++
      (if f = vectorSearch then "; the order of VECTOR_SEARCH is " ++ ", ".intercalate vectorOptions ++ ", or, where the call gives one value in place of the query table (a contract with one table), " ++ ", ".intercalate valueOptions ++ ", and the first one is always given" else "")
  | .outputNames f => "the contract of " ++ f ++ ": the columns of the output need one name each, all different, also from those of the input that it keeps"
  | .type f => "the contract of " ++ f ++ ": it has an array of arrays, which GoogleSQL does not have"
  | .callee f => "two contracts have the same callee " ++ f ++ ": give each a variant of its own"
  | .rowTwice f => "two contracts are about " ++ f ++ ", and at least one takes the values of the arguments as a row (options without consts). Such a contract has to be the only one for its function: write one contract that holds for every call"
  | .twice f => "two contracts are about " ++ f ++ " and nothing in a call tells them apart (letter case is ignored; the types of the input columns tell two contracts of a table function apart only if their results have the same columns). For a table function: give the columns of one of the tables other names in the SQL (AS) and in its contract (inputs), or write one contract if both say the same; for any other function, write one contract that holds for every call"
  | .fixed f => "the contract of " ++ f ++ ": fixed states a value for a constant argument it does not have, for a field that the STRUCT does not have, or of another type than the argument"
  | .undecided f x => "the contract of " ++ f ++ ": the value of " ++ x ++ " decides the columns or the number of the rows of the result, and the contract does not say for which value it is meant; state it in fixed"
  | .letterCase a b => "the contracts write " ++ a ++ " and " ++ b ++ ", which differ in letter case only and are one name for the analyzer: write one of them everywhere"
  | .procedure f p => "the contract of " ++ f ++ ": the procedure " ++ p ++ " is named without a dataset, and no artifact states a default dataset, so that a procedure of the pipeline could be meant unseen. Write project.dataset.name in the CALL and in the effect (statement)"
  | .sameName a b => "the contracts write " ++ a ++ " and " ++ b ++ ", which are one name if the project that runs the statements is the one written here, and no artifact states that project: two contracts could contradict each other unseen. Write the name in full everywhere, in the SQL too"
  | .mixed f => "the contracts of " ++ f ++ " differ in their form (rowwise, table, scalar, aggregate or window) or in the number of tables, or only some of them name a model"
  | .placements f => "the contracts of " ++ f ++ " do not state the same place of the new columns (placement); one function has one order: state it in all of them or in none"
  | .placementOfOther f => "the contract of " ++ f ++ ": only a table function that works row by row (rowwise) keeps the columns of its input, so that it has a place of the new ones (placement); in any other form the statement has no effect"

/-- All values are different, letter case ignored. -/
def distinctNames (l : List String) : Bool := decide (l.map fold).Nodup

mutual
/-- No array has arrays as elements. -/
def declarable : SqlType → Bool
  | .array (.array _) => false
  | .array t => declarable t
  | .struct fs => declarableFields fs
  | _ => true
def declarableFields : List (String × SqlType) → Bool
  | [] => true
  | (_, t) :: fs => declarable t && declarableFields fs
end

/-! ### The definition a contract was written for

A function that stays after the job is found by its name. If a statement of the closure makes it, the contract states the statement in its `variant`, behind a line that ends with the word
`definition`; what stands before the word tells two contracts of one function apart. The whole statement is taken, so that no option and no type of the definition can be forgotten. -/

/-- 意味: 目印を、最初の行と、その後に分けたもの。改行が無ければ「なし」。 -/
def headLine? (cs : List Char) : Option (List Char × List Char) :=
  match cs with
  | [] => none
  | c :: cs => if c = '\n' then some ([], cs) else (headLine? cs).map fun x => (c :: x.1, x.2)

/-- 意味: 目印の最初の行が、語 `definition` だけか、空白とその語で終わること。 -/
def defines (line : List Char) : Bool := line == "definition".toList || " definition".toList.isSuffixOf line

/-- 意味: 契約の目印 `variant` が述べる、関数を作る文。述べていなければ「なし」。 -/
def definitionOf? (variant : String) : Option String :=
  (headLine? variant.toList).bind fun x => if defines x.1 then some (String.ofList x.2) else none

/-- 意味: `text` で作る関数の契約の、目印。 -/
def definitionKey (text : String) : String := String.ofList ("definition".toList ++ '\n' :: text.toList)

/-- 意味: 契約の `callee` に書き足す、関数を作る文 `text` の書き出し。 -/
def definitionPart (text : String) : String := ", variant := " ++ (definitionKey text).quote

theorem headLine?_line : ∀ {line : List Char} (cs : List Char), '\n' ∉ line → headLine? (line ++ '\n' :: cs) = some (line, cs)
  | [], _, _ => by simp [headLine?]
  | c :: line, cs, h => by
    have h1 : c ≠ '\n' := fun e => h (e ▸ .head _)
    rw [List.cons_append, headLine?, ite_eq_right h1, headLine?_line cs fun e => h (.tail _ e)]
    rfl

/-- **The statement is read back from the variant, whatever stands before the word.** So a variant names one definition only.

題名: 目印の最初の行が語 definition で終わっていれば、その後の全体が、契約の書かれた、関数を作る文である

変数:
* `label` — 語 definition の前に書いたもの。空か、空白で終わる
* `text` — 関数を作る文。例: `CREATE OR REPLACE FUNCTION p.d.f(…) …` -/
theorem definitionOf?_key {label : List Char} (text : String) (hn : '\n' ∉ label) (hl : label = [] ∨ ∃ l, label = l ++ [' ']) :
    definitionOf? (String.ofList (label ++ "definition".toList ++ '\n' :: text.toList)) = some text := by
  have h1 : '\n' ∉ label ++ "definition".toList := by simp [hn]
  have h2 : defines (label ++ "definition".toList) = true := by
    rcases hl with rfl | ⟨l, rfl⟩
    · rfl
    · rw [defines, Bool.or_eq_true]; exact .inr (List.isSuffixOf_iff_suffix.2 ⟨l, by simp⟩)
  simp only [definitionOf?, String.toList_ofList, headLine?_line _ h1, Option.bind_some, h2, ite_true, String.ofList_toList]

/-- 意味: 契約が、行ごとの値を返す関数か、集約関数か、窓関数か、表関数（行ごとか、表の全体か）か。 -/
inductive Kind where
  | scalar | aggregate | window | rowwise | table
  deriving DecidableEq, Repr

def kindOf : Form → Kind
  | .scalar .. => .scalar | .aggregate .. => .aggregate | .window .. => .window
  | .rowwise .. => .rowwise | .table .. | .tables .. => .table

/-- 意味: 関数が受け取る表の、列の型。 -/
def tablesOf : Form → List (List SqlType)
  | .rowwise i _ | .table i _ => [i]
  | .tables is _ => is
  | _ => []

/-- `l` cut into parts of the given lengths. -/
def cutInto {α : Type} : List α → List Nat → List (List α)
  | _, [] => []
  | l, n :: ns => l.take n :: cutInto (l.drop n) ns

def Kind.isTable (k : Kind) : Bool := k = .rowwise || k = .table

/-- The output columns of a table function that the contract states. -/
def outOf : Form → List (String × SqlType)
  | .rowwise _ o | .table _ o | .tables _ o => o
  | _ => []

/-- 意味: データセットの中の表関数の契約が、引数の値を、最後の入力の表の 1 行として受け取ると述べていること（`Tree.byRow`）。 -/
def takesRow (c : ContractDecl) : Bool := !c.made && (routine? c.callee.fn).isSome && Tree.byRow c.contract

/-- 意味: 契約の、表関数の定数の引数の名前。書かれていなければ、どれも名前が無い。 -/
def optionsOf (c : ContractDecl) : List String := if takesRow c = true then [] else if c.options = [] then List.replicate c.consts.length "" else c.options

/-- 意味: 解析器に、表の引数として宣言する、契約の入力の表の列の型。引数の値の表は、表の引数ではない。 -/
def relationsOf (c : ContractDecl) : List (List SqlType) := if takesRow c = true then (tablesOf c.form).dropLast else tablesOf c.form

/-- Names of parameters: the ones without a name first, the others all different. -/
def wellNamed (l : List String) : Bool :=
  let named := l.dropWhile (· = "")
  distinctNames named && !named.contains "" && named.all isIdent

/-- 意味: 効果の `statement` が、手続きの名前でなく、書かれたままの EXECUTE IMMEDIATE の文であること。2 つの語の間には、空白か注釈がある。名前には、空白も `/` も無い。 -/
def isText (s : String) : Bool := s.toList.any fun c => c.isWhitespace || c = '/'

/-- 意味: 契約が述べる手続きの名前。どの文字を含むかは調べない。契約が効果を述べていないか、書かれたままの文の効果を述べていれば「なし」。 -/
def _root_.Flowtract.Translate.ContractDecl.procedure? (c : ContractDecl) : Option String := (c.effect.map (·.statement)).filter fun s => !isText s

/-- 意味: 契約が述べる、定数の引数の値の、型。引数か項目が無ければ「なし」。 -/
def fixedType? (c : ContractDecl) (x : Core.Fixed) : Option SqlType :=
  match c.consts[x.arg]? with
  | none => none
  | some t => if x.field = "" then some t else match t with
    | .struct fs => (fs.find? fun f => fold f.1 = fold x.field).map (·.2)
    | _ => none

def fixedOk (c : ContractDecl) (x : Core.Fixed) : Bool := match x.value, fixedType? c x with
  | .bool _, some .bool | .int _, some .int64 | .text _, some .string => true
  | _, _ => false

/-- The settings of functions of BigQuery whose value decides the columns of the result, as far as they were looked at. **The list is not complete**: of a function that is not here
(`ML.PREDICT`, `ML.FORECAST`, `AI.GENERATE_TABLE` and others) nothing is asked, and `constantsAsk` says that the contract has to hold for the values of the SQL.

意味: 結果の列を決める設定の項目と、その根拠。`ML.GENERATE_TEXT` では `flatten_json_output` と `ground_with_google_search`、`ML.GENERATE_EMBEDDING` では `flatten_json_output`。ほかの関数の設定は調べていない。 -/
def decidingRule : Grounded (String → List String) where
  grounds := [.states "bigqueryml-syntax-generate-text#output", .states "bigqueryml-syntax-generate-embedding#output"]
  rule fn := if fn = "ML.GENERATE_TEXT" then ["flatten_json_output", "ground_with_google_search"] else if fn = "ML.GENERATE_EMBEDDING" then ["flatten_json_output"] else []

/-- 意味: 結果の列を決める設定の項目（`decidingRule`）。 -/
def decidingFields : String → List String := decidingRule.rule

/-- 意味: 結果の列か行数を決めるのに、契約が値を述べていない引数か項目。`VECTOR_SEARCH` の `top_k` は、契約が行数を約束するときだけ数える。 -/
def undecided (c : ContractDecl) : List String :=
  ((decidingFields c.callee.fn).filter fun f => c.consts.zipIdx.any fun (t, i) => match t with
      | .struct fs => fs.any (fold ·.1 = f) && !c.fixed.any fun x => x.arg = i ∧ fold x.field = f
      | _ => false) ++
    if c.callee.fn = vectorSearch ∧ c.rows ≠ {} then
      (optionsOf c).zipIdx.filterMap fun (n, i) => if n = "top_k" ∧ !(c.fixed.any fun x => x.arg = i ∧ x.field = "") then some n else none
    else []

/-- 意味: 契約の相手が、値を定めきっていない組み込み関数（分かっていることだけがある関数）で、結果を 1 つ返す形なら、その関数。引数の型と結果の型が、その関数の
取るものであるときだけ。日付の部分のように、値でない引数を取る関数、集約関数、窓関数、呼び出しのたびに違う値を返す関数は「なし」。 -/
def knownFn? (c : ContractDecl) : Option Core.BuiltinFn := match c.form with
  | .scalar ps t =>
    let arg (t : SqlType) : Tree.SigArg := ⟨"REQUIRED", some (Tree.plainTy t), 1, none⟩
    match Tree.calledFor ⟨ownAnswered c.callee.fn, ⟨ps.map arg, arg t, 0, none⟩, false⟩ [] (some t) ps.length with
    | some (.fn (.builtin g)) => if g.sig ps = some t then some g else none
    | _ => none
  | _ => none

/-- 意味: 契約の相手が、解析器が初めから持ち、Flowtract が意味を与えていない、値を 1 つ返す組み込み関数であること。`SAFE.` を付けた呼び出しの契約を作れるのは、これだけである。
BigQuery は、利用者の関数、集約関数、窓関数に `SAFE.` を付けることを認めない。 -/
def guardable (c : ContractDecl) : Bool :=
  isOwn c.callee.fn && (match c.form with | .scalar .. => true | _ => false) && c.knows.isNone && c.consts = []

/-- 意味: 契約 `c` から作った、`SAFE.` を付けた呼び出しの契約のデータ。 -/
def ContractDecl.guard (c : ContractDecl) : ContractDecl := { c with callee := c.callee.guarded, digest := "SAFE. " ++ c.digest, guarded := true }

/-- 意味: 契約の並びに、相手が、値を定めきっていない組み込み関数なら、その関数を書き加え、`SAFE.` を付けた呼び出しの契約（`guardable`）を加えたもの。 -/
def withKnown (cs : List ContractDecl) : List ContractDecl :=
  let ks := cs.map fun c => { c with knows := knownFn? c }
  ks ++ (ks.filter guardable).map (·.guard)

/-- What is true of every contract as the project declares it, and rests on neither of the two things added here, is true of all. -/
theorem withKnown_all {P : ContractDecl → Prop} {cs : List ContractDecl} (h : ∀ c ∈ cs, P c) (h1 : ∀ c f, P c → P { c with knows := f }) (h2 : ∀ c, P c → P c.guard) :
    ∀ c ∈ withKnown cs, P c := by
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc; exact h1 _ _ (h x hx)
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hy).1
    exact h2 _ (h1 _ _ (h x hx))

/-- 意味: `VECTOR_SEARCH` の契約が、検索の表の代わりに 1 つの値（`query_value`）を渡す呼び出しについてのものであること。 -/
def valued (c : ContractDecl) : Bool := c.callee.fn = vectorSearch && c.options.contains queryValue

/-- 意味: 契約 1 つを断る理由。 -/
def refusal (c : ContractDecl) : List DeclareRefusal :=
  let f := c.callee.fn
  (match c.procedure? with
    | some p => if (GoogleSql.routineParts p).length < 2 then [.procedure f p] else []
    | none => []) ++
  (if f ∈ notCalls then [.syntax f] else if c.knows.isSome then (if c.same.isSome then [.knownSame f] else []) else if Tree.hasMeaning (ownAnswered f) = true then [.builtin f]
    else if (names f).isNone then [.name f] else []) ++
  (if (c.form.input ++ c.form.output ++ c.consts).all declarable then [] else [.type f]) ++
  (if c.placement.isSome ∧ kindOf c.form ≠ .rowwise then [.placementOfOther f] else []) ++
  if (kindOf c.form).isTable then
    (match c.callee.model with
      | some m => if (routinePlaces m).isNone then [.model f m] else []
      | none => []) ++
    (let ns := (tablesOf c.form).map (·.length)
     if c.inputs.length = ns.sum ∧ (cutInto c.inputs ns).all distinctNames ∧ "" ∉ c.inputs then [] else [.inputNames f]) ++
    (let ns := optionsOf c
     if (takesRow c = true → c.options = (Tree.rowColumns c.contract).map (·.1) ∧ c.options.all isIdent = true) ∧ ns.length = c.consts.length ∧ wellNamed ns then [] else [.optionNames f]) ++
    (if c.fixed.all (fixedOk c) then [] else [.fixed f]) ++ (undecided c).map (.undecided f) ++
    (let out := (outOf c.form).map (·.1)
     if distinctNames ((if kindOf c.form = .rowwise then c.inputs else []) ++ out) ∧ "" ∉ out then [] else [.outputNames f])
  else
    (if c.inputs = [] ∨ (c.inputs.length = c.form.input.length ∧ wellNamed c.inputs) then [] else [.paramNames f]) ++
    (if c.callee.model.isSome then [.modelOfScalar f] else []) ++ (if c.consts = [] ∧ c.options = [] then [] else [.constsOfScalar f]) ++
    (if c.fixed = [] then [] else [.fixed f])

/-- 意味: 契約の書く 2 つの名前が、同じものを指しうるのに（`GoogleSql.mayName`）、書き方が違うとき、その断る理由。 -/
def spelled (a b : String) : List DeclareRefusal :=
  if a = b then [] else if fold a = fold b then [.letterCase a b] else if GoogleSql.mayName a b then [.sameName a b] else []

/-- 意味: 2 つの契約が、同じ引数か項目に、違う値を述べること。どちらにも合う呼び出しは無い。 -/
def valuesApart (c c' : ContractDecl) : Bool :=
  c.fixed.any fun x => c'.fixed.any fun y => x.arg = y.arg ∧ fold x.field = fold y.field ∧ x.value ≠ y.value

/-- One contract and the ones after it. Of table functions the types and the stated values of the constant arguments tell two contracts apart as well; so do the types of the input columns, where the
results have the same columns: the bridge gives a call the columns of the first contract with its input names. A temporary function is found by its code as well (`Tree.Decls.codeCall`), so that two contracts about one name, with different code,
are told apart. -/
def clash (c c' : ContractDecl) : List DeclareRefusal :=
  let same := fold c.callee.fn = fold c'.callee.fn
  let sameModel := c.callee.model.map fold = c'.callee.model.map fold
  (if c.callee = c'.callee then [.callee c.callee.fn] else []) ++
  (if same ∧ (takesRow c || takesRow c') = true then [.rowTwice c.callee.fn] else []) ++
  (if same ∧ sameModel ∧ c.inputs.map fold = c'.inputs.map fold ∧
      (if (kindOf c.form).isTable then (optionsOf c).map fold = (optionsOf c').map fold ∧ c.consts = c'.consts ∧ valuesApart c c' = false ∧ (tablesOf c.form = tablesOf c'.form ∨ outOf c.form ≠ outOf c'.form) else c.form.input = c'.form.input) ∧
      ¬(isTempFunction c.callee.fn = true ∧ c.callee.variant ≠ c'.callee.variant) ∧ (takesRow c || takesRow c') = false
    then [.twice c.callee.fn] else []) ++
  (if c.knows.isSome ∧ c.knows = c'.knows then [.knownTwice c.callee.fn] else []) ++
  spelled c.callee.fn c'.callee.fn ++
  (if same ∧ (kindOf c.form ≠ kindOf c'.form ∨ c.callee.model.isSome ≠ c'.callee.model.isSome ∨ (tablesOf c.form).length ≠ (tablesOf c'.form).length)
    then (if valued c ≠ valued c' ∧ kindOf c.form = kindOf c'.form ∧ (c.callee.model.isSome || c'.callee.model.isSome) = false then [] else [.mixed c.callee.fn]) else []) ++
  (if same ∧ c.placement ≠ c'.placement then [.placements c.callee.fn] else []) ++
  (match c.callee.model, c'.callee.model with
    | some m, some m' => spelled m m'
    | _, _ => []) ++
  (match c.procedure?, c'.procedure? with
    | some p, some p' => spelled p p'
    | _, _ => [])

/-- The reasons of the contracts one by one and in pairs. -/
def pairRefusals : List ContractDecl → List DeclareRefusal
  | [] => []
  | c :: cs => refusal c ++ cs.flatMap (clash c) ++ pairRefusals cs

theorem spelled_none {a b : String} (h : spelled a b = []) (hm : GoogleSql.mayName a b = true) : a = b := by
  unfold spelled at h
  split at h
  · assumption
  · split at h
    · cases h
    · cases h

/-- **Two contracts are about one function only if they write one name.** So the contracts of a function are all found by its name, and their promises are held
together: contradictory ones have no run that satisfies both.

題名: 受け付けた契約の並びでは、既定のプロジェクトが何であっても同じ関数、モデル、手続きになりうる 2 つの名前は、同じに書かれている

変数:
* `cs` — プロジェクトの契約の並び
* `c`、`c'` — 違う場所にある 2 つの契約。例: 関数 `mart.f` の契約と、関数 `p.mart.f` の契約 -/
theorem one_spelling : ∀ {cs : List ContractDecl}, pairRefusals cs = [] → cs.Pairwise fun c c' =>
    (GoogleSql.mayName c.callee.fn c'.callee.fn = true → c.callee.fn = c'.callee.fn) ∧
    (∀ m ∈ c.callee.model, ∀ m' ∈ c'.callee.model, GoogleSql.mayName m m' = true → m = m') ∧
    ∀ p ∈ c.procedure?, ∀ p' ∈ c'.procedure?, GoogleSql.mayName p p' = true → p = p'
  | [], _ => .nil
  | c :: cs, h => by
    simp only [pairRefusals, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at h
    refine .cons (fun c' hc' => ?_) (one_spelling h.2)
    have := h.1.2 c' hc'
    simp only [clash, List.append_eq_nil_iff] at this
    refine ⟨spelled_none (by simp_all), fun m hm m' hm' => spelled_none ?_, fun p hp p' hp' => spelled_none ?_⟩
    · have h1 := this.1.2
      rw [Option.mem_def.1 hm, Option.mem_def.1 hm'] at h1; exact h1
    · have h1 := this.2
      rw [Option.mem_def.1 hp, Option.mem_def.1 hp'] at h1; exact h1

/-- The functions the contracts are about, in the order of their first contract. -/
def functions (cs : List ContractDecl) : List String := (cs.map (·.callee.fn)).eraseDups

/-- 意味: 表関数の、宣言する定数の引数の名前。その関数のどれかの契約が述べるもののすべて。名前の無いものが先に並ぶ。 -/
def declaredOptions (fn : String) (ds : List ContractDecl) : List String :=
  if fn = vectorSearch then vectorOptions
  else List.replicate ((ds.map fun c => (optionsOf c).count "").max?.getD 0) "" ++ (ds.flatMap fun c => (optionsOf c).filter (· ≠ "")).eraseDups

/-- 意味: 宣言した定数の引数のそれぞれを、契約 `c` の呼び出しが渡すかどうか。 -/
def givenBy (c : ContractDecl) (declared : List String) : List Bool :=
  declared.zipIdx.map fun (n, i) => if n = "" then decide (i < (optionsOf c).count "") else decide (n ∈ optionsOf c)

/-- 意味: 契約 `c` の呼び出しで、宣言する定数の引数の名前。検索の行を 1 つの値で渡す `VECTOR_SEARCH` では、その書き方の引数。 -/
def declaredFor (ds : List ContractDecl) (c : ContractDecl) : List String := if valued c then valueOptions else declaredOptions c.callee.fn ds

/-- The names of the arguments the contract gives, in the order of the declaration. -/
def inOrder (c : ContractDecl) (declared : List String) : List String := ((declared.zip (givenBy c declared)).filter (·.2)).map (·.1)

/-- 意味: 契約の並びを宣言できない理由の、すべて。定数の引数の順序は、宣言した順でなければ、値を取り違える。 -/
def refusals (cs : List ContractDecl) : List DeclareRefusal :=
  pairRefusals cs ++ (functions cs).filterMap fun f =>
    let ds := cs.filter (·.callee.fn = f)
    if ds.all fun c => !(kindOf c.form).isTable || (decide (optionsOf c = inOrder c (declaredFor ds c)) && (f ≠ vectorSearch || (optionsOf c).head? = vectorOptions.head?) && (!valued c || (tablesOf c.form).length = 1))
    then none else some (.optionOrder f)

/-! ## Registrations -/

/-- 意味: 解析器への登録 1 つ。

* `decls` — 表関数では、その関数についての契約のすべて。ほかの関数では、契約 1 つ。
* `context` — 登録の番号。解析器の答えは、呼び出しごとにこの番号を述べる。 -/
structure Registration where
  fn : String
  place : Place
  decls : List ContractDecl
  context : Nat

/-- The first number. The numbers of the functions of GoogleSQL are smaller; nothing depends on that,
because a contract is found by the name as well. -/
def firstContext : Nat := 1000001

/-- 意味: 1 つの関数の契約を、登録ごとに分けたもの。 -/
def groups (ds : List ContractDecl) : List (List ContractDecl) :=
  if ds.all fun c => (kindOf c.form).isTable then [ds] else ds.map ([·])

/-- 意味: すべての登録。関数の順に、その登録の場所の順。番号は、前から順に付ける。解析器が初めから持つ関数は含まない。 -/
def registrations (cs : List ContractDecl) : List Registration :=
  ((functions (cs.filter fun c => !isOwn c.callee.fn && c.knows.isNone)).flatMap fun f => ((names f).getD []).flatMap fun p =>
    (groups (cs.filter (·.callee.fn = f))).map fun ds => (f, p, ds)).zipIdx.map fun x =>
      ⟨x.1.1, x.1.2.1, x.1.2.2, firstContext + x.2⟩

/-- The group of the functions of a place: the namespace, `BigQuery`, or `routine`. It is never `GoogleSQL`. -/
def groupOf (p : Place) : String := match p.path with
  | [] => if '.' ∈ p.name.toList then "routine" else "BigQuery"
  | [ns] => if ns ∈ namespaces then ns else "routine"
  | _ => "routine"

def Registration.kind (r : Registration) : Kind := (r.decls.head?.map (kindOf ·.form)).getD .scalar

/-- 意味: 解析器の答えの中での名前。表関数は、登録した名前そのもの。ほかは、群の名前が前に付く。 -/
def Registration.answered (r : Registration) : String :=
  if r.kind.isTable then r.place.name else groupOf r.place ++ ":" ++ r.place.name

/-- 意味: 変換が使う、契約 `c` と登録 `r` の対応。ルーチンの名前は、大文字と小文字を区別する。 -/
def Registration.extern (r : Registration) (c : ContractDecl) : Tree.Extern where
  name := r.answered
  context := some r.context
  contract := c.contract
  given := if r.kind.isTable then givenBy c (declaredFor r.decls c) else []
  spelling := some ⟨r.fn, groupOf r.place = "routine", kindOf c.form ≠ .rowwise || c.placement.isSome⟩
  repeats := c.same.isSome
  exact := c.made

/-- 意味: 解析器が初めから持つ関数についての契約 `c` が答える呼び出しの名前。`SAFE.` を付けた呼び出しの契約では、目印（`Tree.safeMark`）を前に付ける。 -/
def ownName (c : ContractDecl) : String := if c.guarded then Tree.safeMark ++ ownAnswered c.callee.fn else ownAnswered c.callee.fn

/-- No such name counts as one with a meaning: the mark is in no name the analyzer or the reader gives. -/
theorem ownName_unknown {c : ContractDecl} (h : isOwn c.callee.fn = true) : Tree.hasMeaning (ownName c) = false := by
  unfold ownName
  split
  · cases hm : Tree.hasMeaning (Tree.safeMark ++ ownAnswered c.callee.fn) with
    | false => rfl
    | true =>
      obtain ⟨q, hq, s, e⟩ := Tree.hasMeaning_own hm
      have e := congrArg (fun x : String => x.toList.head?) e
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp [Tree.safeMark] at e
  · exact (of_decide_eq_true h).2

/-- 意味: 解析器が初めから持つ関数についての契約 `c` の対応。名前と、引数と結果の型で見分ける。 -/
def ownExtern (c : ContractDecl) : Tree.Extern where
  name := ownName c
  context := none
  contract := c.contract
  spelling := none

/-- 意味: 変換が使う、解析器の答えの中の関数と契約の対応。 -/
def externs (cs : List ContractDecl) : List Tree.Extern :=
  (registrations cs).flatMap (fun r => r.decls.map r.extern) ++ (cs.filter fun c => isOwn c.callee.fn).map ownExtern

/-- 意味: モデルの登録。モデルの名前、場所、番号。解析器の答えは、モデルを、場所での名前と番号で述べる。 -/
def models (cs : List ContractDecl) : List (String × Place × Int) :=
  (((cs.filterMap (·.callee.model)).eraseDups).flatMap fun m => ((routinePlaces m).getD []).map fun p => (m, p)).zipIdx.map fun ((m, p), i) =>
    (m, p, Int.ofNat i + 1)

/-! ### What the conversion knows -/

/-- The places of the columns with value semantics among themselves, from `n` on. -/
def placesFrom : Nat → List Schema.Column → List (Option Nat)
  | _, [] => []
  | n, c :: cs => if (columnType? c).isSome then some n :: placesFrom (n + 1) cs else none :: placesFrom n cs

/-- 意味: 宣言された表を、変換が使う形にしたもの。値の意味を持つ列だけに、行での位置がある。 -/
def layout (t : Schema.Table) : Tree.Layout := ⟨t.columns.map (·.name), (modelColumns t).map (·.2), placesFrom 0 t.columns⟩

/-- 意味: 変換が使う宣言。文が参照しうる表と、契約。 -/
def treeDecls (tables : List Schema.Table) (cs : List ContractDecl) : Tree.Decls where
  tables n := (tables.find? (·.table = n)).map layout
  externs := externs cs
  contracts := cs.map (·.contract)
  models := (models cs).map fun (m, p, i) => (p.name, i, m)

/-! ### A declaration is not taken for anything else -/

/-- 題名: 登録の番号は、すべて異なる

変数:
* `cs` — 契約の並び -/
theorem context_unique (cs : List ContractDecl) : ((registrations cs).map (·.context)).Nodup := by
  have h : ∀ (l : List (String × Place × List ContractDecl)), (l.zipIdx.map fun x => firstContext + x.2).Nodup := fun l => by
    have : (l.zipIdx.map fun x => firstContext + x.2) = (List.range l.length).map (firstContext + ·) := by
      rw [List.range_eq_range', ← List.zipIdx_map_snd 0 l, List.map_map]; rfl
    rw [this]
    exact List.Pairwise.map _ (fun a b h e => h (Nat.add_left_cancel e)) List.nodup_range
  unfold registrations
  rw [List.map_map]
  exact h _

/-- 題名: 契約が結び付く関数は、Flowtract が意味を与えた関数ではないので、読み取りが付け加える関数の呼び出しに使われることは無い

The parts the reader adds (`Tree.addedFn`) have the number 0 and the name of a function with a meaning.

変数:
* `tables` — 宣言された表
* `cs` — 契約の並び
* `n` — 関数の名前 -/
theorem extern_not_added (tables : List Schema.Table) (cs : List ContractDecl) (n : String) (hn : Tree.hasMeaning n = true) :
    (treeDecls tables cs).extern? n (Tree.addedFn n).sig = none := by
  unfold Tree.Decls.extern?
  refine Option.map_eq_none_iff.2 (List.find?_eq_none.2 fun e he h => ?_)
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  have h1 := (of_decide_eq_true h1).1
  rcases List.mem_append.1 he with he | he
  · obtain ⟨r, hr, he⟩ := List.mem_flatMap.1 he
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 he
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 hr
    have h2 := of_decide_eq_true h2
    simp only [firstContext, Tree.addedFn] at h2
    omega
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
    obtain ⟨-, h4⟩ := List.mem_filter.1 hd
    have h5 := ownName_unknown h4
    rw [show ownName d = n from h1, hn] at h5
    cases h5

theorem place_of {fn : String} {p : Place} (h : p ∈ (names fn).getD []) : ':' ∉ p.name.toList ∨ p.name.toList.head? = some 'n' ∨ p.name.toList.head? = some 't' := by
  have hr : p ∈ (routinePlaces fn).getD [] → ':' ∉ p.name.toList ∨ p.name.toList.head? = some 'n' ∨ p.name.toList.head? = some 't' := fun h => .inl <| by
    unfold routinePlaces routine? at h
    split at h
    · cases h
    · rename_i h0
      split at h
      · split at h
        · rename_i h2
          rcases List.mem_cons.1 h with rfl | h
          · exact h0
          · rcases List.mem_cons.1 h with rfl | h
            · exact h2.2.2.2.1
            · obtain rfl := List.mem_singleton.1 h; exact h2.2.2.2.1
        · cases h
      · split at h
        · rename_i h2
          rcases List.mem_cons.1 h with rfl | h
          · exact h0
          · obtain rfl := List.mem_singleton.1 h; exact h2.2.2.1
        · cases h
      · cases h
  have hc : ∀ {f : String}, isCapital f = true → ':' ∉ f.toList := fun h => by
    simp only [isCapital, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.2
  unfold names at h
  split at h
  · split at h
    · rename_i h1; obtain rfl := List.mem_singleton.1 h; exact .inl (hc h1)
    · cases h
  · split at h
    · rename_i h1; obtain rfl := List.mem_singleton.1 h; exact .inl (hc h1.2)
    · exact hr h
  · split at h
    · rename_i s hs
      split at h
      · obtain rfl := List.mem_singleton.1 h; exact .inr (.inl (nodeTable_head hs))
      · cases h
    · split at h
      · rename_i ht
        obtain rfl := List.mem_singleton.1 h
        unfold isTempFunction at ht
        split at ht
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
          exact .inr (.inr ht.2)
        · cases ht
      · exact hr h

theorem group_not_builtin (p : Place) (s : String) {q : String} (hq : q ∈ ["GoogleSQL:", "Flowtract:"]) (t : String) : groupOf p ++ ":" ++ s ≠ q ++ t := by
  intro h
  have h : (groupOf p ++ ":" ++ s).toList = (q ++ t).toList := congrArg _ h
  simp only [String.toList_append] at h
  have key : ∀ g ∈ "routine" :: "BigQuery" :: namespaces, g.toList ++ ":".toList ++ s.toList ≠ q.toList ++ t.toList := by
    intro g hg e
    simp only [namespaces, GoogleSql.functionSpaces, List.mem_cons, List.not_mem_nil, or_false] at hg hq
    rcases hq with rfl | rfl <;>
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at e
  refine key (groupOf p) ?_ h
  unfold groupOf
  split
  · split <;> simp
  · split
    · rename_i h1; exact .tail _ (.tail _ h1)
    · simp
  · simp

/-- 題名: 登録される契約は、どれも宣言された契約であり、その相手の名前の場所に置かれる -/
theorem registered {cs : List ContractDecl} {r : Registration} (h : r ∈ registrations cs) :
    r.place ∈ (names r.fn).getD [] ∧ ∀ c ∈ r.decls, c ∈ cs ∧ c.callee.fn = r.fn := by
  obtain ⟨⟨⟨f, p, ds⟩, i⟩, h1, rfl⟩ := List.mem_map.1 h
  obtain ⟨f', _, h2⟩ := List.mem_flatMap.1 (List.fst_mem_of_mem_zipIdx h1)
  obtain ⟨p', h3, h4⟩ := List.mem_flatMap.1 h2
  obtain ⟨ds', h5, e⟩ := List.mem_map.1 h4
  cases e
  refine ⟨h3, fun c hc => ?_⟩
  have : c ∈ cs.filter (·.callee.fn = f) := by
    unfold groups at h5
    split at h5
    · rw [List.mem_singleton.1 h5] at hc; exact hc
    · obtain ⟨x, h6, rfl⟩ := List.mem_map.1 h5; rw [List.mem_singleton.1 hc]; exact h6
  simpa using List.mem_filter.1 this

/-- The name of a registration has no part in common with those of the functions the conversion knows. -/
theorem answered_not_builtin {cs : List ContractDecl} {r : Registration} (hr : r ∈ registrations cs) {q : String} (hq : q ∈ ["GoogleSQL:", "Flowtract:"]) (s : String) :
    r.answered ≠ q ++ s := by
  intro hs
  unfold Registration.answered at hs
  split at hs
  · have h1 := place_of (registered hr).1
    rw [hs, String.toList_append] at h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp at h1
  · exact absurd hs (group_not_builtin _ _ hq _)

/-- **A contract with the name of a function of GoogleSQL is about one whose name counts nowhere as one with a meaning**: the names of the functions
of GoogleSQL start with `GoogleSQL:` in every answer, and no declaration has such a name. That `hasMeaning` leaves out no way to a meaning is
`Tree.Fn.Meant.known`; the two together are `meant_no_contract`.

題名: 契約が結び付くのは、宣言した外部の関数か、意味を与えている名前に数えられない GoogleSQL の関数だけである

変数:
* `cs` — 契約の並び
* `e` — 解析器の答えの中の関数と契約の対応の 1 つ
* `s` — GoogleSQL の関数の名前 -/
theorem externs_not_builtin (cs : List ContractDecl) :
    ∀ e ∈ externs cs, ∀ s, e.name = "GoogleSQL:" ++ s → e.context = none ∧ Tree.hasMeaning e.name = false := by
  intro e he s hs
  rcases List.mem_append.1 he with he | he
  · obtain ⟨r, hr, he⟩ := List.mem_flatMap.1 he
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 he
    exact absurd hs (answered_not_builtin hr (.head _) s)
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
    exact ⟨rfl, ownName_unknown (List.mem_filter.1 hc).2⟩

/-- No contract answers a function whose name has a meaning. -/
theorem known_no_contract (tables : List Schema.Table) (cs : List ContractDecl) {f : Tree.Fn} (hk : Tree.hasMeaning f.name = true) :
    (treeDecls tables cs).extern? f.name f.sig = none := by
  unfold Tree.Decls.extern?
  refine Option.map_eq_none_iff.2 (List.find?_eq_none.2 fun e he h' => ?_)
  have h1 : e.name = f.name := (of_decide_eq_true (Bool.and_eq_true_iff.1 h').1).1
  rw [← h1] at hk
  rcases List.mem_append.1 he with he | he
  · obtain ⟨r, hr, he⟩ := List.mem_flatMap.1 he
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 he
    obtain ⟨q, hq, s, hs⟩ := Tree.hasMeaning_own hk
    exact answered_not_builtin hr hq s hs
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
    have := ownName_unknown (List.mem_filter.1 hc).2
    exact absurd (hk.symm.trans this) nofun

/-- 題名: 変換が契約なしで意味を与える呼び出しに、契約が結び付くことは無い

**No contract takes the place of a meaning Flowtract has**: if the conversion gives a call a meaning when no contract answers it (as an expression, an aggregate
or a window function, or read as another call), no contract of a project answers this call.

変数:
* `tables` — 宣言された表
* `cs` — 契約の並び
* `f` — 解析器の答えの中の、呼び出された関数。例: `GoogleSQL:typeof` -/
theorem meant_no_contract (tables : List Schema.Table) (cs : List ContractDecl) {f : Tree.Fn} (h : f.Meant) :
    (treeDecls tables cs).extern? f.name f.sig = none := known_no_contract tables cs h.known

/-- Every contract of the list the conversion uses is a declared one. -/
theorem externs_declared {cs : List ContractDecl} {e : Tree.Extern} (h : e ∈ externs cs) : ∃ d ∈ cs, e.contract = d.contract := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨r, hr, h⟩ := List.mem_flatMap.1 h
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
    exact ⟨d, ((registered hr).2 d hd).1, rfl⟩
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
    exact ⟨d, (List.mem_filter.1 hd).1, rfl⟩

/-- 意味: 解析器の答えの中の名前 `n` とシグネチャ `g` の呼び出しが、契約 `d` の関数の呼び出しであること。宣言した関数では、答えが述べる番号が、その関数の
登録の番号である。解析器が初めから持つ関数では、名前がその関数の名前（`SAFE.` を付けた呼び出しの契約では、その前に目印を付けたもの）で、引数と結果の型が契約のとおりであり、Flowtract はその関数に意味を与えていない。 -/
def IsCallOf (cs : List ContractDecl) (n : String) (g : Tree.Sig) (d : ContractDecl) : Prop :=
  (∃ r ∈ registrations cs, (r.context : Int) = g.context ∧ r.answered = n ∧ d ∈ r.decls ∧ d.callee.fn = r.fn) ∨
    (n = ownName d ∧ Tree.hasMeaning n = false ∧ Tree.Extern.answers.expandedTypes g = d.form.input.map some ∧
      g.ret.type.bind Tree.Ty.sql? = d.form.output.head?)

theorem answers_call {cs : List ContractDecl} {e : Tree.Extern} (h : e ∈ externs cs) {g : Tree.Sig} (ha : e.answers g = true) :
    ∃ d ∈ cs, e.contract = d.contract ∧ IsCallOf cs e.name g d := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨r, hr, h⟩ := List.mem_flatMap.1 h
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
    obtain ⟨h1, h2⟩ := (registered hr).2 d hd
    refine ⟨d, h1, rfl, .inl ⟨r, hr, ?_, rfl, hd, h2⟩⟩
    exact of_decide_eq_true ha
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hd
    obtain ⟨h3, h4⟩ := of_decide_eq_true ha
    exact ⟨d, h1, rfl, .inr ⟨rfl, ownName_unknown h2, h3, h4⟩⟩

/-- 題名: 表関数でない呼び出しに対して見つかる契約は、答えが述べた関数についての契約である

変数:
* `cs` — 契約の並び
* `D` — 変換が使う宣言
* `n` — 答えの中での関数の名前
* `g` — 答えの中でのシグネチャ
* `c` — 見つかった契約 -/
theorem extern_registered {cs : List ContractDecl} {D : Tree.Decls} (hD : D.externs = externs cs) {n : String} {g : Tree.Sig}
    {c : Core.Contract} (h : D.extern? n g = some c) :
    ∃ d ∈ cs, c = d.contract ∧ d.callee.model = none ∧ IsCallOf cs n g d := by
  unfold Tree.Decls.extern? at h
  rw [hD] at h
  obtain ⟨e, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  have h2 := List.find?_some h1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  obtain ⟨⟨rfl, h3⟩, h4⟩ := h2
  obtain ⟨d, h5, h6, h7⟩ := answers_call (List.mem_of_find?_eq_some h1) h4
  exact ⟨d, h5, h6, by rw [h6] at h3; exact h3, h7⟩

/-- The name of a registration does not begin with the mark. -/
theorem answered_no_mark {cs : List ContractDecl} {r : Registration} (hr : r ∈ registrations cs) (s : String) : r.answered ≠ Tree.safeMark ++ s := by
  intro hs
  unfold Registration.answered at hs
  split at hs
  · have h1 := place_of (registered hr).1
    rw [hs, String.toList_append] at h1
    simp [Tree.safeMark] at h1
  · have hs := congrArg String.toList hs
    simp only [String.toList_append] at hs
    have key : ∀ g ∈ "routine" :: "BigQuery" :: namespaces, g.toList ++ ":".toList ++ r.place.name.toList ≠ Tree.safeMark.toList ++ s.toList := by
      intro g hg e
      simp only [namespaces, GoogleSql.functionSpaces, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Tree.safeMark] at e
    refine key (groupOf r.place) ?_ hs
    unfold groupOf
    split
    · split <;> simp
    · split
      · rename_i h1; exact .tail _ (.tail _ h1)
      · exact .head _
    · exact .head _

/-- **A call with `SAFE.` gets the contract made for it**, and only a function the analyzer has itself has one.

題名: `SAFE.` を付けた外部の関数の呼び出しは、その関数の契約から、`SAFE.` を付けた呼び出しのために作った契約だけに結び付く

変数:
* `cs` — 契約の並び
* `D` — 変換が使う宣言
* `f` — 解析器の答えの中の、`SAFE.` を付けて呼ばれた関数
* `g` — 変換が選んだ、呼び出しの相手 -/
theorem safe_callee {cs : List ContractDecl} {D : Tree.Decls} (hD : D.externs = externs cs) {f : Tree.Fn} (hf : f.safe = true) {g : Core.Callee}
    (h : Tree.scalarCallee D f = some g) : ∃ d ∈ cs, d.guarded = true ∧ f.name = ownAnswered d.callee.fn ∧ g = d.callee := by
  unfold Tree.scalarCallee at h
  simp only [hf, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨-, -, c, h1, h2⟩ := h
  obtain ⟨d, hd, rfl, -, hc⟩ := extern_registered hD h1
  have hg : g = d.callee := by
    split at h2
    · split at h2 <;> cases h2; rfl
    · cases h2
  rcases hc with ⟨r, hr, -, h3, -⟩ | ⟨h3, -⟩
  · exact absurd h3 (answered_no_mark hr _)
  · unfold ownName at h3
    split at h3
    · rename_i hy
      refine ⟨d, hd, hy, ?_, hg⟩
      have h3 := congrArg String.toList h3
      simp only [String.toList_append, List.append_cancel_left_eq] at h3
      exact String.toList_inj.1 h3
    · have h3 := congrArg (fun x : String => x.toList.head?) h3
      simp [ownAnswered, Tree.safeMark] at h3

/-- 題名: 表関数の呼び出しに対して見つかる契約は、答えが述べた関数と、渡されたモデル、列、定数の引数の型と値についての契約である

変数:
* `cs` — 契約の並び
* `D` — 変換が使う宣言
* `n` — 答えの中での関数の名前
* `g` — 答えの中でのシグネチャ
* `m` — 渡されたモデル
* `rs` — 答えの中の、渡された引数の形
* `vs` — 渡された定数の値
* `c` — 見つかった契約 -/
theorem tvf_registered {cs : List ContractDecl} {D : Tree.Decls} (hD : D.externs = externs cs) {n : String} {g : Tree.Sig} {m : Option String}
    {rs : List Tree.Kept} {vs : Core.Row} {c : Core.Contract} (h : D.tvf? n g m rs vs = some c) :
    ∃ d ∈ cs, c = d.contract ∧ d.callee.model = m ∧ Tree.namesFit c rs = true ∧ Tree.columnsFit c rs = true ∧ Tree.typesFit c g vs = true ∧
      c.meets (Tree.givenOf vs) = true ∧ IsCallOf cs n g d := by
  obtain ⟨e, h1, rfl, h2, -⟩ := D.tvf_only h
  rw [hD] at h1
  simp only [Tree.Extern.takes, Bool.and_eq_true, decide_eq_true_eq] at h2
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl, h3, -⟩, h4⟩, h8⟩, h11⟩, h9⟩, h10⟩, -⟩ := h2
  obtain ⟨d, h5, h6, h7⟩ := answers_call h1 h4
  exact ⟨d, h5, h6, by rw [h6] at h3; exact h3, h8, h11, h9, h10, h7⟩

/-- 題名: JavaScript の一時的な関数の代わりになるのは、そのノードの、その名前の関数について、その本体、引数の名前と順序、読み込むファイルの場所を書いた目印と、その型で宣言された契約だけである。文が、同じ引数でも結果が変わると述べていれば、同じ結果を約束する契約は代わりにならない

変数:
* `tables` — 宣言された表
* `cs` — 契約の並び
* `node` — 関数を作るノードの名前
* `name` — 関数の名前
* `code` — 関数の契約の目印。本体の前に、読み込むファイルの場所と引数の名前を置いたもの（`Tree.codeKey?`）
* `ps` — 引数の型
* `r` — 結果の型
* `v` — 文が、同じ引数でも結果が変わる（NOT DETERMINISTIC）と述べていること
* `x` — 答えの中での関数の名前と番号 -/
theorem code_declared {tables : List Schema.Table} {cs : List ContractDecl} {node name code : String} {ps : List Tree.Ty} {r : Tree.Ty} {v : Bool} {x : String × Int}
    (h : (treeDecls tables cs).env.codes node name code ps r v = some x) :
    ∃ d ∈ cs, d.callee = Tree.tempCallee node name code ∧ (v = true → d.same = none) ∧ ∃ is o, d.form = .scalar is o ∧ ps.map Tree.Ty.sql? = is.map some ∧ r.sql? = some o := by
  obtain ⟨e, he, -, h0, h1, hv, is, o, h2, h3⟩ := Tree.codeCall_some h
  obtain ⟨d, hd, e1, e2⟩ : ∃ d ∈ cs, e.contract = d.contract ∧ e.repeats = d.same.isSome := by
    rcases List.mem_append.1 he with h | h
    · obtain ⟨r, hr, h⟩ := List.mem_flatMap.1 h
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
      exact ⟨d, ((registered hr).2 d hd).1, rfl, rfl⟩
    · obtain ⟨d, -, rfl⟩ := List.mem_map.1 h
      cases h0
  rw [e1] at h1 h2
  exact ⟨d, hd, h1, fun hs => by have := hv hs; rw [e2] at this; simpa using this, is, o, h2, h3⟩

/-! ## The messages -/

mutual
/-- 意味: 値の型の、解析器の型（`googlesql.TypeProto`）。 -/
def typeMsg : SqlType → Msg
  | .bool => Analyzer.simpleType "TYPE_BOOL"
  | .int64 => Analyzer.simpleType "TYPE_INT64"
  | .float64 => Analyzer.simpleType "TYPE_DOUBLE"
  | .string => Analyzer.simpleType "TYPE_STRING"
  | .date => Analyzer.simpleType "TYPE_DATE"
  | .timestamp => Analyzer.simpleType "TYPE_TIMESTAMP"
  | .json => Analyzer.simpleType "TYPE_JSON"
  | .numeric => Analyzer.simpleType "TYPE_NUMERIC"
  | .bignumeric => Analyzer.simpleType "TYPE_BIGNUMERIC"
  | .bytes => Analyzer.simpleType "TYPE_BYTES"
  | .time => Analyzer.simpleType "TYPE_TIME"
  | .datetime => Analyzer.simpleType "TYPE_DATETIME"
  | .interval => Analyzer.simpleType "TYPE_INTERVAL"
  | .geography => Analyzer.simpleType "TYPE_GEOGRAPHY"
  | .range r => Analyzer.rangeType (Analyzer.simpleType ("TYPE_" ++ r.text))
  | .array t => Analyzer.arrayType (typeMsg t)
  | .struct fs => .mk "googlesql.TypeProto"
      [("type_kind", [.enum "TYPE_STRUCT"]),
       ("struct_type", [.msg (.mk "googlesql.StructTypeProto" (match fieldMsgs fs with | [] => [] | l => [("field", l)]))])]
def fieldMsgs : List (String × SqlType) → List Val
  | [] => []
  | (n, t) :: fs => .msg (.mk "googlesql.StructFieldProto" [("field_name", [.str n]), ("field_type", [.msg (typeMsg t)])]) :: fieldMsgs fs
end

def argMsg (kind cardinality : String) (type : Option SqlType) (options : List (String × List Val)) : Msg :=
  .mk "googlesql.FunctionArgumentTypeProto"
    ([("kind", [.enum kind])] ++ (match type with | some t => [("type", [.msg (typeMsg t)])] | none => []) ++
      [("num_occurrences", [.int (-1)]),
       ("options", [.msg (.mk "googlesql.FunctionArgumentTypeOptionsProto" ([("cardinality", [.enum cardinality])] ++ options))])])

def signatureMsg (args : List Msg) (ret : Msg) (context : Nat) : Msg :=
  .mk "googlesql.FunctionSignatureProto"
    ((if args.isEmpty then [] else [("argument", args.map Val.msg)]) ++ [("return_type", [.msg ret]), ("context_id", [.int context])])

/-- The options of a parameter with this name. The first parameter of a function may be given without its name. -/
def named (name : String) (byPosition : Bool) : List (String × List Val) :=
  if name = "" then [] else [("argument_name", [.str name]), ("named_argument_kind", [.enum (if byPosition then "POSITIONAL_OR_NAMED" else "NAMED_ONLY")])]

/-- The signature of one contract of a function that is no table function. -/
def callSignature (r : Registration) : Option Msg := r.decls.head?.map fun c =>
  signatureMsg (c.form.input.zipIdx.map fun (t, i) => argMsg "ARG_KIND_EXPR_FIXED" "REQUIRED" (some t) (named (c.inputs.getD i "") (i = 0)))
    (.mk "googlesql.FunctionArgumentTypeProto"
      ([("kind", [.enum "ARG_KIND_EXPR_FIXED"])] ++ (c.form.output.head?.toList.map fun t => ("type", [.msg (typeMsg t)])) ++ [("num_occurrences", [.int 1])])) r.context

/-- A function that is no table function, with the registrations `rs` of one place. -/
def functionMsg (p : Place) (kind : Kind) (rs : List Registration) : Msg :=
  .mk "googlesql.FunctionProto"
    ([("name_path", [.str p.name]), ("group", [.str (groupOf p)]),
      ("mode", [.enum (match kind with | .aggregate => "AGGREGATE" | .window => "ANALYTIC" | _ => "SCALAR")]),
      ("signature", rs.filterMap fun r => (callSignature r).map .msg)] ++
      if kind = .window then [("options", [.msg (.mk "googlesql.FunctionOptionsProto"
        [("supports_over_clause", [.bool true]), ("window_ordering_support", [.enum "ORDER_OPTIONAL"])])])] else [])

/-- All columns of the argument at the place `i`. -/
def copied (i : Nat) : Val :=
  .msg (.mk "googlesql.TVFRelationColumnProto" [("name", [.str (toString i)]), ("is_passthrough_column", [.bool true])])

def columnMsgs (type : String) (cols : List (String × SqlType)) : List Val :=
  cols.map fun c => .msg (.mk type [("name", [.str c.1]), ("type", [.msg (typeMsg c.2)])])

/-- The value of an argument that is left out. -/
def omittedOptions : List (String × List Val) := match Tree.omitted with
  | some (.str s) => [("default_value", [.msg (.mk "googlesql.ValueProto" [("string_value", [.str s])])]), ("default_value_type", [.msg (typeMsg .string)])]
  | _ => []

def fixedMsg : Core.FixedValue → Msg
  | .bool b => .mk "googlesql.ValueProto" [("bool_value", [.bool b])]
  | .int i => .mk "googlesql.ValueProto" [("int64_value", [.int i])]
  | .text s => .mk "googlesql.ValueProto" [("string_value", [.str s])]

/-- The value the contract states of its constant argument `i`, whose type is `t`: a part it says nothing of is an empty message. -/
def statedValue (c : ContractDecl) (i : Nat) (t : SqlType) : Option Msg :=
  match c.fixed.filter (·.arg = i), t with
  | [], _ => none
  | xs, .struct fs => some (.mk "googlesql.ValueProto" [("struct_value", [.msg (.mk "googlesql.ValueProto.Struct"
      [("field", fs.map fun f => .msg (((xs.find? fun x => fold x.field = fold f.1).map (fixedMsg ·.value)).getD (.mk "googlesql.ValueProto" [])))])])])
  | x :: _, _ => some (fixedMsg x.value)

/-- What the contract states of the constant arguments of a call, in the order `declared` of the declaration. -/
def constantCases (c : ContractDecl) (declared : List String) : List Msg :=
  let given := givenBy c declared
  given.zipIdx.map fun (g, i) => match g, c.consts[(given.take i).count true]? with
    | true, some t => argMsg "ARG_KIND_EXPR_FIXED" "REQUIRED" (some t) (match statedValue c ((given.take i).count true) t with
      | some v => [("default_value", [.msg v])]
      | none => [])
    | _, _ => argMsg "ARG_KIND_VOID" "OPTIONAL" none []

/-- 意味: 表関数の、契約 `c` の呼び出しの場合。引数の順に、モデル、表の列、定数の引数の型と値を述べ、そのときの結果の列を述べる。 -/
def caseMsg (cs : List ContractDecl) (r : Registration) (ret : ContractDecl → Msg) (c : ContractDecl) : List Msg :=
  let options := constantCases c (declaredFor r.decls c)
  let relations := (cutInto c.inputs ((tablesOf c.form).map (·.length))).map fun names => argMsg "ARG_KIND_RELATION" "REQUIRED" none
    [("extra_relation_input_columns_allowed", [.bool (kindOf c.form = .rowwise)]),
     ("relation_input_schema", [.msg (.mk "googlesql.TVFRelationProto"
       ((if names.isEmpty then [] else [("column", names.map fun n => .msg (.mk "googlesql.TVFRelationColumnProto" [("name", [.str n])]))]) ++ [("is_value_table", [.bool false])]))])]
  let args := if r.fn = vectorSearch then relations.take 1 ++ options.take 1 ++ relations.drop 1 ++ options.drop 1 else relations ++ options
  match c.callee.model with
  | none => [signatureMsg args (ret c) r.context]
  | some m => ((models cs).filter (·.1 = m)).map fun x =>
      signatureMsg (.mk "googlesql.FunctionArgumentTypeProto" [("kind", [.enum "ARG_KIND_MODEL"]), ("num_occurrences", [.int x.2.2])] :: args) (ret c) r.context

/-- A table function: the arguments it takes, and one case per contract with the columns of its calls. -/
def tableFunctionMsg (cs : List ContractDecl) (r : Registration) (c : ContractDecl) : Msg :=
  let model := c.callee.model.isSome
  let relation := argMsg "ARG_KIND_RELATION" "REQUIRED" none [("extra_relation_input_columns_allowed", [.bool true])]
  let relations := (relationsOf c).map fun _ => relation
  let options := declaredFor r.decls c
  let option := fun (n : String) (byPosition : Bool) => argMsg "ARG_KIND_EXPR_ARBITRARY" "OPTIONAL" none (named n byPosition ++ omittedOptions)
  let args := (if model then [argMsg "ARG_KIND_MODEL" "REQUIRED" none []] else []) ++
    if r.fn = vectorSearch then
      relations.take 1 ++ [argMsg "ARG_KIND_EXPR_ARBITRARY" "REQUIRED" none []] ++ relations.drop 1 ++ (options.drop 1).map fun n => option n (n = "query_column_to_search")
    else relations ++ options.map (option · false) ++
      if takesRow c = true then (Tree.rowColumns c.contract).map fun x => argMsg "ARG_KIND_EXPR_FIXED" "REQUIRED" (some x.2) (named x.1 true) else []
  let ret (d : ContractDecl) : Msg :=
    let whole (i : Nat) (name : String) : Val :=
      .msg (.mk "googlesql.TVFRelationColumnProto" [("name", [.str (toString i ++ ":" ++ name)]), ("is_passthrough_column", [.bool true])])
    let table := if kindOf d.form = .rowwise then [copied (if model then 1 else 0)] else []
    let new := columnMsgs "googlesql.TVFRelationColumnProto" (outOf d.form)
    let cols := if d.made then (if valued d then [] else [whole 2 "query"]) ++ [whole 0 "base"] ++ columnMsgs "googlesql.TVFRelationColumnProto" [("distance", .float64)]
      else if d.contract.place = .before then new ++ table else table ++ new
    .mk "googlesql.FunctionArgumentTypeProto"
      [("kind", [.enum "ARG_KIND_RELATION"]), ("num_occurrences", [.int (-1)]),
       ("options", [.msg (.mk "googlesql.FunctionArgumentTypeOptionsProto"
         [("cardinality", [.enum "REQUIRED"]),
          ("relation_input_schema", [.msg (.mk "googlesql.TVFRelationProto"
            ((if cols.isEmpty then [] else [("column", cols)]) ++ [("is_value_table", [.bool false])]))])])])]
  .mk "googlesql.TableValuedFunctionProto"
    [("name_path", [.str r.place.name]), ("type", [.enum "BASIS_TVF"]),
     ("signatures", (signatureMsg args (ret c) r.context :: if takesRow c = true then [] else (r.decls.filter (!·.made)).flatMap (caseMsg cs r ret)).map .msg)]

/-- 意味: カタログに載せるもの 1 つ。`path` のカタログの、項目 `field` に置く。 -/
structure Entry where
  path : List String
  field : String
  name : String
  msg : Msg

/-- 意味: 登録をカタログに載せたもの。表関数でない関数の契約は、場所ごとに、1 つの関数の別々のシグネチャになる。 -/
def functionEntries (cs : List ContractDecl) (rs : List Registration) : List Entry :=
  ((rs.map fun r => (r.fn, r.place)).eraseDups).filterMap fun (f, p) => do
    let here := rs.filter fun r => r.fn = f ∧ r.place = p
    let r ← here.head?
    let c ← r.decls.head?
    some (if (kindOf c.form).isTable then ⟨p.path, "custom_tvf", p.name, tableFunctionMsg cs r c⟩
      else ⟨p.path, "custom_function", p.name, functionMsg p (kindOf c.form) here⟩)

/-- 意味: 文の中の語の並び。語は、英数字と `_` の続く部分で、大文字と小文字を区別しない。

例: ``ML.`Generate_Text`(MODEL m`` の語は、`ml`、`generate_text`、`model`、`m`。 -/
def words (s : String) : List (List Char) :=
  ((fold s).toList.splitOnP fun c => !(c.isAlphanum || c = '_')).filter (· ≠ [])

/-- 意味: 文に、契約の関数の名前の全体と、モデルがあればその名前の全体が、語の並びとして現れること。コメントの中でもよい。`AI.GENERATE_TEXT` だけを書いた文は、
`ML.GENERATE_TEXT` を挙げていない。名前を特別な書き方（エスケープや、名前の途中のコメント）で書いた呼び出しは見落とすが、そのときは
モデルが宣言されず、解析器が文を断る。 -/
def mentions (sql : String) (c : ContractDecl) : Bool :=
  let ws := words sql
  within (words c.callee.fn) ws && c.callee.model.all fun m => within (words m) ws
where
  within (n : List (List Char)) : List (List Char) → Bool
    | [] => false
    | w :: ws => n.isPrefixOf (w :: ws) || within n ws

/-- The models of the contracts `used`, with the numbers they have among all contracts `cs`. -/
def modelEntries (cs used : List ContractDecl) : List Entry :=
  ((models cs).filter fun (m, _, _) => used.any fun c => c.callee.model = some m).map fun (_, p, i) =>
    ⟨p.path, "model", p.name, .mk "googlesql.SimpleModelProto" [("id", [.int i]), ("name", [.str p.name])]⟩

/-- 意味: 語の並びの中に、名前を付けて渡す引数 `query_value =>` があること。 -/
def givesValue : List Tree.Token → Bool
  | [] => false
  | .word w :: .sign '=' :: .sign '>' :: ts => fold w = queryValue || givesValue ts
  | _ :: ts => givesValue ts

/-- **The two forms of `VECTOR_SEARCH` are declared one at a time**, by what the statement writes: with `query_value` the contracts about it, otherwise the others. The numbers of the
registrations are those of all contracts, so that they are found again in the answer.

意味: 登録 `r` のうち、文 `sql` を解析する要求で宣言する契約だけを残したもの。`VECTOR_SEARCH` では、文が `query_value` を渡すかどうかに合う契約。合うものが無ければ、そのまま。 -/
def Registration.forText (sql : String) (r : Registration) : Registration :=
  if r.fn ≠ vectorSearch then r else match r.decls.filter fun c => valued c = givesValue (Tree.tokensSeen sql.toList) with
    | [] => r
    | ds => { r with decls := ds }

/-- 意味: 契約から作る、カタログに載せるもののすべて。モデルは、文が名前を挙げる契約のものだけを載せる。 -/
def contractEntries (cs : List ContractDecl) (sql : String) : List Entry :=
  functionEntries cs ((registrations cs).map (·.forText sql)) ++ modelEntries cs (cs.filter (mentions sql))

/-! ### Functions of BigQuery the analyzer does not know

`MAX_BY`, `MIN_BY`, `CONTAINS_SUBSTR` and `ML.DISTANCE` are functions of BigQuery that the GoogleSQL source does not have. The request declares them with the types of
their pages. An optional argument is not declared (`json_scope` of `CONTAINS_SUBSTR`): the analyzer refuses a call that gives it. -/

/-- 意味: 解析器の知らない、BigQuery の関数 1 つの宣言。`space` は、名前空間（`ML` など）があれば、その名前。名前は、GoogleSQL の関数と同じ形で答えに現れる。 -/
def ownFunction (name mode : String) (args : List Msg) (ret : Msg) (space : List String := []) : Entry :=
  ⟨space, "custom_function", name, .mk "googlesql.FunctionProto"
    [("name_path", (space.map fold ++ [name]).map .str), ("group", [.str "GoogleSQL"]), ("mode", [.enum mode]), ("signature", [.msg (signatureMsg args ret 1)])]⟩

/-- 意味: 解析器の知らない、BigQuery の関数の宣言のうち、文 `sql` を解析する要求に載せるもの。`MAX_BY` と `MIN_BY` は、任意の型の値と、順序のある型のキーを取り、値の型を返す。`CONTAINS_SUBSTR` は、任意の
型の値と文字列を取り、BOOL を返す。`ML.DISTANCE` は、同じ型の配列 2 つと、省いてもよい文字列を取り、FLOAT64 を返す。名前空間を作るので、文がこの名前を挙げるときだけ載せる（`ml` という名前の
データセットがある文を、断らないため）。 -/
def ownFunctions (sql : String) : List Entry :=
  let result (kind : String) (t : List (String × List Val)) : Msg := .mk "googlesql.FunctionArgumentTypeProto" ([("kind", [.enum kind])] ++ t ++ [("num_occurrences", [.int 1])])
  let by_ (name : String) := ownFunction name "AGGREGATE" [argMsg "ARG_KIND_EXPR_ANY_1" "REQUIRED" none [],
    argMsg "ARG_KIND_EXPR_ANY_2" "REQUIRED" none [("must_support_ordering", [.bool true])]] (result "ARG_KIND_EXPR_ANY_1" [])
  [by_ "max_by", by_ "min_by",
   ownFunction "contains_substr" "SCALAR" [argMsg "ARG_KIND_EXPR_ARBITRARY" "REQUIRED" none [], argMsg "ARG_KIND_EXPR_FIXED" "REQUIRED" (some .string) []]
     (result "ARG_KIND_EXPR_FIXED" [("type", [.msg (typeMsg .bool)])])] ++
  if mentions.within (words "ML.DISTANCE") (words sql) then
    let vector := argMsg "ARG_KIND_EXPR_ARRAY_ANY_1" "REQUIRED" none []
    [ownFunction "distance" "SCALAR" [vector, vector, argMsg "ARG_KIND_EXPR_FIXED" "OPTIONAL" (some .string) []]
      (result "ARG_KIND_EXPR_FIXED" [("type", [.msg (typeMsg .float64)])]) ["ML"]]
  else []

/-- The tables, each under its whole name at the root and in its places below it (`Analyzer.placesOf?`). -/
def tableEntries (tables : List Schema.Table) : Except Analyzer.RequestRefusal (List Entry) := do
  let ls ← tables.mapM fun t => match Analyzer.placesOf? t.table with
    | none => .error (.tableName t.table)
    | some ps => do
      let below ← ps.mapM fun p => do .ok (⟨p.1, "table", p.2, ← Analyzer.tableProto t p.2⟩ : Entry)
      .ok (⟨[], "table", t.table, ← Analyzer.tableProto t t.table⟩ :: below)
  .ok ls.flatten

/-! ## The catalog -/

/-- What a catalog holds itself, field by field. -/
def fieldsAt (es : List Entry) : List (String × List Val) :=
  ["table", "custom_function", "custom_tvf", "model"].filterMap fun f =>
    match es.filter fun e => e.path = [] ∧ e.field = f with
    | [] => none
    | l => some (f, l.map (Val.msg ·.msg))

/-- 意味: カタログ。`path` の先頭の名前ごとに、その名前のカタログを中に作る。`depth` は入れ子の深さ。 -/
def catalogMsg : (depth : Nat) → (name : String) → (extra : List (String × List Val)) → List Entry → Msg
  | 0, name, extra, es => .mk "googlesql.SimpleCatalogProto" ([("name", [.str name])] ++ fieldsAt es ++ extra)
  | depth + 1, name, extra, es =>
    let subs := (es.filterMap (·.path.head?)).eraseDups.map fun n =>
      Val.msg (catalogMsg depth n [] ((es.filter (·.path.head? = some n)).map fun e => { e with path := e.path.tail }))
    .mk "googlesql.SimpleCatalogProto"
      ([("name", [.str name])] ++ fieldsAt es ++ (if subs.isEmpty then [] else [("catalog", subs)]) ++ extra)

theorem fieldsAt_named (es : List Entry) : (fieldsAt es).lookup "named_type" = none := by
  rw [List.lookup_eq_none_iff]
  intro p hp
  obtain ⟨f, hf, h⟩ := List.mem_filterMap.1 hp
  split at h
  · cases h
  · cases h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp

/-- The types with a name that are given for the root catalog are what it holds under `named_type`. -/
theorem catalogMsg_named (n : Nat) (b : List Val) (types : List Val) (es : List Entry) :
    (catalogMsg (n + 1) "root" [("builtin_function_options", b), ("named_type", types)] es).get? "named_type" = some types := by
  unfold catalogMsg Msg.get?
  dsimp only [Msg.fields]
  rw [List.lookup_append, List.lookup_append, List.lookup_append, fieldsAt_named]
  split <;> simp [List.lookup]

/-- 意味: 大文字と小文字だけが違う、カタログの中の名前の組。解析器はこれらを区別できない。同じ場所の同じ名前も含む。 -/
def confused : List Entry → List (String × String)
  | [] => []
  | e :: es => (es.filterMap fun e' =>
      if e.field = e'.field ∧ e.path.map fold = e'.path.map fold ∧ fold e.name = fold e'.name then some (e.name, e'.name)
      else match (e.path.zip e'.path).find? fun x => x.1 ≠ x.2 with
        | some (a, b) => if fold a = fold b then some (a, b) else none
        | none => none) ++ confused es

/-! ## The request -/

/-- 意味: 要求を作れない理由。 -/
inductive AskRefusal where
  | table (r : Analyzer.RequestRefusal)
  | contract (r : DeclareRefusal)
  /-- Names that differ in letter case only. -/
  | confused (a b : String)
  /-- Two columns of one table with the same name, letter case ignored. -/
  | columns (table : String)
  deriving DecidableEq, Repr

def AskRefusal.describe : AskRefusal → String
  | .table r => r.describe
  | .contract r => r.describe
  | .confused a b => "the names " ++ a ++ " and " ++ b ++ " are the same for the analyzer, which ignores letter case"
  | .columns t => "table " ++ t ++ ": two columns have the same name (letter case is ignored)"

/-- 意味: 語の並びの中に、名前が `fn`（大文字）の関数の呼び出しがあること。`before` は、読んだ語（後ろから）。 -/
def callsFn (fn : String) : List Tree.Token → List Tree.Token → Bool
  | _, [] => false
  | before, .sign '(' :: ts => Tree.nameBefore before = fn || callsFn fn (.sign '(' :: before) ts
  | before, t :: ts => callsFn fn (t :: before) ts

/-- **What a request declares**: the contracts of the project and, where the statement calls `VECTOR_SEARCH` and the project has no contract for it, the function
with the columns the reference page gives its result. The contracts made from the answers (`ContractDecl.made`) change no request. Their number is that of this
declaration, because it comes last in both lists; were it another, no contract would be found for the call.

意味: 文 `sql` を解析する要求に載せる契約。プロジェクトの契約と、文が呼ぶのに契約の無い `VECTOR_SEARCH` の、列の決まらない宣言。 -/
def declaredIn (cs : List ContractDecl) (sql : String) : List ContractDecl :=
  let own := cs.filter (!·.made)
  if callsFn vectorSearch [] (Tree.tokensSeen sql.toList) && !own.any (·.callee.fn = vectorSearch) then own ++
    [({ value := givesValue (Tree.tokensSeen sql.toList), options := if givesValue (Tree.tokensSeen sql.toList) then [queryValue] else [] } : Searched).contract 0] else own

/-- A type of the root catalog is looked up only where a type is written, whatever the letter case, and after the names the analyzer has itself; tables, columns, functions and variables
of the same name are kept apart from it (`SimpleCatalog::GetType`).

意味: 解析器に渡すカタログの、型の別名。どれも、その型そのものを指す（`Schema.typeAliases`）。 -/
def namedTypes : List Msg := Schema.typeAliases.filterMap fun x =>
  (Analyzer.typeProto? x.type).map fun t => .mk "googlesql.SimpleCatalogProto.NamedTypeProto" [("name", [.str x.name]), ("type", [.msg t])]

/-- 意味: 1 つの文を解析する要求。文が参照しうるテーブルと、契約から作った宣言を、カタログに載せる。どの節がどこに書かれて
いるかも答えさせる（定数の書き方と、呼び出しの名前の書き方を確かめるため）。 -/
def ask (s : Analyzer.Settings) (tables : List Schema.Table) (cs : List ContractDecl) (sql : String) :
    Except (List AskRefusal) Msg := do
  let ts ← (tableEntries tables).mapError fun r => [.table r]
  let es := ts ++ ownFunctions sql ++ contractEntries (declaredIn cs sql) sql
  let bad := (refusals (cs.filter fun c => !c.made && !c.guarded)).map .contract ++
    (tables.filter fun t => !distinctNames (t.columns.map (·.name))).map (.columns ·.table) ++
    (confused es).map fun x => .confused x.1 x.2
  if bad ≠ [] then .error bad
  let lang := Analyzer.languageOptions s
  let cat := catalogMsg 3 "root" [("builtin_function_options", [.msg (.mk "googlesql.GoogleSQLBuiltinFunctionOptionsProto"
    ([("language_options", [.msg lang])] ++
      (match (functions (declaredIn cs sql)).flatMap Analyzer.excluded with | [] => [] | l => [("exclude_function_ids", l.map .enum)])))]),
    ("named_type", namedTypes.map .msg)] es
  .ok (.mk "googlesql.local_service.AnalyzeRequest"
    [("options", [.msg (.mk "googlesql.AnalyzerOptionsProto"
      [("language_options", [.msg lang]), ("error_message_mode", [.enum s.errorMessageMode]),
       ("default_timezone", [.str s.defaultTimeZone]), ("prune_unused_columns", [.bool s.pruneUnusedColumns]),
       ("preserve_column_aliases", [.bool s.preserveColumnAliases]), Analyzer.systemVariables,
       ("parse_location_record_type", [.enum "PARSE_LOCATION_RECORD_FULL_NODE_SCOPE"])])]),
     ("simple_catalog", [.msg cat]), ("sql_statement", [.str sql])])

theorem ask_statement {s : Analyzer.Settings} {tables : List Schema.Table} {cs : List ContractDecl} {sql : String} {m : Msg} (h : ask s tables cs sql = .ok m) :
    m.get? "sql_statement" = some [.str sql] := by
  unfold ask at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h <;> cases h <;> rfl

/-- What the analyzer does with the names is trusted.

題名: どの要求も、型の別名のすべてを、その型として解析器に渡す

変数:
* `s` — 解析器の設定
* `tables` — 文が参照しうるテーブル
* `cs` — 外部契約の宣言
* `sql` — 文
* `m` — 要求
* `x` — 別名と、その型。例: `INTEGER` と INT64 -/
theorem ask_aliases {s : Analyzer.Settings} {tables : List Schema.Table} {cs : List ContractDecl} {sql : String} {m : Msg} (h : ask s tables cs sql = .ok m) :
    ∃ cat types, m.get? "simple_catalog" = some [.msg cat] ∧ cat.get? "named_type" = some types ∧
      ∀ x ∈ Schema.typeAliases, ∃ t, Analyzer.typeProto? x.type = some t ∧
        .msg (.mk "googlesql.SimpleCatalogProto.NamedTypeProto" [("name", [.str x.name]), ("type", [.msg t])]) ∈ types := by
  have all : ∀ x ∈ Schema.typeAliases, ∃ t, Analyzer.typeProto? x.type = some t ∧
      Val.msg (.mk "googlesql.SimpleCatalogProto.NamedTypeProto" [("name", [.str x.name]), ("type", [.msg t])]) ∈ namedTypes.map Val.msg := by
    intro x hx
    have hs : (Analyzer.typeProto? x.type).isSome = true := by
      revert x; simp [Schema.typeAliases, Analyzer.typeProto?]
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hs
    exact ⟨t, ht, List.mem_map_of_mem (List.mem_filterMap.2 ⟨x, hx, by simp [ht]⟩)⟩
  unfold ask at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  split at h
  · cases h
  cases h
  refine ⟨_, namedTypes.map .msg, rfl, ?_, all⟩
  exact catalogMsg_named _ _ _ _

end Flowtract.Translate
