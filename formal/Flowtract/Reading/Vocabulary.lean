import Flowtract.Reading.Template

/-!
# Flowtract.Reading.Vocabulary — the words of a project, declared in Lean

A project says with ordinary Lean declarations how its definitions are to be called in a
reading. There is no table to keep beside the code and nothing to register: the catalog
finds the declarations of the types below in the compiled modules.

    reading_phrase targetOf (p : Package) : "{p}の対象テーブル名" := p.target
    reading_phrase targetIs (p : Package) (t : String) : "{p}の対象テーブル名は{t}である" := p.target = some t
    reading_noun package : "作業パッケージ" := Package
    reading_alias theModel (r : Run) : "検証対象のモデル" := r.model
    reading_names formalize_package : ctx => "実行環境", target => "対象テーブル名"

* `reading_phrase` gives the words of a term with places. The term is checked by Lean. An
  explicit parameter has to stand in the template exactly once; a parameter in `{…}` or
  `[…]` cannot stand there (it is recovered from the others, and that is checked for every
  reading). `Template.check` runs when the declaration is compiled, and again when the
  catalog is made.
* `reading_noun` is a phrase for a type that may also name a variable of this type.
* `reading_alias` is a short name for a term that occurs more than once in a proposition.
  The reading says before its use what the name stands for.
* `reading_names` names the variables of one declaration, by their names in Lean (`"x#2"`
  for the second variable `x`). A name given for `x` also names a later variable `x` whose
  type has the same words as that of the first variable `x` it named; names Lean made, such
  as `__src`, can be named as they are.
* `reading_column` gives the words of a term that reads a column of a row, with the name of the
  column in the place of its position; `reading_intro` (and `reading_intro_column`) those of "there is such a value", which
  the reading then names; `reading_rows` says by which table's columns the positions of a
  variable are called, where the proposition does not determine the table.
* `reading_keep` says that a definition is shown by its Lean name on purpose, and why (a name
  of a product, of SQL or of BigQuery that a reader knows as it is). It gives no words; the
  quality check (`Flowtract.Reading.Quality`) lists such a name as kept, not as missing.

The words of a project may not contain the connectives and brackets the logic is written with
(`Template.wordProblem`).

None of these replaces a proposition: the words stand for a term inside it, and the reading
of the whole is turned back into a term and compared with the proposition. Whether the
words say what the term means is for a person to judge.
-/

namespace Flowtract.Reading

universe u

/-- 意味: 定義や式の、読み下しでの言い方。`pattern` は、引数を取る関数の形で書いた Lean の式である。 -/
structure Phrase {α : Sort u} (pattern : α) where
  template : String
  /-- The phrase of a type may name a variable of the type. -/
  noun : Bool := false
  /-- 意味: 用語の参照先に出す説明。 -/
  note : String := ""
  /-- The parameter that is the position of a column: the template shows the name of the column
  there. The phrase is used only where the table of the row is determined (`Flowtract.Reading.nameAt?`). -/
  column : String := ""
  /-- The line that introduces a value with these words (`introValue`, `introContent`): the
  pattern is the condition on the value, `fun x => t = some x`. Empty: an ordinary phrase. -/
  introduces : String := ""
  /-- The parameter that is written as a number while another is not: the phrase is used only
  then (`100 ≤ x` is read with `x` first). -/
  literal : String := ""

/-- 意味: 同じ式が 2 回以上出る命題で、その式に付ける短い名前。 -/
structure Alias {α : Sort u} (pattern : α) where
  name : String

/-- 意味: 1 つの宣言の変数の、読み下しでの名前。 -/
structure VariableNames {α : Sort u} (declaration : α) where
  names : List (String × String)

/-- 意味: 定義を、読み下しで Lean の名前のまま示すことが意図的であること、とその理由。 -/
structure Keep {α : Sort u} (declaration : α) where
  reason : String

/-- 意味: 宣言の変数（行、または行のリスト）の列を、どのテーブルの列名で示すか。作者が書く。 -/
structure RowNames {α : Sort u} (declaration : α) where
  /-- The Lean name of the variable and the name of the table. -/
  tables : List (String × String)

/-- What a compiled declaration of a phrase is checked for. -/
def problemOf (shown : List String) (template : String) (own : Bool) : Option TemplateProblem :=
  match Template.ofText template with
  | none => some .braces
  | some t => match t.check shown own with
    | .ok () => none
    | .error e => some e

open Lean in
/-- The names of the explicit parameters `(x y : T)`. -/
private def explicitNames (bs : TSyntaxArray `Lean.Parser.Term.bracketedBinder) : List String :=
  bs.toList.flatMap fun b =>
    if b.raw.getKind == `Lean.Parser.Term.explicitBinder then
      b.raw[1].getArgs.toList.map (·.getId.eraseMacroScopes.toString)
    else []

open Lean in
/-- The parameters as those of a function. -/
private def asFun (bs : TSyntaxArray `Lean.Parser.Term.bracketedBinder) (v : TSyntax `term) :
    MacroM (TSyntax `term) := do
  let mut out : Array (TSyntax `Lean.Parser.Term.funBinder) := #[]
  for b in bs do
    if b.raw.getKind == `Lean.Parser.Term.explicitBinder then
      if b.raw[2].getNumArgs != 2 then Macro.throwErrorAt b "the type of the parameter is missing"
      let ty : TSyntax `term := ⟨b.raw[2][1]⟩
      for x in b.raw[1].getArgs do
        let x : TSyntax `ident := ⟨x⟩
        out := out.push ⟨(← `(($x : $ty))).raw⟩
    else out := out.push ⟨b.raw⟩
  if out.isEmpty then return v else `(fun $out* => $v)

open Lean in
private def declare (n : TSyntax `ident) (bs : TSyntaxArray `Lean.Parser.Term.bracketedBinder) (s : TSyntax `str) (v : TSyntax `term)
    (noun : Bool) (own : Bool) (note : Option (TSyntax `str)) (column : String := "") (introduces : String := "") (literal : String := "") : MacroM (TSyntax `command) := do
  if let some p := problemOf (explicitNames bs) s.getString own then
    Macro.throwErrorAt s p.message
  let body ← asFun bs v
  let nn := if noun then mkIdent ``Bool.true else mkIdent ``Bool.false
  let note := note.getD (Syntax.mkStrLit "")
  `(def $n : Flowtract.Reading.Phrase ($body) := { template := $s, noun := $nn, note := $note, column := $(Syntax.mkStrLit column), introduces := $(Syntax.mkStrLit introduces), literal := $(Syntax.mkStrLit literal) })

open Lean in
/-- Words for a term: `reading_phrase name (x : T) : "words {x}" := term`. -/
macro "reading_phrase " n:ident bs:bracketedBinder* " : " s:str note:(&" note " str)? " := " v:term : command => do
  declare n bs s v false true (note.map fun x => ⟨x.raw[1]⟩)

open Lean in
/-- Words for a term that reads a column of a row by its position, where the column can be
named: `reading_column name (r : Row) (i : Nat) : "{r}の `{i}` 列" at i := r[i]?`. -/
macro "reading_column " n:ident bs:bracketedBinder* " : " s:str " at " i:ident note:(&" note " str)? " := " v:term : command => do
  let c := i.getId.eraseMacroScopes.toString
  if !(explicitNames bs).contains c then Macro.throwErrorAt i "this is no explicit parameter"
  declare n bs s v false true (note.map fun x => ⟨x.raw[1]⟩) (column := c)

open Lean in
/-- The line that names the value: `value` (この値を) or `content` (その内容を). -/
private def introLine (k : TSyntax `ident) : MacroM String :=
  match k.getId.eraseMacroScopes with
  | `value => pure "introValue"
  | `content => pure "introContent"
  | _ => Macro.throwErrorAt k "`value` or `content` is expected"

open Lean in
/-- Words for "there is such a value", which the reading then names:
`reading_intro name (r : Row) (i : Nat) : "{r}の位置{i}の列の値は整数である" value := fun n : Int => r[i]? = some (Value.int n)`
reads `∃ n, r[i]? = some (Value.int n) ∧ …` as 「…の列の値は整数である。この値を「n」とする。」. `value` or
`content` is the word for what is named. -/
macro "reading_intro " n:ident bs:bracketedBinder* " : " s:str k:ident " := " v:term : command => do
  declare n bs s v false true none (introduces := ← introLine k)

open Lean in
/-- `reading_intro` with the name of the column in the place of its position:
`reading_intro_column name (r : Row) (i : Nat) : "{r}の `{i}` 列の値は整数である" at i value := …`. -/
macro "reading_intro_column " n:ident bs:bracketedBinder* " : " s:str " at " i:ident k:ident " := " v:term : command => do
  let c := i.getId.eraseMacroScopes.toString
  if !(explicitNames bs).contains c then Macro.throwErrorAt i "this is no explicit parameter"
  declare n bs s v false true none (column := c) (introduces := ← introLine k)

open Lean in
/-- Words for a type, which may also name a variable of the type. -/
macro "reading_noun " n:ident bs:bracketedBinder* " : " s:str note:(&" note " str)? " := " v:term : command => do
  declare n bs s v true true (note.map fun x => ⟨x.raw[1]⟩)

open Lean in
/-- Words of the language module for an operation of Lean's library: they may have the
brackets and connectives that `reservedInTemplates` keeps from the phrases of a project. -/
macro "reading_word " n:ident bs:bracketedBinder* " : " s:str " := " v:term : command => do
  declare n bs s v false false none

open Lean in
/-- `reading_word` for a term one of whose parameters is a written number and the others are not:
`reading_word_number name (a b : Nat) : "{b}は{a}以上である" number a := a ≤ b`. -/
macro "reading_word_number " n:ident bs:bracketedBinder* " : " s:str &" number " i:ident " := " v:term : command => do
  let c := i.getId.eraseMacroScopes.toString
  if !(explicitNames bs).contains c then Macro.throwErrorAt i "this is no explicit parameter"
  declare n bs s v false false none (literal := c)

open Lean in
/-- A short name for a term that occurs more than once. -/
macro "reading_alias " n:ident bs:bracketedBinder* " : " s:str " := " v:term : command => do
  if !nameOk s.getString.toList then
    Macro.throwErrorAt s "the name cannot be used: it is empty, begins with a digit, or has a sign or a word (は, が, を, に, と, で, ない, かつ, …) that is not allowed in a name"
  let body ← asFun bs v
  `(def $n : Flowtract.Reading.Alias ($body) := { name := $s })

open Lean in
/-- Names for the variables of one declaration. -/
macro "reading_names " d:ident " : " ps:sepBy1(group((ident <|> str) " => " str), ", ") : command => do
  let items ← ps.getElems.mapM fun p => do
    let k := p.raw[0]
    let key := match k.isStrLit? with | some s => s | none => k.getId.eraseMacroScopes.toString
    let name : TSyntax `str := ⟨p.raw[2]⟩
    if !nameOk name.getString.toList then
      Macro.throwErrorAt name "the name cannot be used: it is empty, begins with a digit, or has a sign or a word (は, が, を, に, と, で, ない, かつ, …) that is not allowed in a name"
    `(($(Syntax.mkStrLit key), $name))
  let n := mkIdent (d.getId ++ `readingNames)
  `(def $n : Flowtract.Reading.VariableNames @$d := { names := [$items,*] })

open Lean in
/-- The table whose column names are used for a variable of a declaration that is a row or a
list of rows: `reading_rows qualifies : order => "project.raw.orders"`. The reading says so in
a line of its own; it does not claim that the variable is a row of the table. -/
macro "reading_rows " d:ident " : " ps:sepBy1(group(ident " => " str), ", ") : command => do
  let items ← ps.getElems.mapM fun p => do
    let table : TSyntax `str := ⟨p.raw[2]⟩
    `(($(Syntax.mkStrLit (p.raw[0].getId.eraseMacroScopes.toString)), $table))
  let n := mkIdent (d.getId ++ `readingRows)
  `(def $n : Flowtract.Reading.RowNames @$d := { tables := [$items,*] })

open Lean in
/-- A definition that is shown by its Lean name on purpose: `reading_keep Name : "reason"`. -/
macro "reading_keep " d:ident " : " r:str : command => do
  if r.getString.trimAscii.isEmpty then Macro.throwErrorAt r "the reason is empty"
  let n := mkIdent (d.getId ++ `readingKeep)
  `(def $n : Flowtract.Reading.Keep @$d := { reason := $r })

end Flowtract.Reading
