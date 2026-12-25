import Lean
import Flowtract.Reading.Ja
import Flowtract.Reading.Columns
import Generator.Schemas
import Generator.Types
import Flowtract.Translate.Step
import Generator.Budget

/-!
# The vocabulary of a catalog, as found in the compiled modules

One dictionary (`Vocabulary`) and one grammar serve a whole catalog. Neither depends on the
proposition that is read: the way back from a text to a term is a function of the text and
this dictionary.
-/

open Lean Meta
open Flowtract.Reading (Cat Rule Txt Template)
open Flowtract.GoogleSql.Core (SqlType)

namespace Generator.Readings

/-- A phrase declared with `reading_phrase`, `reading_noun` or `reading_word`. -/
structure Entry where
  name : Name
  levels : List Name
  /-- The parameters of the pattern. -/
  params : Nat
  pattern : Expr
  body : Expr
  rule : Rule
  /-- For each place of the template, the number of the parameter. -/
  places : Array Nat
  noun : Bool
  own : Bool
  text : String
  note : String
  size : Nat
  /-- The parameter that is the position of a column, shown by the name of the column, and the
  parameter that is the row. -/
  column : Option (Nat × Nat) := none
  /-- The line that introduces a value with these words, or empty. The body then has one bound
  variable more than `params`, the last: the value that is introduced. -/
  introduces : String := ""
  /-- The parameter that has to be a written number, the others not. -/
  literal : Option Nat := none
  deriving Inhabited

structure AliasEntry where
  name : Name
  params : Nat
  body : Expr
  text : String
  deriving Inhabited

/-- A declared phrase or name that is not used, or that a person should look at. -/
structure Problem where
  declaration : String
  message : String
  used : Bool := false
  /-- Only this: the words have a negation or a quantity (`Flowtract.Reading.notable`). -/
  notable : Bool := false

def ruleKey (r : Rule) : String :=
  toString (repr r.cat) ++ "|" ++ String.ofList r.head ++
    String.join (r.holes.map fun (c, t) => "{" ++ toString (repr c) ++ "}" ++ String.ofList t)

/-- The same for two templates a person could take for each other: their words with letters that
look alike made the same, and without spaces (`SQL の` and `SQLの` look alike). -/
def lookKey (r : Rule) : String :=
  String.ofList (Flowtract.Reading.skeleton ((ruleKey r).toList.filter fun c => c != ' ' && c != '　'))

/-- How many parameters, values looked at and branches a matching function has. -/
structure Matcher where
  params : Nat
  discrs : Nat
  alts : Nat
  /-- Whether a branch can apply to values an earlier branch applies to (`patternsOverlap`):
  then only the first branch that applies counts, and a reading must say so. -/
  overlaps : Bool := true
  deriving Inhabited

structure Vocabulary where
  entries : Array Entry := #[]
  /-- Head constant of the pattern → its phrases, the more specific first. -/
  byHead : Std.HashMap Name (Array Entry) := {}
  byRule : Std.HashMap String (Array Entry) := {}
  /-- The words of a type that may stand for a variable of it → the type. -/
  nouns : Std.HashMap String Entry := {}
  aliases : Array AliasEntry := #[]
  names : Std.HashMap Name (List (String × String)) := {}
  /-- Definitions shown by their Lean name on purpose (`reading_keep`), with the reason. -/
  kept : Std.HashMap Name String := {}
  problems : Array Problem := #[]
  /-- Definition → the name it is shown by where it has no phrase, and back. -/
  shown : Std.HashMap Name String := {}
  ofShown : Std.HashMap String Name := {}
  fields : Std.HashSet String := {}
  /-- Function of a field → its word, from a phrase `{x}の…` for the field. -/
  fieldWords : Std.HashMap Name Entry := {}
  matchers : Array (Name × Matcher) := #[]
  /-- Phrases that show a column by its name, by the head constant of the pattern. -/
  columns : Std.HashMap Name (Array Entry) := {}
  /-- Phrases for "there is such a value" (`reading_intro`), the more specific first. -/
  intros : Array Entry := #[]
  /-- The schemas the modules declare (`schemasIn`). -/
  schemas : List Flowtract.Schema.Table := []
  /-- The final table of each requirement statement with the columns the statement states (`targetsIn`). -/
  targets : List (Name × Flowtract.Schema.Table) := []
  /-- The constant each schema of `schemas` is written in. -/
  schemaSources : List Name := []
  /-- Declaration → its variables whose columns are called by the names of a table. -/
  rowNames : Std.HashMap Name (List (String × String)) := {}
  deriving Inhabited

/-- Whether a name of a column can stand in a reading. -/
def columnNameOk (n : String) : Bool := Flowtract.Reading.nameOk n.toList

partial def termSize : Expr → Nat
  | .app f a => termSize f + termSize a
  | .lam _ t b _ | .forallE _ t b _ => termSize t + termSize b
  | .bvar _ => 0
  | .lit _ => 3
  | .mdata _ e => termSize e
  | _ => 2

partial def stripM (e : Expr) : Expr :=
  e.replace fun | .mdata _ b => some (stripM b) | _ => none

def strLit? (e : Expr) : MetaM (Option String) := do
  match (← whnfR e) with
  | .lit (.strVal s) => return some s
  | _ => return none

/-- The list `[("a", "b"), …]` as written. -/
partial def pairs? (e : Expr) : MetaM (Option (List (String × String))) := do
  let e ← whnfR e
  if e.isAppOfArity ``List.nil 1 then return some []
  if e.isAppOfArity ``List.cons 3 then
    let p := e.getArg! 1
    if !p.isAppOfArity ``Prod.mk 4 then return none
    let some a ← strLit? (p.getArg! 2) | return none
    let some b ← strLit? (p.getArg! 3) | return none
    let some rest ← pairs? (e.getArg! 2) | return none
    return some ((a, b) :: rest)
  return none

/-- The last argument of a declaration of words, read by `f`. The value is a term of the project, so
the work for it is bounded; beyond the bound it counts as not written as a literal. -/
def writtenAs {α : Type} (f : Expr → MetaM (Option α)) (value : Expr) : MetaM (Option α) := do
  return (← bounded? do
    let .app _ a ← whnfR value | return none
    f a).join

/-- The word of a field, if the phrase is `{x}の` followed by a name, for the field alone.
Such a phrase is no rule of its own: the word stands where the name of the field stands,
also where a reading says which fields of a value are changed. -/
def fieldWord? (env : Environment) (e : Entry) : Option (Name × String) := do
  let c ← e.body.getAppFn.constName?
  let info ← env.getProjectionFnInfo? c
  if info.fromClass || e.body.getAppNumArgs != info.numParams + 1 || !e.body.appArg!.isBVar then none
  if !e.rule.head.isEmpty then none
  let [(_, 'の' :: w)] := e.rule.holes | none
  if !Flowtract.Reading.nameOk w then none
  return (c, String.ofList w)

/-- The text a field is shown by. -/
def Vocabulary.fieldText (v : Vocabulary) (c : Name) : String :=
  match v.fieldWords[c]? with
  | some e => String.ofList ((e.rule.holes.flatMap (·.2)).drop 1)
  | none => c.componentsRev.head!.toString (escape := false)

/-- The field of the structure with this text: its word, or its name in Lean. -/
def Vocabulary.fieldOf? (v : Vocabulary) (i : StructureInfo) (text : String) : Option Nat :=
  i.fieldNames.findIdx? fun n => n.toString (escape := false) == text ||
    ((v.fieldWords[i.structName ++ n]?).any fun _ => v.fieldText (i.structName ++ n) == text)

def jaModule : Name := `Flowtract.Reading.Ja

def jaRules : Std.HashMap String Rule := Flowtract.Reading.Ja.rules.foldl (fun m r => m.insert r.id r) {}

/-- Reads one declaration of a phrase; an error is a problem shown in the catalog. -/
def readPhrase (n module : Name) (ls : List Name) (pattern value : Expr) : MetaM (Except String Entry) := do
  let value ← whnfR value
  if !value.isAppOfArity ``Flowtract.Reading.Phrase.mk 8 then return .error "the declaration is not written as a literal"
  let some text ← strLit? (value.getArg! 2) | return .error "the template is not written as a literal"
  let noun := (value.getArg! 3).isConstOf ``Bool.true
  let note := (← strLit? (value.getArg! 4)).getD ""
  let some t := Template.ofText text | return .error (Flowtract.Reading.TemplateProblem.braces).message
  let own := module != jaModule
  let some column ← strLit? (value.getArg! 5) | return .error "the column is not written as a literal"
  let some introduces ← strLit? (value.getArg! 6) | return .error "the line is not written as a literal"
  let some literal ← strLit? (value.getArg! 7) | return .error "the number is not written as a literal"
  let pattern := stripM pattern
  lambdaTelescope pattern fun all body => do
    let xs := if introduces.isEmpty then all else all.pop
    if !introduces.isEmpty && (all.isEmpty || !jaRules.contains introduces) then return .error "there is no value to introduce"
    let mut at_ : Option Nat := none
    let mut row : Option Nat := none
    let mut lit : Option Nat := none
    let mut shown : Array String := #[]
    let mut kinds : Std.HashMap String (Cat × Nat) := {}
    let mut i := 0
    for x in xs do
      let d ← x.fvarId!.getDecl
      let s := d.userName.eraseMacroScopes.toString
      if d.binderInfo.isExplicit then
        shown := shown.push s
        kinds := kinds.insert s (if d.type.isProp then .clause else if !column.isEmpty && s == column then .field else .phrase, i)
      if !column.isEmpty && s == column then at_ := some i
      if !literal.isEmpty && s == literal then lit := some i
      if row.isNone && d.type.isConstOf ``Flowtract.GoogleSql.Core.Row then row := some i
      i := i + 1
    if !column.isEmpty && (at_.isNone || row.isNone) then return .error "a column needs a row and its position"
    if let .error p := t.check shown.toList own then return .error p.message
    let isP ← isProp body
    let rule := t.rule Flowtract.Reading.phraseId (if isP then .clause else .phrase) fun s => ((kinds[s]?).map (·.1)).getD .phrase
    let places := (t.places.map fun p => ((kinds[p.1]?).map (·.2)).getD 0).toArray
    let abs := body.abstract all
    return .ok { name := n, levels := ls, params := xs.size, pattern, body := abs, rule, places, noun, own, text, note, size := termSize abs
                 column := at_.bind fun i => row.map (i, ·), introduces, literal := lit }

/-- The types of the declarations of words; they are no part of the catalog's content. -/
def vocabularyTypes : List Name :=
  [``Flowtract.Reading.Phrase, ``Flowtract.Reading.Alias, ``Flowtract.Reading.VariableNames,
   ``Flowtract.Reading.Keep, ``Flowtract.Reading.RowNames]

/-- The text a term stands for: a literal, or a constant defined as one. -/
def textOf (e : Expr) : MetaM (Option String) := do
  let mut e := (← instantiateMVars e).consumeMData
  for _ in [0:8] do
    match e with
    | .lit (.strVal s) => return some s
    | .const .. => match ← unfoldDefinition? e with
      | some x => e := x.consumeMData
      | none => return none
    | _ => return none
  return none

/-- The columns a list of `Flowtract.OutputColumn` states: the name and the type of each, in order. -/
partial def outputColumnsOf (e : Expr) (acc : Array (String × SqlType) := #[]) : MetaM (Option (Array (String × SqlType))) := do
  let e ← whnf e
  if e.isAppOfArity ``List.nil 1 then return some acc
  if e.isAppOfArity ``List.cons 3 then
    let c ← whnf (e.getArg! 1)
    if !c.isAppOfArity ``Flowtract.OutputColumn.mk 2 then return none
    let some n ← textOf (c.getArg! 0) | return none
    let .ok t := Generator.Types.type "" (← reduce (c.getArg! 1)) | return none
    return ← outputColumnsOf (e.getArg! 2) (acc.push (n, t))
  return none

/-- `outputColumnsOf`, with a bound: the columns of a statement are a term of the project. -/
def columnsIn (e : Expr) : MetaM (Option (Array (String × SqlType))) :=
  return (← bounded? (outputColumnsOf e)).join

/-- The final table a requirement statement names, with a bound as well. -/
def targetIn (statement : Expr) : MetaM (Option String) :=
  return (← bounded? do textOf (← whnf (mkApp (.const ``Flowtract.ReqDef.target []) statement))).join

/-- The columns each requirement statement of the modules states for its final table, under the
constant of the statement. Read from the statement alone: the same with or without a verification
result, and whatever the compiled SQL says. A statement whose columns cannot be read (a name that is
computed) stands here without columns: it agrees with no other statement about the table, so that
the columns of the table are shown by their positions (`Flowtract.Reading.columnsFor?`). -/
def targetsIn (env : Environment) : MetaM (List (Name × Flowtract.Schema.Table)) := do
  let mut out := []
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    if m.getRoot == `Init || m.getRoot == `Std || m.getRoot == `Lean then continue
    for ci in data.constants do
      unless ci.type.isConstOf ``Flowtract.ReqDef do continue
      let c : Expr := .const ci.name []
      let some t ← targetIn c | continue
      let cs ← columnsIn (mkApp (.const ``Flowtract.ReqDef.columns []) c)
      out := (ci.name, Flowtract.Translate.outputTable t ((cs.map (·.toList)).getD [])) :: out
  return out.reverse

/-- The words of a constant that is the name of a table, written as a literal (`def ordersTable : String :=
"shop.raw.orders"`), are that name: a table is called in a reading as it is called in the implementation.
Only tables that a schema declares or a statement names, and only where one constant stands for the
table: of two, the reading could not say which was meant, so they keep the words of their author. -/
def tableConstants (env : Environment) (tables : List String) : Array Entry := Id.run do
  let mut of : Std.HashMap String (Array Name) := {}
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    if m.getRoot == `Init || m.getRoot == `Std || m.getRoot == `Lean then continue
    for ci in data.constants do
      let .defnInfo d := ci | continue
      unless d.type.isConstOf ``String do continue
      let .lit (.strVal s) := d.value.consumeMData | continue
      if tables.contains s then of := of.insert s ((of[s]?.getD #[]).push d.name)
  let mut out := #[]
  for (s, ns) in of.toList do
    let #[n] := ns | continue
    let some t := Flowtract.Reading.Template.ofText s | continue
    if (t.check [] false) matches .error _ then continue
    let e : Expr := .const n []
    out := out.push { name := n, levels := [], params := 0, pattern := e, body := e
                      rule := t.rule Flowtract.Reading.phraseId .phrase fun _ => .phrase
                      places := #[], noun := true, own := false, text := s, note := "", size := termSize e }
  return out.qsort fun a b => a.name.toString < b.name.toString

/-- Every table whose columns are known: those declared, and the final tables of the statements. -/
def Vocabulary.tables (v : Vocabulary) : List Flowtract.Schema.Table := v.schemas ++ v.targets.map (·.2)

/-- **The schemas the modules declare**: the value of every constant of type `Schema.Table` or
`List Schema.Table`, read as a literal (`Generator.Schemas`; no code is evaluated). Among them
are the declared input tables.
A constant that is computed is not read. -/
def schemasIn (env : Environment) : List (Name × Flowtract.Schema.Table) := Id.run do
  if (Schemas.shapeFault? env).isSome then return []
  let mut out := []
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    if m.getRoot == `Init || m.getRoot == `Std || m.getRoot == `Lean then continue
    for ci in data.constants do
      let .defnInfo d := ci | continue
      if d.type.isConstOf ``Flowtract.Schema.Table then
        if let .ok t := Schemas.table d.name.toString d.value then out := (d.name, t) :: out
      else if d.type.isAppOfArity ``List 1 && d.type.appArg!.isConstOf ``Flowtract.Schema.Table then
        if let .ok ts := Schemas.read env d.name then out := (ts.map (d.name, ·)).reverse ++ out
  return out.reverse

/-- Whether a declaration gives words (a phrase, a short name, names of variables). -/
def givesWords (ci : ConstantInfo) : Bool :=
  vocabularyTypes.any ci.type.getForallBody.getAppFn.isConstOf

/-- All declarations of words in the loaded modules. The language module has the same words
for an operation on several types (which is meant is decided by the types on the way back).
Two phrases of a project with the same words, or with words that look the same, are both
refused, as are words of the language. `basics` are the words for Lean's own library
(`basics`, below); those whose definitions the project does not load are left out. -/
def collect (basics : Array Entry) : MetaM Vocabulary := do
  let env ← getEnv
  let mut found : Array Entry := basics.filter fun e => e.pattern.getUsedConstants.all env.contains
  let mut v : Vocabulary := {}
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    if m.getRoot == `Init || m.getRoot == `Std || m.getRoot == `Lean then continue
    if m == jaModule && !basics.isEmpty then continue
    for ci in data.constants do
      let .defnInfo d := ci | continue
      let h := d.type.getAppFn
      let bad (m : String) : Problem := ⟨(privateToUserName d.name).toString, m, false, false⟩
      if h.isConstOf ``Flowtract.Reading.Phrase then
        let r ← match ← bounded (readPhrase d.name m d.levelParams d.type.appArg! d.value) with
          | .ok r => pure r
          | .error (e, _) => pure (.error e)
        match r with
        | .ok e => found := found.push e
        | .error e => v := { v with problems := v.problems.push (bad e) }
      else if h.isConstOf ``Flowtract.Reading.Alias then
        let some s ← writtenAs strLit? d.value
          | v := { v with problems := v.problems.push (bad "the name is not written as a literal") }
        let rec under (e : Expr) (n : Nat) : Expr × Nat := match e with
          | .lam _ _ b _ => under b (n + 1)
          | e => (e, n)
        let (b, n) := under (stripM d.type.appArg!) 0
        if !Flowtract.Reading.nameOk s.toList then
          v := { v with problems := v.problems.push (bad "the name cannot be used") }
        else v := { v with aliases := v.aliases.push ⟨d.name, n, b, s⟩ }
      else if h.isConstOf ``Flowtract.Reading.VariableNames then
        let target := d.type.appArg!.getAppFn
        match target.constName?, ← writtenAs pairs? d.value with
        | some t, some ps =>
          if v.names.contains t then
            v := { v with problems := v.problems.push (bad s!"the variables of {t} are named twice") }
          else
            for (k, s) in ps do
              if !Flowtract.Reading.nameOk s.toList then
                v := { v with problems := v.problems.push (bad s!"the name {s} cannot be used; {k} is shown") }
            v := { v with names := v.names.insert t ps }
        | _, _ => v := { v with problems := v.problems.push (bad "the names are not written as literals") }
      else if h.isConstOf ``Flowtract.Reading.Keep then
        match d.type.appArg!.getAppFn.constName?, ← writtenAs strLit? d.value with
        | some t, some r =>
          if v.kept.contains t then
            v := { v with problems := v.problems.push (bad s!"{t} is kept twice") }
          else v := { v with kept := v.kept.insert t r }
        | _, _ => v := { v with problems := v.problems.push (bad "the reason is not written as a literal") }
      else if h.isConstOf ``Flowtract.Reading.RowNames then
        match d.type.appArg!.getAppFn.constName?, ← writtenAs pairs? d.value with
        | some t, some ps =>
          if v.rowNames.contains t then
            v := { v with problems := v.problems.push (bad s!"the tables of the variables of {t} are named twice") }
          else v := { v with rowNames := v.rowNames.insert t ps }
        | _, _ => v := { v with problems := v.problems.push (bad "the tables are not written as literals") }
  let declared := schemasIn env
  let schemas := declared.map (·.2)
  let targets ← targetsIn env
  let named := tableConstants env ((schemas ++ targets.map (·.2)).map (·.table))
  found := found.filter (fun e => !named.any (·.body == e.body)) ++ named
  -- words of fields: each stands for one field of its structure
  let mut rest : Array Entry := #[]
  for e in found do
    match fieldWord? env e with
    | none => rest := rest.push e
    | some (c, w) =>
      let some info := getStructureInfo? env c.getPrefix | rest := rest.push e; continue
      let bad (m : String) : Problem := ⟨(privateToUserName e.name).toString, m, false, false⟩
      if v.fieldWords.contains c then
        v := { v with problems := v.problems.push (bad s!"the field {c} has two words") }
      else if (v.fieldOf? info w).isSome then
        v := { v with problems := v.problems.push (bad s!"another field of {c.getPrefix} is called {w}") }
      else v := { v with fieldWords := v.fieldWords.insert c e }
  found := rest
  -- a word of a field and a phrase with the same template (or one that looks the same): the
  -- text `xの…` could be read back as either, so every reading that uses one of them would
  -- fail its way back and lose its words without a word of why. Both are refused and reported
  -- here, and only they (a word of Lean's library, not the project's, stays).
  let mut fieldKeys : Std.HashMap String (Array (Name × Entry)) := {}
  for (c, e) in v.fieldWords.toList do
    fieldKeys := fieldKeys.insert (lookKey e.rule) ((fieldKeys[lookKey e.rule]?.getD #[]).push (c, e))
  let mut refusedFields : Std.HashSet Name := {}
  let mut kept : Array Entry := #[]
  for e in found do
    match fieldKeys[lookKey e.rule]? with
    | some fs =>
      if e.own then
        v := { v with problems := v.problems.push ⟨(privateToUserName e.name).toString,
          s!"the template is, or looks like, the word of the field of {", ".intercalate (fs.toList.map (·.2.name.toString))}", false, false⟩ }
      else kept := kept.push e
      for (c, f) in fs do
        if f.own && !refusedFields.contains c then
          refusedFields := refusedFields.insert c
          v := { v with problems := v.problems.push ⟨(privateToUserName f.name).toString,
            s!"the word of the field is, or looks like, the template of {e.name}", false, false⟩ }
    | none => kept := kept.push e
  found := kept
  v := { v with fieldWords := refusedFields.fold (fun m c => m.erase c) v.fieldWords }
  -- one place for the words of a term: two phrases of a project for the same term are reported
  -- (both stay; which of them a reading uses depends on the order, so a person has to choose)
  for e in found do
    if !e.own then continue
    let twins := found.filter fun o => o.own && o.name != e.name && o.params == e.params && o.body == e.body && o.column == e.column && o.introduces == e.introduces
    if !twins.isEmpty then
      v := { v with problems := v.problems.push ⟨(privateToUserName e.name).toString,
        s!"the same term has words in {", ".intercalate (twins.toList.map (·.name.toString))} too: the words of a term are written in one place", true, false⟩ }
  let lang : Std.HashSet String := Flowtract.Reading.Ja.rules.foldl (fun s r => s.insert (lookKey r)) {}
  let mut groups : Std.HashMap String (Array Entry) := {}
  for e in found do
    groups := groups.insert (lookKey e.rule) ((groups[lookKey e.rule]?.getD #[]).push e)
  let mut entries : Array Entry := #[]
  for e in found do
    let others := (groups[lookKey e.rule]!).filter (·.name != e.name)
    let bad (m : String) (notable := false) : Problem := ⟨(privateToUserName e.name).toString, m, notable, notable⟩
    if lang.contains (lookKey e.rule) then
      v := { v with problems := v.problems.push (bad "the template has the words of a construct of the language") }
    else if e.own && !others.isEmpty then
      v := { v with problems := v.problems.push (bad s!"the template is, or looks like, the one of {", ".intercalate (others.toList.map (·.name.toString))}") }
    else
      if e.own then
        for w in Flowtract.Reading.notableIn e.text.toList do
          v := { v with problems := v.problems.push (bad s!"the template has the word {w}, which a reader could take for a part of the logic; reword it if the meaning allows (`対象外` instead of `対象でない`), or keep it when the definition really says so" true) }
        -- one such template is enough: `Grammar.apart` speaks about all rules together
        if !e.rule.apart then
          v := { v with problems := v.problems.push ⟨(privateToUserName e.name).toString,
            "the template has a `／` outside of brackets, or a quotation mark; one such template makes reading back the long case distinctions of the whole catalog slow, and long ones are then shown without a reading (the limit of the work). Reword it, or put the part with `／` in brackets", true, false⟩ }
      entries := entries.push e
  -- the more specific first; of the same size those that ask for a written number
  let sorted := entries.qsort fun a b => a.size > b.size || (a.size == b.size &&
    ((a.literal.isSome && b.literal.isNone) || (a.literal.isSome == b.literal.isSome && a.name.toString < b.name.toString)))
  let mut byHead : Std.HashMap Name (Array Entry) := {}
  let mut byRule : Std.HashMap String (Array Entry) := {}
  let mut nouns : Std.HashMap String Entry := {}
  let mut columns : Std.HashMap Name (Array Entry) := {}
  let mut intros : Array Entry := #[]
  for e in sorted do
    if !e.introduces.isEmpty then
      intros := intros.push e
      continue
    if e.column.isSome then
      if let some c := e.body.getAppFn.constName? then
        columns := columns.insert c ((columns[c]?.getD #[]).push e)
        byRule := byRule.insert (ruleKey e.rule) ((byRule[ruleKey e.rule]?.getD #[]).push e)
      continue
    if let some c := e.body.getAppFn.constName? then
      byHead := byHead.insert c ((byHead[c]?.getD #[]).push e)
      byRule := byRule.insert (ruleKey e.rule) ((byRule[ruleKey e.rule]?.getD #[]).push e)
      if e.noun && e.params == 0 then nouns := nouns.insert e.text e
    else v := { v with problems := v.problems.push ⟨e.name.toString, "the term does not begin with a definition", false, false⟩ }
  for (n, t) in targets do
    if t.columns.isEmpty then
      v := { v with problems := v.problems.push ⟨(privateToUserName n).toString, s!"this statement states no columns for {t.table} that can be read from it, so the readings show the columns of the table by position", true, false⟩ }
  for (n, ps) in v.rowNames.toList do
    for (x, t) in ps do
      if (Flowtract.Reading.columnsFor? (schemas ++ targets.map (·.2)) t).isNone then
        v := { v with problems := v.problems.push ⟨(privateToUserName n).toString, s!"no one schema is declared for the table {t}, whose column names {x} should have", false, false⟩ }
  -- the words with the name of the column before those with its position
  intros := intros.filter (·.column.isSome) ++ intros.filter (·.column.isNone)
  return { v with entries := sorted, byHead, byRule, nouns, columns, intros, schemas, targets, schemaSources := declared.map (·.1) }

/-- The statement of a theorem without the marks of default arguments: `autoParam T tac` and `optParam T v` are
`T` (both are reducible definitions whose value is their first argument; the tactic or value
only says how Lean fills the argument when a caller leaves it out). What is read, and what the
way back is compared with, is this term; it is definitionally equal to the declared one. The
tactic of an `autoParam` is a constant Lean made (`…._auto_1`), which no person can be asked
to name. -/
partial def withoutDefaults (e : Expr) : Expr :=
  e.replace fun x =>
    if x.isAppOfArity ``autoParam 2 || x.isAppOfArity ``optParam 2 then
      some (withoutDefaults x.appFn!.appArg!)
    else none

/-! ### Names of definitions without a phrase -/

def userName (n : Name) : Name := (privateToUserName? n).getD n

def isMatcherName (c : Name) : Bool :=
  match userName c with
  | .str _ s => s.startsWith "match_"
  | _ => false

/-- Whether no value fits both patterns: at some place both are constructors (or literals),
and they differ. Decided from the patterns alone, on the safe side: `false` where it is not
seen (a variable, an inaccessible term, a form `whnf` does not open). -/
partial def disjointPattern (p q : Expr) : MetaM Bool := do
  match p, q with
  | .lit a, .lit b => return a != b
  | _, _ =>
    if let (some a, some b) := (← evalNat p, ← evalNat q) then return a != b
    let some (cp, ap) ← constructorApp'? p | return false
    let some (cq, aq) ← constructorApp'? q | return false
    if cp.name != cq.name then return true
    for i in [cp.numParams:min ap.size aq.size] do
      if ← disjointPattern ap[i]! aq[i]! then return true
    return false

/-- Whether some branch of the matching function can apply to values an earlier one applies
to. The patterns are the arguments of the motive in the types of the branches. `true` unless
every pair of branches is seen to be disjoint at some value looked at. -/
def patternsOverlap (alts : Array Expr) : MetaM Bool := do
  let mut pats : Array (Array Expr) := #[]
  for a in alts do
    let ps ← forallTelescope (← inferType a) fun _ res => pure res.getAppArgs
    for q in pats do
      if q.size != ps.size then return true
      let mut apart := false
      for i in [0:ps.size] do
        if ← (try disjointPattern q[i]! ps[i]! catch _ => pure false) then apart := true; break
      if !apart then return true
    pats := pats.push ps
  return false

def matcherOf (c : Name) : MetaM (Option Matcher) := do
  if !isMatcherName c then return none
  let some ci := (← getEnv).find? c | return none
  forallTelescope ci.type fun xs _ => do
    let mut at_ : Option Nat := none
    let mut arity := 0
    for i in [0:xs.size] do
      let d ← xs[i]!.fvarId!.getDecl
      if at_.isNone && d.userName.eraseMacroScopes == `motive then
        at_ := some i
        arity ← forallTelescope d.type fun ys _ => pure ys.size
    let some m := at_ | return none
    let alts := xs.extract (m + 1 + arity) xs.size
    let overlaps := (← bounded? (patternsOverlap alts)).getD true
    return some ⟨m, arity, xs.size - m - 1 - arity, overlaps⟩

/-- The definitions `used` in the catalog, each with the shortest end of its name that no
other has and that can be shown; the fields of their structures; the matching functions. -/
def Vocabulary.withNames (v : Vocabulary) (env : Environment) (used : Array Name) : MetaM Vocabulary := do
  let tails (n : Name) : List String :=
    let cs := (userName n).componentsRev.map (·.toString (escape := false))
    (List.range cs.length).map fun i => ".".intercalate (cs.take (i + 1)).reverse
  let mut count : Std.HashMap String Nat := {}
  for n in used do
    for t in tails n do count := count.insert t (count.getD t 0 + 1)
  let mut shown : Std.HashMap Name String := {}
  let mut ofShown : Std.HashMap String Name := {}
  let mut fields : Std.HashSet String := {}
  let mut matchers := #[]
  for n in used do
    if isMatcherName n then
      if let some m ← matcherOf n then matchers := matchers.push (n, m)
      continue
    -- a whole name stands for its definition, also if it is the end of other names
    let ok (t : String) : Bool :=
      (count.getD t 0 == 1 || t == (userName n).toString (escape := false)) && Flowtract.Reading.nameOk t.toList
    -- a constructor `mk`, a lemma `rec` and the like say nothing without their type
    let short (t : String) : Bool := t.length < 3
    if let some t := (tails n).find? (fun t => ok t && !short t) <|> (tails n).find? ok then
      shown := shown.insert n t
      ofShown := ofShown.insert t n
    if let some info := getStructureInfo? env n then
      for f in info.fieldNames do
        let f := f.toString (escape := false)
        if Flowtract.Reading.nameOk f.toList then fields := fields.insert f
  for (c, _) in v.fieldWords.toList do fields := fields.insert (v.fieldText c)
  for t in v.tables do
    for c in Flowtract.Reading.modelNames t do
      if columnNameOk c then fields := fields.insert c
  return { v with shown, ofShown, fields, matchers }

end Generator.Readings
