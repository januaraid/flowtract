import Generator.Reading.Columns
import Generator.Reading.Export

/-!
# From a proposition to the structure of its reading

`stmt` turns a Lean term into the nested blocks of a reading (`Flowtract.Reading.Blocks`),
with the words of the vocabulary. What it produces is **not trusted**: the text of the
blocks is read back (`Flowtract.Reading.understand`), turned into a term again
(`Generator.Reading.Back`) and compared with the original, for every reading and on every
run (`Generator.Reading.Check`).

Every choice here goes by the shape of the term — its head constant, its types, whether an
argument is written — and never by the name of a theorem.
-/

open Lean Meta
open Flowtract.Reading (Cat Rule Txt)

namespace Generator.Readings

/-- The place of a part in the proposition: 0 the function, `i + 1` the argument `i` of an
application; 0 the type, 1 the body of a binder. -/
abbrev Pos := Array Nat

/-- A step that is no place of the term: what is read under it (the forms of the values in a
branch of a case distinction, which stand in the type of the branch and not in the term) has
no counterpart in the proposition. No term has an application with this many arguments. -/
def noPlace : Nat := 1000000

/-- A tree of the reading with the place in the proposition each part was made from. -/
inductive A where
  | tok (kind : Flowtract.Reading.Tok) (text : String) (pos : Pos)
  | node (rule : Rule) (pos : Pos) (phrase : Option Name) (kids : Array A)
  deriving Inhabited

inductive ABlock where
  | mk (bullet : Bool) (head : A) (below : Array ABlock)
  deriving Inhabited

mutual
partial def A.tree : A → Flowtract.Reading.Tree
  | .tok k s _ => .tok k s.toList
  | .node r _ _ ks => .node r (kidsOf ks.toList)
partial def kidsOf : List A → Flowtract.Reading.Kids
  | [] => .nil
  | a :: as => .cons a.tree (kidsOf as)
end

partial def blocksOf (bs : List ABlock) : Flowtract.Reading.Blocks :=
  match bs with
  | [] => .nil
  | .mk b h ks :: rest => .cons (.mk b h.tree (blocksOf ks.toList)) (blocksOf rest)

/-! ## The state of one reading -/

/-- A name the reading gives to a variable or a term, for the list beside the reading. -/
structure Binder where
  name : String
  /-- The name in Lean. -/
  original : String
  type : A
  pos : Pos
  kind : String
  /-- The name came from the name `reading_names` gives an earlier variable of the same Lean
  name and the same words of its type (not from a name of its own): an author has to see that
  the role is the same too. The key an author writes in `reading_names` to give it a name of its
  own (`"x#2"`). -/
  carried : Option String := none
  /-- The noun the vocabulary has for the type of the variable, when it cannot name a variable
  (`nameOk` refuses it): the variable was not named by it. -/
  refusedNoun : Option String := none
  deriving Inhabited

structure Config where
  vocabulary : Vocabulary
  /-- The declaration whose names for variables are used. -/
  declaration : Name
  /-- 0: ordinary; 1: every composed part in brackets, variables by their Lean names, no short names, no columns of `reading_rows`;
  2: no phrases either. (Brackets alone, as a level of their own, made no reading of the whole specification possible.) -/
  level : Nat := 0
  /-- Places where the arguments nobody wrote are shown too. -/
  explicit : Std.HashSet Pos := {}
  /-- Places whose parts stand in brackets, because the line could not be read back without. -/
  bracket : Std.HashSet Pos := {}
  /-- Places where no phrase is used: its words there could be read in another way too. -/
  plain : Std.HashSet Pos := {}
  /-- Words that name no variable in this reading: they could be read in another way too. The
  variable keeps the name its author gave it in Lean. -/
  unnamed : Std.HashSet String := {}
  /-- Definitions whose unwritten arguments are shown, because they cannot be found. -/
  inFull : Std.HashSet Name := {}
  /-- Numbers that are shown with their type, because the type of a number with this value was
  not decided by the rest of the text. -/
  typedNumbers : Std.HashSet Nat := {}
  /-- Short names that are not used. -/
  noAlias : Std.HashSet String := {}
  /-- How many variables each noun would name (from a first pass). -/
  nouns : Std.HashMap String Nat := {}
  /-- Names of definitions in the proposition: no variable is called like them. -/
  avoid : Std.HashSet String := {}
  /-- Columns are shown by their names where the table is determined. -/
  columns : Bool := true
  /-- "There is such a value, and …" is written as a statement that names the value. -/
  intros : Bool := true
  /-- The variables whose columns are called by a table's names (`reading_rows`) and are used so,
  by the names of the reading (from a first pass; none: every variable). -/
  namedRows : Option (Std.HashSet String) := none

structure State where
  names : Std.HashMap FVarId String := {}
  /-- What names in use look like (`Flowtract.Reading.skeleton`). -/
  taken : Std.HashSet String := {}
  binders : Array Binder := #[]
  nouns : Std.HashMap String Nat := {}
  /-- The most variables of one noun that were in use at the same time. -/
  mostNouns : Std.HashMap String Nat := {}
  seen : Std.HashMap String Nat := {}
  /-- The words of the type of the first variable a name of `reading_names` named, by its key. -/
  namedTypes : Std.HashMap String String := {}
  aliases : Array (Expr × String) := #[]
  /-- Parts in Lean's notation, with the reason. -/
  leaves : Std.HashMap Pos (String × String) := {}
  /-- What the lines so far say of tables and rows (`Fact`), the latest first. -/
  facts : List Fact := []
  /-- The list the next function is applied to the elements of. -/
  elements : Option Expr := none
  /-- The columns shown by name: the place of the position, the table, the position, the name. -/
  columnsShown : Array (Pos × String × Nat × String) := #[]
  /-- The variables whose naming line was used, by the names Lean has for them. -/
  namedUsed : Std.HashSet String := {}

abbrev M := ReaderT Config (StateRefT State MetaM)

def fail {α : Type} (s : String) : M α := throwError s

def mk (id : String) (pos : Pos) (kids : Array A) : M A := do
  let some r := jaRules[id]? | fail s!"no words for {id}"
  if r.holes.length != kids.size then fail s!"wrong number of parts for {id}"
  return .node r pos none kids

def opening : List Char := ['〔', '［', '（', '「']
def closing : List Char := ['〕', '］', '）', '」']

/-- Whether the extent of a part is visible without brackets: a name, words between brackets,
a definition with its arguments in brackets, and a field of such a part. -/
partial def A.closed (a : A) : Bool :=
  match a with
  | .tok .. => true
  | .node r _ _ ks =>
    ks.isEmpty ||
    ((r.id == "apply" || r.id == "fieldOf") && ks[0]?.any A.closed) ||
    (match r.head.head?, r.last with
     | some c, some d => opening.contains c && closing.contains d
     | _, _ => false)

/-- A part of another part, in brackets where its extent would not be seen at once: a phrase
with two or more parts, or with a part that has parts itself; a clause that joins others.
Phrases that begin and end with a bracket, and names, stand without. -/
def wrap (a : A) : M A := do
  let cfg ← read
  let lvl := if cfg.level > 0 || cfg.bracket.contains (match a with | .tok _ _ p => p | .node _ p _ _ => p) then 1 else 0
  match a with
  | .tok .. => return a
  | .node r pos _ ks =>
    if ks.isEmpty || (a.closed && lvl == 0) then return a
    let clause := r.cat == .clause
    let simple := ks.all fun k => match k with
      | .tok .. => true
      | .node _ _ _ kk => k.closed || kk.size ≤ 1
    let need := if clause then ["both", "either", "implies", "forEach", "thereIs", "byCase", "byCaseFirst"].contains r.id || lvl > 0
      else ks.size ≥ 2 || !simple || lvl > 0
    if need then mk (if clause then "group" else "paren") pos #[a] else return a

/-! ### Matching a phrase -/

/-- `e` itself if its head is `c`; a type also if it unfolds, by reducible definitions only,
to one with the head `c` (so that `AssumptionSet` is the list it abbreviates). -/
def withHead (c : Name) (e : Expr) : MetaM (Option Expr) := do
  let some d := e.getAppFn.constName? | return none
  if d == c then return some e
  if !(← isReducible d) then return none
  if !(← try isType e catch _ => pure false) then return none
  let mut cur := e
  for _ in [0:8] do
    let some next ← (do try unfoldDefinition? cur catch _ => pure none) | return none
    cur := next.headBeta
    if cur.getAppFn.isConstOf c then return some cur
  return none

abbrev Holes := Array (Option (Expr × Pos))

/-- First-order matching: the places of the pattern are its free `bvar`s. -/
partial def matchTerm (nb : Nat) (pat e : Expr) (pos : Pos) (hs : Holes) : MetaM (Option Holes) := do
  match pat with
  | .bvar i =>
    let k := nb - 1 - i
    match hs[k]! with
    | some (x, _) => return if x == e then some hs else none
    | none => return some (hs.set! k (some (e, pos)))
  | .lit l => return match e with | .lit l' => if l == l' then some hs else none | _ => none
  | .const .. | .app .. =>
    let args := pat.getAppArgs
    match pat.getAppFn with
    | .bvar _ =>
      -- a place applied to arguments: a function of as many arguments stands there
      let es := e.getAppArgs
      if es.size != args.size then return none
      let mut hs := hs
      match ← matchTerm nb pat.getAppFn e.getAppFn (pos.push 0) hs with
      | some h => hs := h
      | none => return none
      for i in [0:args.size] do
        match ← matchTerm nb args[i]! es[i]! (pos.push (i + 1)) hs with
        | some h => hs := h
        | none => return none
      return some hs
    | .const c _ =>
      let some e ← withHead c e |
        -- a type without places, written in another way that Lean takes for the same
        if pat.hasLooseBVars || e.hasLooseBVars || !(← isReducible c) then return none
        if !(← try isType e catch _ => pure false) then return none
        return if ← withNewMCtxDepth (withReducible (try isDefEq pat e catch _ => pure false)) then some hs else none
      let es := e.getAppArgs
      if es.size != args.size then return none
      let mut hs := hs
      for i in [0:args.size] do
        match ← matchTerm nb args[i]! es[i]! (pos.push (i + 1)) hs with
        | some h => hs := h
        | none => return none
      return some hs
    | _ => return none
  | .sort _ => return if e.isSort then some hs else none
  -- a function in a pattern stands among the arguments Lean does not write; whether it is
  -- the same one is decided by the comparison
  -- (a condition that is not written as a function does not stand where the pattern writes one)
  | .lam .. =>
    if e.isLambda then return some hs
    return if (← try inferType e catch _ => pure (.sort .zero)).getForallBody.isProp then none else some hs
  | _ => return if pat == e then some hs else none

/-- The holes of a phrase that the term does not fill: each must be an instance the
pattern asks for and does not use (`[LawfulBEq α]`, for words that speak of equality), and
Lean must find it for the values in the other holes. Else the phrase does not apply. -/
def completeHoles (p : Entry) (hs : Holes) (pos : Pos) : MetaM (Option Holes) := do
  if hs.all (·.isSome) then return some hs
  withNewMCtxDepth do
    let us ← mkFreshLevelMVars p.levels.length
    let mut t := p.pattern.instantiateLevelParams p.levels us
    let mut hs := hs
    for i in [0:p.params] do
      let .lam _ d b bi := t | return none
      let v ← match hs[i]! with
        | some (x, _) =>
          if !(← isDefEq d (← inferType x)) then return none
          pure x
        | none =>
          if !bi.isInstImplicit then return none
          let d ← instantiateMVars d
          if d.hasMVar then return none
          let some x ← (try synthInstance? d catch _ => pure none) | return none
          hs := hs.set! i (some (x, pos))
          pure x
      t := b.instantiate1 v
    return some hs

/-- An instance that is a local variable (or made from one) where Lean also knows instances
of its type without the variables: the bare words of an operation would make a reader think of
the usual one, so the instance is written out. -/
def localInstance (x : Expr) : MetaM Bool := do
  if !x.hasFVar then return false
  let t ← instantiateMVars (← inferType x)
  if t.hasMVar || (← isClass? t).isNone then return false
  if !t.hasFVar then return true
  -- of a type with variables: written out when the context has two or more local
  -- instances of it, so that the reader sees which one stands where
  let mut n := 0
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if (← instantiateMVars d.type) == t then n := n + 1
  return n ≥ 2

/-- The name of the column a phrase shows, if the table of its row is determined. -/
def columnOf (p : Entry) (hs : Holes) : M (Option (Origin × Nat × String)) := do
  let some (at_, row) := p.column | return none
  let some (some (i, _)) := hs[at_]? | return none
  let some (some (r, _)) := hs[row]? | return none
  let some n := positionOf i | return none
  let some (o, names) ← columnsOfRow (← read).vocabulary (← get).facts r | return none
  let some name := Flowtract.Reading.nameAt? names n | return none
  return if columnNameOk name then some (o, n, name) else none

/-- A number as it is written: digits, or the negation of one. -/
def writtenNumber (e : Expr) : Bool :=
  let e := e.consumeMData
  (positionOf e).isSome || (e.isAppOfArity ``Neg.neg 3 && (positionOf e.appArg!).isSome)

/-- Whether a phrase that asks for a written number at one place has one there, and none at the
other places of the template. -/
def numberFits (p : Entry) (hs : Holes) : Bool :=
  match p.literal with
  | none => true
  | some i => p.places.all fun k => match hs[k]? with
    | some (some (x, _)) => writtenNumber x == (k == i)
    | _ => false

/-- The phrase for a term, with the terms in its places. -/
def findPhrase (e : Expr) (pos : Pos) (clause : Bool) : M (Option (Entry × Holes)) := do
  let cfg ← read
  if cfg.level ≥ 2 || cfg.explicit.contains pos || cfg.plain.contains pos then return none
  let some c := e.getAppFn.constName? | return none
  if cfg.inFull.contains c then return none
  let n := e.getAppNumArgs
  if cfg.columns then
    for p in cfg.vocabulary.columns.getD c #[] do
      if (p.rule.cat == .clause) != clause || p.body.getAppNumArgs != n then continue
      if let some hs ← matchTerm p.params p.body e pos (Array.replicate p.params none) then
        if hs.all (·.isSome) then
          if (← columnOf p hs).isSome then return some (p, hs)
  for p in cfg.vocabulary.byHead.getD c #[] do
    if (p.rule.cat == .clause) != clause then continue
    if p.body.getAppNumArgs != n then continue
    if let some hs ← matchTerm p.params p.body e pos (Array.replicate p.params none) then
      if !numberFits p hs then continue
      if let some hs ← completeHoles p hs pos then
        -- an instance the words do not show is the usual one
        let mut usual := true
        for i in [0:hs.size] do
          if !p.places.contains i then
            if let some (x, _) := hs[i]! then
              if ← localInstance x then usual := false
        if usual then return some (p, hs)
  return none

/-! ### Names of variables -/

def cleanName (n : Name) : String :=
  let s := (n.eraseMacroScopes).toString (escape := false)
  if Flowtract.Reading.nameOk s.toList && s != "[anonymous]" && !s.startsWith "_" then s else "x"

/-- The noun for a variable of the type, if the vocabulary has one. -/
def nounOf (t : A) : M (Option String) := do
  match t with
  | .node _ _ (some n) #[] =>
    let s := String.ofList t.tree.text
    return if ((← read).vocabulary.nouns[s]?).any (·.name == n) && Flowtract.Reading.nameOk s.toList then some s else none
  | _ => return none

/-- The noun the vocabulary has for a variable of the type, when that noun cannot be a name
(a word of the logic stands in it): what `nounOf` leaves out. -/
def refusedNounOf (t : A) : M (Option String) := do
  match t with
  | .node _ _ (some n) #[] =>
    let s := String.ofList t.tree.text
    return if ((← read).vocabulary.nouns[s]?).any (·.name == n) && !Flowtract.Reading.nameOk s.toList then some s else none
  | _ => return none

def look (s : String) : String := String.ofList (Flowtract.Reading.skeleton s.toList)

def fresh (want : String) : M String := do
  let st ← get
  let avoid := (← read).avoid
  let nouns := (← read).vocabulary.nouns
  let mut s := want
  let mut n := 2
  while st.taken.contains (look s) || avoid.contains s || (s != want && nouns.contains s) do
    s := want ++ toString n
    n := n + 1
  modify fun st => { st with taken := st.taken.insert (look s) }
  return s

/-- The name of a new variable, and whether its type has to stand beside it. A name stands
without its type only if it is the noun of exactly that type in the dictionary. `ty`: the words
of its type. -/
def chooseName (n : Name) (noun : Option String) (ty : String) : M (String × Bool × Option String) := do
  let cfg ← read
  let orig := cleanName n
  let k := (← get).seen.getD orig 0 + 1
  modify fun st => { st with seen := st.seen.insert orig k }
  if let some s := noun then modify fun st =>
    let n := st.nouns.getD s 0 + 1
    { st with nouns := st.nouns.insert s n, mostNouns := st.mostNouns.insert s (max n (st.mostNouns.getD s 0)) }
  if cfg.level < 1 then
    let own := cfg.vocabulary.names.getD cfg.declaration []
    -- `"x#2"` names the second variable `x`. A name given for `x` also names every later
    -- variable `x` that has no name of its own, if its type has the words of the type of the
    -- first variable `x` it named (a variable of another type has another role). Each is a
    -- variable of its own: `fresh` adds a number where the name is in use.
    -- the second component: the name is carried over from the first variable `x` (the key
    -- that would name this variable on its own)
    let lookup (o : String) (k : Nat) : M (Option (String × Option String)) := do
      let key := if k == 1 then o else s!"{o}#{k}"
      if let some (_, s) := own.find? (·.1 == key) then
        if k == 1 then modify fun st => { st with namedTypes := st.namedTypes.insert o ty }
        return some (s, none)
      if k == 1 then return none
      match own.find? (·.1 == o), (← get).namedTypes[o]? with
      | some (_, s), some t => return if t == ty then some (s, some key) else none
      | _, _ => return none
    -- a name Lean made (`__src` of `{ s with … }`) is shown as `x` and named by its own name
    let raw := n.eraseMacroScopes.toString (escape := false)
    let given ← if raw == orig then lookup orig k else do
      -- counted apart from the variables `x`, so that `"x#2"` keeps its meaning
      let kr := (← get).seen.getD ("raw:" ++ raw) 0 + 1
      modify fun st => { st with seen := st.seen.insert ("raw:" ++ raw) kr }
      match ← lookup raw kr with
      | some s => pure (some s)
      | none => lookup orig k
    if let some (s, carried) := given then
      if Flowtract.Reading.nameOk s.toList then
        let t ← fresh s
        if !cfg.unnamed.contains t then return (t, noun != some t, carried)
    if let some s := noun then
      if cfg.nouns.getD s 0 ≤ 1 then
        let t ← fresh s
        if !cfg.unnamed.contains t then return (t, t != s, none)
  return (← fresh orig, true, none)

/-! ### Terms -/

def quoted (s : String) : String :=
  -- brackets that are not in pairs are written by their numbers
  let alone := !Flowtract.Reading.paired s.toList
  "\"" ++ s.foldl (fun acc c =>
    if c == '"' then acc ++ "\\\"" else if c == '\\' then acc ++ "\\\\" else if c == '\n' then acc ++ "\\n"
    else if Flowtract.Reading.visible c && !(alone && (Flowtract.Reading.opensPair c || Flowtract.Reading.closesPair c)) then acc.push c
    else acc ++ "\\u{" ++ String.ofList (Nat.toDigits 16 c.toNat) ++ "}") "" ++ "\""

def logical (c : Name) : Bool := [``And, ``Or, ``Not, ``Iff, ``Exists].contains c

def isPropM (e : Expr) : MetaM Bool := try isProp e catch _ => pure false
def isProofM (e : Expr) : MetaM Bool := try isProof e catch _ => pure false

/-- A part in Lean's notation, with the names the reading uses for the variables
(`leanNotation`). The check reads these characters back with Lean's elaborator at their place in
the rebuilt term (`readLeaf`) and requires the part of the proposition to be what Lean read;
nothing else the front end records is used. -/
def leanText (e : Expr) : M (Option String) := do
  let st ← get
  let mut lctx ← getLCtx
  for (id, s) in st.names.toList do
    if lctx.contains id then lctx := lctx.setUserName id (.mkSimple s)
  withLCtx lctx (← getLocalInstances) (leanNotation e)

def leaf (e : Expr) (pos : Pos) (why : String) : M A := do
  let some s ← leanText e | fail why
  modify fun st => { st with leaves := st.leaves.insert pos (s, why) }
  return .tok .lean s pos

/-- A part; where it cannot be read, the part in Lean's notation. -/
def orLeaf (e : Expr) (pos : Pos) (act : M A) : M A := do
  let st ← get
  try act catch ex =>
    set st
    leaf e pos (← ex.toMessageData.toString)

/-- The word of a field; without phrases its name in Lean. -/
def fieldText (c : Name) : M String := do
  let cfg ← read
  return if cfg.level ≥ 2 then c.componentsRev.head!.toString (escape := false) else cfg.vocabulary.fieldText c

/-- Names introduced by `act` are free again after it: it is one entry of a list, and the
extent of its names ends with it. -/
def ownExtent {α : Type} (act : M α) : M α := do
  let st ← get
  let r ← act
  modify fun s => { s with taken := st.taken, nouns := st.nouns, aliases := st.aliases, facts := st.facts }
  return r

/-- What `act` learns of tables and rows ends with it. -/
def ownFacts {α : Type} (act : M α) : M α := do
  let st ← get
  let r ← act
  modify fun s => { s with facts := st.facts }
  return r

def learn (f : Fact) : M Unit := modify fun st => { st with facts := f :: st.facts }
def learnHolds (e : Expr) : M Unit := do if Fact.useful e then learn (.holds e)

def findMatcher (c : Name) : M (Option Matcher) := do
  return ((← read).vocabulary.matchers.find? (·.1 == c)).map (·.2)

def isKanji (c : Char) : Bool := '\u4E00' ≤ c && c ≤ '\u9FFF'
def isKatakana (c : Char) : Bool := '\u30A1' ≤ c && c ≤ '\u30FF'

/-- Whether the end of `a` is the beginning of `b`: two characters or more, not all of them
hiragana (a particle such as `の` or `する` before a word that begins with it is no repetition),
or one kanji (`節{x}` with a part that begins with `節`). -/
def repeats (a b : List Char) : Bool :=
  let ar := a.reverse
  (List.range (min a.length b.length + 1)).any fun n =>
    (n ≥ 2 || (n == 1 && (b.take 1).all isKanji)) && (ar.take n).reverse == b.take n &&
      (b.take n).any fun c => !('\u3041' ≤ c && c ≤ '\u309F') && Flowtract.Reading.visible c &&
        !Flowtract.Reading.opensPair c && !Flowtract.Reading.closesPair c && !"、。・：".contains c

def wordChar (c : Char) : Bool := isKanji c || isKatakana c
def isHiragana (c : Char) : Bool := '\u3041' ≤ c && c ≤ '\u309F'
/-- A character of an ASCII word (`run_results.json`, `metadata`). -/
def asciiWordChar (c : Char) : Bool := c.isAlphanum || c == '_'

/-- Whether a part runs on into the words around it with no visible boundary: the words before
it end with a kanji or katakana and the part begins with one or with a hiragana (`内容{c}` with
a part `文書の文字列`, `前提{as}` with a part `使用する前提の定義一覧`, `マニフェスト{m}` with a part
`もう一方のマニフェスト`), the words before it end with an ASCII word and the part begins with a
kanji or katakana (`run_results.json{r}` with a part `全件更新の実行結果`), or the part ends
with a kanji or katakana and the words after it begin with one. -/
def runsOn (before text after : List Char) : Bool :=
  (before.getLast?.any wordChar && text.head?.any fun c => wordChar c || isHiragana c) ||
  (before.getLast?.any asciiWordChar && text.head?.any wordChar) ||
  (text.getLast?.any wordChar && after.head?.any wordChar)

mutual

partial def many (es : Array A) (one more : String) (pos : Pos) : M A := do
  let some last := es.back? | fail "an empty list of parts"
  let mut acc ← mk one pos #[last]
  for a in es.pop.reverse do acc ← mk more pos #[a, acc]
  return acc

/-- Introduces a variable: gives the tree that introduces it. `known`: its type follows from
the text (the list it is taken from, the form of a branch, the term it names). -/
partial def bind (n : Name) (ty fv : Expr) (pos : Pos) (kind : String) (known : Bool := false) : M A := do
  let t ← phrase ty pos
  let (s, typed, carried) ← chooseName n (← nounOf t) (String.ofList t.tree.text)
  let refusedNoun ← refusedNounOf t
  modify fun st => { st with
    names := st.names.insert fv.fvarId! s
    binders := st.binders.push { name := s, original := n.eraseMacroScopes.toString, type := t, pos, kind, carried, refusedNoun } }
  let tok := A.tok .name s pos
  if typed && !known then
    return ← mk "binderTyped" pos #[tok, t]
  return tok

partial def phrases (es : Array (Expr × Pos)) (pos : Pos) : M A := do
  many (← es.mapM fun (e, p) => do wrap (← phrase e p)) "one" "more" pos

/-- Fills the places of a phrase. -/
partial def fill (p : Entry) (hs : Holes) (pos : Pos) : M A := do
  let hole := p.rule.holes.toArray
  let mut before := p.rule.head
  let mut kids := #[]
  let over : Option (Expr × Expr) := do
    let (f, l) ← overElements p.body
    let at_ (i : Nat) : Option Expr := do
      let .bvar b := p.body.getArg! i | none
      (← hs[p.params - 1 - b]?).map (·.1)
    return (← at_ f, ← at_ l)
  for i in [0:p.places.size] do
    let some (e, q) := hs[p.places[i]!]! | fail "a place of a phrase is empty"
    if (hole[i]!).1 == .field then
      let some (o, n, name) ← columnOf p hs | fail "a column without a name"
      let by_ ← match o.2 with
        | some (.fvar x) => pure (some (← x.getUserName).eraseMacroScopes.toString)
        | _ => pure none
      modify fun st => { st with
        columnsShown := st.columnsShown.push (q, o.1, n, name)
        namedUsed := by_.elim st.namedUsed st.namedUsed.insert }
      kids := kids.push (.tok .field name q)
      before := (hole[i]!).2
      continue
    if let some (f, l) := over then if f == e && e.isLambda then modify fun st => { st with elements := some l }
    let k ← if (hole[i]!).1 == .clause then clause e q else phrase e q
    -- a place between 「 and 」 needs no further brackets
    let after := (hole[i]!).2
    -- at the end of a phrase, `（…）` or `の…` after a part could belong to the whole phrase
    let loose := after.isEmpty && match k with
      | .node r _ _ _ => r.id == "apply" || r.id == "fieldOf"
      | _ => false
    let k ← if before.getLast? == some '「' && after.head? == some '」' then pure k
      else if loose then mk "paren" q #[k] else wrap k
    -- a part whose words begin with the words before the place, or end with the words after
    -- it (`前提{as}` with a variable called `前提の一覧`), stands in brackets, so that a word
    -- never runs into the same word
    let text := k.tree.text
    let k ← if text.head? != some '「' && (repeats before text || repeats text after || runsOn before text after)
      then mk "paren" q #[k] else pure k
    kids := kids.push k
    before := after
  return .node p.rule pos (some p.name) kids

partial def phrase (e : Expr) (pos : Pos) : M A := orLeaf e pos do
  let cfg ← read
  let st ← get
  -- a function applied to the elements of a list: its first variable is one of them
  let elements := st.elements
  if elements.isSome then modify fun s => { s with elements := none }
  if let some (_, s) := st.aliases.find? (·.1 == e) then return .tok .var s pos
  match e with
  | .mdata _ b => phrase b pos
  | .fvar id =>
    match st.names[id]? with
    | some s => return .tok .var s pos
    | none => fail "a variable without a name"
  | .lit (.strVal s) => return .tok .str (quoted s) pos
  | .lit (.natVal _) => fail "a number in the form of the kernel"
  | .sort .zero => mk "sortProp" pos #[]
  | .sort (.succ .zero) => mk "sortType" pos #[]
  | .sort _ => fail "a universe other than the first"
  | .letE n t v b _ =>
    let va ← wrap (← phrase v (pos.push 1))
    withLetDecl n t v fun fv => do
      let x ← bind n t fv (pos.push 0) "let" true
      mk "letIn" pos #[va, x, ← wrap (← phrase (b.instantiate1 fv) (pos.push 2))]
  | .proj .. => fail "a projection in the form of the kernel"
  | .bvar _ | .mvar _ => fail "an open term"
  | .lam .. => if ← isProofM e then mk "proof" pos #[] else ownFacts (lambda e pos #[] pos elements)
  | .forallE _ t b _ =>
    if ← isPropM e then mk "statement" pos #[← clause e pos]
    else if b.hasLooseBVars then fail "a type that depends on a value"
    else mk "arrow" pos #[← wrap (← phrase t (pos.push 0)), ← wrap (← phrase b (pos.push 1))]
  | .const .. | .app .. => application e pos cfg

/-- The arguments from `start` on: those nobody writes, if they have to be shown (`asked`, or one of them is an
instance the reader has to see: `localInstance`), and those that are written. -/
partial def arguments (fn : Expr) (args : Array Expr) (argP : Nat → Expr × Pos) (start : Nat) (asked : Bool) :
    M (Array (Expr × Pos) × Array (Expr × Pos)) := do
  let info ← getFunInfoNArgs fn args.size
  let mut hidden := #[]
  let mut written := #[]
  let mut seen := asked
  for i in [start:args.size] do
    if (info.paramInfo[i]?).all (·.isExplicit) then written := written.push (argP i)
    else
      hidden := hidden.push (argP i)
      if (info.paramInfo[i]?).any (·.isInstImplicit) then
        if ← localInstance args[i]! then seen := true
  return (if seen then hidden else #[], written)

partial def application (e : Expr) (pos : Pos) (cfg : Config) : M A := do
  let fn := e.getAppFn
  let args := e.getAppArgs
  let argP (i : Nat) : Expr × Pos := (args[i]!, pos.push (i + 1))
  let c := fn.constName?.getD .anonymous
  if fn.isLambda then fail "a function applied where it is written"
  if c == ``OfNat.ofNat && args.size == 3 then
    if let .lit (.natVal k) := args[1]! then
      let num := A.tok .num (toString k) pos
      let plain := args[0]!.isConstOf ``Nat || args[0]!.isConstOf ``Int
      if plain && !cfg.explicit.contains pos && !cfg.typedNumbers.contains k then return num
      return ← mk "typed" pos #[← wrap (← phrase args[0]! (pos.push 1)), num]
  if c == ``Char.ofNat && args.size == 1 then
    if let .lit (.natVal k) := args[0]! then
      if (Char.ofNat k).toNat == k then
        return ← mk "char" pos #[.tok .str (quoted (String.singleton (Char.ofNat k))) pos]
  if c == ``List.cons && args.size == 3 && !cfg.explicit.contains pos then
    let mut items : Array (Expr × Pos) := #[]
    let mut cur := e
    let mut p := pos
    while cur.isAppOfArity ``List.cons 3 do
      items := items.push (cur.getArg! 1, p.push 2)
      cur := cur.getArg! 2
      p := p.push 3
    if cur.isAppOfArity ``List.nil 1 then return ← mk "list" pos #[← phrases items pos]
  if let some (p, hs) ← findPhrase e pos false then return ← fill p hs pos
  if logical c || (← findPhrase e pos true).isSome then
    return ← mk "statement" pos #[← clause e pos]
  if let some m ← findMatcher c then
    if args.size == m.params + 1 + m.discrs + m.alts then return ← matchValue e m pos
    fail "a case distinction that is applied to further values"
  if ← isProofM e then return ← mk "proof" pos #[]
  let env ← getEnv
  -- a structure written out, or with some fields changed
  if let some (.ctorInfo ci) := env.find? c then
    if args.size == ci.numParams + ci.numFields && !cfg.explicit.contains pos && cfg.level < 2 then
      if let some info := getStructureInfo? env ci.induct then
        if info.fieldNames.size == ci.numFields && ci.numFields > 0 then
          if let some r ← structureValue e ci info pos then return r
  if let some info := env.getProjectionFnInfo? c then
    if !info.fromClass && args.size > info.numParams && !cfg.explicit.contains pos then
      let field ← fieldText c
      if cfg.vocabulary.fields.contains field then
        let s ← phrase args[info.numParams]! (pos.push (info.numParams + 1))
        let f ← mk "fieldOf" pos #[← wrap s, .tok .field field pos]
        if args.size == info.numParams + 1 then return f
        -- a field that is a function can take arguments nobody writes, too (`post : [RunMoment] → …`)
        let r ← arguments fn args argP (info.numParams + 1) (cfg.inFull.contains c)
        let f ← if r.1.isEmpty then pure f else mk "inFull" pos #[← wrap f, ← phrases r.1 pos]
        return ← if r.2.isEmpty then pure f else mk "apply" pos #[f, ← phrases r.2 pos]
  -- a definition or a variable with its arguments
  let head ← match fn with
    | .const c _ =>
      if isMatcherName c || isRecCore env c || isCasesOnRecursor env c || isAuxRecursor env c || isNoConfusion env c then
        fail "an internal definition of Lean"
      match cfg.vocabulary.shown[c]? with
      | some s => pure (A.tok .const s (if args.isEmpty then pos else pos.push 0))
      | none => fail s!"the definition {c} has no name that can be shown"
    | _ => wrap (← phrase fn (pos.push 0))
  if args.isEmpty then return head
  let (hiddenArgs, shownArgs) ← arguments fn args argP 0 (cfg.explicit.contains pos || cfg.inFull.contains c)
  let head ← if hiddenArgs.isEmpty then pure head else mk "inFull" pos #[head, ← phrases hiddenArgs pos]
  if shownArgs.isEmpty then return head
  mk "apply" pos #[head, ← phrases shownArgs pos]

partial def lambda (e : Expr) (pos : Pos) (binders : Array A) (start : Pos) (elements : Option Expr := none) : M A := do
  match e with
  | .lam n t b _ =>
    withLocalDeclD n t fun fv => do
      let x ← bind n t fv (pos.push 0) "function"
      if let some l := elements then learn (.elem fv l)
      lambda (b.instantiate1 fv) (pos.push 1) (binders.push x) start
  | _ =>
    let bs ← many binders "oneBinder" "moreBinders" start
    if ← isPropM e then mk "condition" start #[bs, ← clause e pos]
    else mk "function" start #[bs, ← wrap (← phrase e pos)]

/-- A value of a structure: with the changed fields if at least one field is taken over
unchanged from one other value, else with all fields. -/
partial def structureValue (e : Expr) (ci : ConstructorVal) (info : StructureInfo) (pos : Pos) : M (Option A) := do
  let cfg ← read
  let args := e.getAppArgs
  let fields := args.extract ci.numParams args.size
  for f in info.fieldNames do
    if !cfg.vocabulary.fields.contains (← fieldText (ci.induct ++ f)) then return none
  for f in fields do
    if ← isProofM f then return none
  let source (i : Nat) : Option Expr := do
    let pn ← info.getProjFn? i
    let f := fields[i]!
    if f.isAppOfArity pn (ci.numParams + 1) then some f.appArg! else none
  let item (id : String) (i : Nat) : M A := do
    let f ← fieldText (ci.induct ++ info.fieldNames[i]!)
    let p := pos.push (ci.numParams + i + 1)
    mk id p #[.tok .field f p, ← wrap (← phrase fields[i]! p)]
  let ids := Array.range fields.size
  if let some kept := ids.find? (fun i => (source i).isSome) then
    let s := (source kept).get!
    let changed := ids.filter fun i => source i != some s
    if changed.size > 0 && changed.size < fields.size then
      -- the value whose fields are kept, where it stands first
      let at_ := (pos.push (ci.numParams + kept + 1)).push (ci.numParams + 1)
      let sA ← wrap (← phrase s at_)
      return some (← mk "updated" pos #[sA, ← many (← changed.mapM (item "to")) "oneChange" "moreChanges" pos])
  let some shown := cfg.vocabulary.shown[ci.name]? | return none
  let items ← ids.mapM (item "is")
  return some (← mk "record" pos #[.tok .const shown pos, ← many items "oneChange" "moreChanges" pos])

/-- The branches of a case distinction: variables, forms of the values, and what follows. -/
partial def branches {α : Type} (e : Expr) (m : Matcher) (pos : Pos)
    (k : Array (Expr × Pos) → Array Expr → Expr → Pos → M α) : M (Array α) := do
  let fn := e.getAppFn
  let args := e.getAppArgs
  let rec constant (e : Expr) (n : Nat) : Bool := match e, n with
    | e, 0 => !e.hasLooseBVars
    | .lam _ _ b _, n + 1 => constant b n
    | _, _ => false
  let motive := args[m.params]!
  if !constant motive m.discrs then fail "a case distinction whose type depends on the value"
  let some ci := (← getEnv).find? fn.constName! | fail "unknown"
  let raw := ci.instantiateTypeLevelParams fn.constLevels!
  let altRaw ← instantiateForall raw (args.extract 0 m.params)
  withLocalDeclD `motive (← inferType motive) fun mo => do
    let t ← instantiateForall altRaw #[mo]
    let mut t ← instantiateForall t (args.extract (m.params + 1) (m.params + 1 + m.discrs))
    let mut out := #[]
    for i in [0:m.alts] do
      let j := m.params + 1 + m.discrs + i
      let .forallE _ altT rest _ := t | fail "a case distinction of an unknown form"
      t := rest
      let rec go (altT alt : Expr) (p : Pos) (vars : Array (Expr × Pos)) : M α := do
        match altT with
        | .forallE n d b _ =>
          let unitOnly := d.isConstOf ``Unit && !b.hasLooseBVars
          match alt with
          | .lam n' t ab _ =>
            let n := if n'.isAnonymous || unitOnly then n else n'
            -- the variable has the place of the type of its binder in the term, where that
            -- type is the one of the branch; else no place of the term
            let at_ := if t == d then p.push 0 else p.push noPlace
            withLocalDeclD n d fun fv => do
              go (b.instantiate1 fv) (ab.instantiate1 fv) (p.push 1) (if unitOnly then vars else vars.push (fv, at_))
          | _ => fail "a branch that is not written as a function of its variables"
        | _ =>
          if altT.getAppFn != mo then fail "a branch of an unknown form"
          k vars altT.getAppArgs alt p
      out := out.push (← go altT args[j]! (pos.push (j + 1)) #[])
    return out

/-- Whether a branch is the last of a case distinction that is read in order, takes every value
(its forms are its variables) and does not use them: it is what holds otherwise. -/
partial def isOtherwise (m : Matcher) (pos p : Pos) (vars : Array (Expr × Pos)) (pats : Array Expr) (body : Expr) : Bool :=
  m.overlaps && m.alts ≥ 2 && p[pos.size]? == some (m.params + 1 + m.discrs + m.alts) &&
    pats == vars.map (·.1) && !vars.any fun v => body.containsFVar v.1.fvarId!

partial def introduce (vars : Array (Expr × Pos)) (pos : Pos) : M (Option A) := do
  if vars.isEmpty then return none
  let mut bs := #[]
  for (v, at_) in vars do
    let d ← v.fvarId!.getDecl
    bs := bs.push (← bind d.userName d.type v at_ "branch" true)
  return some (← many bs "oneBinder" "moreBinders" pos)

partial def matchValue (e : Expr) (m : Matcher) (pos : Pos) : M A := do
  let args := e.getAppArgs
  let ds ← phrases ((Array.range m.discrs).map fun i => (args[m.params + 1 + i]!, pos.push (m.params + 2 + i))) pos
  let prop ← isPropM e
  let bs ← branches e m pos fun vars pats body p => do
    if (← read).level < 2 && isOtherwise m pos p vars pats body then
      return ← mk (if prop then "whenHoldsOther" else "whenOther") p #[← if prop then clause body p else do wrap (← phrase body p)]
    let intro ← introduce vars p
    let ps ← phrases (pats.map (·, p.push noPlace)) p
    let b ← if prop then clause body p else do wrap (← phrase body p)
    match intro with
    | some i => mk (if prop then "whenHoldsWith" else "whenWith") p #[i, ps, b]
    | none => mk (if prop then "whenHolds" else "when") p #[ps, b]
  let id := (if prop then "byCase" else "valueByCase") ++ (if m.overlaps then "First" else "")
  mk id pos #[ds, ← many bs "oneBranch" "moreBranches" pos]

/-- A proposition inside a line. -/
partial def clause (e : Expr) (pos : Pos) : M A := orLeaf e pos do
  match e with
  | .mdata _ b => clause b pos
  | .forallE .. => quantified e pos #[] pos
  | _ =>
    if let some (p, hs) ← findPhrase e pos true then return ← fill p hs pos
    let args := e.getAppArgs
    let two (id : String) : M A := do
      mk id pos #[← wrap (← clause args[0]! (pos.push 1)), ← wrap (← clause args[1]! (pos.push 2))]
    match e.getAppFn.constName?, args.size with
    | some ``And, 2 => ownFacts do
      let a ← wrap (← clause args[0]! (pos.push 1))
      learnHolds args[0]!
      mk "both" pos #[a, ← wrap (← clause args[1]! (pos.push 2))]
    | some ``Or, 2 => two "either"
    | some ``Iff, 2 => mk "same" pos #[← clause args[0]! (pos.push 1), ← clause args[1]! (pos.push 2)]
    | some ``Not, 1 => mk "fails" pos #[← clause args[0]! (pos.push 1)]
    | some ``Exists, 2 => inlineExists e pos #[] pos
    | some c, n =>
      if let some m ← findMatcher c then
        if n == m.params + 1 + m.discrs + m.alts then return ← matchValue e m pos
      mk "holds" pos #[← wrap (← phrase e pos)]
    | _, _ => mk "holds" pos #[← wrap (← phrase e pos)]

partial def inlineExists (e : Expr) (p : Pos) (bs : Array A) (start : Pos) : M A := do
  if e.isAppOfArity ``Exists 2 then
    if let .lam n t b _ := e.getArg! 1 then
      return ← withLocalDeclD n t fun fv => do
        let x ← bind n t fv ((p.push 2).push 0) "exists"
        inlineExists (b.instantiate1 fv) ((p.push 2).push 1) (bs.push x) start
  if bs.isEmpty then fail "an existence statement of an unknown form"
  mk "thereIs" start #[← many bs "oneBinder" "moreBinders" start, ← clause e p]

partial def quantified (e : Expr) (pos : Pos) (bs : Array A) (start : Pos) : M A := do
  match e with
  | .forallE n t b _ =>
    if !b.hasLooseBVars && (← isPropM t) then
      if bs.isEmpty then return ← ownFacts do
        let a ← clause t (pos.push 0)
        learnHolds t
        mk "implies" pos #[a, ← clause b (pos.push 1)]
    else
      return ← withLocalDeclD n t fun fv => do
        let x ← bind n t fv (pos.push 0) "all"
        quantified (b.instantiate1 fv) (pos.push 1) (bs.push x) start
  | _ => pure ()
  if bs.isEmpty then clause e pos
  else mk "forEach" start #[← many bs "oneBinder" "moreBinders" start, ← clause e pos]

end

/-! ### Statements, as nested blocks -/

def line (id : String) (pos : Pos) (kids : Array A) (below : Array ABlock := #[]) : M ABlock := do
  return .mk false (← mk id pos kids) below

def item (bs : Array ABlock) : M (Array ABlock) := do
  match bs[0]? with
  | some (ABlock.mk _ h ks) => return bs.set! 0 (.mk true h ks)
  | none => fail "an empty entry"

partial def conjuncts (e : Expr) (pos : Pos) (acc : Array (Expr × Pos) := #[]) (c : Name := ``And) : Array (Expr × Pos) :=
  if e.isAppOfArity c 2 then conjuncts (e.getArg! 1) (pos.push 2) (acc.push (e.getArg! 0, pos.push 1)) c
  else acc.push (e, pos)

/-- Instances of the short names that occur at least twice in `e`: the term, the name, where
it stands first. -/
partial def aliasIn (e : Expr) (pos : Pos) : M (Array (Expr × String × Pos)) := do
  let cfg ← read
  if cfg.level ≥ 1 || cfg.vocabulary.aliases.isEmpty then return #[]
  let found ← IO.mkRef (#[] : Array (Expr × String × Pos × Nat))
  let rec go (e : Expr) (pos : Pos) : M Unit := do
    match e with
    | .mdata _ b => go b pos
    | .lam _ t b _ | .forallE _ t b _ => go t (pos.push 0); go b (pos.push 1)
    | .const .. | .app .. =>
      if !e.hasLooseBVars then
        if let some c := e.getAppFn.constName? then
          for a in cfg.vocabulary.aliases do
            if a.body.getAppFn.isConstOf c && !cfg.noAlias.contains a.text then
              if (← matchTerm a.params a.body e pos (Array.replicate a.params none)).isSome then
                let fs ← found.get
                match fs.findIdx? (·.1 == e) with
                | some i => found.set (fs.modify i fun (x, s, p, n) => (x, s, p, n + 1))
                | none => found.set (fs.push (e, a.text, pos, 1))
      let args := e.getAppArgs
      for i in [0:args.size] do go args[i]! (pos.push (i + 1))
    | _ => pure ()
  go e pos
  let fs := (← found.get).filter (·.2.2.2 ≥ 2)
  let done := (← get).aliases
  -- the same name for two terms names neither
  return (fs.filter fun f => (fs.filter (·.2.1 == f.2.1)).size == 1 && !done.any (fun d => d.1 == f.1 || d.2 == f.2.1)).map
    fun (x, s, p, _) => (x, s, p)

/-- Lines that give names to terms that occur more than once in what follows. -/
def aliasLines (e : Expr) (pos : Pos) : M (Array ABlock) := do
  let mut out := #[]
  for (x, s, p) in ← aliasIn e pos do
    let a ← wrap (← phrase x p)
    let t ← phrase (← inferType x) p
    let s ← fresh s
    modify fun st => { st with
      aliases := st.aliases.push (x, s)
      binders := st.binders.push { name := s, original := "", type := t, pos := p, kind := "alias" } }
    out := out.push (← line "alias" p #[a, .tok .name s p])
  return out

/-- The table whose column names `reading_rows` gives a variable of the declaration. -/
def namedRow (n : Name) (fv : Expr) : M Unit := do
  let cfg ← read
  if !cfg.columns || cfg.level ≥ 1 then return
  let some ts := cfg.vocabulary.rowNames[cfg.declaration]? | return
  let name := n.eraseMacroScopes.toString
  let some (_, t) := ts.find? (·.1 == name) | return
  if cfg.namedRows.any (!·.contains name) then return
  learn (.named fv t)

/-- The lines that say by which tables' names the columns of these variables are called. -/
def namingLines (vars : Array (Expr × Pos)) : M (Array ABlock) := do
  let mut out := #[]
  for (x, p) in vars do
    for f in (← get).facts do
      if let .named y t := f then
        if x == y then
          let some s := (← get).names[x.fvarId!]? | continue
          out := out.push (← line "columnNames" (p.push noPlace) #[.tok .var s (p.push noPlace), .tok .str (quoted t) (p.push noPlace)])
  return out

mutual

/-- A proposition as blocks of one level. `after`: premises stand before it, so that the
conclusion is marked by words. -/
partial def stmt (e : Expr) (pos : Pos) (after : Bool := false) : M (Array ABlock) := do
  match e with
  | .mdata _ b => stmt b pos after
  | .forallE .. => variables e pos #[] pos after
  | .letE n t v b _ =>
    let va ← wrap (← phrase v (pos.push 1))
    withLetDecl n t v fun fv => do
      let x ← bind n t fv (pos.push 0) "let" true
      return #[← line "let" pos #[va, x]] ++ (← stmt (b.instantiate1 fv) (pos.push 2) after)
  | _ =>
    let args := e.getAppArgs
    if e.isAppOfArity ``And 2 then return #[← line "every" pos #[] (← items (conjuncts e pos) true)]
    if e.isAppOfArity ``Or 2 then return #[← line "some" pos #[] (← items (conjuncts e pos #[] ``Or))]
    if e.isAppOfArity ``Iff 2 then
      return #[← line "iff" pos #[] (← items #[(args[0]!, pos.push 1), (args[1]!, pos.push 2)])]
    if e.isAppOfArity ``Exists 2 then
      if let some bs ← introduction e pos then
        -- a line that states something is marked as the conclusion
        if after then return #[← line "thus" pos #[] (← item bs)]
        return bs
      return ← existence e pos false pos #[]
    if e.isAppOfArity ``Not 1 && (← findPhrase e pos true).isNone then
      let b := args[0]!
      let p := pos.push 1
      if b.isAppOfArity ``Exists 2 then return ← existence b p true pos #[]
      if b.isAppOfArity ``And 2 then return #[← line "notEvery" pos #[] (← items (conjuncts b p) true)]
      let id ← match b with
        | .forallE _ t bb _ => pure (if !bb.hasLooseBVars && (← isPropM t) then "notGiven" else "notAll")
        | _ => pure "not"
      return #[← line id pos #[] (← items #[(b, p)])]
    if let some c := e.getAppFn.constName? then
      if let some m ← findMatcher c then
        if args.size == m.params + 1 + m.discrs + m.alts then
          let ds ← phrases ((Array.range m.discrs).map fun i => (args[m.params + 1 + i]!, pos.push (m.params + 2 + i))) pos
          let bs ← branches e m pos fun vars pats body p => ownExtent do
            if (← read).level < 2 && isOtherwise m pos p vars pats body then
              return ABlock.mk true (← mk "caseOther" p #[]) (← item (← stmt body p))
            let intro ← introduce vars p
            let ps ← phrases (pats.map (·, p.push noPlace)) p
            let ks ← item (← stmt body p)
            match intro with
            | some i => return ABlock.mk true (← mk "caseWith" p #[i, ps]) ks
            | none => return ABlock.mk true (← mk "case" p #[ps]) ks
          -- branches that can overlap are read in their order: the first that applies counts
          return #[← line (if m.overlaps then "casesFirst" else "cases") pos #[ds] bs]
    claim e pos after

partial def claim (e : Expr) (pos : Pos) (after : Bool) : M (Array ABlock) := do
  let c ← clause e pos
  if after then return #[← line "thus" pos #[] (← item #[← line "claim" pos #[c]])]
  return #[← line "claim" pos #[c]]

/-- Entries. `together`: they all hold, so that what an entry says of tables and rows counts for
the entries after it. `keep`: and for what follows the entries (premises). -/
partial def items (es : Array (Expr × Pos)) (together : Bool := false) (keep : Bool := false) : M (Array ABlock) := do
  let st ← get
  let mut out := #[]
  for (e, p) in es do
    out := out ++ (← ownExtent do item (← stmt e p))
    if together then learnHolds e
  if !keep then modify fun s => { s with facts := st.facts }
  return out

/-- `∃ x, t = some x ∧ …` as a statement about `t` that names the value, then the rest — if the
vocabulary has words for it (`reading_intro`) and nothing else of the first part speaks of `x`.
None where it has none. -/
partial def introduction (e : Expr) (pos : Pos) : M (Option (Array ABlock)) := do
  let cfg ← read
  if !cfg.intros || cfg.level ≥ 2 || cfg.explicit.contains pos || cfg.plain.contains pos then return none
  let .lam n t b _ := e.getArg! 1 | return none
  if !b.isAppOfArity ``And 2 then return none
  withLocalDeclD n t fun fv => do
    let c := (b.getArg! 0).instantiate1 fv
    let p := (pos.push 2).push 1
    let q := p.push 1
    for i in cfg.vocabulary.intros do
      if i.column.isSome && !cfg.columns then continue
      let some hs ← matchTerm (i.params + 1) i.body c q (Array.replicate (i.params + 1) none) | continue
      if hs.any (·.isNone) || (hs.back?.join).all (·.1 != fv) then continue
      let hs := hs.pop
      if hs.any (·.any (·.1.containsFVar fv.fvarId!)) then continue
      if i.column.isSome && (← columnOf i hs).isNone then continue
      let words ← fill i hs q
      let name ← bind n t fv ((pos.push 2).push 0) "introduced" true
      learnHolds c
      let l ← line i.introduces pos #[words, name]
      return some (#[l] ++ (← stmt ((b.getArg! 1).instantiate1 fv) (p.push 2)))
    return none

partial def existence (e : Expr) (p : Pos) (none_ : Bool) (start : Pos) (bs : Array A) : M (Array ABlock) := do
  if e.isAppOfArity ``Exists 2 then
    if let .lam n t b _ := e.getArg! 1 then
      return ← withLocalDeclD n t fun fv => do
        let x ← bind n t fv ((p.push 2).push 0) "exists"
        existence (b.instantiate1 fv) ((p.push 2).push 1) none_ start (bs.push x)
  if bs.isEmpty then fail "an existence statement of an unknown form"
  let cs := conjuncts e p
  let many_ := cs.size > 1
  let below ← items cs true
  if none_ then
    return #[← line (if many_ then "existsNoneAll" else "existsNone") start #[← many bs "oneBinder" "moreBinders" start] below]
  if bs.size == 1 then return #[← line (if many_ then "existsAll" else "exists") start bs below]
  return #[← line (if many_ then "existsManyAll" else "existsMany") start #[← many bs "oneBinder" "moreBinders" start] below]

/-- The variables and premises at the beginning, in their order, then the rest. -/
partial def variables (e : Expr) (pos : Pos) (bs : Array A) (start : Pos) (after : Bool) : M (Array ABlock) := do
  let flush : M (Array ABlock) := do
    if bs.isEmpty then return #[] else return #[← line "all" start #[← many bs "oneBinder" "moreBinders" start]]
  match e with
  | .forallE n t b _ =>
    if ← isPropM t then
      let out := (← flush) ++ (← aliasLines e pos)
      if b.hasLooseBVars then
        return ← withLocalDeclD n t fun fv => do
          let below ← ownExtent do item (← stmt t (pos.push 0))
          let s ← fresh (cleanName n)
          modify fun st => { st with names := st.names.insert fv.fvarId! s }
          return out ++ #[← line "givenNamed" pos #[.tok .name s (pos.push 0)] below] ++ (← rest (b.instantiate1 fv) (pos.push 1) true)
      let mut ps : Array (Expr × Pos) := #[]
      let mut cur := e
      let mut p := pos
      repeat
        match cur with
        | .forallE _ t b _ =>
          if !b.hasLooseBVars && (← isPropM t) then
            ps := ps.push (t, p.push 0)
            cur := b
            p := p.push 1
          else break
        | _ => break
      return out ++ #[← line (if ps.size == 1 then "given" else "givenAll") pos #[] (← items ps true true)] ++ (← rest cur p true)
    else
      -- `∀ x ∈ l, …` for a list `l`
      if let .forallE _ m b' _ := b then
        if m.isAppOfArity ``Membership.mem 5 && !b'.hasLooseBVar 0 then
          let a := m.getAppArgs
          if a[4]! == .bvar 0 && !a[3]!.hasLooseBVar 0 && a[2]!.isAppOf ``List.instMembership &&
              !(← read).explicit.contains pos then
            let out ← flush
            let out := out ++ (← aliasLines e pos)
            let l := a[3]!.lowerLooseBVars 1 1
            let la ← wrap (← phrase l (((pos.push 1).push 0).push 4))
            return ← withLocalDeclD n t fun fv => do
              let x ← bind n t fv (pos.push 0) "allIn" true
              learn (.elem fv l)
              return out ++ #[← line "allIn" pos #[la, x]] ++
                (← rest ((b'.lowerLooseBVars 1 1).instantiate1 fv) ((pos.push 1).push 1) after)
      withLocalDeclD n t fun fv => do
        let x ← bind n t fv (pos.push 0) "all"
        variables (b.instantiate1 fv) (pos.push 1) (bs.push x) start after
  | _ => return (← flush) ++ (← rest e pos after)

partial def rest (e : Expr) (pos : Pos) (after : Bool) : M (Array ABlock) := do
  match e with
  | .forallE .. => variables e pos #[] pos after
  | _ => return (← aliasLines e pos) ++ (← stmt e pos after)

end

/-- The reading of a definition, given as `∀ parameters, (definition applied ↔ what it stands
for)`, or with `=` for a value. -/
partial def definition (e : Expr) (pos : Pos) (bs : Array A) (start : Pos := pos) (vs : Array (Expr × Pos) := #[]) : M (Array ABlock) := do
  match e with
  | .forallE n t b _ =>
    withLocalDeclD n t fun fv => do
      let x ← bind n t fv (pos.push 0) "all"
      namedRow n fv
      definition (b.instantiate1 fv) (pos.push 1) (bs.push x) start (vs.push (fv, pos.push 0))
  | _ =>
    let vars ← if bs.isEmpty then pure #[] else
      pure (#[← line "all" start #[← many bs "oneBinder" "moreBinders" start]] ++ (← namingLines vs))
    let args := e.getAppArgs
    if e.isAppOfArity ``And 2 then
      -- a structure written out: one entry for each field
      let mut out := #[]
      for (c, p) in conjuncts e pos do
        out := out ++ (← ownExtent do
          if c.isAppOfArity ``Eq 3 then item (← stmt c p) else item (← definition c p #[]))
      return vars ++ #[← line "every" pos #[] out]
    if e.isAppOfArity ``Iff 2 then
      let l ← clause args[0]! (pos.push 1)
      learnHolds args[0]!
      if args[1]!.isAppOfArity ``And 2 then
        return vars ++ #[← line "defineAll" pos #[l] (← items (conjuncts args[1]! (pos.push 2)) true)]
      return vars ++ #[← line "define" pos #[l] (← items #[(args[1]!, pos.push 2)])]
    else
      return vars ++ #[← line "defineValue" pos #[← wrap (← phrase args[1]! (pos.push 2)), ← wrap (← phrase args[2]! (pos.push 3))]]

end Generator.Readings
