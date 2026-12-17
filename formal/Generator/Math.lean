import Lean
import Generator.Pretty
import Flowtract.Reading.Ja

/-!
# Mathematical notation of a proposition

A Lean term is turned into a display model (`N`) by a fixed list of rules (`rules`). Each
rule recognises a term by its head constant, its types and its instances — never by a
name a person chose and never by the printed text — and each rule has one fixed entry in
the symbol reference. The same symbol on different types is a different rule (`+` on
natural numbers, on integers, on another type).

What no rule covers stays a leaf in Lean's own notation. Nothing is dropped and nothing
is replaced by a symbol that only looks alike.

**Check.** The model is read back into a term (`rebuild`) by the meaning of its rules
alone, and the result is compared with the original term. A formula is given only if
they are equal. What the check does not cover: the arguments a rule does not show
(implicit arguments, instances) are carried, not reconstructed; the text of a leaf is
Lean's pretty printer; the wording of the reference is written by people; the drawing in
the browser.
-/

open Lean Meta

namespace Generator

def jarr (xs : List String) : String := "[" ++ ",".intercalate xs ++ "]"
def jobj (kvs : List (String × String)) : String :=
  "{" ++ ",".intercalate (kvs.map fun (k, v) => jq k ++ ":" ++ v) ++ "}"

def segsOrText (e : Expr) : MetaM String := do
  match ← pp e with
  | some s => return segsJ s
  | none => return jarr [jq "…"]

namespace Math

open Flowtract.Reading.Ja (explain)

/-! ## The rules and their reference -/

structure Rule where
  id : String
  /-- How it is drawn: infix, infixrev (second argument first), prefix, bind, call, dot,
  abs, big, tuple, list, ite, word, lean. -/
  form : String
  sym : String
  /-- 1 implication, 2 and/or, 3 relation, 4 sum, 5 product, 6 prefix, 9 closed, 0 binder.
  An argument is put in parentheses unless its number is higher than the operator's. -/
  prec : Nat
  group : String
  read : String
  mean : String
  /-- Lean's notation, where it differs from the symbol. -/
  lean : String := ""

def arith (op sym : String) (prec : Nat) (name natMean intMean : String) : List Rule := [
  { id := op ++ "-nat", form := "infix", sym, prec, group := "自然数", read := name, mean := natMean },
  { id := op ++ "-int", form := "infix", sym, prec, group := "整数", read := name, mean := intMean },
  { id := op ++ "-inst", form := "infix", sym, prec, group := "型ごとに定義された演算", read := name,
    mean := s!"自然数と整数の標準の演算ではない「{name}」。意味は、使われているインスタンスの定義で決まる（下の「参照している定義」にある）。" }]

def order (op sym name : String) : List Rule := [
  { id := op ++ "-nat", form := "infix", sym, prec := 3, group := "自然数", read := name,
    mean := s!"自然数の大小比較（{name}）。命題である。" },
  { id := op ++ "-int", form := "infix", sym, prec := 3, group := "整数", read := name,
    mean := s!"整数の大小比較（{name}）。命題である。" },
  { id := op ++ "-inst", form := "infix", sym, prec := 3, group := "型ごとに定義された演算", read := name,
    mean := s!"自然数と整数の標準の順序ではない順序（{name}）。意味は、使われているインスタンスの定義で決まる。" }]

def rules : List Rule := [
  { id := "all", form := "bind", sym := "∀", prec := 0, group := "論理", read := "すべての",
    mean := "∀ x : T, P は、型 T のどの x についても P が成り立つことを表す。x が使えるのは、その後ろ（式の終わり、または閉じ括弧まで）である。" },
  { id := "ex", form := "bind", sym := "∃", prec := 0, group := "論理", read := "ある…が存在する",
    mean := "∃ x : T, P は、P が成り立つような型 T の x が少なくとも 1 つあることを表す。" },
  { id := "imp", form := "infix", sym := "⇒", prec := 1, group := "論理", read := "ならば",
    mean := "A ⇒ B は、A が成り立つときには B も成り立つことを表す。A が成り立たないときについては何も求めない。行に分けて「A」「⇒ B」「⇒ C」と並ぶときは、上の行すべてが成り立つならば最後の行が成り立つ、と読む（A ⇒ (B ⇒ C)。左に線のある行は、括弧でくくった 1 つのまとまり）。", lean := "→" },
  { id := "and", form := "infix", sym := "∧", prec := 2, group := "論理", read := "かつ",
    mean := "両方が成り立つ。並べた順序に意味は無く、手順でもない。" },
  { id := "or", form := "infix", sym := "∨", prec := 2, group := "論理", read := "または",
    mean := "少なくとも一方が成り立つ。両方成り立ってもよい。" },
  { id := "not", form := "prefix", sym := "¬", prec := 6, group := "論理", read := "でない",
    mean := "その命題が成り立たない。" },
  { id := "iff", form := "infix", sym := "⇔", prec := 1, group := "論理", read := "同値",
    mean := "一方が成り立つのは、他方が成り立つとき、そのときに限る。", lean := "↔" },
  { id := "eq", form := "infix", sym := "=", prec := 3, group := "論理", read := "等しい",
    mean := "両辺が同じ値である、という命題。真偽値を計算する == とは別のものである。" },
  { id := "ne", form := "infix", sym := "≠", prec := 3, group := "論理", read := "等しくない",
    mean := "両辺が同じ値ではない、という命題（= の否定）。" },
  { id := "true", form := "word", sym := "True", prec := 9, group := "論理", read := "真",
    mean := "常に成り立つ命題。真偽値の true とは別のものである。" },
  { id := "false", form := "word", sym := "False", prec := 9, group := "論理", read := "偽",
    mean := "決して成り立たない命題。真偽値の false とは別のものである。" },
  { id := "app", form := "call", sym := "f(x)", prec := 9, group := "関数と値", read := "f の x での値",
    mean := "関数または述語 f に引数を与えた結果。Lean が自動で補う引数（暗黙の引数、インスタンス）は表示していない。省略のない形は「Lean の形式命題」と宣言のページにある。", lean := "f x" },
  { id := "lam", form := "bind", sym := "↦", prec := 0, group := "関数と値", read := "…を…に対応させる関数",
    mean := "x ↦ e は、x を受け取って e を返す関数。", lean := "fun x => e" },
  { id := "proj", form := "dot", sym := "x.f", prec := 9, group := "関数と値", read := "x の f",
    mean := "構造を持つ値 x の、f という名前の項目。" },
  { id := "pair", form := "tuple", sym := "(a, b)", prec := 9, group := "関数と値", read := "組",
    mean := "a と b の組。順序に意味がある。" },
  { id := "ite", form := "ite", sym := "if … then … else …", prec := 0, group := "関数と値", read := "もし…ならば…、そうでなければ…",
    mean := "条件が成り立つときは then の値、成り立たないときは else の値。" },
  { id := "mem-list", form := "infixrev", sym := "∈", prec := 3, group := "リスト", read := "に現れる",
    mean := explain "mem-list" },
  { id := "mem-inst", form := "infixrev", sym := "∈", prec := 3, group := "型ごとに定義された演算", read := "に属する",
    mean := "リストの標準の定義ではない「属する」。意味は、使われているインスタンスの定義で決まる。" },
  { id := "subset-list", form := "infix", sym := "⊆", prec := 3, group := "リスト", read := "の要素はすべて…に現れる",
    mean := explain "subset-list" },
  { id := "subset-inst", form := "infix", sym := "⊆", prec := 3, group := "型ごとに定義された演算", read := "に含まれる",
    mean := "リストの標準の定義ではない「含まれる」。意味は、使われているインスタンスの定義で決まる。" },
  { id := "append-list", form := "infix", sym := "++", prec := 4, group := "リスト", read := "連結",
    mean := explain "append-list" },
  { id := "append-inst", form := "infix", sym := "++", prec := 4, group := "型ごとに定義された演算", read := "連結",
    mean := explain "append-inst" },
  { id := "cons", form := "infix", sym := "::", prec := 4, group := "リスト", read := "先頭に付ける",
    mean := "a :: l は、リスト l の先頭に a を付けたリスト。" },
  { id := "list", form := "list", sym := "[a, b]", prec := 9, group := "リスト", read := "リスト",
    mean := "書かれた順に要素を並べたリスト。[] は要素の無いリスト。順序と重複に意味がある。" },
  { id := "length", form := "abs", sym := "|l|", prec := 9, group := "リスト", read := "長さ",
    mean := "リストの要素の個数。同じ値が複数回現れていれば、その回数だけ数える。", lean := "l.length" },
  { id := "band", form := "infix", sym := "&&", prec := 2, group := "真偽値（Bool）", read := "かつ（計算）",
    mean := "2 つの真偽値がどちらも true のとき true、それ以外は false。計算で決まる値であり、命題の ∧ とは別のものである。" },
  { id := "bor", form := "infix", sym := "||", prec := 2, group := "真偽値（Bool）", read := "または（計算）",
    mean := "2 つの真偽値の少なくとも一方が true のとき true。計算で決まる値であり、命題の ∨ とは別のものである。" },
  { id := "bnot", form := "prefix", sym := "!", prec := 6, group := "真偽値（Bool）", read := "否定（計算）",
    mean := "true を false に、false を true にする。計算で決まる値であり、命題の ¬ とは別のものである。" },
  { id := "beq", form := "infix", sym := "==", prec := 3, group := "真偽値（Bool）", read := "等しいかの判定",
    mean := "両辺が等しいかを計算した真偽値。判定の方法はその型のインスタンスの定義で決まる。命題の = とは別のものである。" },
  { id := "bne", form := "infix", sym := "!=", prec := 3, group := "真偽値（Bool）", read := "等しくないかの判定",
    mean := "== の結果の否定（真偽値）。" },
  { id := "lean", form := "lean", sym := "（Lean の表記）", prec := 9, group := "変換していない部分", read := "Lean の表記のまま",
    mean := "数学記法に変換していない部分。意味を変えずに表せる規則が無いので、Lean の標準の表記のまま示している。等幅の文字で表示される。" }
  ] ++ arith "add" "+" 4 "加算" (explain "add-nat") (explain "add-int")
    ++ arith "sub" "−" 4 "減算" (explain "sub-nat") (explain "sub-int")
    ++ arith "mul" "×" 5 "乗算" (explain "mul-nat") (explain "mul-int")
    ++ arith "div" "/" 5 "除算" (explain "div-nat") (explain "div-int")
    ++ arith "mod" "mod" 4 "余り" (explain "mod-nat") (explain "mod-int")
    ++ order "le" "≤" "以下" ++ order "lt" "<" "より小さい" ++ order "ge" "≥" "以上" ++ order "gt" ">" "より大きい"

def rulesJ : String :=
  jarr (rules.map fun r => jobj [("id", jq r.id), ("form", jq r.form), ("sym", jq r.sym),
    ("prec", toString r.prec), ("group", jq r.group), ("read", jq r.read), ("mean", jq r.mean),
    ("lean", jq r.lean)])

/-! ## The display model -/

inductive N where
  /-- Lean's notation, unchanged. -/
  | leaf (e : Expr) (segs : String)
  | var (fv : Expr)
  | const (e : Expr) (shown : String)
  | lit (e : Expr) (kind text : String)
  /-- `head` applied to the children, in this order. `head` holds what is not shown. -/
  | op (rule : String) (head : Expr) (cs : Array N)
  /-- A function applied to arguments; those not shown are carried as terms. -/
  | app (rule : String) (fn : N) (args : Array (Expr ⊕ N))
  | proj (head : Expr) (x : N) (field name : String)
  /-- all, ex (`wrap`: `Exists T`), lam. -/
  | bind (kind : String) (wrap : Option Expr) (n : Name) (bi : BinderInfo) (ty : Expr)
      (tySegs : String) (fv : Expr) (dep prop : Bool) (body : N)
  deriving Inhabited

/-- The term the model denotes, by the meaning of its rules alone. -/
partial def rebuild : N → Expr
  | .leaf e _ => e
  | .var fv => fv
  | .const e _ => e
  | .lit e _ _ => e
  | .op rule head cs =>
    if rule == "imp" then mkForall `a .default (rebuild cs[0]!) (rebuild cs[1]!)
    else if rule == "list" then
      let nil := mkApp (.const ``List.nil head.getAppFn.constLevels!) head.appArg!
      cs.foldr (fun c acc => mkApp2 head (rebuild c) acc) nil
    else mkAppN head (cs.map rebuild)
  | .app _ fn args => mkAppN (rebuild fn) (args.map fun | .inl e => e | .inr n => rebuild n)
  | .proj head x _ _ => mkApp head (rebuild x)
  | .bind kind wrap n bi ty _ fv _ _ body =>
    let b := (rebuild body).abstract #[fv]
    if kind == "lam" then .lam n ty b bi
    else if kind == "ex" then mkApp (wrap.getD default) (.lam n ty b bi)
    else .forallE n ty b bi

/-- The connectives only, as `Views.tree` gives them. -/
partial def outline : N → String
  | .bind "all" _ _ _ _ _ _ dep _ body => if dep then "all(" ++ outline body ++ ")" else "·"
  | .bind "ex" _ _ _ _ _ _ _ _ body => "ex(" ++ outline body ++ ")"
  | .op "imp" _ cs => "imp(" ++ outline cs[0]! ++ "," ++ outline cs[1]! ++ ")"
  | .op "and" _ cs => "and(" ++ outline cs[0]! ++ "," ++ outline cs[1]! ++ ")"
  | .op "or" _ cs => "or(" ++ outline cs[0]! ++ "," ++ outline cs[1]! ++ ")"
  | .op "iff" _ cs => "iff(" ++ outline cs[0]! ++ "," ++ outline cs[1]! ++ ")"
  | .op "not" _ cs => "not(" ++ outline cs[0]! ++ ")"
  | _ => "·"

/-- Under the parameters of a definition. -/
partial def underLams : N → N
  | .bind "lam" _ _ _ _ _ _ _ _ body => underLams body
  | n => n

/-! ## From a term to the model -/

partial def strip (e : Expr) : Expr :=
  e.replace fun | .mdata _ b => some (strip b) | _ => none

abbrev M := MetaM

/-! The instances of the standard library that give an operation its usual meaning, as
terms. An operation whose instance is exactly this term gets the rule of that type; any
other instance gets the rule that refers to the definition of the instance. -/

def arithInst (op tag : String) : Option Expr :=
  let h (hi : Name) (i : Name) : Option Expr :=
    some (mkApp2 (.const hi [.zero]) (.const (if tag == "nat" then ``Nat else ``Int) []) (.const i []))
  match op, tag with
  | "add", "nat" => h `instHAdd `instAddNat | "add", "int" => h `instHAdd `Int.instAdd
  | "sub", "nat" => h `instHSub `instSubNat | "sub", "int" => h `instHSub `Int.instSub
  | "mul", "nat" => h `instHMul `instMulNat | "mul", "int" => h `instHMul `Int.instMul
  | "div", "nat" => h `instHDiv `Nat.instDiv | "div", "int" => h `instHDiv `Int.instDiv
  | "mod", "nat" => h `instHMod `Nat.instMod | "mod", "int" => h `instHMod `Int.instMod
  | _, _ => none

def orderInst (cls : Name) (tag : String) : Option Expr :=
  match cls, tag with
  | ``LE, "nat" => some (.const `instLENat []) | ``LE, "int" => some (.const `Int.instLEInt [])
  | ``LT, "nat" => some (.const `instLTNat []) | ``LT, "int" => some (.const `Int.instLTInt [])
  | _, _ => none

/-- The instance of a list type `List α`, by the name of the instance. -/
def listInst (inst : Name) (listTy : Expr) : Option Expr :=
  if listTy.isAppOfArity ``List 1 then
    some (mkApp (.const inst listTy.getAppFn.constLevels!) listTy.appArg!)
  else none

/-- Whether two terms are the same when reducible definitions and instances are unfolded: a
type written by an abbreviation (`abbrev Amount := Nat`) is the type it abbreviates. -/
def sameUpToAbbrev (a b : Expr) : MetaM Bool := do
  if a == b then return true
  withNewMCtxDepth <| withReducibleAndInstances <| try isDefEq a b catch _ => pure false

/-- Which of the two number types the instance `inst` belongs to, if it is the standard one. -/
def numberTag (expected : String → Option Expr) (inst : Expr) : MetaM String := do
  for t in ["nat", "int"] do
    if let some i := expected t then if ← sameUpToAbbrev i inst then return t
  return "inst"

/-- Whether `inst` is the instance called `name` of the type `List α` that `ty` stands for. -/
def isListInst (name : Name) (ty inst : Expr) (wrap : Expr → Expr → Expr := fun _ i => i) : MetaM Bool := do
  let ty ← whnfR ty
  let some i := listInst name ty | return false
  sameUpToAbbrev (wrap ty i) inst

def numInst (ty lit : Expr) : Option Expr :=
  if ty.isConstOf ``Nat then some (mkApp (.const `instOfNatNat []) lit)
  else if ty.isConstOf ``Int then some (mkApp (.const `instOfNat []) lit)
  else none

/-- The name as it reads from the namespace of the declaration. -/
def shownConst (e : Expr) : MetaM String := do
  let t ← try pure (← ppExpr e).pretty catch _ => pure (toString e)
  return if t.startsWith "@" then (t.drop 1).toString else t

def tagOf (ty : Expr) : String :=
  if ty.isConstOf ``Nat then "nat" else if ty.isConstOf ``Int then "int" else "inst"

def arithOps : List (Name × Name × String) := [
  (``HAdd.hAdd, ``HAdd, "add"), (``HSub.hSub, ``HSub, "sub"), (``HMul.hMul, ``HMul, "mul"),
  (``HDiv.hDiv, ``HDiv, "div"), (``HMod.hMod, ``HMod, "mod")]

def orderOps : List (Name × Name × String) := [
  (``LE.le, ``LE, "le"), (``LT.lt, ``LT, "lt"), (``GE.ge, ``LE, "ge"), (``GT.gt, ``LT, "gt")]

def isAux (env : Environment) (c : Name) : Bool :=
  c.isInternal || isMatcherCore env c || isCasesOnRecursor env c || isRecCore env c ||
  isNoConfusion env c || isBRecOnRecursor env c || isAuxRecursor env c

partial def conv (e : Expr) : M N := do
  let leaf : M N := do return .leaf e (← (segsOrText e : MetaM String))
  let binder (kind : String) (wrap : Option Expr) (n : Name) (ty b : Expr) (bi : BinderInfo) : M N := do
    let prop ← try (isProp ty : MetaM Bool) catch _ => pure false
    let tySegs ← (segsOrText ty : MetaM String)
    withLocalDecl n bi ty fun fv => do
      let body ← conv (b.instantiate1 fv)
      return .bind kind wrap n bi ty tySegs fv (b.hasLooseBVar 0) prop body
  match e with
  | .fvar _ => return .var e
  | .lit (.natVal n) => return .lit e "num" (toString n)
  | .lit (.strVal s) => return .lit e "str" s
  | .const _ _ => return .const e (← shownConst e)
  | .lam n ty b bi => binder "lam" none n ty b bi
  | .forallE n ty b bi =>
    let whole ← try (isProp e : MetaM Bool) catch _ => pure false
    if !whole then leaf
    else if !b.hasLooseBVar 0 && (← try (isProp ty : MetaM Bool) catch _ => pure false) then
      return .op "imp" default #[← conv ty, ← conv b]
    else binder "all" none n ty b bi
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    let n := args.size
    let op (rule : String) (shown : Nat) : M N := do
      return .op rule (mkAppN fn (args.extract 0 (n - shown))) (← (args.extract (n - shown) n).mapM conv)
    let general : M N := do
      let info ← try (getFunInfoNArgs fn n : MetaM FunInfo) catch _ => return ← leaf
      let f ← conv fn
      let mut out : Array (Expr ⊕ N) := #[]
      for h : k in [0:n] do
        let a := args[k]
        let explicit := (info.paramInfo[k]?).all (·.isExplicit)
        if !explicit then out := out.push (.inl a)
        else
          let plain ← try (do return (← isType a) || (← isProof a) : MetaM Bool) catch _ => pure true
          if plain then out := out.push (.inr (.leaf a (← (segsOrText a : MetaM String))))
          else out := out.push (.inr (← conv a))
      return .app "app" f out
    match fn with
    | .const c ls =>
      if (c == ``And || c == ``Or || c == ``Iff) && n == 2 then
        return ← op (if c == ``And then "and" else if c == ``Or then "or" else "iff") 2
      if c == ``Not && n == 1 then return ← op "not" 1
      if c == ``Eq && n == 3 then return ← op "eq" 2
      if c == ``Ne && n == 3 then return ← op "ne" 2
      if c == ``Exists && n == 2 then
        match args[1]! with
        | .lam x ty b bi =>
          if ty == args[0]! then return ← binder "ex" (some (mkApp fn ty)) x ty b bi else return ← leaf
        | _ => return ← leaf
      if let some (_, cls, name) := arithOps.find? (·.1 == c) then
        if n == 6 && args[0]! == args[1]! && args[1]! == args[2]! then
          -- by the instance, not by how the type is written: a type synonym keeps its rule
          let tag ← numberTag (arithInst name) args[3]!
          return ← op (name ++ "-" ++ tag) 2
        return ← leaf
      if let some (_, cls, name) := orderOps.find? (·.1 == c) then
        if n == 4 then
          let tag ← numberTag (orderInst cls) args[1]!
          return ← op (name ++ "-" ++ tag) 2
        return ← leaf
      if c == ``Membership.mem && n == 5 then
        let isList ← isListInst `List.instMembership args[1]! args[2]!
        return ← op (if isList then "mem-list" else "mem-inst") 2
      if c == ``HasSubset.Subset && n == 4 then
        let isList ← isListInst `List.instHasSubset args[0]! args[1]!
        return ← op (if isList then "subset-list" else "subset-inst") 2
      if c == ``HAppend.hAppend && n == 6 then
        let isList ← isListInst `List.instAppend args[0]! args[3]! fun ty i =>
          mkApp2 (.const `instHAppendOfAppend ty.getAppFn.constLevels!) ty i
        return ← op (if isList then "append-list" else "append-inst") 2
      if c == ``List.nil && n == 1 then
        return .op "list" (mkApp (.const ``List.cons ls) args[0]!) #[]
      if c == ``List.cons && n == 3 then
        -- a chain that ends in the empty list is a written list
        let mut items : Array Expr := #[args[1]!]
        let mut cur := args[2]!
        while cur.isAppOfArity ``List.cons 3 do
          items := items.push cur.appFn!.appArg!
          cur := cur.appArg!
        if cur.isAppOfArity ``List.nil 1 then
          return .op "list" (mkApp fn args[0]!) (← items.mapM conv)
        return ← op "cons" 2
      if c == ``List.length && n == 2 then return ← op "length" 1
      if (c == `and || c == `Bool.and) && n == 2 then return ← op "band" 2
      if (c == `or || c == `Bool.or) && n == 2 then return ← op "bor" 2
      if (c == `not || c == `Bool.not) && n == 1 then return ← op "bnot" 1
      if c == ``BEq.beq && n == 4 then return ← op "beq" 2
      if c == ``bne && n == 4 then return ← op "bne" 2
      if c == ``Prod.mk && n == 4 then return ← op "pair" 2
      if c == ``ite && n == 5 then
        return .app "ite" (.const fn "if") #[.inl args[0]!, .inr (← conv args[1]!), .inl args[2]!,
          .inr (← conv args[3]!), .inr (← conv args[4]!)]
      if c == ``OfNat.ofNat && n == 3 then
        match args[1]! with
        | .lit (.natVal k) =>
          if numInst args[0]! args[1]! == some args[2]! then return .lit e "num" (toString k)
          return ← leaf
        | _ => return ← leaf
      let env ← getEnv
      if isAux env c then return ← leaf
      match env.getProjectionFnInfo? c with
      | some info =>
        if !info.fromClass && n > info.numParams then
          let p : N := .proj (mkAppN fn (args.extract 0 info.numParams)) (← conv args[info.numParams]!)
            c.componentsRev.head!.toString (c.toString (escape := true))
          if n == info.numParams + 1 then return p
          let rest ← (args.extract (info.numParams + 1) n).mapM fun a => do return Sum.inr (← conv a)
          return .app "app" p rest
        general
      | none => general
    | .fvar _ => general
    | _ => leaf
  | _ => leaf

/-! ## The model as data -/

structure Out where
  ids : Std.HashMap FVarId Nat := {}
  vars : Array String := #[]
  rules : Array String := #[]
  consts : Array String := #[]
  hidden : Nat := 0
  /-- Every place given, with what must be there: a bound variable, a constant, or anything. -/
  places : Array (Array Nat × Option (Option Name)) := #[]

abbrev W := StateM Out

def useRule (r : String) : W Unit :=
  modify fun s => if s.rules.contains r then s else { s with rules := s.rules.push r }

def useConsts (e : Expr) : W Unit :=
  modify fun s => { s with consts := e.getUsedConstants.foldl (fun acc c =>
    let t := c.toString (escape := true)
    if acc.contains t then acc else acc.push t) s.consts }

def bkNat' : BinderInfo → Nat
  | .default => 0 | .implicit => 1 | .strictImplicit => 2 | .instImplicit => 3

def nameText (n : Name) : String :=
  if n.hasMacroScopes || n.isAnonymous then "_" else n.toString

/-- `p` is the place of the node in the proposition (`Generator.placeText`), the same that the
reading and the printed Lean use. -/
partial def emit (n : N) (p : Array Nat := #[]) : W String := do
  let at_ := ("p", jq (placeText p))
  let must : Option (Option Name) := match n with
    | .var _ => some none
    | .const e _ => some e.constName?
    | _ => none
  modify fun s => { s with places := s.places.push (p, must) }
  match n with
  | .leaf e segs => do
    useRule "lean"; useConsts e
    return jobj [("k", jq "lean"), ("t", segs), at_]
  | .var fv => do
    let id := (← get).ids[fv.fvarId!]?
    return jobj [("k", jq "var"), ("v", match id with | some i => toString i | none => "null"), at_]
  | .const e shown => do
    useConsts e
    let rule := if e.isConstOf ``True then "true" else if e.isConstOf ``False then "false" else ""
    if rule != "" then useRule rule
    return jobj ([("k", jq "const"), ("n", jq (e.constName!.toString (escape := true))), ("t", jq shown), at_] ++
      (if rule != "" then [("r", jq rule)] else []))
  | .lit _ kind text => return jobj [("k", jq kind), ("t", jq text), at_]
  | .op rule head cs => do
    useRule rule
    -- what the rule does not show: instances and types
    if rule.endsWith "-inst" || rule == "beq" || rule == "bne" then useConsts head
    let before := head.getAppNumArgs
    let js ← cs.mapIdxM fun i c => emit c <|
      if rule == "imp" then p.push i
      -- an element of a written list: in the tail of the ones before it
      else if rule == "list" then p ++ Array.replicate i 3 |>.push 2
      else p.push (before + i + 1)
    return jobj [("k", jq "op"), ("r", jq rule), ("c", jarr js.toList), at_]
  | .app rule fn args => do
    useRule rule
    -- the arguments of a field of a structure come after those of the field itself
    let (f, before) ← match fn with
      | .proj head .. => pure (← emit fn p, head.getAppNumArgs + 1)
      | _ => pure (← emit fn (p.push 0), 0)
    let mut i := before
    let mut js : List String := []
    let mut hidden := 0
    for a in args do
      i := i + 1
      match a with
      | .inl e => hidden := hidden + 1; useConsts e
      | .inr n => js := js ++ [← emit n (p.push i)]
    modify fun s => { s with hidden := s.hidden + hidden }
    return jobj [("k", jq "app"), ("r", jq rule), ("f", f), ("c", jarr js), ("h", toString hidden), at_]
  | .proj head x field name => do
    useRule "proj"; useConsts head
    return jobj [("k", jq "proj"), ("c", jarr [← emit x (p.push (head.getAppNumArgs + 1))]), ("f", jq field), ("n", jq name), at_]
  | .bind kind _ n' bi ty tySegs fv dep prop body => do
    useRule kind; useConsts ty
    let vid := (← get).vars.size
    let entry := jobj [("v", toString vid), ("n", jq (nameText n')), ("by", jq kind),
      ("bk", toString (bkNat' bi)), ("p", if prop then "true" else "false"),
      ("used", if dep then "true" else "false"), ("ty", tySegs)]
    let key := fv.fvarId!
    modify fun s => { s with ids := s.ids.insert key vid, vars := s.vars.push entry }
    let b ← emit body (if kind == "ex" then p ++ #[2, 1] else p.push 1)
    return jobj [("k", jq kind), ("v", toString vid), ("c", jarr [b]), at_]

/-- The formula of a statement, or of the body of a definition that is a proposition; with
the outline of its connectives. `none`: no formula (not a proposition). -/
def mathOf (ci : ConstantInfo) : MetaM (Option (String × Option String)) := do
  let run (e : Expr) (of : String) : MetaM (Option (String × Option String)) := do
    let e := strip e
    let n ← conv e
    if !(rebuild n == e) then
      return some (jobj [("none", jq "roundtrip")], none)
    let (j, o) := (emit n).run {}
    -- the places, checked against the term: a fault here is one of this program
    let fits : Array Nat × Option (Option Name) → Bool := fun (p, must) =>
      match partAt e p, must with
      | none, _ => false
      | some _, none => true
      | some x, some none => x.isBVar
      | some x, some (some c) => x.getAppFn.constName? == some c
    if !o.places.all fits then
      return some (jobj [("none", jq "place")], none)
    return some (jobj [("of", jq of), ("m", j), ("rules", jarr (o.rules.toList.map jq)),
      ("vars", jarr o.vars.toList), ("consts", jarr (o.consts.toList.map jq)),
      ("hidden", toString o.hidden)], some (outline (underLams n)))
  try
    match ci with
    | .thmInfo _ | .axiomInfo _ => run ci.type "statement"
    | .defnInfo v =>
      let isP ← lambdaTelescope v.value fun _ b => do
        try isProp b catch _ => pure false
      if isP then run v.value "body" else return none
    | _ => return none
  catch _ => return some (jobj [("none", jq "error")], none)

end Math
end Generator
