import Lean

/-!
# Who calls an expensive function in a compiled program

`#calls f : g from [a, b]` fails if, among the functions the compiled code of `f` can reach, one other than `a` and `b`
calls `g`. It reads the intermediate code (IR) Lean made for the program, so replacements by `@[csimp]` and
`@[implemented_by]` are followed, and proofs and types are gone.

**This is no bound.** It says that a known expensive function is called at known places only; it says nothing of any other
function. It is for the case that a proved-equal cheap function exists and a later definition computes with the
expensive one beside it, which no theorem about the cheap one can notice.

What it does not see: calls through a function value that comes from outside `f`; calls inside code that is not
Lean's (`@[extern]`); a call the compiler has replaced by the body of `g` (take a `g` that calls itself, which is never put in
place). A name without compiled code of its own is an error, not a pass.
-/

namespace Cost.Reach
open Lean

/-- The functions one piece of code names. -/
partial def named (b : IR.FnBody) (acc : Array Name) : Array Name :=
  match b with
  | .vdecl _ _ e b => named b <| match e with
    | .fap c _ | .pap c _ => acc.push c
    | _ => acc
  | .jdecl _ _ v b => named b (named v acc)
  | .case _ _ _ cs => cs.foldl (fun acc a => named a.body acc) acc
  | .set _ _ _ b | .setTag _ _ b | .uset _ _ _ b | .sset _ _ _ _ _ b | .inc _ _ _ _ b | .dec _ _ _ _ b | .del _ b => named b acc
  | .ret _ | .jmp _ _ | .unreachable => acc

/-- The compiled code of a name. A name that ends in `_boxed` is the same code behind another way to pass arguments. -/
def code? (env : Environment) (n : Name) : Option IR.Decl :=
  match IR.findEnvDecl env n with
  | some d => some d
  | none => match n with
    | .str p "_boxed" => IR.findEnvDecl env p
    | _ => none

/-- A specialised copy of `g` has `g` as the beginning of its name. -/
def isCopy (g n : Name) : Bool := g == n || (g.isPrefixOf n && (n.replacePrefix g .anonymous).components.any fun c => c.toString.startsWith "_")

structure Walk where
  /-- From where a name was reached first. -/
  from? : Std.HashMap Name Name
  /-- Calls of the function looked for: who calls. -/
  callers : Array Name := #[]
  recursive : Nat := 0
  /-- Reached names without code: written in another language, or built in. -/
  outside : Array Name := #[]

partial def walk (env : Environment) (start : Name) (g : Name := .anonymous) : Walk := go #[start] { from? := {(start, .anonymous)} }
where go (todo : Array Name) (w : Walk) : Walk :=
  if h : todo.size = 0 then w else
    let n := todo[todo.size - 1]
    let todo := todo.pop
    match code? env n with
    | some (.fdecl (body := b) ..) =>
      let ns := named b #[]
      let w := if ns.contains n then { w with recursive := w.recursive + 1 } else w
      let w := if !g.isAnonymous && !isCopy g n && ns.any (isCopy g) then { w with callers := w.callers.push n } else w
      let (todo, w) := ns.foldl (init := (todo, w)) fun (todo, w) m =>
        if w.from?.contains m then (todo, w) else (todo.push m, { w with from? := w.from?.insert m n })
      go todo w
    | _ => go todo { w with outside := w.outside.push n }

partial def way (w : Walk) (n : Name) : List Name :=
  match w.from?[n]? with
  | some .anonymous | none => [n]
  | some m => way w m ++ [n]

open Elab Command in
elab "#calls " f:ident " : " g:ident " from " "[" as:ident,* "]" : command => do
  let env ← getEnv
  let name (x : TSyntax `ident) : CommandElabM Name := do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo x
    unless (code? env n).isSome do throwError "{n} has no compiled code of its own"
    return n
  let f ← name f
  let g ← name g
  let as ← as.getElems.mapM name
  let w := walk env f g
  let others := w.callers.filter fun n => !as.any (isCopy · n)
  unless others.isEmpty do
    throwError "{g} is called on the way from {f} by {others.toList}; one way: {way w others[0]!}"
  for a in as do
    unless w.callers.any (isCopy a) do throwError "{a} does not call {g} any more; take it from the list"

open Elab Command in
/-- How much code a function reaches: for judging what a bound of the whole would have to deal with. -/
elab "#reach_size " f:ident : command => do
  let env ← getEnv
  let f ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo f
  let w := walk env f
  logInfo m!"{f}: {w.from?.size} functions with their copies, {w.recursive} that call themselves directly, {w.outside.size} without code of Lean"

end Cost.Reach
