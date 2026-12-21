import Lean

/-!
# JavaScript from the compiler's own intermediate code (rival B of the study)

Reads the Lean IR of a program and of everything it calls from the environment and prints one script. The IR is what the
C backend starts from, so what is translated here is small: values, calls, joins and cases. Reference counts are
dropped (the browser collects), in-place updates are never taken (`isShared` is always true). What the C runtime gives
the C code is given by `prim.js`; a primitive without an entry there is reported and the run ends with 1.

    lake env lean --run ../js/EmitJs.lean <module> <prim.js> <out.js> <exported Lean name>=<js name> ...
-/

open Lean IR

abbrev M := StateT (Array String × NameSet × Array Name) IO

def mangle (n : Name) : String :=
  n.toString.foldl (init := "l_") fun s c =>
    if c.isAlphanum then s.push c else if c = '.' then s ++ "_" else s ++ "$" ++ (String.ofList (Nat.toDigits 16 c.toNat)) ++ "$"

def v (x : VarId) : String := s!"x{x.idx}"
def arg : Arg → String
  | .var x => v x
  | .erased => "0"
def args (ys : Array Arg) : String := ", ".intercalate (ys.toList.map arg)

def jsStr (s : String) : String :=
  s.foldl (init := "\"") (fun o c =>
    if c = '"' ∨ c = '\\' ∨ c = '<' ∨ c.toNat < 32 ∨ c.toNat = 0x2028 ∨ c.toNat = 0x2029 ∨ c.toNat = 0x7f then
      o ++ "\\u" ++ String.ofList ((Nat.toDigits 16 (0x10000 + c.toNat)).drop 1)
    else o.push c) ++ "\""

def lit (ty : IRType) : LitVal → String
  | .str s => jsStr s
  | .num n => match ty with
    | .uint64 => s!"{n}n"
    | _ => if n < 2 ^ 53 then toString n else s!"{n}n"

/-- `_boxed` names the same function here: a boxed scalar is the scalar. -/
def unboxed (f : Name) : Name := match f with
  | .str p "_boxed" => p
  | f => f

def expr (env : Environment) (ty : IRType) : IR.Expr → M String
  | .ctor i ys | .reuse _ i _ ys => return if i.size = 0 && i.usize = 0 && i.ssize = 0 then toString i.cidx else s!"[{i.cidx}, {args ys}]"
  | .reset _ _ => return "0"
  | .proj i x => return s!"{v x}[{i + 1}]"
  | .uproj i x => return s!"{v x}.u{i}"
  | .sproj n o x => return s!"{v x}.s{n}_{o}"
  | .fap f ys => do need f; return s!"{mangle (unboxed f)}({args ys})"
  | .pap f ys => do
    need f
    let some d := findEnvDecl env f | throw (.userError s!"no code of {f}")
    return s!"new Pap({mangle (unboxed f)}, {d.params.size}, [{args ys}])"
  | .ap x ys => return s!"apply({v x}, [{args ys}])"
  | .box _ x | .unbox x => return v x
  | .lit l => return lit ty l
  | .isShared _ => return "1"
where
  need (f : Name) : M Unit := modify fun (o, seen, todo) =>
    let f := unboxed f
    if seen.contains f then (o, seen, todo) else (o, seen.insert f, todo.push f)

partial def body (env : Environment) (self : Name) (ps : Array Param) (ind : String) : FnBody → M String
  | .vdecl x ty e b => do
    match e, b with
    | .fap f ys, .ret (.var y) =>
      if f == self && x == y && ys.size > 0 then
        return s!"{ind}[{", ".intercalate (ps.toList.map (v ·.x))}] = [{args ys}]; continue _start;\n"
    | _, _ => pure ()
    return s!"{ind}const {v x} = {← expr env ty e};\n" ++ (← body env self ps ind b)
  | .jdecl j xs jb b => do
    -- the join point's code follows a labelled block that every jump leaves
    let ds := String.join (xs.toList.map fun p => s!"let {v p.x}; ")
    return s!"{ind}{ds}j{j.idx}: \{\n{← body env self ps (ind ++ " ") b}{ind}}\n" ++ (← body env self ps ind jb)
  | .set x i y b => return s!"{ind}{v x}[{i + 1}] = {arg y};\n" ++ (← body env self ps ind b)
  | .setTag x c b => return s!"{ind}{v x}[0] = {c};\n" ++ (← body env self ps ind b)
  | .uset x i y b => return s!"{ind}{v x}.u{i} = {v y};\n" ++ (← body env self ps ind b)
  | .sset x n o y _ b => return s!"{ind}{v x}.s{n}_{o} = {v y};\n" ++ (← body env self ps ind b)
  | .inc _ _ _ _ b | .dec _ _ _ _ b | .del _ b => body env self ps ind b
  | .case _ x ty cs => do
    let t := match ty with
      | .uint8 | .uint16 | .uint32 => v x
      | _ => s!"tag({v x})"
    let mut o := s!"{ind}switch ({t}) \{\n"
    for c in cs do
      match c with
      | .ctor i b => o := o ++ s!"{ind}case {i.cidx}: \{\n{← body env self ps (ind ++ " ") b}{ind}}\n"
      | .default b => o := o ++ s!"{ind}default: \{\n{← body env self ps (ind ++ " ") b}{ind}}\n"
    return o ++ s!"{ind}}\n"
  | .ret y => return s!"{ind}return {arg y};\n"
  | .jmp j ys => do
    let some xs := (← read' j) | return s!"{ind}{← assign j ys}break j{j.idx};\n"
    return xs
  | .unreachable => return s!"{ind}throw new Error('unreachable code');\n"
where
  read' (_ : JoinPointId) : M (Option String) := return none
  assign (j : JoinPointId) (ys : Array Arg) : M String :=
    return if ys.isEmpty then "" else s!"[{", ".intercalate ((List.range ys.size).map fun i => s!"%{j.idx}.{i}%")}] = [{args ys}]; "

/-- The parameters of the join points of a body, to name them at the jumps. -/
partial def joins : FnBody → List (Nat × Array Param)
  | .jdecl j xs jb b => (j.idx, xs) :: joins jb ++ joins b
  | .case _ _ _ cs => cs.toList.flatMap fun c => joins c.body
  | .ret _ | .jmp _ _ | .unreachable => []
  | b => joins b.body

def decl (env : Environment) (prims : String) (f : Name) : M (Option String) := do
  let some d := findEnvDecl env f | return some s!"{f}: no code"
  let n := mangle f
  let prim (c : String) : Bool := (prims.splitOn s!"function {c}(").length > 1
  let put (s : String) : M Unit := modify fun (o, r) => (o.push s, r)
  match d with
  | .fdecl _ xs _ b _ =>
    -- a definition that has a C name of the runtime's too is taken from its Lean code
    if prim n then return none
    let mut s ← body env f xs "  " b
    for (j, ps) in joins b do
      for h : i in [0:ps.size] do s := s.replace s!"%{j}.{i}%" (v ps[i].x)
    if xs.isEmpty then put s!"let {n}_v; function {n}() \{ return {n}_v === undefined ? ({n}_v = {n}_i()) : {n}_v; }\nfunction {n}_i() \{\n{s}}\n"
    else put s!"function {n}({", ".intercalate (xs.toList.map (v ·.x))}) \{\n _start: while (true) \{\n{s} }\n}\n"
    return none
  | .extern _ xs _ data =>
    if prim n then return none
    match getExternEntryFor data `c with
    | some (.standard _ c) =>
      if prim c then put s!"const {n} = {c};\n"; return none
      else return some s!"{f}: primitive {c} ({xs.size})"
    | some (.inline _ p) => return some s!"{f}: inline C {p}"
    | _ => return some s!"{f}: no body in the IR and no C name"

def main : List String → IO UInt32
  | mod :: primFile :: out :: exports => do
    initSearchPath (← findSysroot)
    let env ← importModules #[{ module := mod.toName }] {} (loadExts := false)
    let prims ← IO.FS.readFile primFile
    let ex := exports.map fun e => match e.splitOn "=" with
      | [a, b] => (a.toName, b)
      | _ => (`x, "x")
    let run : M (Array String) := do
      let mut bad := #[]
      for (f, _) in ex do modify fun (o, s, t) => (o, s.insert f, t.push f)
      repeat
        let (o, s, t) ← get
        if t.isEmpty then break
        else
          set (o, s, t.pop)
          if let some b ← decl env prims t.back! then bad := bad.push b
      return bad
    let (bad, (o, s, _)) ← run.run (#[], {}, #[])
    for b in bad do IO.eprintln b
    IO.FS.writeFile out (prims ++ String.join o.toList ++
      s!"return \{ {", ".intercalate (ex.map fun e => s!"{e.2}: {mangle e.1}")} };\n})();\n")
    IO.println s!"{s.toList.length} definitions, {bad.size} without code"
    return if bad.isEmpty then 0 else 1
  | _ => return 2
