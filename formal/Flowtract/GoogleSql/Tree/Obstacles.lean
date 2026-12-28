import Flowtract.GoogleSql.Tree.Plain

/-!
# Flowtract.GoogleSql.Tree.Obstacles — every part of a tree the conversion refuses

`Stmt.conv` ends at the first obstacle. A person who has to decide what to do with a statement needs all
of them. `Stmt.obstacles` converts every scan and every expression of the tree **on its own**, with the
conversion itself: the scans and expressions inside it are replaced by stubs that always convert — a
query with the same columns, a NULL of the same type. So no rule of the conversion is written twice.

It is a list for a person. Whether a statement is in range is decided by `Stmt.conv` alone. An
obstacle that only shows when two parts are put together can be missing in the list.
-/

namespace Flowtract.GoogleSql.Tree

open Core (SqlType)

/-- NULL of the type of the expression. A part of a date stays: it is no value. -/
def Expr.stub (e : Expr) : Expr := if (partOf e).isSome then e else .lit e.type .null false 0

def stubName : String := "$part"

/-- A query with the columns of the scan. An ORDER BY stays, because LIMIT looks at it. -/
def Scan.stub : Scan → Scan
  | .orderBy h i is => .orderBy h (.withRef i.head stubName) is
  | s => .withRef s.head stubName

/-- A scan whose rows have an order, for the array of a subquery: ORDER BY, and LIMIT and computed columns above it, stay. -/
def Scan.sortedStub : Scan → Scan
  | .orderBy h i is => .orderBy h (.withRef i.head stubName) is
  | .limit h i c off => .limit h i.sortedStub c off
  | .project h cs i => .project h (cs.map fun c => (c.1, c.2.stub)) i.sortedStub
  | s => s.stub

/-- The scan below them. -/
def Scan.sortedInput : Scan → Scan
  | .limit _ i _ _ | .project _ _ i => i.sortedInput
  | s => s

/-- What the name of the stub stands for, where the scan `s` is meant. -/
def stubPlan (s : Scan) : Plan :=
  let h := match s with | .orderBy _ i _ => i.head | s => s.head
  ⟨.values (h.cols.map fun c => c.type.sql?.getD .bool) [], h.cols⟩

/-- The reasons that lie in the SQL. What contradicts itself is an effect of the stubs. -/
def ownReasons {α : Type} : V α → List ReadRefusal
  | .ok _ => []
  | .error r => r.all.filter (·.kind = .unsupported)

/-- 意味: 部分の式を NULL で置き換えた式 1 つを断る理由。変換できても、値の型に意味が無ければ、それも理由である。 -/
def exprReasons (D : Decls) (e : Expr) : List ReadRefusal :=
  match e.conv D [] {} [] with
  | .ok (x, []) => match x.type? [] [] with
    | none => ((exprFault [] [] x).map ReadRefusal.types).toList
    | some _ => []
  | r => ownReasons r

/-- One scan whose inputs are stubs. -/
def scanReasons (D : Decls) (inputs : List Scan) (s : Scan) : List ReadRefusal :=
  match inputs with
  | [] => ownReasons (s.conv D [] {})
  | is => is.flatMap fun i => ownReasons (s.conv D [(stubName, stubPlan i)] {})

mutual
/-- 意味: 式の中の、変換が断る部分のすべて。 -/
def Expr.obstacles (D : Decls) : Expr → List ReadRefusal
  | .lit t l x f => exprReasons D (.lit t l x f)
  | .col _ _ => []
  | .call f t as => exprReasons D (.call f t (as.map (·.stub))) ++ Expr.obstaclesAll D as
  | .cast t a s => exprReasons D (.cast t a.stub s) ++ a.obstacles D
  | .makeStruct t fs => exprReasons D (.makeStruct t (fs.map (·.stub))) ++ Expr.obstaclesAll D fs
  | .getField t a i => exprReasons D (.getField t a.stub i) ++ a.obstacles D
  | .withExpr t vs a b => ownReasons (withCheck t vs a) ++ b.obstacles D
  | .subquery t k ps none s =>
    if k = "ARRAY" ∧ s.head.ordered then
      ownReasons ((Expr.subquery t k ps none s.sortedStub).conv D [(stubName, stubPlan s.sortedInput)] {} (ps.map fun p => some p.1)) ++ s.sortedObstacles D
    else ownReasons ((Expr.subquery t k ps none s.stub).conv D [(stubName, stubPlan s)] {} (ps.map fun p => some p.1)) ++ s.obstacles D
  | .subquery t k ps (some a) s =>
    ownReasons ((Expr.subquery t k ps (some a.stub) s.stub).conv D [(stubName, stubPlan s)] {} (ps.map fun p => some p.1)) ++
      a.obstacles D ++ s.obstacles D
def Expr.obstaclesAll (D : Decls) : List Expr → List ReadRefusal
  | [] => []
  | e :: es => (if (partOf e).isSome then [] else e.obstacles D) ++ Expr.obstaclesAll D es
def Computed.obstacles (D : Decls) : List (Col × Expr) → List ReadRefusal
  | [] => []
  | (_, e) :: es => e.obstacles D ++ Computed.obstacles D es
def Expr.obstacles? (D : Decls) : Option Expr → List ReadRefusal
  | none => []
  | some e => e.obstacles D
def Aggs.obstacles (D : Decls) (h : Head) (i : Scan) : List (Col × Agg) → List ReadRefusal
  | [] => []
  | (c, .mk f t as d n h' o l) :: rest =>
    scanReasons D [i] (.aggregate { h with all := [c] } (.withRef i.head stubName) [] [(c, .mk f t (as.map (·.stub)) d n h' o l)]) ++
      Expr.obstaclesAll D as ++ Aggs.obstacles D h i rest
def Wins.obstacles (D : Decls) (h : Head) (i : Scan) (part : Option (List (Col × Bool))) (order : Option (List OrderItem)) :
    List (Col × Win) → List ReadRefusal
  | [] => []
  | (c, .mk f t as d n fr) :: rest =>
    scanReasons D [i] (.analytic { h with all := [c] } (.withRef i.head stubName) [.mk part order [(c, .mk f t (as.map (·.stub)) d n fr)]]) ++
      Expr.obstaclesAll D as ++ Wins.obstacles D h i part order rest
def Groups.obstacles (D : Decls) (h : Head) (i : Scan) : List WinGroup → List ReadRefusal
  | [] => []
  | .mk p o fs :: rest => Wins.obstacles D h i p o fs ++ Groups.obstacles D h i rest
def Args.obstacles (D : Decls) : List TvfArg → List ReadRefusal
  | [] => []
  | .relation s _ :: as => s.obstacles D ++ Args.obstacles D as
  | _ :: as => Args.obstacles D as
def Entries.obstacles (D : Decls) : List (String × Scan) → List ReadRefusal
  | [] => []
  | (_, s) :: es => s.obstacles D ++ Entries.obstacles D es
def Inputs.obstacles (D : Decls) : List (Scan × List Col) → List ReadRefusal
  | [] => []
  | (s, _) :: is => s.obstacles D ++ Inputs.obstacles D is
/-- The same of a scan whose rows have an order, below the operators that `sortedStub` keeps. -/
def Scan.sortedObstacles (D : Decls) : Scan → List ReadRefusal
  | .orderBy _ i _ => i.obstacles D
  | .limit _ i _ _ => i.sortedObstacles D
  | .project _ cs i => i.sortedObstacles D ++ Computed.obstacles D cs
  | _ => []
/-- 意味: 走査の中の、変換が断る部分のすべて。 -/
def Scan.obstacles (D : Decls) : Scan → List ReadRefusal
  | .singleRow _ | .withRef _ _ | .recursiveRef _ => []
  | .table h n a is => scanReasons D [] (.table h n a is)
  | .filter h i p => scanReasons D [i] (.filter h i.stub p.stub) ++ i.obstacles D ++ p.obstacles D
  | .project h cs i => scanReasons D [i] (.project h (cs.map fun c => (c.1, c.2.stub)) i.stub) ++ i.obstacles D ++ Computed.obstacles D cs
  | .join _ k l r on _ =>
    -- the kind of the join, over one row: the columns of both sides are not needed for it
    ownReasons (joinOf k ⟨.values [] [], []⟩ ⟨.values [] [], []⟩) ++ l.obstacles D ++ r.obstacles D ++ Expr.obstacles? D on
  | .aggregate h i ks as | .grouping h i ks as _ _ _ =>
    scanReasons D [i] (.aggregate { h with all := ks.map (·.1) } i.stub (ks.map fun c => (c.1, c.2.stub)) []) ++
      i.obstacles D ++ Computed.obstacles D ks ++ Aggs.obstacles D h i as
  | .keyed _ _ b => b.obstacles D
  | .analytic h i gs => i.obstacles D ++ Groups.obstacles D h i gs
  | .pivot h i ks cs t vs ps => scanReasons D [] (.pivot h i ks cs t vs ps) ++ i.obstacles D
  | .unpivot h i vs c ls as ps n => scanReasons D [] (.unpivot h i vs c ls as ps n) ++ i.obstacles D
  | .sample h i m z u => scanReasons D [] (.sample h i m z u) ++ i.obstacles D
  | .setOp h k is => is.flatMap (fun i => scanReasons D [i.1] (.setOp h k [(i.1.stub, i.2)])) ++ Inputs.obstacles D is
  | .recursive h b st =>
    let D' := D.bind ((h.cols.mapM fun c => sqlType c.type).toOption.getD [])
    (b ++ st).flatMap (fun i => scanReasons D [i.1] (.recursive h [(i.1.stub, i.2)] [(i.1.stub, i.2)])) ++ Inputs.obstacles D b ++ Inputs.obstacles D' st
  | .array h i as cs off on outer =>
    (match i with
      | none => scanReasons D [] (.array h none (as.map (·.stub)) cs off (on.map (·.stub)) outer)
      | some i => scanReasons D [i] (.array h (some i.stub) (as.map (·.stub)) cs off (on.map (·.stub)) outer) ++ i.obstacles D) ++
      Expr.obstaclesAll D as ++ Expr.obstacles? D on
  | .withs _ es q => Entries.obstacles D es ++ q.obstacles D
  | .tvf h n a rs out as is sig =>
    let inputs := as.filterMap fun | .relation s _ => some s | _ => none
    scanReasons D inputs (.tvf h n a rs out (as.map fun | .relation s cs => .relation s.stub cs | x => x) is sig) ++ Args.obstacles D as
  | .orderBy h i is => scanReasons D [i] (.orderBy h i.stub is) ++ i.obstacles D
  | .limit h i c off => scanReasons D [i] (.limit h i.stub c off) ++ i.obstacles D
end

/-- 意味: 文の変換が断った理由に、残りの部分だけを見て断る理由を加えたもの。同じ理由は 1 回だけ挙げる。大きすぎて断った文には、理由を加えない。 -/
def Stmt.reasons (D : Decls) (s : Stmt) (r : Refusals) : Refusals :=
  if spanLimit < s.span then r else ⟨r.first, ((r.more ++ (s.plain D.externs).scan.obstacles D).filter (· ≠ r.first)).eraseDups⟩

/-- The function a reason is about. -/
def ReadRefusal.about? : ReadRefusal → Option String
  | .function n _ | .call n _ | .external _ n | .code n .. => some n
  | _ => none

/-- 意味: 答えの読み取りが断った文の、理由のすべてと、出力の列の名前。呼び出す関数を問わなければ木が読めるときは、その木の、変換が断る部分も
加える。読み取りが断った関数については、2 度は述べない。木が読めなければ、読み取りの理由だけで、名前は無い。

例: `WHERE UPPER(s) = 'A' AND x = ANY (SELECT …)` では、`UPPER` と `= ANY` の両方を挙げる。 -/
def unreadReasons (D : Decls) (sql : String) (m : Proto.Msg) (r : Refusals) : Refusals × List String :=
  match read { D.env with call := fun _ _ _ => [] } sql m with
  | .error _ => (r, [])
  | .ok s =>
    let known := r.all.filterMap (·.about?)
    let more := ((s.plain D.externs).scan.obstacles D).filter fun x => !(x.about?.map (known.contains ·)).getD false
    (⟨r.first, ((r.more ++ more).filter (· ≠ r.first)).eraseDups⟩, s.output.map (·.1))

end Flowtract.GoogleSql.Tree
