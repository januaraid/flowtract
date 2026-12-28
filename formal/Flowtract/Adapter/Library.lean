import Flowtract.Adapter.Sent
import Flowtract.Adapter.Policy
import Flowtract.Adapter.Once
import Flowtract.GoogleSql.Routine

/-!
# Flowtract.Adapter.Library — functions that stay, and the nodes that call them

`CREATE OR REPLACE FUNCTION p.d.f(x T) AS (body)` in an operation of the project makes a function that later nodes call. What a
node sends says nothing of the body; the operation does. So the text of the operation is put before the statements of
every node that calls the function and waits for the operation (`linkFunctions`), as a job of its own (`Role.library`). The conversion then reads
the definition as it reads one the node wrote itself, and replaces the calls by the body. The text is part of what identifies the node.

**What is found here in the text is never relied on alone.** The words of a text say which operation is a candidate. That the text defines
the function, and what its body is, is read from the answer of the analyzer. A definition that is overlooked here is one the
conversion does not find: the call is refused. Two judgements need the list of the functions a node defines to be complete, namely that no
other node of the closure defines the same function (`functionClash?`), and the conversion checks this: it refuses a statement that
creates a function whose name is not in the list (`Translate.checkFunctions`).

Only an operation that does nothing but define functions is put before other nodes. With other statements beside the definition, these would be read as
statements of the caller too.
-/

namespace Flowtract.Adapter

/-! ## The words of a text -/

/-- 意味: SQL の字面の 1 語。逆引用符の名前は、中身を持つ。文字列は `other`。 -/
inductive Word where
  | word (s : String)
  | name (s : String)
  | sign (c : Char)
  | other
  deriving DecidableEq, Repr

/-- 意味: SQL の文字列の部分 1 つの、語。 -/
def wordOf (p : GoogleSql.Lex.Piece) : Option Word :=
  match p.kind with
  | .word => some (.word (String.ofList p.chars))
  | .name => some (.name (String.ofList p.body))
  | .sign => p.chars.head?.map .sign
  | _ => some .other

/-- 意味: SQL の文字の並びの、語の並び（`wordsOf`）。 -/
def wordsIn (cs : List Char) : List Word := (GoogleSql.Lex.solid (GoogleSql.Lex.lex cs)).filterMap wordOf

/-- 意味: SQL の文字列の、語の並び。注釈は除く。逆引用符の名前にある `\` で始まる書き方は、書かれたまま残る。そのような名前は、`GoogleSql.mayName` が、値の分からないものとして比べる。 -/
def wordsOf (s : String) : List Word := wordsIn s.toList

theorem wordsOf_text {l : List Char} : wordsOf (String.ofList l) = wordsIn l := by rw [wordsOf, String.toList_ofList]

/-- 意味: 語 `w` が、予約語 `k`（小文字）であること。 -/
def Word.is (k : String) : Word → Bool
  | .word s => s.toLower == k
  | _ => false

/-- 意味: 語の並びの先頭にある、`.` でつないだ名前と、その後。書かれた引用符は除く。先頭が名前でなければ「なし」。

例: `` `p.d`.f(x) `` では、`p.d.f` と、`(` から後。 -/
def pathAt : List Word → Option (String × List Word)
  | .word s :: .sign '.' :: rest => (pathAt rest).map fun x => (s ++ "." ++ x.1, x.2)
  | .name s :: .sign '.' :: rest => (pathAt rest).map fun x => (s ++ "." ++ x.1, x.2)
  | .word s :: .sign '-' :: rest => (pathAt rest).map fun x => (s ++ "-" ++ x.1, x.2)
  | .word s :: rest | .name s :: rest => some (s, rest)
  | _ => none

/-- 意味: 語の並びの、それぞれの場所から後の部分。 -/
def suffixes {α : Type} : List α → List (List α)
  | [] => []
  | x :: xs => (x :: xs) :: suffixes xs

/-- 意味: 文字列が、括弧を続けて書く名前（関数の呼び出しの形）のすべて。`a.b.c(…)` では、`b.c` と `c` も入る。 -/
def calledNames (s : String) : List String :=
  (suffixes (wordsOf s)).filterMap fun ws => match pathAt ws with
    | some (n, .sign '(' :: _) => some n
    | _ => none

/-- 意味: 語の並びの、呼び出しの名前が始まりうる場所から後の部分。`.` の後と、テーブルの名前の前に書く語（`INSERT INTO t (a)`、`CREATE TABLE IF NOT EXISTS t (a INT64)`）の後からは
始まらない。`within` は、直前の語がそれであること。 -/
def starts (within : Bool) : List Word → List (List Word)
  | [] => []
  | w :: ws => (if within then [] else [w :: ws]) ++ starts (w == .sign '.' || w.is "into" || w.is "insert" || w.is "table" || w.is "exists") ws

/-- 意味: 文字列が、括弧を続けて書く名前（関数か手続きの呼び出しの形）の、書かれたとおりの全体。先頭の `SAFE.` は除く。
例: `` `p.d`.f(x) `` では `p.d.f`。 -/
def calledPaths (s : String) : List String :=
  (starts false (wordsOf s)).filterMap fun ws => match pathAt ws with
    | some (n, .sign '(' :: _) => some (if n.toLower.startsWith "safe." then (n.drop 5).toString else n)
    | _ => none

/-! ## Which functions a text defines -/

/-- 意味: `CREATE [OR REPLACE] FUNCTION [IF NOT EXISTS]` の後の語の並び。その形で始まらなければ「なし」。 -/
def afterCreateFunction : List Word → Option (List Word)
  | c :: rest => if !c.is "create" then none else
    let rest := match rest with
      | a :: b :: more => if a.is "or" && b.is "replace" then more else rest
      | _ => rest
    match rest with
    | f :: more => if !f.is "function" then none else
      match more with
      | i :: n :: e :: more' => some (if i.is "if" && n.is "not" && e.is "exists" then more' else more)
      | _ => some more
    | [] => none
  | [] => none

/-- 意味: 文字列が `CREATE FUNCTION` で定義する、ジョブの後にも残る関数の名前。一時的な関数（`CREATE TEMP FUNCTION`）は入らない。
文字列の中の文は見落とす。

例: `` CREATE OR REPLACE FUNCTION `p.d.f`(x INT64) AS (x + 1) `` では `p.d.f`。 -/
def definedFunctions (s : String) : List String :=
  (suffixes (wordsOf s)).filterMap fun ws => ((afterCreateFunction ws).bind pathAt).map (·.1)

/-- 意味: `CREATE [OR REPLACE] PROCEDURE [IF NOT EXISTS]` の後の語の並び。その形で始まらなければ「なし」。 -/
def afterCreateProcedure : List Word → Option (List Word)
  | c :: rest => if !c.is "create" then none else
    let rest := match rest with
      | a :: b :: more => if a.is "or" && b.is "replace" then more else rest
      | _ => rest
    match rest with
    | f :: i :: n :: e :: more => if !f.is "procedure" then none else some (if i.is "if" && n.is "not" && e.is "exists" then more else i :: n :: e :: more)
    | _ => none
  | [] => none

/-- 意味: 文字列が `CREATE PROCEDURE` で作る手続きの名前。文字列の中の文は見落とす。 -/
def definedProcedures (s : String) : List String :=
  (suffixes (wordsOf s)).filterMap fun ws => ((afterCreateProcedure ws).bind pathAt).map (·.1)

/-- 意味: 語の並びを、`;` で文に切ったもの。 -/
def statementsOf (ws : List Word) : List (List Word) := (ws.splitOnP (· == .sign ';')).filter (· ≠ [])

/-- 意味: 文字列のどの文も `CREATE [OR REPLACE] FUNCTION` で、1 つは在ること。 -/
def onlyFunctions (s : String) : Bool :=
  let l := statementsOf (wordsOf s)
  !l.isEmpty && l.all fun x => (afterCreateFunction x).isSome

example : definedFunctions "-- f\ncreate or replace function `p.d.f`(x INT64) as (x + 1); create temp function g() as (1)" = ["p.d.f"] ∧
    onlyFunctions "CREATE OR REPLACE FUNCTION p.d.f(x INT64) AS (x + 1);\n" = true ∧ onlyFunctions "CREATE FUNCTION p.d.f() AS (1); SELECT 1" = false ∧
    calledNames "SELECT `p.d.f`(a), p.d.g(b) -- h(1)\nFROM t" = ["p.d.f", "p.d.g", "d.g", "g"] ∧
    calledPaths "SELECT `p.d`.f(a), SAFE.d.g(b); INSERT INTO d.t (a); CREATE TABLE IF NOT EXISTS d.u (b INT64)" = ["p.d.f", "d.g"] ∧
    definedProcedures "CREATE OR REPLACE PROCEDURE `p.d.q`(OUT x INT64) BEGIN END" = ["p.d.q"] := by decide +kernel

/-! ## The nodes -/

/-- 意味: ノードが自分で送る SQL のうち、本体の文のほかのもの。更新の文の前に置く `sql_header` を含む。 -/
def RawNode.ownTexts (n : RawNode) : List String := ((n.runs.sqls.filter fun x => x.1 != .library).map (·.2) ++ n.updateHeader).eraseDups

/-- 意味: ノードが自分で定義する、ジョブの後にも残る関数の名前。成果物が名前を述べているものと、送る SQL に見つけたもの。 -/
def RawNode.defines (n : RawNode) : List String := (n.defined ++ n.ownTexts.flatMap definedFunctions).eraseDups

/-- 意味: ノードが自分で定義する、ジョブの後にも残る関数と手続きの名前。 -/
def RawNode.routines (n : RawNode) : List String := (n.defines ++ n.ownTexts.flatMap definedProcedures).eraseDups

/-- 意味: ノードが関数を呼びうる SQL のすべて。 -/
def RawNode.callers (n : RawNode) : List String :=
  n.ownTexts ++ n.written

/-- 意味: 関数を定義することだけをする操作の、送る SQL。そうでないノードでは「なし」。 -/
def RawNode.library? (n : RawNode) : Option (List String) :=
  if n.kind == .operation && !n.ownTexts.isEmpty && n.ownTexts.all onlyFunctions then some n.ownTexts else none

/-- 意味: ノード `n` より先に終わるノード。`fuel` は、たどる段数。 -/
def waitsFor (nodes : List RawNode) : Nat → List String → List String
  | 0, seen => seen
  | fuel + 1, seen =>
    let next := (seen ++ (nodes.filter fun n => seen.contains n.name).flatMap (·.declaredDeps)).eraseDups
    if next.length = seen.length then seen else waitsFor nodes fuel next

/-- 意味: SQL の文字列のどれかが呼ぶ名前を、部分に分けたもの（`GoogleSql.routineParts`）。 -/
def calledIn (callers : List String) : List (List String) := ((callers.flatMap calledPaths).map GoogleSql.routineParts).eraseDups

/-- 意味: 部分に分けた呼び出しの名前 `called` のどれかが、`f` を指しうること（`GoogleSql.mayName`）。 -/
def reaches (called : List (List String)) (f : String) : Bool :=
  let l := GoogleSql.routineParts f
  called.any (GoogleSql.mayParts · l)

/-- 意味: `callers` の SQL が呼びうる関数を定義する操作の SQL を、呼ばれるものが先に来るように並べたもの。`defs` は、関数を定義する操作（プロジェクトのもの）、
`deps` は、それを待つ側の宣言された依存先。定義の中の呼び出しも、その操作が待つ操作についてたどる。
経路ごとに作り直すので、意味を述べるためだけに使う。動くのは `libraryFrom` である（`libraryFrom_eq`）。 -/
def libraryOf (nodes : List RawNode) (defs : List (RawNode × List String)) : Nat → List String → List String → List (List String)
  | 0, _, _ => []
  | fuel + 1, deps, callers =>
    let before := waitsFor nodes nodes.length deps.eraseDups
    let called := calledIn callers
    (defs.filter fun d => before.contains d.1.name && d.1.defines.any (reaches called)).flatMap (fun d =>
      libraryOf nodes defs fuel d.1.declaredDeps d.2 ++ [d.2]) |>.eraseDups

/-- 意味: `defs` の操作のうち、`deps` を待つ側が待ち、`callers` の SQL が呼びうる関数を定義するものの、`defs` の中の位置。 -/
def candidatesAt (nodes : List RawNode) (defs : List (RawNode × List String)) (deps callers : List String) : List Nat :=
  let before := waitsFor nodes nodes.length deps.eraseDups
  let called := calledIn callers
  (defs.zipIdx.filter fun x => before.contains x.1.1.name && x.1.1.defines.any (reaches called)).map (·.2)

/-- 意味: 呼ばれる操作の位置と、その前に置く SQL から、呼ぶ側の前に置く SQL を並べたもの。 -/
def placed (defs : List (RawNode × List String)) (ds : List (Nat × Option (List (List String)))) : List (List String) :=
  (ds.flatMap fun d => d.2.getD [] ++ (defs[d.1]?.map (·.2)).toList).eraseDups

/-- 意味: 関数を定義する操作の位置と、その操作が呼ぶ操作の位置。 -/
def libraryGraph (nodes : List RawNode) (defs : List (RawNode × List String)) : List (Nat × List Nat) :=
  defs.zipIdx.map fun x => (x.2, candidatesAt nodes defs x.1.1.declaredDeps x.1.2)

/-- 意味: 関数を定義する操作の位置と、その前に置く SQL の表。どの操作についても 1 回だけ作る（`Once.table`）。 -/
def libraryTable (nodes : List RawNode) (defs : List (RawNode × List String)) : List (Nat × List (List String)) :=
  Once.table (libraryGraph nodes defs) (placed defs) defs.length

/-- 意味: `libraryOf` を、プロジェクトに 1 つの表 `found` から作ること。 -/
def libraryFrom (nodes : List RawNode) (defs : List (RawNode × List String)) (found : List (Nat × List (List String))) (deps callers : List String) : List (List String) :=
  placed defs ((candidatesAt nodes defs deps callers).map fun i => (i, found.lookup i))

private theorem lookup_zipIdx {α β : Type} (f : α → β) (i : Nat) : ∀ (l : List α) (k : Nat),
    ((l.zipIdx k).map fun x => (x.2, f x.1)).lookup (k + i) = l[i]?.map f := by
  induction i with
  | zero => intro l k; cases l <;> simp [List.zipIdx_cons]
  | succ i ih =>
    intro l k
    cases l with
    | nil => rfl
    | cons a l =>
      have h : (k + (i + 1) == k) = false := beq_eq_false_iff_ne.2 (by omega)
      simp only [List.zipIdx_cons, List.map_cons, List.lookup_cons, h, List.getElem?_cons_succ]
      rw [show k + (i + 1) = k + 1 + i by omega]
      exact ih l (k + 1)

/-- One level: the operations as positions in the list say what the operations themselves say. -/
private theorem placed_eq (nodes : List RawNode) (defs : List (RawNode × List String)) (deps callers : List String)
    {get : Nat → Option (List (List String))} {f : RawNode × List String → List (List String)}
    (h : ∀ i d, defs[i]? = some d → (get i).getD [] = f d) :
    placed defs ((candidatesAt nodes defs deps callers).map fun i => (i, get i)) =
      ((defs.filter fun d => (waitsFor nodes nodes.length deps.eraseDups).contains d.1.name && d.1.defines.any (reaches (calledIn callers))).flatMap
        fun d => f d ++ [d.2]).eraseDups := by
  have hd (p : RawNode × List String → Bool) : defs.filter p = (defs.zipIdx.filter fun x => p x.1).map (·.1) := by
    conv => lhs; rw [← List.zipIdx_map_fst 0 defs]
    rw [List.filter_map]; rfl
  rw [hd, placed, candidatesAt]
  simp only [List.flatMap_map]
  rw [List.flatMap_def, List.flatMap_def]
  congr 2
  refine List.map_congr_left fun x hx => ?_
  have hi : defs[x.2]? = some x.1 := List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 hx).1
  rw [h _ _ hi, hi]; rfl

private theorem level_library (nodes : List RawNode) (defs : List (RawNode × List String)) : ∀ (n i : Nat) (d : RawNode × List String), defs[i]? = some d →
    (Once.level (libraryGraph nodes defs) (placed defs) n i).getD [] = libraryOf nodes defs n d.1.declaredDeps d.2
  | 0, _, _, _ => rfl
  | n + 1, i, d, h => by
    have hl : (libraryGraph nodes defs).lookup i = some (candidatesAt nodes defs d.1.declaredDeps d.2) := by
      have := lookup_zipIdx (fun d : RawNode × List String => candidatesAt nodes defs d.1.declaredDeps d.2) i defs 0
      rw [Nat.zero_add, h] at this
      exact this
    rw [Once.level, hl]
    exact placed_eq nodes defs _ _ (level_library nodes defs n)

/-- 題名: 表から作った、前に置く SQL の並びは、呼び出しを経路ごとにたどって作った並びと、順序も含めて同じである

No premise: operations that call each other in a circle, and several operations of one name, are included.

変数:
* `nodes` — プロジェクトのノード
* `defs` — 関数を定義する操作と、その SQL
* `deps` — 呼ぶ側の、宣言された依存先
* `callers` — 呼ぶ側の SQL -/
theorem libraryFrom_eq (nodes : List RawNode) (defs : List (RawNode × List String)) (deps callers : List String) :
    libraryFrom nodes defs (libraryTable nodes defs) deps callers = libraryOf nodes defs (defs.length + 1) deps callers := by
  refine placed_eq nodes defs deps callers fun i d h => ?_
  rw [libraryTable, Once.table_level _ _ (by simp [libraryGraph])]
  exact level_library nodes defs _ i d h

/-- 題名: 関数を定義する操作が互いに循環して呼ばなければ、前に置く SQL は、どの操作についてもちょうど 1 回だけ作られる

`linkFunctions` makes the table once for a project. The numbers are positions in `defs`.

変数:
* `nodes` — プロジェクトのノード
* `defs` — 関数を定義する操作と、その SQL
* `i` — 操作の位置 -/
theorem libraryTable_once (nodes : List RawNode) (defs : List (RawNode × List String)) (hc : ∀ i, ¬ Once.Below (libraryGraph nodes defs) i i) :
    let graph := libraryGraph nodes defs
    Once.settle graph (placed defs) ((graph.map (·.2.length)).sum + 2 * graph.length) (graph.map (·.1, none)) [] = some (libraryTable nodes defs) ∧
      ((libraryTable nodes defs).map (·.1)).Nodup ∧ ∀ i, i ∈ (libraryTable nodes defs).map (·.1) ↔ i ∈ graph.map (·.1) :=
  Once.table_once _ _ _ hc

/-- 意味: ノードのどの実行でも、`texts` を、それぞれ 1 つのジョブとして先に送るもの。 -/
def Runs.behind (r : Runs) (texts : List (List String)) : Runs :=
  let before := texts.map fun t => t.map (Piece.sql .library)
  if texts.isEmpty then r else ⟨before ++ r.create, before ++ r.refresh, before ++ r.incremental⟩

/-- **The functions and procedures a node calls that another node of the project makes, although the node does not wait for it.** The name is found in the words of the
SQL, so a table of the same name can be taken for a function: what follows from an entry is a warning or a refusal, never an acceptance.

意味: ノード `n` の SQL が呼ぶ関数と手続きのうち、プロジェクトの別のノードが定義し、しかも `n` がそのノードを待つと宣言されていないもの。関数の名前と、定義するノード。 -/
def strayFunctions (nodes : List RawNode) (n : RawNode) : List (String × RawNode) :=
  let called := calledIn n.callers
  let found := (nodes.filter (·.name != n.name)).flatMap fun d => (d.routines.filter (reaches called)).map (·, d)
  if found.isEmpty then [] else
  let before := waitsFor nodes nodes.length n.declaredDeps
  found.filter fun x => !before.contains x.2.name

/-- 意味: `strayFunctions` のうち、対応範囲の外にあるノード（フックのある関数など）が定義するものを、断る理由にしたもの。 -/
def strayReasons (nodes : List RawNode) (n : RawNode) : List (String × String) :=
  ((strayFunctions nodes n).filter fun x => !x.2.unsupported.isEmpty).map fun x =>
    ("the SQL calls or defines the function or procedure " ++ x.1 ++ ", which " ++ x.2.name ++ " makes, a node outside the supported range that is not declared as a dependency",
      ", ".intercalate (x.2.unsupported.map fun r => r.1 ++ ": " ++ r.2))

/-- 意味: 待つと宣言されていないノードが、呼ばれる関数を定義していることについて、外で確認する事実。 -/
def strayPremise : String :=
  "The SQL of this node calls or defines the function or procedure, and the named node of the project makes a function or a procedure of this name (compared without regard to letter case), but the calling node does not wait for it. To be confirmed outside Flowtract: whenever the calling node runs, the function is the one that was verified (the definition in the dependency closure, or what the external contract states), and the named node does not replace it by another one during the run."

/-- 意味: ノードごとの、`strayFunctions` についての警告。 -/
def strayWarnings (nodes : List RawNode) : List Warning :=
  if nodes.all fun n => n.routines.isEmpty then [] else
  (nodes.filter fun n => supportedNodeKind n.kind).flatMap fun n => (strayFunctions nodes n).map fun x =>
    { code := "function_made_elsewhere", subject := n.name ++ ": " ++ x.1 ++ ", made by " ++ x.2.name, confirm := strayPremise, node := n.name }

/-! ## Views written beside a node

dbt can write one more view for the latest version of a model, under a name that belongs to no node (`Reading.pointers`). If a node of the project
has that name, two processes write one table, and no order between them is declared: such a node is refused. If only an input or a function has it, the
artifact does not say what the name stands for in the warehouse, and it is a fact to confirm. Whether a view can have the name of
a function in BigQuery was not examined, so the names of functions count too. Letter case is ignored. -/

/-- 意味: 名前が、大文字と小文字の違いを除いて同じであること。 -/
def sameName (a b : String) : Bool := a.toLower == b.toLower

/-- 意味: ノードを断る理由のうち、ノードのほかに書かれるビュー `pointers` が、ノードのテーブルか、ノードの読むファイルのテーブル `files` と同じ名前であること。 -/
def pointerReasons (pointers : List (String × String)) (files : List String) (n : RawNode) : List (String × String) :=
  (pointers.filter fun p => sameName p.1 n.name || n.declaredDeps.any fun d => files.contains d && sameName p.1 d).map fun p =>
    ("latest_version_pointer: dbt writes the view " ++ p.1 ++ " for " ++ p.2 ++ ", and the project makes a table of that name too",
      "which of the two is there when it is read depends on the order of the run; give the view another alias, or switch latest_version_pointer off")

/-- 意味: ノードのほかに書かれるビューが、読むテーブルか、呼ぶ関数の名前であることについて、外で確認する事実。 -/
def pointerElsewherePremise : String :=
  "dbt writes, beside the named model, a view under the model's name without the version, and this node reads a table or calls a function of that name. To be confirmed outside Flowtract: what this node reads or calls is what was verified (the declared input, the definition in the dependency closure, or what the external contract states), and the view neither replaces it nor changes during the run."

/-- 意味: ノードごとの、`Reading.pointers` のビューと同じ名前の入力テーブルを読むか、同じ名前の関数を呼ぶことについての警告。断るものは除く。 -/
def pointerReads (pointers : List (String × String)) (inputs files : List String) (nodes : List RawNode) : List Warning :=
  if pointers.isEmpty then [] else
  nodes.flatMap fun n =>
    let called := calledIn n.callers
    (pointers.filter fun p => (n.declaredDeps.any fun d => inputs.contains d && !files.contains d && sameName p.1 d) ||
      reaches called p.1 && !n.defines.any (sameName p.1)).map fun p =>
      { code := "pointer_elsewhere", subject := n.name ++ ": " ++ p.1 ++ ", written for " ++ p.2, confirm := pointerElsewherePremise, node := n.name }

/-! ## Names whose value is not known

A tool writes the name of a table between backquotes as it is. In a name with a backslash GoogleSQL reads another character there, so such a node, which is refused itself, can write a table that
another node makes or reads. Only what stands before the first such character is certain (`Schema.mayStandFor`). -/

/-- 意味: `made` の、テーブルの名前と、それを作るものの組のうち、名前の表すものが分からないもの（`Schema.unsure`）。 -/
def unsureTables (made : List (String × String)) : List (String × String) := made.filter fun w => Schema.unsure w.1

/-- 意味: 名前の表すものが分からないテーブル `ws` のどれかが、ノード `n` の作るテーブル（ツールの途中のテーブルも）か、読むと宣言されたテーブルでありうるときの、`n` を断る理由。 -/
def unsureReasons (ws : List (String × String)) (n : RawNode) : List (String × String) :=
  let lower (s : String) := s.toList.map Char.toLower
  ws.flatMap fun w => ((n.name :: n.declaredDeps ++ n.helpers).eraseDups.filter fun d => d != w.1 && Schema.mayStandFor (lower w.1) (lower d)).map fun d =>
    ("the project makes a table under a name that can stand for " ++ d ++ ", which this node makes or reads", "the name " ++ Json.quote w.1 ++ " of " ++ Json.quote w.2 ++
      ", written between backquotes as it is, may denote another name (a backslash begins an escape); give it a name without backquotes, backslashes, control characters, $ and *")

/-- 意味: ノード `n` に、ほかに断る理由が無いとき、`n` の名前と、依存先の名前のうち、逆引用符の間にそのまま書けないものを、断る理由にしたもの。 -/
def quotedReasons (n : RawNode) : List (String × String) :=
  if n.unsupported.isEmpty then ((n.name :: n.declaredDeps).filter fun s => !s.toList.all Schema.quotedChar).map fun s =>
    ("a name that cannot be put between backquotes as it is", Json.quote s) else []

theorem quotedReasons_nil {n : RawNode} (hu : n.unsupported = []) (h : quotedReasons n = []) : ∀ s ∈ n.name :: n.declaredDeps, ∀ c ∈ s.toList, Schema.quotedChar c = true := by
  intro s hs
  have h1 := List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1 (by simpa only [quotedReasons, hu, List.isEmpty_nil, ite_true] using h)) s hs
  exact List.all_eq_true.1 (by simpa only [Bool.not_eq_true', Bool.not_eq_false] using h1)

/-- **The definitions of the functions a node calls are put before its statements.** An operation that declares the function as its output
(`hasOutput: true` with the name of the function) declares no table.

意味: ノードごとに、呼ぶ関数を定義する操作の SQL を、送るものの前に加えたもの。待つと宣言されていない、対応範囲の外のノードが作る関数を呼ぶノードには、断る理由も
加える（`strayReasons`）。プログラムが作るテーブルのノードは変えない。自分の名前の
関数を定義する操作は、自分の名前のテーブルを宣言していないものとする。 -/
def linkFunctions (nodes : List RawNode) : List RawNode :=
  let defs := nodes.filterMap fun n => n.library?.map (n, ·)
  if nodes.all fun n => n.defines.isEmpty then nodes else
  let found := libraryTable nodes defs
  nodes.map fun n =>
    let n := if n.kind == .operation && n.defines.contains n.name then { n with relation := "" } else n
    if n.external.isSome || !supportedNodeKind n.kind then n
    else { n.withReasons (strayReasons nodes n) with runs := n.runs.behind (libraryFrom nodes defs found n.declaredDeps n.callers) }

/-- 意味: ノードの名前、種別、SQL、依存先、宣言された更新を、関数の定義の追加は変えない。 -/
theorem linkFunctions_same (nodes : List RawNode) :
    (linkFunctions nodes).map (fun n => (n.name, n.kind, n.aliases, n.declaredDeps, n.compiledSql, n.incremental)) =
      nodes.map fun n => (n.name, n.kind, n.aliases, n.declaredDeps, n.compiledSql, n.incremental) := by
  unfold linkFunctions
  dsimp only
  split
  · rfl
  · rw [List.map_map]
    refine List.map_congr_left fun n _ => ?_
    dsimp only [Function.comp]
    split <;> split <;> rfl

/-- 題名: 残る関数を定義するノードが無いプロジェクトでは、どのノードも変わらない -/
theorem linkFunctions_none {nodes : List RawNode} (h : ∀ n ∈ nodes, n.defines = []) : linkFunctions nodes = nodes := by
  unfold linkFunctions
  dsimp only
  rw [ite_eq_left (List.all_eq_true.2 fun n hn => by rw [h n hn]; rfl)]

/-! ## One definition for every function -/

/-- 意味: 2 つのノードがどちらも定義しうる、残る関数の名前（`GoogleSql.mayName`）。無ければ「なし」。 -/
def functionClash? : List RawNode → Option (String × String × String)
  | [] => none
  | n :: rest => (rest.findSome? fun m =>
      (n.defines.find? fun f => m.defines.any fun g => GoogleSql.mayName f g).map fun f => (f, n.name, m.name)).orElse fun _ => functionClash? rest

/-- 題名: 断られなかった閉包では、残る関数のそれぞれを定義するノードは、多くても 1 つである

変数:
* `nodes` — 依存閉包のノード
* `n`、`m` — 違う場所にある 2 つのノード
* `f`、`g` — それぞれが定義する関数の名前。例: `p.d.f` -/
theorem functionClash_none : ∀ {nodes : List RawNode}, functionClash? nodes = none →
    nodes.Pairwise fun n m => ∀ f ∈ n.defines, ∀ g ∈ m.defines, GoogleSql.mayName f g = false
  | [], _ => .nil
  | n :: rest, h => by
    unfold functionClash? at h
    have h1 : (rest.findSome? fun m =>
      (n.defines.find? fun f => m.defines.any fun g => GoogleSql.mayName f g).map fun f => (f, n.name, m.name)) = none := by
      cases hc : (rest.findSome? fun m =>
        (n.defines.find? fun f => m.defines.any fun g => GoogleSql.mayName f g).map fun f => (f, n.name, m.name)) with
      | none => rfl
      | some x => rw [hc] at h; cases h
    rw [h1] at h
    refine .cons (fun m hm f hf g hg => Bool.eq_false_iff.2 fun he => ?_) (functionClash_none h)
    have h2 := List.find?_eq_none.1 (Option.map_eq_none_iff.1 (List.findSome?_eq_none_iff.1 h1 m hm)) f hf
    exact h2 (List.any_eq_true.2 ⟨g, hg, he⟩)

end Flowtract.Adapter
