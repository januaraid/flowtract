import Flowtract.Schema.Earlier
import Flowtract.Adapter.Sent
import Flowtract.Adapter.Policy
import Flowtract.Adapter.Once
import Flowtract.GoogleSql.Routine
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas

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

/-- 意味: 語の並びが、括弧を続けて書く名前（`calledPaths`）。 -/
abbrev callsOf (ws : List Word) : List String :=
  (starts false ws).filterMap fun ws => match pathAt ws with
    | some (n, .sign '(' :: _) => some (if n.toLower.startsWith "safe." then (n.drop 5).toString else n)
    | _ => none

/-- 意味: 文字列が、括弧を続けて書く名前（関数か手続きの呼び出しの形）の、書かれたとおりの全体。先頭の `SAFE.` は除く。
例: `` `p.d`.f(x) `` では `p.d.f`。 -/
def calledPaths (s : String) : List String := callsOf (wordsOf s)

/-! ## Which functions a text defines -/

/-- 意味: `CREATE [OR REPLACE] [TABLE] FUNCTION [IF NOT EXISTS]` の後の語の並び。その形で始まらなければ「なし」。`kinds` は、`FUNCTION` の前に書けるものとする語。 -/
def afterCreateFunction (kinds : List String) : List Word → Option (List Word)
  | c :: rest => if !c.is "create" then none else
    let rest := match rest with
      | a :: b :: more => if a.is "or" && b.is "replace" then more else rest
      | _ => rest
    let rest := match rest with
      | t :: more => if kinds.any t.is then more else rest
      | _ => rest
    match rest with
    | f :: more => if !f.is "function" then none else
      match more with
      | i :: n :: e :: more' => some (if i.is "if" && n.is "not" && e.is "exists" then more' else more)
      | _ => some more
    | [] => none
  | [] => none

/-- 意味: 文字列が `CREATE FUNCTION`、`CREATE TABLE FUNCTION`、`CREATE AGGREGATE FUNCTION` で定義する、ジョブの後にも残る関数の名前。一時的な関数（`CREATE TEMP FUNCTION`）は入らない。
文字列の中の文は見落とす。

例: `` CREATE OR REPLACE FUNCTION `p.d.f`(x INT64) AS (x + 1) `` では `p.d.f`。 -/
def definedFunctions (s : String) : List String :=
  (suffixes (wordsOf s)).filterMap fun ws => ((afterCreateFunction ["table", "aggregate"] ws).bind pathAt).map (·.1)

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

/-- A tool writes a query into a statement of its own, and what stands behind a `;` in the query is then a statement of its own as well: `create or replace view v as select 1; delete from t where true`.

意味: `ss` のうち、文字列と注釈の外に `;` があって、2 つ以上の文に分かれるもの。語に分けられないものは、`;` があれば含む。終わりの `;` だけのものは含まない。

例: `select 1; delete from t where true` は含む。`select ';'` と `select 1;` は含まない。 -/
def severalAmong (ss : List String) : List String :=
  ss.filter fun s => s.toList.contains ';' && (decide (1 < (statementsOf (wordsOf s)).length) || (GoogleSql.Lex.lex s.toList).any (·.kind == .broken))

example : severalAmong ["select 1; delete from t where true", "select 1;", "select ';' -- ;\n;", "select 1 /* ; */", "select 1; select 'a"] = ["select 1; delete from t where true", "select 1; select 'a"] := by decide +kernel

/-- 意味: 文字列のどの文も `CREATE [OR REPLACE] [TABLE] FUNCTION` で、1 つは在ること。 -/
def onlyFunctions (s : String) : Bool :=
  let l := statementsOf (wordsOf s)
  !l.isEmpty && l.all fun x => (afterCreateFunction ["table"] x).isSome

example : definedFunctions "-- f\ncreate or replace function `p.d.f`(x INT64) as (x + 1); create temp function g() as (1)" = ["p.d.f"] ∧
    onlyFunctions "CREATE OR REPLACE FUNCTION p.d.f(x INT64) AS (x + 1);\n" = true ∧ onlyFunctions "CREATE FUNCTION p.d.f() AS (1); SELECT 1" = false ∧
    definedFunctions "CREATE OR REPLACE TABLE FUNCTION p.d.t(k STRING) AS SELECT 1 AS x" = ["p.d.t"] ∧ definedFunctions "CREATE AGGREGATE FUNCTION p.d.a(x INT64) AS (SUM(x))" = ["p.d.a"] ∧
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

/-- 意味: 依存先 `seen` を待つノードより先に終わるノード。`fuel` は、たどる段数。毎回すべてのノードを見るので、意味を述べるためと、まれに通る所でだけ使う。
ノードごとに計算する所は `Waits.before` を使う（`before_eq`）。 -/
def waitsFor (nodes : List RawNode) : Nat → List String → List String
  | 0, seen => seen
  | fuel + 1, seen =>
    let next := (seen ++ (nodes.filter fun n => seen.contains n.name).flatMap fun (n : RawNode) => awaited n.name n.declaredDeps).eraseDups
    if next.length = seen.length then seen else waitsFor nodes fuel next

/-- 意味: 名前から、辺 `m` をたどって着く名前のすべて。`front` は、いま着いたばかりの名前、`seen` は、もう着いた名前、`fuel` は、たどる段数。 -/
def reached (m : Std.HashMap String (List String)) : Nat → List String → Std.HashSet String → Std.HashSet String
  | 0, _, seen => seen
  | fuel + 1, front, seen =>
    let next := front.foldl (fun acc x => (m.getD x []).foldl (fun acc y => if acc.2.contains y then acc else (y :: acc.1, acc.2.insert y)) acc) (([] : List String), seen)
    if next.1.isEmpty then seen else reached m fuel next.1 next.2

/-- 意味: 辺の一覧を、始まりの名前ごとにまとめたもの。 -/
def edges (es : List (String × String)) : Std.HashMap String (List String) := es.foldl (fun m e => m.insert e.1 (e.2 :: m.getD e.1 [])) {}

/-- 意味: プロジェクトのノードの依存先を、名前で引けるようにしたもの。`most` は、たどる段数の上限（ノードの数）。 -/
structure Waits where
  deps : Std.HashMap String (List String)
  most : Nat

/-- 意味: ノード `nodes` の `Waits`。プロジェクトに 1 回作る。 -/
def waitsOf (nodes : List RawNode) : Waits := ⟨edges (nodes.flatMap fun n => (awaited n.name n.declaredDeps).map (n.name, ·)), nodes.length⟩

/-- 意味: `deps` に依存すると宣言されたノードが待つ名前のすべて。 -/
def Waits.before (w : Waits) (deps : List String) : Std.HashSet String := reached w.deps w.most deps (.ofList deps)

theorem mem_edges (k x : String) (es : List (String × String)) : x ∈ (edges es).getD k [] ↔ (k, x) ∈ es := by
  have gen : ∀ (es : List (String × String)) (m : Std.HashMap String (List String)),
      x ∈ (es.foldl (fun m e => m.insert e.1 (e.2 :: m.getD e.1 [])) m).getD k [] ↔ x ∈ m.getD k [] ∨ (k, x) ∈ es := by
    intro es
    induction es with
    | nil => intro m; simp
    | cons e es ih =>
      intro m
      rw [List.foldl_cons, ih, Std.HashMap.getD_insert, List.mem_cons]
      by_cases h : e.1 = k
      · subst h; simp [Prod.ext_iff, or_left_comm, or_assoc]
      · have h' : ¬ k = e.1 := fun g => h g.symm
        simp [h, h', Prod.ext_iff]
  rw [edges, gen]; simp

private theorem mem_round (x : String) : ∀ (ds : List String) (acc : List String × Std.HashSet String),
    (x ∈ (ds.foldl (fun acc y => if acc.2.contains y then acc else (y :: acc.1, acc.2.insert y)) acc).1 ↔ x ∈ acc.1 ∨ (x ∈ ds ∧ x ∉ acc.2)) ∧
    (x ∈ (ds.foldl (fun acc y => if acc.2.contains y then acc else (y :: acc.1, acc.2.insert y)) acc).2 ↔ x ∈ acc.2 ∨ x ∈ ds)
  | [], acc => by simp
  | d :: ds, acc => by
    rw [List.foldl_cons, (mem_round x ds _).1, (mem_round x ds _).2]
    by_cases hd : d ∈ acc.2 <;> by_cases hx : x = d
    · subst hx; simp [hd]
    · simp [hd, hx]
    · subst hx; simp [hd]
    · have hx' : ¬ d = x := fun g => hx g.symm
      simp [hd, hx, hx']

private theorem eraseDups_twice (xs : List String) : xs.eraseDups.eraseDups = xs.eraseDups := by
  match xs with
  | [] => rfl
  | x :: xs =>
    have h : (xs.filter fun y => !y == x).eraseDups.filter (fun y => !y == x) = (xs.filter fun y => !y == x).eraseDups :=
      List.filter_eq_self.2 fun y hy => (List.mem_filter.1 (List.mem_eraseDups.1 hy)).2
    rw [List.eraseDups_cons, List.eraseDups_cons, h, eraseDups_twice (xs.filter fun y => !y == x)]
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- Both follow the dependencies level by level. One looks at every node in every level, the other only at the names the last level added. -/
private theorem mem_reached {nodes : List RawNode} (x : String) : ∀ (fuel : Nat) {front seen : List String} {s : Std.HashSet String},
    (∀ y, y ∈ s ↔ y ∈ seen) → (∀ y ∈ front, y ∈ seen) → (∀ n ∈ nodes, n.name ∈ seen → n.name ∉ front → ∀ d ∈ awaited n.name n.declaredDeps, d ∈ seen) →
    seen.eraseDups = seen → (x ∈ reached (waitsOf nodes).deps fuel front s ↔ x ∈ waitsFor nodes fuel seen)
  | 0, _, _, _, hs, _, _, _ => hs x
  | fuel + 1, front, seen, s, hs, hf, hc, hn => by
    have hm (y : String) : y ∈ front.flatMap (fun k => (waitsOf nodes).deps.getD k []) ↔ ∃ n ∈ nodes, n.name ∈ front ∧ y ∈ awaited n.name n.declaredDeps := by
      simp only [List.mem_flatMap, waitsOf, mem_edges, List.mem_map, Prod.mk.injEq]
      exact ⟨fun ⟨k, hk, n, hn, d, hd, e, e'⟩ => ⟨n, hn, e ▸ hk, e' ▸ hd⟩, fun ⟨n, hn, hk, hd⟩ => ⟨_, hk, n, hn, _, hd, rfl, rfl⟩⟩
    have hd (y : String) : y ∈ ((nodes.filter fun n => seen.contains n.name).flatMap fun (n : RawNode) => awaited n.name n.declaredDeps) ↔ ∃ n ∈ nodes, n.name ∈ seen ∧ y ∈ awaited n.name n.declaredDeps := by
      simp [List.mem_flatMap, and_assoc]
    unfold reached waitsFor
    rw [← List.foldl_flatMap]
    have h1 (y : String) := (mem_round y (front.flatMap fun k => (waitsOf nodes).deps.getD k []) ([], s)).1
    have h2 (y : String) := (mem_round y (front.flatMap fun k => (waitsOf nodes).deps.getD k []) ([], s)).2
    simp only [List.not_mem_nil, false_or, hm, hs] at h1 h2
    generalize (front.flatMap fun k => (waitsOf nodes).deps.getD k []).foldl _ (([] : List String), s) = r at h1 h2 ⊢
    generalize he : ((nodes.filter fun n => seen.contains n.name).flatMap fun (n : RawNode) => awaited n.name n.declaredDeps) = ds at hd ⊢
    have hall : r.1.isEmpty = true ↔ ∀ y ∈ ds, y ∈ seen := by
      rw [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem]
      refine ⟨fun h y hy => ?_, fun h y hy => ?_⟩
      · obtain ⟨n, hn, hk, hd⟩ := (hd y).1 hy
        by_cases hq : n.name ∈ front
        · exact Decidable.byContradiction fun g => h y ((h1 y).2 ⟨⟨n, hn, hq, hd⟩, g⟩)
        · exact hc n hn hk hq y hd
      · obtain ⟨⟨n, hn, hk, hd'⟩, g⟩ := (h1 y).1 hy
        exact g (h y ((hd y).2 ⟨n, hn, hf _ hk, hd'⟩))
    have hlen : (seen ++ ds).eraseDups.length = seen.length ↔ ∀ y ∈ ds, y ∈ seen := by
      rw [List.eraseDups_append, hn, List.length_append, Nat.add_eq_left, List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
      simp [List.mem_eraseDups, List.removeAll]
    by_cases h : ∀ y ∈ ds, y ∈ seen
    · simp only [hall.2 h, hlen.2 h, ite_true]; exact hs x
    · simp only [mt hall.1 h, mt hlen.1 h, ite_false, Bool.false_eq_true]
      have hnext (y : String) : y ∈ r.2 ↔ y ∈ (seen ++ ds).eraseDups := by
        rw [h2, List.mem_eraseDups, List.mem_append, hd]
        refine ⟨Or.imp_right fun ⟨n, hn, hk, g⟩ => ⟨n, hn, hf _ hk, g⟩, fun g => ?_⟩
        rcases g with g | ⟨n, hn, hk, g⟩
        · exact .inl g
        · by_cases hq : n.name ∈ front
          · exact .inr ⟨n, hn, hq, g⟩
          · exact .inl (hc n hn hk hq y g)
      refine mem_reached x fuel hnext (fun y hy => (hnext y).1 ((h2 y).2 (.inr ((h1 y).1 hy).1))) (fun n hn hk hq y hy => ?_) (eraseDups_twice _)
      have hk' : n.name ∈ seen := Decidable.byContradiction fun g =>
        hq ((h1 _).2 ⟨((h2 _).1 ((hnext _).2 hk)).resolve_left g, g⟩)
      exact List.mem_eraseDups.2 (List.mem_append_right _ ((hd y).2 ⟨n, hn, hk', hy⟩))

/-- 題名: 一度に引けるようにした依存先から求めた「待つノード」は、毎回すべてのノードを見て求めたものと同じである

No premise: circles, several nodes of one name, and names that belong to no node are included.

変数:
* `nodes` — プロジェクトのノード
* `deps` — 待つ側の、宣言された依存先
* `x` — 名前。例: `p.mart.orders` -/
theorem before_eq (nodes : List RawNode) (deps : List String) (x : String) :
    ((waitsOf nodes).before deps).contains x = (waitsFor nodes nodes.length deps.eraseDups).contains x := by
  rw [Bool.eq_iff_iff, Std.HashSet.contains_iff_mem, List.contains_iff_mem]
  exact mem_reached x nodes.length (fun y => by simp [Std.HashSet.mem_ofList]) (fun y hy => List.mem_eraseDups.2 hy)
    (fun n _ hk hq => absurd (List.mem_eraseDups.1 hk) hq) (eraseDups_twice _)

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
def candidatesAt (waits : Waits) (defs : List (RawNode × List String)) (deps callers : List String) : List Nat :=
  let before := waits.before deps
  let called := calledIn callers
  (defs.zipIdx.filter fun x => before.contains x.1.1.name && x.1.1.defines.any (reaches called)).map (·.2)

/-- 意味: 呼ばれる操作の位置と、その前に置く SQL から、呼ぶ側の前に置く SQL を並べたもの。 -/
def placed (defs : List (RawNode × List String)) (ds : List (Nat × Option (List (List String)))) : List (List String) :=
  (ds.flatMap fun d => d.2.getD [] ++ (defs[d.1]?.map (·.2)).toList).eraseDups

/-- 意味: 関数を定義する操作の位置と、その操作が呼ぶ操作の位置。 -/
def libraryGraph (waits : Waits) (defs : List (RawNode × List String)) : List (Nat × List Nat) :=
  defs.zipIdx.map fun x => (x.2, candidatesAt waits defs x.1.1.declaredDeps x.1.2)

/-- 意味: 関数を定義する操作の位置と、その前に置く SQL の表。依存に循環が無ければ、どの操作についても 1 回だけ作る（`Once.table`）。 -/
def libraryTable (waits : Waits) (defs : List (RawNode × List String)) : List (Nat × List (List String)) :=
  Once.table (libraryGraph waits defs) (placed defs) defs.length

/-- 意味: `libraryOf` を、プロジェクトに 1 つの表 `found` から作ること。 -/
def libraryFrom (waits : Waits) (defs : List (RawNode × List String)) (found : List (Nat × List (List String))) (deps callers : List String) : List (List String) :=
  placed defs ((candidatesAt waits defs deps callers).map fun i => (i, found.lookup i))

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
    placed defs ((candidatesAt (waitsOf nodes) defs deps callers).map fun i => (i, get i)) =
      ((defs.filter fun d => (waitsFor nodes nodes.length deps.eraseDups).contains d.1.name && d.1.defines.any (reaches (calledIn callers))).flatMap
        fun d => f d ++ [d.2]).eraseDups := by
  have hd (p : RawNode × List String → Bool) : defs.filter p = (defs.zipIdx.filter fun x => p x.1).map (·.1) := by
    conv => lhs; rw [← List.zipIdx_map_fst 0 defs]
    rw [List.filter_map]; rfl
  rw [hd, placed, candidatesAt]
  simp only [List.flatMap_map, before_eq]
  rw [List.flatMap_def, List.flatMap_def]
  congr 2
  refine List.map_congr_left fun x hx => ?_
  have hi : defs[x.2]? = some x.1 := List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 hx).1
  rw [h _ _ hi, hi]; rfl

private theorem level_library (nodes : List RawNode) (defs : List (RawNode × List String)) : ∀ (n i : Nat) (d : RawNode × List String), defs[i]? = some d →
    (Once.level (libraryGraph (waitsOf nodes) defs) (placed defs) n i).getD [] = libraryOf nodes defs n d.1.declaredDeps d.2
  | 0, _, _, _ => rfl
  | n + 1, i, d, h => by
    have hl : (libraryGraph (waitsOf nodes) defs).lookup i = some (candidatesAt (waitsOf nodes) defs d.1.declaredDeps d.2) := by
      have := lookup_zipIdx (fun d : RawNode × List String => candidatesAt (waitsOf nodes) defs d.1.declaredDeps d.2) i defs 0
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
    libraryFrom (waitsOf nodes) defs (libraryTable (waitsOf nodes) defs) deps callers = libraryOf nodes defs (defs.length + 1) deps callers := by
  refine placed_eq nodes defs deps callers fun i d h => ?_
  rw [libraryTable, Once.table_level _ _ (by simp [libraryGraph])]
  exact level_library nodes defs _ i d h

/-- 題名: 関数を定義する操作が互いに循環して呼ばなければ、前に置く SQL は、どの操作についてもちょうど 1 回だけ作られる

`linkFunctions` makes the table once for a project. The numbers are positions in `defs`.

変数:
* `nodes` — プロジェクトのノード
* `defs` — 関数を定義する操作と、その SQL
* `i` — 操作の位置 -/
theorem libraryTable_once (nodes : List RawNode) (defs : List (RawNode × List String)) (hc : ∀ i, ¬ Once.Below (libraryGraph (waitsOf nodes) defs) i i) :
    let graph := libraryGraph (waitsOf nodes) defs
    Once.settle graph (placed defs) ((graph.map (·.2.length)).sum + 2 * graph.length) (graph.map (·.1, none)) [] = some (libraryTable (waitsOf nodes) defs) ∧
      ((libraryTable (waitsOf nodes) defs).map (·.1)).Nodup ∧ ∀ i, i ∈ (libraryTable (waitsOf nodes) defs).map (·.1) ↔ i ∈ graph.map (·.1) :=
  Once.table_once _ _ _ hc

/-- 意味: ノードのどの実行でも、`texts` を、それぞれ 1 つのジョブとして先に送るもの。 -/
def Runs.behind (r : Runs) (texts : List (List String)) : Runs :=
  let before := texts.map fun t => t.map (Piece.sql .library)
  if texts.isEmpty then r else ⟨before ++ r.create, before ++ r.refresh, before ++ r.incremental⟩

/-- 意味: ノードのそれぞれと、それが作る関数と手続きの名前。プロジェクトに 1 回作る。 -/
def madeBy (nodes : List RawNode) : List (RawNode × List String) := nodes.map fun d => (d, d.routines)

/-- **The functions and procedures a node calls that another node of the project makes, although the node does not wait for it.** The name is found in the words of the
SQL, so a table of the same name can be taken for a function: what follows from an entry is a refusal, never an acceptance.

意味: ノード `n` の SQL が呼ぶ関数と手続きのうち、プロジェクトの別のノードが定義し、しかも `n` がそのノードを待つと宣言されていないもの。関数の名前と、定義するノード。
`made` は、プロジェクトのノードと、それが作るもの（`madeBy`）。 -/
def strayFunctions (waits : Waits) (made : List (RawNode × List String)) (n : RawNode) : List (String × RawNode) :=
  let called := calledIn n.callers
  let found := (made.filter (·.1.name != n.name)).flatMap fun d => (d.2.filter (reaches called)).map (·, d.1)
  if found.isEmpty then [] else
  let before := waits.before n.declaredDeps
  found.filter fun x => !before.contains x.2.name

/-- 題名: 「待たないノードが作る関数」は、重なりを除いた依存先について、プロジェクトのノードを毎回すべて見て求めたものと同じである

No premise. A dependency that a node names twice counts once (`eraseDups`).

変数:
* `nodes` — プロジェクトのノード
* `n` — 関数を呼ぶノード -/
theorem strayFunctions_eq (nodes : List RawNode) (n : RawNode) :
    strayFunctions (waitsOf nodes) (madeBy nodes) n =
      ((nodes.filter (·.name != n.name)).flatMap fun d => (d.routines.filter (reaches (calledIn n.callers))).map (·, d)).filter
        fun x => !(waitsFor nodes nodes.length n.declaredDeps.eraseDups).contains x.2.name := by
  simp only [strayFunctions, madeBy, before_eq, List.filter_map, List.flatMap_map]
  split
  · rename_i h; exact (congrArg (List.filter _) (List.isEmpty_iff.1 h)).symm
  · rfl

/-- 意味: ノードが、実行の種類ごとに違う文を送る、dbt の `on-run-start` などのフックであること（`Dbt.operationRuns`）。 -/
def RawNode.isHook (n : RawNode) : Bool := n.kind != .operation && n.runs.sqls.any (·.1 == .operation)

/-- 意味: 対応範囲の外にあるノードで、`on-run-start` などのフックでないこと。 -/
def RawNode.strays (d : RawNode) : Bool := !d.unsupported.isEmpty && !d.isHook

/-- 意味: `strayFunctions` のうち、対応範囲の外にあるノード（フックのある関数など）が定義するものを、断る理由にしたもの。`on-run-start` などのフックは除く。フックは、待つと宣言されなくても先に動くので、
使うものを、どの種類の実行でも先に作るかを、変換が調べる（`Adapter.Provides`、`Translate.step_makers`）。 -/
def strayReasons (waits : Waits) (made : List (RawNode × List String)) (n : RawNode) : List (String × String) :=
  ((strayFunctions waits made n).filter (·.2.strays)).map fun x =>
    ("the SQL calls or defines the function or procedure " ++ x.1 ++ ", which " ++ x.2.name ++ " makes, a node outside the supported range that is not declared as a dependency",
      ", ".intercalate (x.2.unsupported.map fun r => r.1 ++ ": " ++ r.2))

/-- 題名: 待たないノードが作る関数による断る理由は、断る理由になりうるノードだけを見て求めても、同じである

So a project asks only these nodes (`linkFunctions`); most have none.

変数:
* `waits` — 待つものを引く表
* `made` — ノードと、それが作る関数
* `n` — 関数を呼ぶノード -/
theorem strayReasons_only (waits : Waits) (made : List (RawNode × List String)) (n : RawNode) : strayReasons waits (made.filter (·.1.strays)) n = strayReasons waits made n := by
  have key : ∀ l : List (RawNode × List String), (strayFunctions waits l n).filter (·.2.strays) =
      ((l.filter (·.1.name != n.name)).flatMap fun d => (d.2.filter (reaches (calledIn n.callers))).map (·, d.1)).filter fun x => !(waits.before n.declaredDeps).contains x.2.name && x.2.strays := by
    intro l
    unfold strayFunctions
    dsimp only
    split
    · rename_i h; rw [List.isEmpty_iff.1 h]; rfl
    · rw [List.filter_filter]; exact List.filter_congr fun _ _ => Bool.and_comm _ _
  unfold strayReasons
  rw [key, key]
  congr 1
  induction made with
  | nil => rfl
  | cons d l ih =>
    cases hs : d.1.strays <;> cases hn : d.1.name != n.name <;>
      simp only [List.filter_cons, hs, hn, Bool.false_eq_true, ite_false, ite_true, List.flatMap_cons, List.filter_append, ih]
    have h0 : ((d.2.filter (reaches (calledIn n.callers))).map (·, d.1)).filter (fun x => !(waits.before n.declaredDeps).contains x.2.name && x.2.strays) = [] :=
      List.filter_eq_nil_iff.2 fun x hx => by obtain ⟨f, -, rfl⟩ := List.mem_map.1 hx; simp [hs]
    rw [h0, List.nil_append]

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
加える（`strayReasons`）。それには、対応範囲の外のノードだけを渡す。どのノードを渡しても同じ理由になることは、`strayReasons_only` が述べる。プログラムが作るテーブルのノードは変えない。自分の名前の
関数を定義する操作は、自分の名前のテーブルを宣言していないものとする。 -/
def linkFunctions (nodes : List RawNode) : List RawNode :=
  let defs := nodes.filterMap fun n => n.library?.map (n, ·)
  if nodes.all fun n => n.defines.isEmpty then nodes else
  let waits := waitsOf nodes
  let made := (madeBy nodes).filter fun d => d.1.strays
  let found := libraryTable waits defs
  nodes.map fun n =>
    let n := if n.kind == .operation && n.defines.contains n.name then { n with relation := "" } else n
    if n.external.isSome || !supportedNodeKind n.kind then n
    else { n.withReasons (strayReasons waits made n) with runs := n.runs.behind (libraryFrom waits defs found n.declaredDeps n.callers) }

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
