import Flowtract.Translate.BodyReads
import Flowtract.Adapter.Makers

/-!
# Flowtract.Translate.HookMade — functions that a hook makes before any model runs

dbt runs the hooks `on-run-start` before every model of a run. A function that such a hook makes is there when a model calls it, although no node waits for the hook, and no node can declare
that it does. The artifact has the statement, so an external contract can state it, like the statement of any function whose body is not read.

The hook is no node of the closure: nothing asks the analyzer about its SQL. So the statement is taken from the text, by its words. **What the words do not settle is refused, never guessed**: a
function counts only if the hook is rendered, is a plain list of statements of a few kinds, makes the function with CREATE OR REPLACE FUNCTION, and nothing else of the project makes a function or a
procedure that can have this name (`hookFunctions_alone`). Every name of two or more words in the body counts as a table that the body reads.
-/

namespace Flowtract.Translate
open Flowtract.GoogleSql (mayName routineParts)
open Flowtract.GoogleSql.Lex (Piece lex solid isOpen)
open Flowtract.GoogleSql.Tree (BodyNames)
open Flowtract.Adapter (Word Writer RawNode wordOf pathAt afterCreateFunction definedFunctions definedProcedures)

/-- 意味: フックの文が作る関数 1 つ。名前、書かれたままの文、本体に書かれた名前、フックの名前。 -/
structure HookFunction where
  name : String
  text : String
  names : BodyNames
  hook : String
  deriving DecidableEq, Repr

/-- **An aggregate function is no scalar function.** A query that calls an aggregate function gives one row for many, so a contract of the wrong form would give another query a meaning.

意味: 契約の形 `form` が、関数を作る文 `text` の種類に合うこと。集計の関数には `aggregate` と `window`、表関数には表を返す形、ほかの関数には `scalar`。種類の分からない文は、合わない。 -/
def formFits (form : GoogleSql.Core.Form) (text : String) : Bool :=
  let made (kinds : List String) : Bool := (afterCreateFunction kinds (Adapter.wordsOf text)).isSome
  match form with
  | .scalar .. => made []
  | .aggregate .. | .window .. => made ["aggregate"] && !made []
  | .rowwise .. | .table .. | .tables .. => made ["table"] && !made []

#guard formFits (.scalar [] .int64) "CREATE OR REPLACE FUNCTION p.d.f() AS (1)" && !formFits (.scalar [] .int64) "CREATE OR REPLACE AGGREGATE FUNCTION p.d.f() AS (1)" &&
  formFits (.aggregate [] .int64) "create aggregate function p.d.f() as (1)" && !formFits (.aggregate [] .int64) "CREATE FUNCTION p.d.f() AS (1)" && formFits (.table [] []) "CREATE OR REPLACE TABLE FUNCTION p.d.f() AS SELECT 1 AS x"

/-- 意味: SQL の文字列の部分の並びから、前後の空白と注釈を除いたもの。 -/
def stripped (ps : List Piece) : List Piece := ((ps.dropWhile (·.isGap)).reverse.dropWhile (·.isGap)).reverse

/-- 意味: SQL の文字列を、`;` で文に切り、前後の空白と注釈を除いたもの。空の文は除く。 -/
def plainStatements (s : String) : List (List Piece) := (((lex s.toList).splitOnP (·.is ';')).map stripped).filter (!·.isEmpty)

/-- 意味: 文の部分の並びの、語の並び。 -/
def pieceWords (ps : List Piece) : List Word := (solid ps).filterMap wordOf

/-- A path before `(` is a call. Any other path of two or more words counts as a table, also a column behind an alias; the test errs on the side of refusing.

意味: 語の並びに書かれた名前（`GoogleSql.Tree.bodyNames` と同じ形）。`behind` は、直前が `.` であること。モデルやグラフを表す語は、読むものを決められないものとする。別の言語とリモートの関数では、その言語も挙げる。 -/
def wordNames (behind : Bool) : List Word → BodyNames
  | [] => []
  | w :: ws =>
    (if behind then [] else match pathAt (w :: ws) with
      | some (n, .sign '(' :: _) => [("function", n)]
      | some (n, _) => if 1 < (routineParts n).length then [("table", n)] else []
      | none => []) ++
    (if w.is "model" then [("unclear", "the word MODEL")] else if w.is "graph" || w.is "graph_table" then [("unclear", "a property graph")]
      else if w.is "remote" then [("language", "of a remote service")]
      else if w.is "language" then match ws with | .word l :: _ | .name l :: _ => if l.toLower == "sql" then [] else [("language", l)] | _ => [] else []) ++
    wordNames (w == .sign '.') ws

/-- 意味: 文が `CREATE OR REPLACE [TABLE | AGGREGATE] FUNCTION` なら、作る関数の名前と、その後に書かれた名前。 -/
def replacedFunction? (ws : List Word) : Option (String × BodyNames) :=
  match ws with
  | _ :: o :: r :: _ => if o.is "or" && r.is "replace" then ((afterCreateFunction ["table", "aggregate"] ws).bind pathAt).map fun x => (x.1, wordNames false x.2) else none
  | _ => none

/-- 意味: 関数を作らない文で、関数や手続きを作ることも、消すことも、流れを変えることも無いと、語から分かるもの。 -/
def harmless (ws : List Word) : Bool :=
  ws.head?.any (fun w => ["create", "insert", "delete", "update", "merge", "truncate", "grant", "revoke", "alter", "select", "with", "assert"].any w.is) &&
    !ws.any fun w => ["function", "routine", "procedure", "immediate", "call", "begin"].any w.is

/-- 意味: 要素が `on-run-start` のフックで、SQL がすべて書き出されていて、決まった種類の文を並べただけのものなら、それが作る関数の並び。ほかの要素では、空。 -/
def startFunctions (w : Writer) : List HookFunction :=
  if !w.first || w.hidden || w.texts.any (fun t => isOpen (lex t.toList) || !(plainStatements t).all (fun ps => let ws := pieceWords ps; (replacedFunction? ws).isSome || harmless ws)) then [] else
    w.texts.flatMap fun t => (plainStatements t).filterMap fun ps => (replacedFunction? (pieceWords ps)).map fun x => ⟨x.1, String.ofList (ps.flatMap (·.chars)), x.2, w.name⟩

/-- 意味: `on-run-start` のフックが作る関数（`startFunctions`）のうち、同じ名前でありうるものを、プロジェクトのほかのどの作り手（`Adapter.makers`）も、作りも、変えも、消しもしないもの。 -/
def hookFunctions (ws : List Writer) (nodes : List RawNode) : List HookFunction :=
  let found := (ws.flatMap startFunctions).eraseDups
  if found.isEmpty then [] else
  let ms := Adapter.makers ws nodes
  found.filter fun h => found.all (fun g => g == h || !mayName h.name g.name) && ms.all fun x => !x.makes (.routine h.name) || (startFunctions x.entry).contains h

/-- 意味: 要素 `w` が `o` を作るのは、フックから受け付ける関数 `hs` としてだけであること。`w` は、`o` でありうる関数を作り、そのどれもが `hs` にある。 -/
def accepted (hs : List HookFunction) (w : Writer) (o : Adapter.Made) : Bool :=
  (startFunctions w).any (fun h => o.named h.name) && (startFunctions w).all fun h => !o.named h.name || hs.contains h

theorem startFunctions_hook {w : Writer} {h : HookFunction} (hh : h ∈ startFunctions w) : h.hook = w.name := by
  unfold startFunctions at hh
  split at hh
  · cases hh
  · obtain ⟨t, -, hh⟩ := List.mem_flatMap.1 hh
    obtain ⟨ps, -, hh⟩ := List.mem_filterMap.1 hh
    obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 hh
    rfl

/-- What an entry can make, models apart, does not depend on what the conversion knows of its uses. -/
theorem makes_known {ws : List Writer} {nodes : List RawNode} {known : String → List Adapter.Made} {models : String → List (String × Bool)} {x : Adapter.Maker} (hx : x ∈ Adapter.makers ws nodes known models)
    {o : Adapter.Made} (ho : ∀ m, o ≠ .model m) (hm : x.Makes o) : ∃ y ∈ Adapter.makers ws nodes, y.entry = x.entry ∧ y.Makes o := by
  have key : ∀ y : Adapter.Maker, y.entry = x.entry → y.view = x.view → y.Makes o := fun y h1 h2 => by
    cases hm with
    | text h h' => exact .text (h1 ▸ h) h'
    | schema h h' h'' => exact .schema (h1 ▸ h) h' h''
    | tool h h' h'' h3 => exact .tool (h1 ▸ h) h' h'' h3
    | read h h' => exact absurd rfl (ho _)
    | view h => exact .view (h2.trans h)
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem hw), rfl, key _ rfl rfl⟩
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx
    exact ⟨_, List.mem_append_right _ (List.mem_map_of_mem hn), rfl, key _ rfl rfl⟩

/-- **A function that is taken from a hook has one maker and one statement.**

題名: フックから受け付ける関数は、書き出された `on-run-start` のフックの 1 つが作り、プロジェクトの作り手のうち、同じ名前でありうるものを作るか、変えるか、消しうるのは、その文を持つ、そのフックだけである

作り手は、使うものを作る順を調べるときと同じ一覧（`Adapter.makers`）から取る。

述べていないこと: 要素の文字列に無い作り方（`Adapter.Writer.unclear`）。それは、変換の警告が、要素の名前を挙げる。プロジェクトの外で作られるもの。

変数:
* `ws` — 成果物の要素が送る SQL
* `nodes` — プロジェクトのノード
* `known` — 変換が知った、ノードの使うもの
* `models` — 変換が読んだ文が作るか消すモデル
* `h` — フックから受け付ける関数
* `w` — それを作るフック
* `x` — プロジェクトの作り手 -/
theorem hookFunctions_alone {ws : List Writer} {nodes : List RawNode} {known : String → List Adapter.Made} {models : String → List (String × Bool)} {h : HookFunction} (hh : h ∈ hookFunctions ws nodes) :
    (∃ w ∈ ws, h ∈ startFunctions w) ∧ ∀ x ∈ Adapter.makers ws nodes known models, x.Makes (.routine h.name) → h ∈ startFunctions x.entry ∧ x.entry.name = h.hook := by
  unfold hookFunctions at hh
  dsimp only at hh
  split at hh
  · cases hh
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hh
  refine ⟨List.mem_flatMap.1 (List.mem_eraseDups.1 h1), fun x hx hm => ?_⟩
  obtain ⟨y, hy, e, hm⟩ := makes_known (o := .routine h.name) hx (fun _ => by simp) hm
  have h3 := List.all_eq_true.1 (Bool.and_eq_true_iff.1 h2).2 y hy
  rw [Adapter.Maker.makes_of (Adapter.makers_lists y hy) hm, e] at h3
  have h4 : h ∈ startFunctions x.entry := by simpa using h3
  exact ⟨h4, (startFunctions_hook h4).symm⟩

/-- 意味: 要素 `h.hook` が作る関数を、契約で使うことについての、外部で確認する前提の文。 -/
def hookNote (hook name : String) : String :=
  "The function " ++ name ++ " is made by the hook " ++ hook ++ ", which dbt runs before the models of a run (on-run-start). An external contract about it has to state the CREATE statement of this hook. Confirm outside that the run executes the hook and that it succeeds (dbt can go on with the models after a hook that failed), and that nothing replaces, alters or drops the function before the last statement that calls it."

private def js : String := "CREATE OR REPLACE FUNCTION `p`.f.pick(a STRING) RETURNS STRING LANGUAGE js AS 'return a;'"
private def hookOf (n t : String) : Writer := { name := n, texts := [t], first := true }

#guard hookFunctions [hookOf "h" ("CREATE SCHEMA IF NOT EXISTS p.f; -- one\n" ++ js ++ " ;")] [] == [⟨"p.f.pick", js, [("language", "js")], "h"⟩]
#guard hookFunctions [hookOf "h" js, hookOf "h" js] [] != [] && hookFunctions [hookOf "h" js, hookOf "k" js] [] == [] && hookFunctions [{ hookOf "h" js with hidden := true }] [] == [] &&
  hookFunctions [hookOf "h" ("BEGIN " ++ js ++ "; END")] [] == [] && hookFunctions [hookOf "h" js, { name := "m", texts := ["CREATE FUNCTION f.pick() AS (1)"] }] [] == []
#guard (hookFunctions [hookOf "h" "CREATE OR REPLACE FUNCTION p.f.g(x INT64) AS ((SELECT MAX(o.a) + p.f.k(x) FROM `p.mart.sales` o))"] []).map (·.names) ==
  [[("function", "AS"), ("function", "MAX"), ("table", "o.a"), ("function", "p.f.k"), ("table", "p.mart.sales")]]

end Flowtract.Translate
