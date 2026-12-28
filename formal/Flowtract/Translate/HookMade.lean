import Flowtract.Translate.BodyReads
import Flowtract.Adapter.Logs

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
  if !w.first || w.hidden then [] else w.texts.flatMap fun t =>
    let ss := plainStatements t
    if isOpen (lex t.toList) || !ss.all (fun ps => let ws := pieceWords ps; (replacedFunction? ws).isSome || harmless ws) then [] else
      ss.filterMap fun ps => (replacedFunction? (pieceWords ps)).map fun x => ⟨x.1, String.ofList (ps.flatMap (·.chars)), x.2, w.name⟩

/-- 意味: 要素が作る、残る関数と手続きの名前。定数の `EXECUTE IMMEDIATE` の中も見る。 -/
def writerMakes (w : Writer) : List String := w.runs.flatMap fun t => definedFunctions t ++ definedProcedures t

/-- The names a node declares are not enough: the text of a hook of the whole project, and of a node of a kind that is not read, is kept only among the `writers` of the artifact.

意味: 成果物の要素 `ws` の送る SQL（定数の `EXECUTE IMMEDIATE` の中も）と、ノード `nodes` が作る、残る関数と手続きと、それを作る要素。 -/
def makersOf (ws : List Writer) (nodes : List RawNode) : Makers :=
  (nodes.flatMap fun n => n.routines.map (·, n.name)) ++ ws.flatMap fun w => (writerMakes w).map (·, w.name)

/-- 意味: `on-run-start` のフックが作る関数（`startFunctions`）のうち、同じ名前でありうる関数や手続きを、プロジェクトのほかの何も、違う文でも、作らないもの。 -/
def hookFunctions (ws : List Writer) (nodes : List RawNode) : List HookFunction :=
  let found := (ws.flatMap startFunctions).eraseDups
  if found.isEmpty then [] else found.filter fun h =>
    found.all (fun g => g == h || !mayName h.name g.name) && nodes.all (fun n => n.routines.all (!mayName h.name ·)) &&
      ws.all fun w => (writerMakes w).all fun m => !mayName h.name m || (startFunctions w).any (·.name == m)

/-- **A function that is taken from a hook has one maker and one statement.**

題名: フックから受け付ける関数は、書き出された `on-run-start` のフックの 1 つが作り、成果物のどの要素が作る、同じ名前でありうる関数や手続きも、そのフックの、その関数である

述べていないこと: 文字列からは見つからない作り方（実行の中で組み立てる文字列、マクロが送る文、書き出されていないフック）で作るもの。プロジェクトの外で作られるもの。

変数:
* `ws` — 成果物の要素が送る SQL
* `nodes` — プロジェクトのノード
* `h` — フックから受け付ける関数
* `w` — それを作るフック
* `m` — 成果物の要素が作る関数か手続きの名前と、その要素の名前 -/
theorem hookFunctions_alone {ws : List Writer} {nodes : List RawNode} {h : HookFunction} (hh : h ∈ hookFunctions ws nodes) :
    (∃ w ∈ ws, h ∈ startFunctions w) ∧ ∀ m ∈ makersOf ws nodes, mayName h.name m.1 = true → m = (h.name, h.hook) := by
  unfold hookFunctions at hh
  dsimp only at hh
  split at hh
  · cases hh
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hh
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h2
  obtain ⟨⟨h2, h3⟩, h4⟩ := h2
  refine ⟨List.mem_flatMap.1 (List.mem_eraseDups.1 h1), fun m hm hn => ?_⟩
  rcases List.mem_append.1 hm with hm | hm
  · obtain ⟨n, hn1, hm⟩ := List.mem_flatMap.1 hm
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hm
    rw [h3 n hn1 r hr] at hn; cases hn
  · obtain ⟨w, hw, hm⟩ := List.mem_flatMap.1 hm
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hm
    rcases h4 w hw r hr with h5 | h5
    · rw [h5] at hn; cases hn
    · obtain ⟨g, hg, h6⟩ := List.any_eq_true.1 h5
      have h7 : g.name = r := by simpa using h6
      subst h7
      have h8 : g.hook = w.name := by
        unfold startFunctions at hg
        split at hg
        · cases hg
        · obtain ⟨t, -, hg⟩ := List.mem_flatMap.1 hg
          dsimp only at hg
          split at hg
          · cases hg
          · obtain ⟨ps, -, hg⟩ := List.mem_filterMap.1 hg
            obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 hg
            rfl
      rcases h2 g (List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨w, hw, hg⟩)) with h9 | h9
      · subst h9; rw [h8]
      · rw [h9] at hn; cases hn

/-- 意味: 要素 `h.hook` が作る関数を、契約で使うことについての、外部で確認する前提の文。 -/
def hookNote (hook name : String) : String :=
  "The function " ++ name ++ " is made by the hook " ++ hook ++ ", which dbt runs before the models of a run (on-run-start). An external contract about it has to state the CREATE statement of this hook. Confirm outside that the run executes the hook and that it succeeds (dbt can go on with the models after a hook that failed), and that nothing replaces, alters or drops the function before the last statement that calls it."

/-- 意味: 要素の SQL（定数の `EXECUTE IMMEDIATE` の中も）が `CALL` で呼ぶ手続きの名前。BigQuery の手続き（`BQ.` で始まる名前）は除く。 -/
def calledProcedures (w : Writer) : List String :=
  (w.runs.flatMap fun t => (Adapter.suffixes (Adapter.wordsOf t)).filterMap fun
    | c :: r => if !c.is "call" then none else match pathAt r with
      | some (n, .sign '(' :: _) => if (routineParts n).head?.any (·.toLower == "bq") then none else some n
      | _ => none
    | [] => none).eraseDups

/-- 意味: 要素の SQL に、文字列の定数だけからは分からない文か、`Writer.runs` の見る深さより深い文を実行する、`EXECUTE IMMEDIATE` があること。 -/
def computesUnseen (w : Writer) : Bool :=
  let runs := w.runs
  runs.any fun t => ((solid (lex t.toList)).splitOnP (·.is ';')).any fun ps => (Adapter.immediateTexts ps).any fun
    | none => true
    | some u => !runs.contains u

/-- The body of a procedure of the project stands in the text of the entry that makes it. What a procedure from elsewhere does is seen by nobody here.

意味: 成果物の要素が実行するもののうち、関数や手続きを作るかどうかを、Flowtract が見ていないものの理由。無ければ空。`made` は、成果物の要素が作る関数と手続き（`makersOf`）。 -/
def notLooked (made : Makers) (w : Writer) : List String :=
  w.unseen ++ (if w.hidden && w.unseen.isEmpty then ["have a hook whose SQL is not rendered in the artifact"] else []) ++
    (if computesUnseen w then ["run a text that is put together at run time (EXECUTE IMMEDIATE)"] else []) ++
    ((calledProcedures w).filter fun n => !made.any (mayName n ·.1)).map fun n => "call the procedure " ++ n ++ ", which no statement found in the project makes"

/-- 意味: 名前だけに結び付く契約を使うノードについての前提の文。`names` は、契約の相手の名前、`hidden` は、見ていない理由と、その要素の名前。 -/
def notLookedNote (names : List String) (hidden : List (String × List String)) : String :=
  "The external contracts about [" ++ ", ".intercalate names ++ "] are tied to a name only. Flowtract found nothing in the project that makes these functions or procedures, but did not look into what these entries of the project run: " ++
    "; ".intercalate (hidden.map fun x => "entries that " ++ x.1 ++ ": " ++ ", ".intercalate x.2) ++ ". Confirm outside that none of them makes, replaces or drops one of these functions or procedures."

private def js : String := "CREATE OR REPLACE FUNCTION `p`.f.pick(a STRING) RETURNS STRING LANGUAGE js AS 'return a;'"
private def hookOf (n t : String) : Writer := { name := n, texts := [t], first := true }

#guard notLooked [] (hookOf "h" "EXECUTE IMMEDIATE 'EXECUTE IMMEDIATE x'") != [] && notLooked [] (hookOf "h" "EXECUTE IMMEDIATE 'EXECUTE IMMEDIATE \"SELECT 1\"'") == [] &&
  notLooked [] (hookOf "h" "BEGIN CALL q.d.p(1); END") != [] && notLooked [("q.d.p", "k")] (hookOf "h" "CALL q.d.p(1)") == [] && notLooked [] (hookOf "h" "CALL BQ.REFRESH_MATERIALIZED_VIEW('a.b')") == []
#guard hookFunctions [hookOf "h" ("CREATE SCHEMA IF NOT EXISTS p.f; -- one\n" ++ js ++ " ;")] [] == [⟨"p.f.pick", js, [("language", "js")], "h"⟩]
#guard hookFunctions [hookOf "h" js, hookOf "h" js] [] != [] && hookFunctions [hookOf "h" js, hookOf "k" js] [] == [] && hookFunctions [{ hookOf "h" js with hidden := true }] [] == [] &&
  hookFunctions [hookOf "h" ("BEGIN " ++ js ++ "; END")] [] == [] && hookFunctions [hookOf "h" js, { name := "m", texts := ["CREATE FUNCTION f.pick() AS (1)"] }] [] == []
#guard (hookFunctions [hookOf "h" "CREATE OR REPLACE FUNCTION p.f.g(x INT64) AS ((SELECT MAX(o.a) + p.f.k(x) FROM `p.mart.sales` o))"] []).map (·.names) ==
  [[("function", "AS"), ("function", "MAX"), ("table", "o.a"), ("function", "p.f.k"), ("table", "p.mart.sales")]]

end Flowtract.Translate
