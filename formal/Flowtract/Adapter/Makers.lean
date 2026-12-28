import Flowtract.Adapter.Logs

/-!
# Flowtract.Adapter.Makers — who in the project makes a function, a procedure or a model that a node uses

What a function, a procedure or a model is, is a premise of the verification where a contract answers for it, and is read from a node of the closure where a definition does. Both are about one
object. If another entry of the project makes the object anew and no declared dependency puts that entry before the node that uses it, the node can meet the object of an earlier
run or the new one, and in the first run none at all. The artifact itself then contradicts what the verification takes for granted, so such a node is refused (`unorderedMaker?`,
`Translate.makerFault?`).

**What makes an object is never recognised, only what does not.** Every place that can name the object after one of the words MODEL, FUNCTION and PROCEDURE counts, unless the words before it show that the
object is only used there (`Writer.makes`). A kind of statement that nobody thought of is counted and not missed. What a text does without naming the object is another matter (`Writer.unclear`):
that no such entry interferes is an outside premise (`noInterferencePremise`).
-/

namespace Flowtract.Adapter

/-- 意味: 名前で使われ、テーブルではないもの。モデルか、関数か手続き。関数と手続きは区別しない。`answered` は、契約が答える関数か手続き。 -/
inductive Made where
  | model (name : String)
  | routine (name : String)
  | answered (name : String)
  deriving DecidableEq, Repr, Hashable

def Made.name : Made → String | .model n | .routine n | .answered n => n

/-- 意味: 報告での書き方。 -/
def Made.shown : Made → String | .model n => "the model " ++ n | .routine n | .answered n => "the function or procedure " ++ n

/-- 意味: 語が、`o` の種類のものの名前の前に書く語であること。 -/
def Made.word (o : Made) (w : Word) : Bool := match o with
  | .model _ => w.is "model"
  | .routine _ | .answered _ => w.is "function" || w.is "procedure"

/-- 意味: 近い順に並べた、`MODEL`、`FUNCTION`、`PROCEDURE` の前の語から、そこに名前の書かれたものが、使われるだけか、列や別名であると分かること。引数（`(` と `,` の後）、`EXPORT MODEL`、権限の文の `ON` の後と、
スクリプトとともに消える `TEMP FUNCTION` を含む。 -/
def onlyUsed : List Word → Bool
  | w :: r => ["export", "on", "temp", "temporary"].any (w.is ·) || (!w.is "table" && readingBefore (w :: r))
  | [] => false

/-- 意味: `IF`、`NOT`、`EXISTS` を除いた、続きの語。 -/
def pastIf (ws : List Word) : List Word := ws.dropWhile fun v => v.is "if" || v.is "not" || v.is "exists"

/-- 意味: 書かれた名前 `n` が、`o` を指しうること。1 つの部分だけの名前は、スクリプトがデータセットを決めうる（`SET @@dataset_id`）ので、最後の部分だけを比べる。使う側の名前が 1 つの部分だけなら、
契約の答えるものでだけ、同じに比べる。ほかでは、組み込みの関数（`COUNT`）の名前だからである。 -/
def Made.named (o : Made) (n : String) : Bool :=
  let a := GoogleSql.routineParts n
  let b := GoogleSql.routineParts o.name
  let short (l : List String) := l.length = 1
  GoogleSql.mayName n o.name || ((short a || (short b && match o with | .routine _ => false | _ => true)) && (GoogleSql.hidden a || a.getLast? == b.getLast?))

/-- 意味: 語が、名前の始まりではありえない記号であること。`MODEL` という名前の列の後の `,` など。 -/
def notName : List Word → Bool
  | .sign c :: _ => [',', ')', '(', '=', '<', '>', '+', '*', '/', '|', ';', '.', ':', '[', ']'].contains c
  | [] => true
  | _ => false

/-- 意味: 前の語 `before`（近い順）と後の語 `after` に挟まれた語 `w` の所で、`o` を作るか、変えるか、消しうること。続く名前が読めなければ、そうでありうるとする。 -/
def makesAt (o : Made) (before : List Word) (w : Word) (after : List Word) : Bool :=
  o.word w && !onlyUsed before && match pathAt (pastIf after) with
    | some (n, _) => o.named n
    | none => !notName after

/-- 意味: `o` のデータセット（小文字）。書かれていなければ、空。 -/
def Made.dataset (o : Made) : List Char := match (GoogleSql.routineParts o.name).reverse with
  | _ :: d :: _ => d.toList
  | _ => []

/-- 意味: 語の並びに、`Made` のものか、データセットを変える文がありうること。 -/
def concerns (ws : List Word) : Bool := ws.any fun w => w.is "model" || w.is "function" || w.is "procedure" || w.is "schema"

/-- 意味: 要素の SQL の語の並びのうち、`concerns` を満たすもの。定数だけから作る `EXECUTE IMMEDIATE` の文の語も、別の並びとして入る。 -/
def Writer.wordLists (x : Writer) : List (List Word) := x.texts.flatMap fun t =>
  let ws := wordsOf t
  (ws :: if ws.any (·.is "immediate") then (keyStatements 2 t).flatMap fun s => s.2.drop 1 else []).filter concerns

/-- 意味: 語の並び `ws` のどこかで、`o` を作るか、変えるか、消しうること。データセットごと変える文（`mayChangeAll`）も数える。 -/
def makesIn (o : Made) (ws : List Word) : Bool :=
  anyPlace (fun before w after => makesAt o before w after || mayChangeAll o.dataset before w after) [] ws

/-- 意味: 要素の SQL のどこかで、`o` を作るか、変えるか、消しうること。文字列から見つけられないものは、`Writer.unclear` が述べる。 -/
def Writer.makes (x : Writer) (o : Made) : Bool := x.wordLists.any (makesIn o)

/-- 意味: 要素と、その語の並び。何かを使うノードが在るときに、1 度だけ作る。 -/
abbrev Scanned := List (Writer × List (List Word))

def scanned (writers : List Writer) : Scanned := writers.map fun x => (x, x.wordLists)

/-- 意味: `o` を作りうる要素。 -/
def Scanned.makersOf (xs : Scanned) (o : Made) : List Writer := (xs.filter (·.2.any (makesIn o))).map (·.1)

theorem mem_makersOf {writers : List Writer} {o : Made} {x : Writer} : x ∈ (scanned writers).makersOf o ↔ x ∈ writers ∧ x.makes o = true := by
  constructor
  · intro h
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h1
    exact ⟨hz, h2⟩
  · exact fun ⟨h1, h2⟩ => List.mem_map.2 ⟨(x, x.wordLists), List.mem_filter.2 ⟨List.mem_map_of_mem h1, h2⟩, rfl⟩

/-- **No list of the statements that make something has to be complete.**

題名: 要素の SQL のどこかに、`MODEL`、`FUNCTION`、`PROCEDURE` のどれかと、それに続く名前が書かれていて、前の語から、使われるだけだと分からなければ、その要素は、その名前のものを作りうるものに数えられる

`CREATE OR REPLACE TABLE FUNCTION`、`CREATE AGGREGATE FUNCTION`、`ALTER MODEL`、`DROP PROCEDURE` も、知らない種類の文も、繰り返しや手続きの本体の中の文でも、同じである。

述べていないこと: `onlyUsed` の挙げる語の後の名前が、BigQuery で本当に使われるだけであること。名前を書かずに行われる変更が見つかること。語への分け方が BigQuery と同じであること。

変数:
* `x` — 成果物の要素
* `text` — それが送る SQL の文字列の 1 つ。例: `CREATE OR REPLACE MODEL p.ml.churn OPTIONS (…) AS SELECT …`
* `o` — 使われるもの。例: モデル `p.ml.churn`
* `a`、`b` — 名前の前の語の前と、後の語
* `w` — 名前の種類を述べる語。例: `MODEL`
* `n` — 書かれた名前。`r`: その後の語 -/
theorem Writer.makes_named {x : Writer} {text : String} (ht : text ∈ x.texts) {o : Made} {a b : List Word} {w : Word} (h : wordsOf text = a ++ w :: b) (hw : o.word w = true)
    (hu : onlyUsed a.reverse = false) {n : String} {r : List Word} (hp : pathAt (pastIf b) = some (n, r)) (hn : o.named n = true) : x.makes o = true := by
  have hc : concerns (wordsOf text) = true := by
    rw [h, concerns, List.any_eq_true]
    refine ⟨w, by simp, ?_⟩
    cases o <;> simp only [Made.word, Bool.or_eq_true] at hw ⊢
    · exact .inl (.inl (.inl hw))
    all_goals exact .inl (hw.elim (fun h => .inl (.inr h)) .inr)
  refine List.any_eq_true.2 ⟨wordsOf text, List.mem_flatMap.2 ⟨text, ht, List.mem_filter.2 ⟨List.mem_cons_self, hc⟩⟩, ?_⟩
  rw [makesIn, h]
  exact anyPlace_at (by simp [makesAt, hw, hu, hp, hn])

/-! ## Before, after, or neither -/

/-- 意味: 要素 `x` が作るものを、ノード `n` が、決まった順で見ること。`x` が `n` 自身か、`n` が `x` を待つか、`x` が `n` を待つか、`x` がどのノードよりも前か後に実行されるもの（dbt の `on-run-start` と `on-run-end`）。 -/
def settledOrder (nodes : List RawNode) (n : RawNode) (x : Writer) : Bool :=
  x.first || x.last || x.name == n.origin || (waitsFor nodes nodes.length n.declaredDeps).contains x.name ||
    (nodes.any fun m => m.name == x.name && (waitsFor nodes nodes.length m.declaredDeps).any fun y => y == n.name || y == n.origin)

/-- **An object made in an order nobody declares.**

意味: ノード `n` の使う `os` のうち、プロジェクトのほかの要素が作りえて、しかも、その要素と `n` のどちらが先かが決まっていないものと、その要素の名前。無ければ「なし」。 -/
def unorderedMaker? (xs : Scanned) (nodes : List RawNode) (n : RawNode) (os : List Made) : Option (Made × String) :=
  os.findSome? fun o => ((xs.makersOf o).find? fun x => !settledOrder nodes n x).map fun x => (o, x.name)

/-- 題名: 断る理由が無ければ、ノードの使うどの関数、手続き、モデルについても、それを作りうるプロジェクトの要素は、どれも、そのノードとの順が決まっている

変数:
* `writers` — 成果物のすべての要素が送る SQL
* `nodes` — プロジェクトのノード
* `n` — 使うノード
* `os` — 使うもの
* `o` — その 1 つ。例: モデル `p.ml.churn`
* `x` — 成果物の要素。例: `CREATE OR REPLACE MODEL p.ml.churn` を送る操作 -/
theorem makers_settled {writers : List Writer} {nodes : List RawNode} {n : RawNode} {os : List Made} (h : unorderedMaker? (scanned writers) nodes n os = none) {o : Made} (ho : o ∈ os)
    {x : Writer} (hx : x ∈ writers) (hm : x.makes o = true) : settledOrder nodes n x = true := by
  simpa using List.find?_eq_none.1 (Option.map_eq_none_iff.1 (List.findSome?_eq_none_iff.1 h o ho)) x (mem_makersOf.2 ⟨hx, hm⟩)

/-! ## What the reports name -/

/-- 意味: SQL の文字列が `MODEL` の後に書く名前。 -/
def modelsIn (s : String) : List String := (suffixes (wordsOf s)).filterMap fun
  | w :: ws => if w.is "model" then (pathAt ws).map (·.1) else none
  | [] => none

/-- 意味: ノードの SQL の字面から分かる、使うもの。 -/
def RawNode.usesByName (n : RawNode) : List Made :=
  ((n.callers.flatMap modelsIn).map Made.model ++ (n.callers.flatMap calledPaths).map Made.routine).eraseDups

/-- 意味: 使うものを、待たない要素が作ることについて、外で確認する事実。`settled` は、順が決まっていること（`settledOrder`）。 -/
def makerPremise (settled : Bool) : String :=
  "The SQL of this node uses the object, and the named entry of the project makes, changes or drops an object of this name (compared without regard to letter case), but the node does not wait for it. " ++
    (if settled then "The entry always runs before every node, or always after this one. " else
      "No declared dependency says which of the two runs first, so a target whose closure uses the object in this way is refused; declare the entry as a dependency of the node. ") ++
    "To be confirmed outside Flowtract: whenever the node runs, also in the first run, the object is there and is the one that was verified (the definition in the dependency closure, or what the external contract states)."

/-- 意味: ノードの読むか作るテーブルを、プロジェクトの別の要素も書くことについて、外で確認する事実。`settled` は、順が決まっていること、`input` は、外部の入力テーブルであること。 -/
def writtenPremise (input settled : Bool) : String :=
  "The node reads or makes this table, and the named entry of the project, for which the node does not wait, names it in a way that can write, replace or drop it. " ++
    (if settled then "The entry always runs before every node, or always after this one. " else
      "No declared dependency says which of the two runs first: the node can meet the rows that an earlier run left, the rows this run writes, or a state between two statements of the entry. ") ++
    (if input then "Flowtract assumes of the rows only what the specification states of the input table. To be confirmed outside Flowtract: these premises hold whenever the node reads the table, whichever of these states it meets, also in the first run"
      else "To be confirmed outside Flowtract: the table has the rows that the nodes of the dependency closure make, whenever a node reads it and at the end of the run") ++
    "; or declare the entry as a dependency, so that it is verified as well."

/-- 意味: 大文字と小文字だけが違う名前のテーブルを、プロジェクトの別のノードが作ることについて、外で確認する事実。 -/
def casePremise : String :=
  "The node reads or makes this table, and another node of the project makes a table whose name differs from it in letter case only. BigQuery takes the two for two tables unless the dataset was created with is_case_insensitive; then they are one table, which both nodes write. To be confirmed outside Flowtract: the dataset tells letter case apart; or give one of the two another name."

/-- 意味: 名前の最後の部分（小文字）から、それを語の終わりに持つ要素と語の並びへの表。どの名前でもありうる語か、データセットを変える文のある並びは、もう一方の一覧に入る。 -/
def mentions (writers : List Writer) : Std.HashMap (List Char) (List (Writer × List Word)) × List (Writer × List Word) :=
  writers.foldl (fun acc x => x.texts.foldl (fun acc t =>
    let ws := wordsOf t
    if ws.any fun w => w.hides || w.is "schema" then (acc.1, (x, ws) :: acc.2) else
      ((Std.HashSet.ofList (ws.filterMap (·.parts.getLast?))).fold (fun m k => m.insert k ((x, ws) :: m.getD k [])) acc.1, acc.2)) acc) ({}, [])

/-- 意味: ノードの使うものと、読むか作るテーブルを、待たない要素のどれが作るか書くかについての、警告。`sources` は、外部の入力テーブルの名前。 -/
def makerWarnings (writers : List Writer) (sources : List String) (nodes : List RawNode) : List Warning :=
  let users := (nodes.filter fun n => supportedNodeKind n.kind).map fun n => (n, n.usesByName)
  let xs := scanned writers
  let objects := (Std.HashSet.ofList (users.flatMap (·.2))).toList
  let makers := Std.HashMap.ofList ((objects.map fun o => (o, xs.makersOf o)).filter (!·.2.isEmpty))
  let inputs := Std.HashSet.ofList sources
  let index := mentions writers
  let tables := (Std.HashSet.ofList (users.flatMap fun u => u.1.name :: u.1.declaredDeps)).toList
  let written := Std.HashMap.ofList (tables.map fun t =>
    let last := ((Word.name t).parts.getLast?.getD [])
    let own := nodes.filterMap fun n => if n.name == t then some n.origin else none
    (t, ((index.1.getD last [] ++ (if last.contains '-' then index.1.getD (last.takeWhile (· != '-')) [] else []) ++ index.2).filter fun x => !own.contains x.1.name && writesIn t x.2).map (·.1)))
  let folded := (nodes.map (·.name)).foldl (fun (m : Std.HashMap String (List String)) x => m.insert x.toLower (x :: m.getD x.toLower [])) {}
  users.flatMap fun (n, os) =>
    let others (ws : List Writer) := if ws.isEmpty then [] else
      let near := waitsFor nodes nodes.length n.declaredDeps
      (namesOnce ws).filter fun x => x != n.origin && !near.contains x
    let sure (x : String) := writers.all fun w => w.name != x || settledOrder nodes n w
    (os.flatMap fun o => (others (makers.getD o [])).map fun x =>
        ({ code := "object_made_elsewhere", subject := n.name ++ ": " ++ o.shown ++ ", made by " ++ x, confirm := makerPremise (sure x), node := n.name } : Warning)) ++
      (((n.name :: n.declaredDeps).eraseDups.flatMap fun t => ((folded.getD t.toLower []).filter (· != t)).eraseDups.map fun x =>
        ({ code := "table_name_differs_in_case", subject := t ++ ", used by " ++ n.name ++ ", and " ++ x, confirm := casePremise, node := n.name } : Warning)) ++
      ((n.name :: n.declaredDeps).filter fun t => !n.beside.contains t).eraseDups.flatMap fun t => (others (written.getD t [])).map fun x =>
        { code := "table_written_elsewhere", subject := t ++ ", used by " ++ n.name ++ ", written by " ++ x, confirm := writtenPremise (inputs.contains t) (sure x), node := n.name })

end Flowtract.Adapter
