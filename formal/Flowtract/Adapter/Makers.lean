import Flowtract.Adapter.Logs
import Std.Data.DHashMap

/-!
# Flowtract.Adapter.Makers — who in the project makes a function, a procedure or a model that a node uses

What a function, a procedure or a model is, is a premise of the verification where a contract answers for it, and is read from a node of the closure where a definition does. Both are about one
object. If another entry of the project makes the object anew and does not run before the node that uses it, the node can meet the object of an earlier run or the new one, and in the first run
none at all. The artifact itself then contradicts what the verification takes for granted, so such a node is refused (`Translate.makerFault?`).

**What a node uses is not only what its own SQL names.** The body of a function is evaluated when the function is called, and the query of a view when the view is read. So what they use counts for the node, at any
depth (`Uses`).

**What makes an object is never recognised, only what does not.** Every place that can name the object after one of the words MODEL, FUNCTION and PROCEDURE counts, unless the words before it show that the
object is only used there (`NamedIn`). A kind of statement that nobody thought of is counted and not missed. An entry that can do what its text does not show (`Writer.unclear`) is
named for every node that does not depend on it, with everything the node uses (`makers_told`).

**A node that makes the object itself** has no name before it: there the places of its statements are compared (`MadeFirst`).

**That an entry can make an object does not say that this run made it.** A table that is updated has several kinds of run, and one of them can make the object while another does not. So in every kind of run
that uses the object a CREATE of it has to stand before the use, and an entry that runs before the node has to make it in every kind of its own runs (`Provides`).
-/

namespace Flowtract.Adapter

/-- 意味: 使われた時に、使う側の時点で評価されるもの。モデルか、関数か手続きか、ビュー。関数と手続きは区別しない。`answered` は、契約が答える関数か手続き。 -/
inductive Made where
  | model (name : String)
  | routine (name : String)
  | answered (name : String)
  | view (name : String)
  deriving DecidableEq, Repr, Hashable

def Made.name : Made → String | .model n | .routine n | .answered n | .view n => n

/-- 意味: 報告での書き方。 -/
def Made.shown : Made → String | .model n => "the model " ++ n | .routine n | .answered n => "the function or procedure " ++ n | .view n => "the view " ++ n

/-- 意味: 語が、`o` の種類のものの名前の前に書く語であること。 -/
def Made.word (o : Made) (w : Word) : Bool := match o with
  | .model _ => w.is "model"
  | .routine _ | .answered _ => w.is "function" || w.is "procedure"
  | .view _ => false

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

/-- 意味: 要素の送る文の、語の並び。SQL の文字列のそれぞれと、その中の、定数だけから作る `EXECUTE IMMEDIATE` の文（`Writer.runs`）。 -/
def Writer.sent (x : Writer) : List (List Word) := x.runs.map wordsOf

theorem Writer.sent_text {x : Writer} {t : String} (h : t ∈ x.texts) : wordsOf t ∈ x.sent := List.mem_map_of_mem (withImmediate_all h)

/-- 意味: 要素の送る文の、語の並びのうち、`concerns` を満たすもの。 -/
def Writer.wordLists (x : Writer) : List (List Word) := x.sent.filter concerns

/-- 意味: 語の並び `ws` のどこかで、`o` を作るか、変えるか、消しうること。データセットごと変える文（`mayChangeAll`）も数える。 -/
def makesIn (o : Made) (ws : List Word) : Bool :=
  anyPlace (fun before w after => makesAt o before w after || mayChangeAll o.dataset before w after) [] ws

/-- 意味: ツールの作る文が、関数か手続き `o` を定義すること。 -/
def Writer.definesIt (x : Writer) : Made → Bool
  | .model _ | .view _ => false
  | o => x.defines.any o.named

/-! ## What a text names, and what an entry uses -/

/-- 意味: 語の並びが `MODEL` の後に書く名前。 -/
def modelsOf (ws : List Word) : List String := (suffixes ws).filterMap fun
  | w :: ws => if w.is "model" then (pathAt ws).map (·.1) else none
  | [] => none

/-- **A name of this list belongs to a function of BigQuery itself.** In a call `ML.PREDICT(…)` the name has two parts, and GoogleSQL resolves it to its own function; no dataset `ml` and no
`CREATE FUNCTION` is concerned. A function of BigQuery that is missing here counts as one a project can make: a refusal too many, never one too few.

意味: BigQuery ML と AI の組み込みの関数の名前（小文字）。名前空間ごと。 -/
def builtInRoutines : List (String × List String) :=
  [("ml", ["predict", "evaluate", "forecast", "explain_predict", "explain_forecast", "global_explain", "weights", "advanced_weights", "generate_text", "generate_embedding", "generate_text_embedding",
      "understand_text", "translate", "process_document", "transcribe", "annotate_image", "detect_anomalies", "recommend", "centroids", "confusion_matrix", "roc_curve", "training_info", "trial_info",
      "feature_info", "feature_importance", "features_at_time", "entity_features_at_time", "transform", "distance", "arima_evaluate", "arima_coefficients", "holiday_info", "reconstruction_loss",
      "principal_components", "principal_component_info"]),
   ("ai", ["generate", "generate_bool", "generate_int", "generate_double", "generate_text", "generate_table", "generate_embedding", "embed", "similarity", "search", "if", "score", "classify", "agg", "forecast",
      "evaluate", "detect_anomalies"])]

/-- 意味: 書かれた名前が、`builtInRoutines` の関数の呼び出しであること。 -/
def builtIn (n : String) : Bool := match GoogleSql.routineParts n with
  | [d, f] => (builtInRoutines.lookup d).any (·.contains f)
  | _ => false

/-- 意味: 語の並びの字面が使う、モデルと、関数か手続き。組み込みの関数（`builtIn`）は除く。 -/
def usesOfWords (ws : List Word) : List Made := (modelsOf ws).map .model ++ ((callsOf ws).filter (!builtIn ·)).map .routine

/-- 意味: SQL の文字列の字面が使うもの。 -/
def usesIn (s : String) : List Made := usesOfWords (wordsOf s)

/-- 意味: SQL の文字列の並びが、名前のデータセットを決めうること（`SET @@dataset_id`）。 -/
def setsDataset (ts : List String) : Bool := ts.any fun t => (wordsOf t).any (·.is "dataset_id")

/-- **The one list of what the statements of an entry name.** The refusal and the warnings, the entries and the nodes all use this one.

意味: 要素かノードの送る文 `texts` の字面が使うもの。定数だけから作る `EXECUTE IMMEDIATE` の文も読む。文がデータセットを決めうるなら、1 つの部分だけの名前も、プロジェクトの作るものでありうる（`.answered`）とする。 -/
def usesOfTexts (texts : List String) : List Made :=
  let texts := withImmediate 3 texts
  let os := texts.flatMap usesIn
  if setsDataset texts then os.map fun | .routine f => if (GoogleSql.routineParts f).length = 1 then .answered f else .routine f | o => o else os

/-- 意味: 要素の SQL の字面が使うもの。関数の本体も読む。 -/
def Writer.uses (x : Writer) : List Made := usesOfTexts (x.texts ++ x.bodies)

/-- 意味: ノードの SQL の字面から分かる、使うもの。先に置いた関数の定義（`Runs.behind`）の本体も読む。 -/
def RawNode.usesByName (n : RawNode) : List Made := (usesOfTexts (n.runs.sqls.map (·.2) ++ n.callers).eraseDups).eraseDups

/-- 意味: 使うものの作り手 1 つ。成果物の要素か、ノード。

* `entry` — 要素の名前と、その SQL
* `lists` — `Writer.wordLists`
* `view` — 論理ビューかマテリアライズドビューのノードなら、その名前
* `uses` — 作るものを使うと、使うことになりうるもの -/
structure Maker where
  entry : Writer
  lists : List (List Word)
  view : Option String := none
  uses : List Made

/-- 意味: `o` を作るか、変えるか、消しうること。文字列から見つけられないものは、`Writer.unclear` が述べる。 -/
def Maker.makes (x : Maker) (o : Made) : Bool := match o with
  | .view v => x.view == some v
  | o => x.entry.definesIt o || x.lists.any (makesIn o)

/-- 意味: ノードが直接に使うもの。自分の SQL の字面の挙げるもの、変換が知ったもの `known`、読むビュー `views`。 -/
def RawNode.usesOf (views : Std.HashSet String) (known : String → List Made) (n : RawNode) : List Made :=
  known n.name ++ n.usesByName ++ (n.declaredDeps.filter views.contains).map .view

/-- 意味: 作り手としてのノード。`first` は、最初に動く要素の名前。 -/
def RawNode.maker (views : Std.HashSet String) (known : String → List Made) (first : Std.HashSet String) (n : RawNode) : Maker :=
  let entry : Writer := { name := n.origin, texts := n.ownTexts, first := first.contains n.origin, defines := n.routines }
  { entry, lists := entry.wordLists, view := if n.kind.computed then some n.name else none, uses := n.usesOf views known }

/-- 意味: プロジェクトのビューのノードの名前。 -/
def viewNames (nodes : List RawNode) : Std.HashSet String := Std.HashSet.ofList ((nodes.filter (·.kind.computed)).map (·.name))

/-- **Every entry and every node, whatever the framework.** A node counts beside its entry, so a routine that a node defines has a maker also where the list of the entries does not show it (`makers_cover`).

意味: プロジェクトの作り手のすべて。成果物のすべての要素と、すべてのノード。`known` は、ノードの名前ごとの、変換が知った使うもの（契約が答えた呼び出しなど）。 -/
def makers (writers : List Writer) (nodes : List RawNode) (known : String → List Made := fun _ => []) : List Maker :=
  let views := viewNames nodes
  let first := Std.HashSet.ofList ((writers.filter (·.first)).map (·.name))
  writers.map (fun x => { entry := x, lists := x.wordLists, uses := x.uses }) ++ nodes.map (·.maker views known first)

/-! ## What makes an object, stated without the search

These statements do not mention the search. What they rest on is how a name is read and compared: `wordsOf` (the words of a text), `Made.word` (the word before the name of a new object), `pathAt` (the name at
a place) and `Made.named` (whether a written name can be the object). -/

/-- 意味: 語の並び `ws` のどこかに、`o` の種類の語と、それに続いて、`o` を指しうる名前か、名前だとも、名前でないとも読めないものが書かれていて、前の語から、使われるだけだとは分からないこと。文の種類は問わない。 -/
def NamedIn (o : Made) (ws : List Word) : Prop :=
  ∃ a w b, ws = a ++ w :: b ∧ o.word w = true ∧ onlyUsed a.reverse = false ∧ ((∃ n r, pathAt (pastIf b) = some (n, r) ∧ o.named n = true) ∨ (pathAt (pastIf b) = none ∧ notName b = false))

/-- 意味: 作り手 `x` が `o` を作りうること。送る文（`Writer.sent`）のどれかが `o` を名指すか、`o` のデータセットを中のものごと変えうるか、ツールの作る文が関数 `o` を定義するか、`x` がビュー `o` のノードであること。 -/
inductive Maker.Makes (x : Maker) : Made → Prop
  | text {o : Made} {ws : List Word} : ws ∈ x.entry.sent → NamedIn o ws → x.Makes o
  | schema {o : Made} {a b : List Word} {w : Word} : (a ++ w :: b) ∈ x.entry.sent → (∀ v, o ≠ .view v) → mayChangeAll o.dataset a.reverse w b = true → x.Makes o
  | tool {o : Made} {f : String} : f ∈ x.entry.defines → (∀ m, o ≠ .model m) → (∀ v, o ≠ .view v) → o.named f = true → x.Makes o
  | view {v : String} : x.view = some v → x.Makes (.view v)

/-- 意味: `own` を直接に使うものが、使うことになりうるもの。直接に使うものと、使うものを作りうる作り手が、また使うもの。深さは問わない。

例: `own` が関数 `f` だけで、`f` の本体が `g` を呼ぶなら、`g` も。 -/
inductive Uses (ms : List Maker) (own : List Made) : Made → Prop
  | own {o : Made} : o ∈ own → Uses ms own o
  | through {o p : Made} {x : Maker} : Uses ms own o → x ∈ ms → x.Makes o → p ∈ x.uses → Uses ms own p

/-- 意味: `a` が、宣言された依存（順序だけのものを含む）をたどって、`b` を待つこと。 -/
inductive WaitsOn (nodes : List RawNode) : String → String → Prop
  | direct {n : RawNode} {b : String} : n ∈ nodes → b ∈ n.declaredDeps ++ n.ordering → WaitsOn nodes n.name b
  | through {a b c : String} : WaitsOn nodes a b → WaitsOn nodes b c → WaitsOn nodes a c

/-- 意味: 作り手 `x` が、ノード `n` よりも先に終わること。`x` がどのモデルよりも先に動く（dbt の `on-run-start`）か、`n` が `x` を待つこと。`n` 自身の文については、何も言わない（`MadeFirst`）。無効にされた要素への依存は、
ノードが無いので、その先へはたどらない。 -/
def Before (nodes : List RawNode) (n : RawNode) (x : Maker) : Prop :=
  x.entry.first = true ∨ x.entry.name ∈ n.declaredDeps ++ n.ordering ∨ ∃ d ∈ n.declaredDeps ++ n.ordering, WaitsOn nodes d x.entry.name

/-! ## The statements of one node, in the order it sends them

A node can make an object itself and use it. Then the names of the nodes say nothing, and the places of the statements decide. The places are those of `RawNode.runs`, for every kind of run. -/

/-- 意味: SQL の文字列の文を、送る順に並べたもの。1 つの要素は、1 つの文と、その中の、定数だけから作る `EXECUTE IMMEDIATE` の文（`keyStatements`）の、語の並び。 -/
def sentAt (t : String) : List (List (List Word)) := (keyStatements 3 t).map (·.2)

/-- 意味: 語の並びの後の、開いたままの `BEGIN` と `CASE` の数。`d` は、並びの前の数。多く数えることはあっても、少なく数えることは無い（`BEGIN TRANSACTION` も数える）。 -/
def openBlocks : (d : Nat) → List Word → Nat
  | d, [] => d
  | d, [w] => if w.is "end" then d - 1 else if w.is "begin" || w.is "case" then d + 1 else d
  | d, w :: v :: ws =>
    if w.is "end" then
      if ["if", "while", "loop", "for", "repeat"].any (v.is ·) then openBlocks d ws else if v.is "case" then openBlocks (d - 1) ws else openBlocks (d - 1) (v :: ws)
    else openBlocks (if w.is "begin" || w.is "case" then d + 1 else d) (v :: ws)

/-- **The body of a procedure runs when it is called.** Its statements get a second place, after all others, because the place of the call is not looked for.

意味: 文の並びのうち、手続きの本体の中の文。`d` は、いま居る本体の、開いたままの数で、0 なら本体の外。 -/
def bodiesIn : (d : Nat) → List (List (List Word)) → List (List (List Word))
  | _, [] => []
  | 0, g :: r =>
    if g.any (·.any (·.is "procedure")) then
      let g := g.map (·.dropWhile (!·.is "begin"))
      g :: bodiesIn (openBlocks 0 (g.headD [])) r
    else bodiesIn 0 r
  | d + 1, g :: r => g :: bodiesIn (openBlocks (d + 1) (g.headD [])) r

/-- The second procedure and the function stand outside the bodies; a condition and a CASE end nothing. -/
example : (bodiesIn 0 (sentAt "create procedure d.p() begin if a then select case when b then 1 end; end if; select 2; end; create function d.f() as (1); create procedure d.q() begin select 3; end; call d.p()")).map
    (fun g => (g.headD []).head?) = ["begin", "end", "select", "end", "begin", "end"].map (some ∘ Word.word) := by decide +kernel

/-- 意味: ノードが、1 つの種類の実行で送る文を、送る順に並べたもの。本体の文の場所には、増分更新なら更新の文の前の `sql_header`（`RawNode.updateHeader`）の文と、クエリと書き込まれる条件（`RawNode.writtenOn`）を
1 つの文として置く。クエリと条件は、その種類の実行の文に入るものだけである。手続きの本体の文は、書かれた所のほかに、すべての文の後にも置く（`bodiesIn`）。ほかの操作の定義（`Role.library`）は、このノードの文ではないので、除く。 -/
def RawNode.sends (n : RawNode) (path : RunPath) : List (List (List Word)) :=
  let texts := (n.runs.on path).flatten.filterMap fun | .main => none | .sql r s => if r = .library then none else some s
  ((n.runs.on path).flatten.flatMap fun
    | .main => (match path with | .incremental => n.updateHeader.flatMap sentAt | .create | .refresh => []) ++ [(n.writtenOn path).map wordsOf]
    | .sql r s => if r = .library then [] else sentAt s) ++ texts.flatMap fun t => bodiesIn 0 (sentAt t)

/-- 意味: 前の語 `before`（近い順）と後の語 `after` に挟まれた語 `w` の所で、`p` を使いうること。`p` を作るか変える文が、変えるものとして名前を書く所（`CREATE FUNCTION f(…)` の `f`）は、使う所に数えない。ビューを使う所は、語からは探さない。 -/
def Made.useAt (p : Made) (before : List Word) (w : Word) (after : List Word) : Bool := match p with
  | .view _ => false
  | .model _ => w.is "model" && !makesAt p before w after && match pathAt (pastIf after) with
    | some (n, _) => p.named n
    | none => false
  | .routine _ | .answered _ => !(match pastIf before with | v :: _ => v.is "function" || v.is "procedure" || v == .sign '.' | [] => false) && match pathAt (w :: after) with
    | some (n, .sign '(' :: _) => p.named (if n.toLower.startsWith "safe." then (n.drop 5).toString else n)
    | _ => false

/-- 意味: 語の並び `ws` のどこかで、`o` を作るか、変えるか、消しうること。`o` を名指すか、`o` のデータセットを中のものごと変えうること。 -/
def MadeIn (o : Made) (ws : List Word) : Prop := NamedIn o ws ∨ ∃ a w b, ws = a ++ w :: b ∧ (∀ v, o ≠ .view v) ∧ mayChangeAll o.dataset a.reverse w b = true

/-- 意味: 語の並び `ws` のどこかで、`p` を使いうること。 -/
def UsedIn (p : Made) (ws : List Word) : Prop := ∃ a w b, ws = a ++ w :: b ∧ p.useAt a.reverse w b = true

/-- 意味: 作り手 `ms` のうち、ノード `n` 自身のほかのもの。 -/
def others (ms : List Maker) (n : RawNode) : List Maker := ms.filter (·.entry.name != n.origin)

/-! ### What a kind of run surely makes

What can make an object is counted widely (`MadeIn`), so it does not show that the object is there afterwards: a DROP counts too. For that a statement has to be a CREATE of this very name, and
nothing before it may keep it from running. -/

/-- 意味: 書かれた名前 `n` が、`o` の名前と、大文字と小文字も含めて同じであること。どちらかで、プロジェクトが省かれていてもよい。1 つの部分だけの名前は、同じだとは分からないとする。 -/
def Made.spelt (o : Made) (n : String) : Bool :=
  n.toList.contains '.' && o.name.toList.contains '.' && (n == o.name || o.name.endsWith ("." ++ n) || n.endsWith ("." ++ o.name))

/-- 意味: 語の並びが、`o` を、その名前で作る `CREATE` か `CREATE OR REPLACE` の文で始まること。`IF NOT EXISTS` のあるものは、前からあるものを残すので、除く。 -/
def createsNow (o : Made) : List Word → Bool
  | c :: r => c.is "create" && match r.dropWhile fun w => ["or", "replace", "aggregate", "table"].any (w.is ·) with
    | w :: b => o.word w && match pathAt b with
      | some (n, _) => o.spelt n
      | none => false
    | [] => false
  | [] => false

/-- 意味: 語の並びが、`EXECUTE IMMEDIATE` の文であること。 -/
def isImmediate : List Word → Bool
  | w :: v :: _ => w.is "execute" && v.is "immediate"
  | _ => false

/-- 意味: 1 つの文（中の、定数だけから作る `EXECUTE IMMEDIATE` の文を含む）が、`o` を作り、同じ文の中で、その後に変えも消しもしないこと。 -/
def makesSurely (o : Made) (g : List (List Word)) : Bool := match g.dropWhile isImmediate with
  | ws :: r => createsNow o ws && r.all (!makesIn o ·)
  | [] => false

/-- 意味: 文が、後の文を動かさないことのありうるものであること。分岐、繰り返し、`BEGIN`、ラベルの付いたもので始まる文。手続きの本体は `bodyDepth` が数える。 -/
def mayTurn (g : List (List Word)) : Bool := g.any fun ws =>
  match ws with
  | w :: r => ["if", "while", "loop", "for", "repeat", "case", "begin", "return", "leave", "break", "continue", "iterate"].any (w.is ·) || r.head? == some (.sign ':')
  | [] => false

/-- 意味: 深さ `d` の所の文 `g` の後の、開いたままの手続きの本体の深さ。0 なら本体の外。`bodiesIn` と同じに数える。 -/
def depthStep (d : Nat) (g : List (List Word)) : Nat :=
  if d = 0 then if g.any (·.any (·.is "procedure")) then openBlocks 0 ((g.headD []).dropWhile (!·.is "begin")) else 0 else openBlocks d (g.headD [])

/-- 意味: 文の並びの後の、開いたままの手続きの本体の深さ。 -/
def bodyDepth (l : List (List (List Word))) : Nat := l.foldl depthStep 0

/-- 意味: 文の並び `l` の後に、`o` が、そこで作られたものとして在ること。`o` を作る文があり、手続きの本体の中でなく、その前に、後の文を動かさないことのありうる文が無く、その後に、`o` を作るか、変えるか、消しうる文が無い。 -/
def Settled (o : Made) (l : List (List (List Word))) : Prop :=
  ∃ c g d, l = c ++ g :: d ∧ makesSurely o g = true ∧ (∀ k ∈ c, mayTurn k = false) ∧ bodyDepth c = 0 ∧ ∀ k ∈ d, ∀ ws ∈ k, ¬MadeIn o ws

/-- 意味: 名前 `o` のものを、ノードが、どの種類の実行でも作ること。ツールが定義するもの（dbt の `functions`）か、作成、全件更新、増分更新のそれぞれで送る文の後に、`Settled` であるもの。 -/
def RawNode.Leaves (n : RawNode) (o : Made) : Prop := (∃ f ∈ n.defined, o.spelt f = true) ∨ ∀ path, Settled o (n.sends path)

/-- **A maker that ends before the node has made the object in this run.** Which kind of run of the maker goes with which kind of run of the user is not known, so every kind counts.

意味: 先に終わる作り手 `x` が、どの種類の実行でも `o` を作ること。ビューは、そのノードがいつも作る。どのモデルよりも先に動く要素（`on-run-start`）は、残すものを警告が挙げる（`makers_told`）ので、除く。 -/
def Provides (nodes : List RawNode) (x : Maker) (o : Made) : Prop :=
  x.entry.first = true ∨ (∃ v, o = .view v) ∨ ((∃ k ∈ nodes, k.origin = x.entry.name) ∧ ∀ k ∈ nodes, k.origin = x.entry.name → k.Leaves o)

/-- **A node that makes an object itself makes it before it uses it.** Places of statements are compared, in every kind of run.

意味: ノード `n` 自身である作り手 `x` の文が `o` を作りうるなら、そのどれもが、`n` が `o` を使うことになりうるどの文よりも、前にあること。`own` は、`n` が直接に使うもの、`known` は、そのうち変換が知ったもの。

* `sent` — `x` の文のうち `o` を作りうるものは、`n` の送るものである
* `before` — `o` を作りうる文と、それより前の文は、`o` を使わず、`o` を使うことになりうるものも使わない
* `there` — どの種類の実行でも、`o` を使うことになりうる文の前に、同じ実行の中で `o` を作る文がある（`Settled`）。作らない種類の実行では、使わない
* `found` — `o` を作りうる文が、どれかの種類の実行に見つかる。ツールが定義すると述べられているだけのものは、ここに入らないので、断る
* `placed` — `o` を使うことになりうるものには、使う所がどれかの文に見つかる。見つからないのは、字面が、変えるものとして名前を挙げるだけのものに限る -/
structure MadeFirst (ms : List Maker) (n : RawNode) (known own : List Made) (x : Maker) (o : Made) : Prop where
  sent : ∀ ws ∈ x.entry.sent, MadeIn o ws → ∃ t ∈ n.ownTexts, ws ∈ ({ name := n.origin, texts := [t] } : Writer).sent
  before : ∀ path a g b, n.sends path = a ++ g :: b → (∃ ws ∈ g, MadeIn o ws) → ∀ p ∈ own, Uses (others ms n) [p] o → ∀ h ∈ a ++ [g], ∀ ws ∈ h, ¬UsedIn p ws
  there : ∀ path a h b, n.sends path = a ++ h :: b → ∀ p ∈ own, Uses (others ms n) [p] o → (∃ ws ∈ h, UsedIn p ws) → Settled o a
  found : (∀ v, o ≠ .view v) → ∃ path, ∃ g ∈ n.sends path, ∃ ws ∈ g, MadeIn o ws
  placed : ∀ p ∈ own, Uses (others ms n) [p] o → (∃ path, ∃ g ∈ n.sends path, ∃ ws ∈ g, UsedIn p ws) ∨ (p ∈ usesOfTexts n.callers ∧ p ∉ known)

theorem makesIn_of {o : Made} {ws : List Word} (h : MadeIn o ws) : makesIn o ws = true ∧ concerns ws = true := by
  rcases h with ⟨a, w, b, rfl, hw, hu, hn⟩ | ⟨a, w, b, rfl, -, hm⟩
  · refine ⟨anyPlace_at (by rcases hn with ⟨n, r, hp, hn⟩ | ⟨hp, hn⟩ <;> simp [makesAt, hw, hu, hp, hn]), List.any_eq_true.2 ⟨w, by simp, ?_⟩⟩
    cases o <;> simp only [Made.word, Bool.or_eq_true, Bool.false_eq_true] at hw ⊢
    · exact .inl (.inl (.inl hw))
    all_goals exact .inl (hw.elim (fun h => .inl (.inr h)) .inr)
  · refine ⟨anyPlace_at (by simp [hm]), List.any_eq_true.2 ⟨w, by simp, ?_⟩⟩
    simp only [mayChangeAll, Bool.and_eq_true] at hm
    simp [hm.1.1]

theorem Maker.makes_list {x : Maker} (hl : x.lists = x.entry.wordLists) {o : Made} (hv : ∀ v, o ≠ .view v) {a b : List Word} {w : Word} (ht : (a ++ w :: b) ∈ x.entry.sent)
    (hc : (w.is "model" || w.is "function" || w.is "procedure" || w.is "schema") = true) (hm : (makesAt o a.reverse w b || mayChangeAll o.dataset a.reverse w b) = true) : x.makes o = true := by
  have key : x.lists.any (makesIn o) = true := by
    rw [hl]
    refine List.any_eq_true.2 ⟨_, List.mem_filter.2 ⟨ht, ?_⟩, ?_⟩
    · rw [concerns, List.any_eq_true]
      exact ⟨w, by simp, hc⟩
    · rw [makesIn]
      exact anyPlace_at (by simpa using hm)
  cases o with
  | view v => exact absurd rfl (hv v)
  | _ => simp [Maker.makes, key]

theorem Maker.makes_of {x : Maker} (hl : x.lists = x.entry.wordLists) {o : Made} (h : x.Makes o) : x.makes o = true := by
  cases h with
  | view h => simp [Maker.makes, h]
  | tool hf hm hv hn =>
    cases o with
    | model m => exact absurd rfl (hm m)
    | view v => exact absurd rfl (hv v)
    | routine | answered =>
      simp only [Maker.makes, Writer.definesIt, Bool.or_eq_true]
      exact .inl (List.any_eq_true.2 ⟨_, hf, hn⟩)
  | schema ht hv hm =>
    refine Maker.makes_list hl hv ht ?_ (by rw [hm, Bool.or_true])
    simp only [mayChangeAll, Bool.and_eq_true] at hm
    simp [hm.1.1]
  | text ht hn =>
    obtain ⟨a, w, b, rfl, hw, hu, hn⟩ := hn
    refine Maker.makes_list hl (fun v hv => by subst hv; cases hw) ht ?_ (by rcases hn with ⟨n, r, hp, hn⟩ | ⟨hp, hn⟩ <;> simp [makesAt, hw, hu, hp, hn])
    cases o <;> simp only [Made.word, Bool.or_eq_true, Bool.false_eq_true] at hw ⊢
    · exact .inl (.inl (.inl hw))
    all_goals exact .inl (hw.elim (fun h => .inl (.inr h)) .inr)

/-! ## The search -/

/-- 意味: 名前ごとの、直接に待つものの表と、待つものの数の合計。プロジェクトに 1 つだけ作る。 -/
structure Links where
  table : Std.HashMap String (List String)
  size : Nat

/-- 意味: 名前と、それが直接に待つものの並びからの、`Links`。同じ名前が複数あれば、どれの待つものも入る。 -/
def linksOf (edges : List (String × List String)) : Links :=
  ⟨edges.foldl (fun m e => m.insert e.1 (e.2 ++ m.getD e.1 [])) {}, (edges.map (·.2.length)).sum⟩

/-- 意味: プロジェクトのノードが、宣言された依存（順序だけのものを含む）で待つものの表。 -/
def waitLinks (nodes : List RawNode) : Links := linksOf (nodes.map fun n => (n.name, n.declaredDeps ++ n.ordering))

/-- 意味: プロジェクトのノードが、宣言された依存で読むものの表。順序だけの依存（アサーションを通るもの）は、入らない。 -/
def readLinks (nodes : List RawNode) : Links := linksOf (nodes.map fun n => (n.name, n.declaredDeps))

/-- 意味: `todo` と、それらから表をたどって着く名前を、`seen` に加えたもの。どの名前も 1 度だけ開く。`fuel` は、見る名前の数の上限。 -/
def Links.follow (l : Links) : (fuel : Nat) → (todo : List String) → (seen : Std.HashSet String) → Std.HashSet String
  | 0, _, seen | _, [], seen => seen
  | fuel + 1, b :: todo, seen => if seen.contains b then l.follow fuel todo seen else l.follow fuel (l.table.getD b [] ++ todo) (seen.insert b)

/-- 意味: `start` と、それらが表 `l` によって待つもののすべて。 -/
def Links.from (l : Links) (start : List String) : Std.HashSet String := l.follow (start.length + l.size + 1) start {}

/-- 意味: `start` のどれかから、直接に待つことの並び `edges` を 0 回以上たどって、`b` に着くこと。 -/
inductive Reached (edges : List (String × List String)) (start : List String) : String → Prop
  | start {b : String} : b ∈ start → Reached edges start b
  | step {a b : String} {ds : List String} : Reached edges start a → (a, ds) ∈ edges → b ∈ ds → Reached edges start b

theorem linksOf_mem {edges : List (String × List String)} {a b : String} (h : b ∈ (linksOf edges).table.getD a []) : ∃ ds, (a, ds) ∈ edges ∧ b ∈ ds := by
  have key : ∀ (es : List (String × List String)) (m : Std.HashMap String (List String)), b ∈ (es.foldl (fun m e => m.insert e.1 (e.2 ++ m.getD e.1 [])) m).getD a [] →
      b ∈ m.getD a [] ∨ ∃ ds, (a, ds) ∈ es ∧ b ∈ ds := by
    intro es
    induction es with
    | nil => intro m h; exact .inl h
    | cons e es ih =>
      intro m h
      rcases ih _ h with h1 | ⟨ds, h1, hb⟩
      · rw [Std.HashMap.getD_insert] at h1
        split at h1
        · rename_i he
          obtain rfl := beq_iff_eq.1 he
          rcases List.mem_append.1 h1 with h2 | h2
          · exact .inr ⟨_, List.mem_cons_self, h2⟩
          · exact .inl h2
        · exact .inl h1
      · exact .inr ⟨ds, List.mem_cons_of_mem _ h1, hb⟩
  rcases key edges {} h with h | h
  · simp at h
  · exact h

theorem follow_reached {edges : List (String × List String)} {start : List String} {b : String} : ∀ (fuel : Nat) {todo : List String} {seen : Std.HashSet String},
    (∀ x ∈ todo, Reached edges start x) → (∀ x ∈ seen, Reached edges start x) → b ∈ (linksOf edges).follow fuel todo seen → Reached edges start b
  | 0, _, _, _, hs, h => hs _ (by simpa [Links.follow] using h)
  | _ + 1, [], _, _, hs, h => hs _ (by simpa [Links.follow] using h)
  | fuel + 1, c :: todo, seen, ht, hs, h => by
    simp only [Links.follow] at h
    have hc := ht c List.mem_cons_self
    have ht' : ∀ x ∈ todo, Reached edges start x := fun x hx => ht x (List.mem_cons_of_mem _ hx)
    split at h
    · exact follow_reached fuel ht' hs h
    · refine follow_reached fuel (fun x hx => ?_) (fun x hx => ?_) h
      · rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨ds, he, hb⟩ := linksOf_mem hx
          exact .step hc he hb
        · exact ht' x hx
      · rcases Std.HashSet.mem_insert.1 hx with hx | hx
        · rw [← beq_iff_eq.1 hx]; exact hc
        · exact hs x hx

theorem from_reached {edges : List (String × List String)} {start : List String} {b : String} (h : b ∈ (linksOf edges).from start) : Reached edges start b :=
  follow_reached _ (fun _ hx => .start hx) (fun _ hx => absurd hx (by simp)) h

theorem waits_reached {nodes : List RawNode} {start : List String} {b : String} (h : Reached (nodes.map fun n => (n.name, n.declaredDeps ++ n.ordering)) start b) : b ∈ start ∨ ∃ d ∈ start, WaitsOn nodes d b := by
  induction h with
  | start h => exact .inl h
  | step _ he hb ih =>
    obtain ⟨n, hn, e⟩ := List.mem_map.1 he
    cases e
    rcases ih with h | ⟨d, hd, hw⟩
    · exact .inr ⟨_, h, .direct hn hb⟩
    · exact .inr ⟨d, hd, .through hw (.direct hn hb)⟩

/-- 意味: `Before` の判定。`before` は、`n` が待つもの（`waitLinks`）。 -/
def isBefore (before : Std.HashSet String) (x : Maker) : Bool := x.entry.first || before.contains x.entry.name

theorem isBefore_sound {nodes : List RawNode} {n : RawNode} {x : Maker} (h : isBefore ((waitLinks nodes).from (n.declaredDeps ++ n.ordering)) x = true) : Before nodes n x := by
  simp only [isBefore, Bool.or_eq_true, Std.HashSet.contains_iff_mem] at h
  rcases h with h | h
  · exact .inl h
  · exact .inr (waits_reached (from_reached h))

/-- 意味: 使われるものごとの、それを作りうる作り手のすべて。 -/
abbrev Index (ms : List Maker) := Std.DHashMap Made fun o => { l : List Maker // l = ms.filter (·.makes o) }

/-- 意味: 使われるもの `os` について、作り手を 1 度だけ探した表。 -/
def indexOf (ms : List Maker) (os : List Made) : Index ms := os.foldl (fun m o => if m.contains o then m else m.insert o ⟨_, rfl⟩) {}

/-- 意味: `o` を作りうる作り手のすべて。 -/
def Index.of {ms : List Maker} (m : Index ms) (o : Made) : List Maker := match m.get? o with
  | some l => l.1
  | none => ms.filter (·.makes o)

theorem Index.of_eq {ms : List Maker} (m : Index ms) (o : Made) : m.of o = ms.filter (·.makes o) := by
  unfold Index.of
  split
  · rename_i l _; exact l.2
  · rfl

/-- 意味: `o` を作りうる作り手があること。 -/
def Index.has {ms : List Maker} (m : Index ms) (o : Made) : Bool := !(m.of o).isEmpty

/-- 意味: 使うもの `os` に、それを作りうる作り手（`look`）が使うもののうち、残すもの（`keep`。プロジェクトの作るもの）を、増えなくなるまで加えたもの。`fuel` は段数。 -/
def allUses (look : Made → List Maker) (keep : Made → Bool) : Nat → List Made → List Made
  | 0, os => os
  | fuel + 1, os =>
    let next := (os ++ os.flatMap fun o => (look o).flatMap fun x => x.uses.filter keep).eraseDups
    if next.length = os.eraseDups.length then os else allUses look keep fuel next

/-- 意味: 使うもの `os` が、作り手（`look`）の使うものを、すべて含むこと。残さないものは除く。 -/
def closedUses (look : Made → List Maker) (keep : Made → Bool) (os : List Made) : Bool :=
  os.all fun o => (look o).all fun x => x.uses.all fun p => !keep p || os.contains p

theorem closed_mem {look : Made → List Maker} {keep : Made → Bool} {os own : List Made} {ms : List Maker} (hc : closedUses look keep os = true) (hs : ∀ p ∈ own, keep p = true → p ∈ os)
    (hl : ∀ o, ∀ x ∈ ms, x.Makes o → x ∈ look o ∧ keep o = true) {p : Made} (h : Uses ms own p) : keep p = true → p ∈ os := by
  induction h with
  | own h => exact hs _ h
  | through _ hx hm hp ih =>
    intro hk
    obtain ⟨hx, hq⟩ := hl _ _ hx hm
    have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 hc _ (ih hq)) _ hx) _ hp
    simpa [hk] using this

/-- 意味: `own` を直接に使うものが、使うことになりうるもののすべて。作り手の無いものも含む。`allUses` が閉じなければ、どの作り手の使うものも、すべて加える。 -/
def usedOf {ms : List Maker} (m : Index ms) (own : List Made) : List Made :=
  let os := allUses m.of m.has (ms.length + 1) own
  let os := if closedUses m.of m.has os && own.all os.contains then os else own ++ ms.flatMap (·.uses)
  (os ++ os.flatMap fun o => (m.of o).flatMap (·.uses)).eraseDups

theorem Index.mem_of {ms : List Maker} (m : Index ms) (hl : ∀ x ∈ ms, x.lists = x.entry.wordLists) {o : Made} {x : Maker} (hx : x ∈ ms) (hm : x.Makes o) : x ∈ m.of o := by
  rw [m.of_eq]; exact List.mem_filter.2 ⟨hx, Maker.makes_of (hl _ hx) hm⟩

theorem Index.has_of {ms : List Maker} (m : Index ms) (hl : ∀ x ∈ ms, x.lists = x.entry.wordLists) {o : Made} {x : Maker} (hx : x ∈ ms) (hm : x.Makes o) : m.has o = true := by
  rw [Index.has, Bool.not_eq_true', List.isEmpty_eq_false_iff]; exact List.ne_nil_of_mem (m.mem_of hl hx hm)

theorem mem_usedOf {ms : List Maker} (m : Index ms) (hl : ∀ x ∈ ms, x.lists = x.entry.wordLists) {own : List Made} {o : Made} (ho : Uses ms own o) : o ∈ usedOf m own := by
  unfold usedOf
  dsimp only
  generalize ho' : (if (closedUses m.of m.has (allUses m.of m.has (ms.length + 1) own) && own.all (allUses m.of m.has (ms.length + 1) own).contains) = true then allUses m.of m.has (ms.length + 1) own else own ++ ms.flatMap (·.uses)) = os
  rw [List.mem_eraseDups]
  have all : (∀ p ∈ own, p ∈ os) ∧ ∀ {p}, Uses ms own p → m.has p = true → p ∈ os := by
    split at ho' <;> subst ho'
    · rename_i h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
      have start : ∀ p ∈ own, p ∈ allUses m.of m.has (ms.length + 1) own := fun p hp => by simpa using List.all_eq_true.1 h2 p hp
      exact ⟨start, fun hp => closed_mem h1 (fun p hp _ => start p hp) (fun _ _ hx hm => ⟨m.mem_of hl hx hm, m.has_of hl hx hm⟩) hp⟩
    · refine ⟨fun p hp => List.mem_append_left _ hp, fun hp _ => ?_⟩
      cases hp with
      | own h => exact List.mem_append_left _ h
      | through _ hx _ hp => exact List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hx, hp⟩)
  cases ho with
  | own h => exact List.mem_append_left _ (all.1 _ h)
  | through hu hx hm hp => exact List.mem_append_right _ (List.mem_flatMap.2 ⟨_, all.2 hu (m.has_of hl hx hm), List.mem_flatMap.2 ⟨_, m.mem_of hl hx hm, hp⟩⟩)

/-- 意味: `p` を使うと、ノード `skip` のほかの作り手を通して、`o` を使うことになりうること。たどり終えなければ、そうでありうるとする。 -/
def Index.mayReach {ms : List Maker} (m : Index ms) (skip : String) (p o : Made) : Bool :=
  let look := fun q => (m.of q).filter (·.entry.name != skip)
  let os := allUses look m.has (ms.length + 1) [p]
  !(closedUses look m.has os && os.contains p) || os.contains o

/-- 意味: 文の並びで、`used` を満たす文から後に、`made` を満たす文が無いこと。その文自身も含む。 -/
def inOrder {α : Type} (made used : α → Bool) : List α → Bool
  | [] => true
  | g :: r => if used g then !(g :: r).any made else inOrder made used r

theorem inOrder_split {α : Type} {made used : α → Bool} {g : α} {b : List α} (hg : made g = true) : ∀ {a : List α}, inOrder made used (a ++ g :: b) = true → ∀ h ∈ a ++ [g], used h = false
  | [], h, x, hx => by
    obtain rfl := List.mem_singleton.1 hx
    cases hu : used x with
    | false => rfl
    | true => simp [inOrder, hu, hg] at h
  | c :: a, h, x, hx => by
    simp only [List.cons_append, inOrder] at h
    split at h
    · simp [hg] at h
    · rename_i hc
      rcases List.mem_cons.1 hx with rfl | hx
      · simpa using hc
      · exact inOrder_split hg h x hx

/-- 意味: `Settled` を、文を順に見て決める。組は、後の文を動かさないことのありうる文を見たことと、いまの所で `Settled` であることと、手続きの本体の深さ。 -/
def settleStep (o : Made) (s : Bool × Bool × Nat) (g : List (List Word)) : Bool × Bool × Nat :=
  (s.1 || mayTurn g, if g.any (makesIn o) then makesSurely o g && (!s.1 && s.2.2 == 0) else s.2.1, depthStep s.2.2 g)

/-- 意味: `Settled` の判定。 -/
def isSettled (o : Made) (l : List (List (List Word))) : Bool := (l.foldl (settleStep o) (false, false, 0)).2.1

/-- 意味: `used` を満たすどの文の前でも、`Settled` であること。 -/
def readyFor (o : Made) (used : List (List Word) → Bool) : Bool × Bool × Nat → List (List (List Word)) → Bool
  | _, [] => true
  | s, g :: r => (!used g || s.2.1) && readyFor o used (settleStep o s g) r

theorem isSettled_sound {o : Made} {l : List (List (List Word))} (h : isSettled o l = true) : Settled o l := by
  have key : ∀ r : List (List (List Word)), ((r.reverse.foldl (settleStep o) (false, false, 0)).1 = false → ∀ k ∈ r.reverse, mayTurn k = false) ∧
      ((r.reverse.foldl (settleStep o) (false, false, 0)).2.1 = true → Settled o r.reverse) ∧ (r.reverse.foldl (settleStep o) (false, false, 0)).2.2 = bodyDepth r.reverse := by
    intro r
    induction r with
    | nil => exact ⟨fun _ _ h => (by simp at h), fun h => (by simp at h), rfl⟩
    | cons g r ih =>
      rw [List.reverse_cons, List.foldl_append]
      generalize r.reverse.foldl (settleStep o) (false, false, 0) = s at ih
      simp only [List.foldl_cons, List.foldl_nil, settleStep]
      refine ⟨fun h k hk => ?_, fun h => ?_, by rw [ih.2.2, bodyDepth, bodyDepth, List.foldl_append]; rfl⟩
      · obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.1 h
        rcases List.mem_append.1 hk with hk | hk
        · exact ih.1 h1 k hk
        · rw [List.mem_singleton.1 hk]; exact h2
      · split at h
        · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
          obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.1 h2
          exact ⟨_, g, [], rfl, h1, ih.1 (by simpa using h2), by rw [← ih.2.2]; exact beq_iff_eq.1 h3, fun _ hk => (by simp at hk)⟩
        · rename_i hn
          obtain ⟨c, e, d, hl, h1, h2, hb, h3⟩ := ih.2.1 h
          refine ⟨c, e, d ++ [g], by rw [hl]; simp, h1, h2, hb, fun k hk ws hw hm => ?_⟩
          rcases List.mem_append.1 hk with hk | hk
          · exact h3 k hk ws hw hm
          · obtain rfl := List.mem_singleton.1 hk
            exact hn (List.any_eq_true.2 ⟨ws, hw, (makesIn_of hm).1⟩)
  have := (key l.reverse).2.1
  rw [List.reverse_reverse] at this
  exact this h

theorem readyFor_sound {o : Made} {used : List (List Word) → Bool} {h : List (List Word)} {b : List (List (List Word))} (hu : used h = true) :
    ∀ {a : List (List (List Word))} {s : Bool × Bool × Nat}, readyFor o used s (a ++ h :: b) = true → (a.foldl (settleStep o) s).2.1 = true
  | [], s, hr => by
    simp only [List.nil_append, readyFor, hu, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hr
    exact hr.1
  | g :: a, s, hr => by
    simp only [List.cons_append, readyFor, Bool.and_eq_true] at hr
    exact readyFor_sound hu (a := a) hr.2

/-- 意味: 実行の種類のすべて。 -/
def RunPath.all : List RunPath := [.create, .refresh, .incremental]

/-- 意味: `RawNode.Leaves` の判定。 -/
def RawNode.leaves (n : RawNode) (o : Made) : Bool := n.defined.any o.spelt || RunPath.all.all fun p => isSettled o (n.sends p)

theorem leaves_sound {n : RawNode} {o : Made} (h : n.leaves o = true) : n.Leaves o := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact .inl (List.any_eq_true.1 h)
  · exact .inr fun p => isSettled_sound (List.all_eq_true.1 h p (by cases p <;> simp [RunPath.all]))

/-- 意味: `Provides` の判定。 -/
def provides (nodes : List RawNode) (x : Maker) (o : Made) : Bool :=
  x.entry.first || (match o with | .view _ => true | _ => false) || (nodes.any (·.origin == x.entry.name) && nodes.all fun k => k.origin != x.entry.name || k.leaves o)

theorem provides_sound {nodes : List RawNode} {x : Maker} {o : Made} (h : provides nodes x o = true) : Provides nodes x o := by
  simp only [provides, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (h | h) | ⟨h1, h2⟩
  · exact .inl h
  · cases o <;> first | exact .inr (.inl ⟨_, rfl⟩) | cases h
  · refine .inr (.inr ⟨by simpa using List.any_eq_true.1 h1, fun k hk e => leaves_sound ?_⟩)
    simpa [e] using List.all_eq_true.1 h2 k hk

/-- 意味: 使うもの `os` のうち、作り手のどれかが、どの種類の実行でも作るとは分からない（`Provides`）ものと、その作り手。 -/
def looseMakers {ms : List Maker} (m : Index ms) (nodes : List RawNode) (os : List Made) : List (Made × Maker) :=
  os.flatMap fun o => ((m.of o).filter fun x => !provides nodes x o).map (o, ·)

theorem loose_none {ms : List Maker} {m : Index ms} {nodes : List RawNode} {os : List Made} {n : RawNode} {own : List Made}
    (h : (looseMakers m nodes os).find? (fun x => x.2.entry.name != n.origin && (usedOf m own).contains x.1) = none) (hs : ∀ o ∈ usedOf m own, o ∈ os)
    (hl : ∀ x ∈ ms, x.lists = x.entry.wordLists) {o : Made} (ho : Uses ms own o) {x : Maker} (hx : x ∈ ms) (hm : x.Makes o) (hn : x.entry.name ≠ n.origin) : Provides nodes x o := by
  have hu := mem_usedOf m hl ho
  refine provides_sound ?_
  cases hp : provides nodes x o with
  | true => rfl
  | false =>
    have := List.find?_eq_none.1 h (o, x) (List.mem_flatMap.2 ⟨o, hs o hu, List.mem_map.2 ⟨x, List.mem_filter.2 ⟨m.mem_of hl hx hm, by simp [hp]⟩, rfl⟩⟩)
    exact absurd (by simp [hn, hu]) this

/-- 意味: `MadeFirst` の判定。`o` を作りうる文が 1 つも見つからなければ、満たさないとする。 -/
def Index.madeFirst {ms : List Maker} (m : Index ms) (n : RawNode) (known own : List Made) (x : Maker) (o : Made) : Bool :=
  let ps := own.filter fun p => m.mayReach n.origin p o
  let paths := [n.sends .create, n.sends .refresh, n.sends .incremental]
  let made := fun g : List (List Word) => g.any (makesIn o)
  let used := fun (p : Made) (g : List (List Word)) => g.any (anyPlace p.useAt [])
  let names := usesOfTexts n.callers
  let sent := n.ownTexts.flatMap fun t => ({ name := n.origin, texts := [t] } : Writer).sent
  paths.any (·.any made) && x.lists.all (fun ws => !makesIn o ws || sent.contains ws) && ps.all (fun p => paths.any (·.any (used p)) || (names.contains p && !known.contains p)) &&
    paths.all (inOrder made fun g => ps.any (used · g)) && paths.all (readyFor o (fun g => ps.any (used · g)) (false, false, 0))

theorem anyPlace_split {f : List Word → Word → List Word → Bool} : ∀ {b ws : List Word}, anyPlace f b ws = true → ∃ a w c, ws = a ++ w :: c ∧ f (a.reverse ++ b) w c = true
  | _, [], h => by simp [anyPlace] at h
  | b, w :: ws, h => by
    simp only [anyPlace, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨[], w, ws, rfl, by simpa using h⟩
    · obtain ⟨a, v, c, rfl, h1⟩ := anyPlace_split h
      exact ⟨w :: a, v, c, rfl, by simpa using h1⟩

theorem usedIn_iff {p : Made} {ws : List Word} : anyPlace p.useAt [] ws = true ↔ UsedIn p ws :=
  ⟨fun h => by obtain ⟨a, w, c, e, h⟩ := anyPlace_split h; exact ⟨a, w, c, e, by simpa using h⟩, fun ⟨_, _, _, e, h⟩ => e ▸ anyPlace_at (by simpa using h)⟩

theorem madeIn_of {o : Made} {ws : List Word} (hv : ∀ v, o ≠ .view v) (h : makesIn o ws = true) : MadeIn o ws := by
  obtain ⟨a, w, b, rfl, hp⟩ := anyPlace_split h
  clear h
  rw [List.append_nil, Bool.or_eq_true] at hp
  rcases hp with h | h
  · simp only [makesAt, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine .inl ⟨a, w, b, rfl, h1, h2, ?_⟩
    split at h3
    · rename_i n r hp; exact .inl ⟨n, r, hp, h3⟩
    · rename_i hp; exact .inr ⟨hp, by simpa using h3⟩
  · exact .inr ⟨a, w, b, rfl, hv, h⟩

theorem Index.madeFirst_sound {ms : List Maker} (m : Index ms) (hl : ∀ x ∈ ms, x.lists = x.entry.wordLists) {n : RawNode} {known own : List Made} {x : Maker} (hx : x ∈ ms) {o : Made} (hm : x.Makes o)
    (h : m.madeFirst n known own x o = true) : MadeFirst ms n known own x o := by
  simp only [Index.madeFirst, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  have on (path : RunPath) : n.sends path ∈ [n.sends .create, n.sends .refresh, n.sends .incremental] := by cases path <;> simp
  have reach : ∀ p ∈ own, Uses (others ms n) [p] o → p ∈ own.filter fun p => m.mayReach n.origin p o := fun p hp hu => by
    refine List.mem_filter.2 ⟨hp, ?_⟩
    simp only [Index.mayReach]
    cases hc : (closedUses (fun q => (m.of q).filter (·.entry.name != n.origin)) m.has (allUses (fun q => (m.of q).filter (·.entry.name != n.origin)) m.has (ms.length + 1) [p]) &&
      (allUses (fun q => (m.of q).filter (·.entry.name != n.origin)) m.has (ms.length + 1) [p]).contains p) with
    | false => rfl
    | true =>
      obtain ⟨hc, hs⟩ := Bool.and_eq_true_iff.1 hc
      have := closed_mem hc (own := [p]) (ms := others ms n) (fun q hq _ => by obtain rfl := List.mem_singleton.1 hq; simpa using hs)
        (fun q y hy hm => by
          obtain ⟨hy, ho⟩ := List.mem_filter.1 hy
          exact ⟨List.mem_filter.2 ⟨m.mem_of hl hy hm, ho⟩, m.has_of hl hy hm⟩) hu (m.has_of hl hx hm)
      simpa using this
  have some_path : ∀ gs ∈ [n.sends .create, n.sends .refresh, n.sends .incremental], ∃ path, gs = n.sends path := fun gs hg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h <;> exact ⟨_, h⟩
  refine ⟨fun ws hw hi => ?_, fun path a g b e hg p hp hu h hh ws hw hc => ?_, fun path a h b e p hp hu hc => ?_, fun hv => ?_, fun p hp hu => ?_⟩
  · obtain ⟨hi, hc⟩ := makesIn_of hi
    have := List.all_eq_true.1 h1 ws (by rw [hl x hx]; exact List.mem_filter.2 ⟨hw, hc⟩)
    simp only [hi, Bool.not_true, Bool.false_or, List.contains_iff_mem] at this
    exact List.mem_flatMap.1 this
  · obtain ⟨vs, hv, hi⟩ := hg
    have := inOrder_split (made := fun g : List (List Word) => g.any (makesIn o)) (List.any_eq_true.2 ⟨vs, hv, (makesIn_of hi).1⟩) (e ▸ List.all_eq_true.1 h3 _ (on path)) h hh
    refine absurd (List.any_eq_true.2 ⟨p, reach p hp hu, ?_⟩) (by rw [this]; exact Bool.false_ne_true)
    exact List.any_eq_true.2 ⟨ws, hw, usedIn_iff.2 hc⟩
  · obtain ⟨ws, hw, hc⟩ := hc
    exact isSettled_sound (readyFor_sound (List.any_eq_true.2 ⟨p, reach p hp hu, List.any_eq_true.2 ⟨ws, hw, usedIn_iff.2 hc⟩⟩) (e ▸ List.all_eq_true.1 h4 _ (on path)))
  · obtain ⟨gs, hg, a1⟩ := List.any_eq_true.1 h0
    obtain ⟨g, hg', a2⟩ := List.any_eq_true.1 a1
    obtain ⟨ws, hw, a3⟩ := List.any_eq_true.1 a2
    obtain ⟨path, rfl⟩ := some_path gs hg
    exact ⟨path, g, hg', ws, hw, madeIn_of hv a3⟩
  · have := List.all_eq_true.1 h2 p (reach p hp hu)
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at this
    rcases this with h | ⟨h1, h2⟩
    · obtain ⟨gs, hg, a1⟩ := List.any_eq_true.1 h
      obtain ⟨g, hg', a2⟩ := List.any_eq_true.1 a1
      obtain ⟨ws, hw, a3⟩ := List.any_eq_true.1 a2
      obtain ⟨path, rfl⟩ := some_path gs hg
      exact .inl ⟨path, g, hg', ws, hw, usedIn_iff.1 a3⟩
    · exact .inr ⟨h1, by simpa using h2⟩

/-- 意味: ノード `n` の使うもの `own`（そのうち変換が知ったものは `known`）から始めて、使うことになりうるもの `os` のうち、作り手のどれかが、`n` より先に終わるとも、`n` 自身の文で、使う文より前にあるとも決まっていないものと、その作り手。
`none` は、無いこと。`links` は、`waitLinks`。`os` が閉じていなければ、それ自体を挙げる。 -/
def lateMaker? {ms : List Maker} (m : Index ms) (links : Links) (n : RawNode) (known own : List Made) : Option (Made × Option Maker) :=
  match own.filter m.has with
  | [] => none
  | o :: r =>
    let before := links.from (n.declaredDeps ++ n.ordering)
    let os := allUses m.of m.has (ms.length + 1) (o :: r)
    if closedUses m.of m.has os && (o :: r).all os.contains then
      os.findSome? fun o => ((m.of o).find? fun x => !(if x.entry.name == n.origin then m.madeFirst n known own x o else isBefore before x)).map fun x => (o, some x)
    else some (o, none)

/-- 題名: 断る理由が無ければ、ノードの使うことになりうるどのものについても、それを作りうるどの作り手も、そのノードとは別で、先に終わるか、そのノード自身であって、使うどの種類の実行でも、作る文が、使う文より前にある

「使うことになりうるもの」は、直接に使うものと、使う関数の本体や、読むビューが、また使うものである。深さは問わない（`Uses`）。「作りうる」は、探し方によらずに述べてある（`Maker.Makes`）。

変数:
* `ms` — プロジェクトの作り手のすべて
* `m` — 作り手を探した表
* `nodes` — プロジェクトのノード
* `n` — 使うノード
* `own` — それが直接に使うもの
* `known` — そのうち、変換が知ったもの
* `o` — 使うことになりうるもの。例: モデル `p.ml.churn`
* `x` — 作り手。例: `CREATE OR REPLACE MODEL p.ml.churn` を送る操作 -/
theorem makers_before {ms : List Maker} {m : Index ms} {nodes : List RawNode} {n : RawNode} {known own : List Made} (h : lateMaker? m (waitLinks nodes) n known own = none)
    (hl : ∀ x ∈ ms, x.lists = x.entry.wordLists) {o : Made} (ho : Uses ms own o) {x : Maker} (hx : x ∈ ms) (hm : x.Makes o) :
    (x.entry.name ≠ n.origin ∧ Before nodes n x) ∨ (x.entry.name = n.origin ∧ MadeFirst ms n known own x o) := by
  have hk : ∀ o, ∀ x ∈ ms, x.Makes o → x ∈ m.of o ∧ m.has o = true := fun _ _ hx hm => ⟨m.mem_of hl hx hm, m.has_of hl hx hm⟩
  unfold lateMaker? at h
  split at h
  · rename_i he
    have := closed_mem (look := m.of) (keep := m.has) (os := []) rfl (fun p hp hk => absurd (List.mem_filter.2 ⟨hp, hk⟩) (by simp [he])) hk ho (hk o x hx hm).2
    cases this
  · rename_i q r he
    dsimp only at h
    split at h
    · rename_i hc
      obtain ⟨hc, hin⟩ := Bool.and_eq_true_iff.1 hc
      have hos := closed_mem hc (fun p hp hk => by simpa using List.all_eq_true.1 hin p (he ▸ List.mem_filter.2 ⟨hp, hk⟩)) hk ho (hk o x hx hm).2
      have h1 := List.find?_eq_none.1 (Option.map_eq_none_iff.1 (List.findSome?_eq_none_iff.1 h o hos)) x (hk o x hx hm).1
      simp only [Bool.not_eq_true', Bool.not_eq_false, beq_iff_eq] at h1
      split at h1
      · rename_i he; exact .inr ⟨he, m.madeFirst_sound hl hx hm h1⟩
      · rename_i he; exact .inl ⟨he, isBefore_sound h1⟩
    · cases h

theorem makers_lists {writers : List Writer} {nodes : List RawNode} {known : String → List Made} : ∀ x ∈ makers writers nodes known, x.lists = x.entry.wordLists := fun x hx => by
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; rfl
  · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; rfl

theorem Made.named_self (f : String) : (Made.routine f).named f = true := by
  simp only [Made.named, Made.name, GoogleSql.mayName_self, Bool.true_or]

/-- **No entry that defines something is missing among the makers.** The framework makes no difference: dbt functions, operations and hooks are nodes or entries alike.

題名: 作り手の一覧には、成果物のどの要素も、どのノードもあり、ノードが定義する関数と手続きは、どれもその作り手が作るものに数えられる

変数:
* `writers` — 成果物のすべての要素が送る SQL
* `nodes` — プロジェクトのノード
* `known` — 変換が知った、ノードの使うもの -/
theorem makers_cover (writers : List Writer) (nodes : List RawNode) (known : String → List Made) :
    (∀ w ∈ writers, ∃ x ∈ makers writers nodes known, x.entry = w) ∧
    ∀ n ∈ nodes, ∃ x ∈ makers writers nodes known, x.entry.name = n.origin ∧ x.entry.texts = n.ownTexts ∧ (∀ f ∈ n.routines, x.Makes (.routine f)) ∧
      (n.kind.computed = true → x.Makes (.view n.name)) ∧ x.uses = n.usesOf (viewNames nodes) known :=
  ⟨fun w hw => ⟨_, List.mem_append_left _ (List.mem_map_of_mem hw), rfl⟩, fun n hn =>
    ⟨_, List.mem_append_right _ (List.mem_map_of_mem hn), rfl, rfl, fun f hf => .tool hf (fun _ => nofun) (fun _ => nofun) (Made.named_self f), fun hc => .view (by simp [RawNode.maker, hc]), rfl⟩⟩

/-! ## What the reports name -/

/-- 意味: ある要素が動く時の、ノードから見た順。`first` は、どのモデルよりも先（dbt の `on-run-start`）、`ordered` は、ノードより先だが、
アサーションなど、順序だけの依存を通ってだけ決まること、`after` は、ノードよりも後（ノードを待つか、`on-run-end`）、`unknown` は、決まっていないこと。 -/
inductive Turn where
  | first
  | ordered
  | after
  | unknown
  deriving DecidableEq, Repr

/-- **What a node reads through its declared dependencies is part of what is verified.** An entry reached only through an assertion is put before the node, but nothing of it is converted.

意味: `n` が、宣言された依存だけをたどって、名前 `b` のものを待つこと。待つものは、どれも検証の対象の依存閉包に入り、変換される。順序だけの依存（アサーションを通るもの）は、たどらない。 -/
def Reads (nodes : List RawNode) (n : RawNode) (b : String) : Prop := Reached (nodes.map fun m => (m.name, m.declaredDeps)) n.declaredDeps b

/-- 意味: 要素 `x` の、ノード `n` から見た順。`n` の依存閉包に入らないもの（`Reads`）について述べる。`links` は、`waitLinks`。 -/
def turnOf (links : Links) (nodes : List RawNode) (n : RawNode) (x : Writer) : Turn :=
  if x.first then .first else if (links.from (n.declaredDeps ++ n.ordering)).contains x.name then .ordered else
  if x.last || nodes.any (fun m => m.origin == x.name && let b := links.from (m.declaredDeps ++ m.ordering); b.contains n.name || b.contains n.origin) then .after else .unknown

/-- 意味: 使うものを、`n` の依存閉包に入らない要素が作ることについて、外で確認する事実。 -/
def makerPremise (t : Turn) : String :=
  "This node uses the object, itself or through a view it reads or a function it calls, and the named entry of the project, which is not among the nodes that this node depends on, makes, changes or drops an object of this name (compared without regard to letter case). " ++
    match t with
    | .first => "The entry runs before every node. To be confirmed outside Flowtract: what it leaves is the object that was verified (the definition in the dependency closure, or what the external contract states)."
    | .ordered => "The entry runs before this node, which waits for it through an assertion only, so that nothing of it is verified. To be confirmed outside Flowtract: what it leaves is the object that was verified (the definition in the dependency closure, or what the external contract states)."
    | .after => "The entry runs after this node: in a first run the object is not there yet, and in a later run the node uses the one that the run before left. A target whose closure uses the object in this way is refused; make the object before the node and declare the dependency."
    | .unknown => "No declared dependency says which of the two runs first: in a first run the object may not be there, and in a later run it may be the one of an earlier run. A target whose closure uses the object in this way is refused; declare the entry as a dependency of the node."

/-- 意味: ノードの読むか作るテーブルを、プロジェクトの別の要素も書くことについて、外で確認する事実。`input` は、外部の入力テーブルであること。 -/
def writtenPremise (input : Bool) (t : Turn) : String :=
  "The node reads or makes this table, and the named entry of the project, which is not among the nodes that this node depends on, names it in a way that can write, replace or drop it. " ++
    (match t with
    | .first => "The entry runs before every node. "
    | .ordered => "The entry runs before this node, which waits for it through an assertion only, so that nothing of it is verified. "
    | .after => "The entry runs after this node: the node meets what the run before left, and in a first run what was there without the entry, if anything. "
    | .unknown => "No declared dependency says which of the two runs first: the node can meet the rows that an earlier run left, the rows this run writes, or a state between two statements of the entry. ") ++
    (if input then "Flowtract assumes of the rows only what the specification states of the input table. To be confirmed outside Flowtract: these premises hold whenever the node reads the table, whichever of these states it meets, also in the first run"
      else "To be confirmed outside Flowtract: the table has the rows that the nodes of the dependency closure make, whenever a node reads it and at the end of the run") ++
    "; or declare the entry as a dependency, so that it is verified as well."

/-- 意味: することのすべては文字列に無い要素が、使うものを変えうることについて、外で確認する事実。 -/
def hiddenPremise : String :=
  "The named entries of the project, which are not among the nodes that this node depends on, do things that their text does not show (a statement built at run time, the call of a procedure, a program, or no text in the artifact). To be confirmed outside Flowtract: none of them makes, changes, replaces or drops one of the listed objects or tables, whenever this node runs, also in the first run; or declare the dependency and write the statements out."

/-- 意味: 大文字と小文字だけが違う名前のテーブルを、プロジェクトの別のノードが作ることについて、外で確認する事実。 -/
def casePremise : String :=
  "The node reads or makes this table, and another node of the project makes a table whose name differs from it in letter case only. BigQuery takes the two for two tables unless the dataset was created with is_case_insensitive; then they are one table, which both nodes write. To be confirmed outside Flowtract: the dataset tells letter case apart; or give one of the two another name."

/-- 意味: 名前の最後の部分（小文字）から、それを語の終わりに持つ要素と語の並びへの表。どの名前でもありうる語か、データセットを変える文のある並びは、もう一方の一覧に入る。 -/
def mentions (writers : List Writer) : Std.HashMap (List Char) (List (Writer × List Word)) × List (Writer × List Word) :=
  writers.foldl (fun acc x => x.runs.foldl (fun acc t =>
    let ws := wordsOf t
    if ws.any fun w => w.hides || w.is "schema" then (acc.1, (x, ws) :: acc.2) else
      ((Std.HashSet.ofList (ws.filterMap (·.parts.getLast?))).fold (fun m k => m.insert k ((x, ws) :: m.getD k [])) acc.1, acc.2)) acc) ({}, [])

/-- 意味: 使うもののうち、報告に名前を挙げるもの。モデルと、契約が答える関数か手続きと、データセットを書いた名前のもの。GoogleSQL の名前空間の関数（`NET.HOST` など）と、ビューは除く。 -/
def Made.told : Made → Bool
  | .model _ => true
  | .answered f => !builtIn f
  | .view _ => false
  | .routine f => match GoogleSql.routineParts f with
    | [_] => false
    | [d, _] => !["net", "keys", "hll_count", "kll_quantiles", "aead", "obj", "safe", "ml", "ai"].contains d
    | _ => true

/-- 意味: することのすべては文字列に無い要素 `entries` を、ノード `n` の使うもの `os` とテーブル `ts` とともに挙げる警告。 -/
def hiddenWarning (n : RawNode) (ts : List String) (os : List Made) (entries : List String) : Warning :=
  { code := "object_perhaps_made_elsewhere"
    subject := n.name ++ ": " ++ ", ".intercalate (ts.map ("the table or view " ++ ·) ++ (os.filter Made.told).map (·.shown)) ++ "; perhaps made, changed or dropped by " ++ ", ".intercalate entries
    confirm := hiddenPremise, node := n.name }

/-- 意味: `entries` があるときの `hiddenWarning`。 -/
def hiddenNote (n : RawNode) (ts : List String) (os : List Made) (entries : List String) : List Warning := if entries.isEmpty then [] else [hiddenWarning n ts os entries]

/-- 意味: ノード `n` の使う `o` を、依存閉包に入らない要素 `name` が、順 `t` で作るか、変えるか、消しうることの警告。 -/
def madeWarning (n : RawNode) (o : Made) (name : String) (t : Turn) : Warning :=
  { code := "object_made_elsewhere", subject := n.name ++ ": " ++ o.shown ++ ", made by " ++ name, confirm := makerPremise t, node := n.name }

/-- 意味: 要素 `ws` のうち、ノード `n` 自身のものでも、`n` の待つもの `before` でもないもの。名前ごとに 1 つ。 -/
def strangers (before : Std.HashSet String) (n : RawNode) (ws : List Writer) : List Writer :=
  (ws.filter fun x => x.name != n.origin && !before.contains x.name).foldl (fun acc x => if acc.any (·.name == x.name) then acc else acc ++ [x]) []

theorem mem_strangers {before : Std.HashSet String} {n : RawNode} {ws : List Writer} {x : Writer} (hx : x ∈ ws) (ho : x.name ≠ n.origin) (hb : before.contains x.name = false) :
    ∃ y ∈ strangers before n ws, y.name = x.name := by
  have key : ∀ (l acc : List Writer), ((∃ y ∈ acc, y.name = x.name) ∨ ∃ y ∈ l, y.name = x.name) →
      ∃ y ∈ l.foldl (fun acc x => if acc.any (·.name == x.name) then acc else acc ++ [x]) acc, y.name = x.name := by
    intro l
    induction l with
    | nil => intro acc h; simpa using h
    | cons z l ih =>
      intro acc h
      refine ih _ ?_
      rcases h with ⟨y, hy, e⟩ | ⟨y, hy, e⟩
      · refine .inl ⟨y, ?_, e⟩
        dsimp only
        split
        · exact hy
        · exact List.mem_append_left _ hy
      rcases List.mem_cons.1 hy with rfl | hy
      · left
        dsimp only
        split
        · rename_i h
          obtain ⟨v, hv, h⟩ := List.any_eq_true.1 h
          exact ⟨v, hv, (beq_iff_eq.1 h).trans e⟩
        · exact ⟨y, by simp, e⟩
      · exact .inr ⟨y, hy, e⟩
  exact key _ [] (.inr ⟨x, List.mem_filter.2 ⟨hx, by simp [ho, hb]⟩, rfl⟩)

/-- 意味: ノードの使うものと、読むか作るテーブルを、依存閉包に入らない要素のどれが作るか書くかについての、警告。`sources` は、外部の入力テーブルの名前。 -/
def makerWarnings (writers : List Writer) (sources : List String) (nodes : List RawNode) : List Warning :=
  let views := viewNames nodes
  let users := nodes.map fun n => (n, n.usesOf views fun _ => [])
  let ms := makers writers nodes
  let made := indexOf ms (Std.HashSet.ofList (users.flatMap (·.2) ++ ms.flatMap (·.uses))).toList
  let unclear := writers.filter (·.unclear)
  let inputs := Std.HashSet.ofList sources
  let index := mentions writers
  let tables := (Std.HashSet.ofList (users.flatMap fun u => u.1.name :: u.1.declaredDeps)).toList
  let written := Std.HashMap.ofList (tables.map fun t =>
    let last := ((Word.name t).parts.getLast?.getD [])
    let own := nodes.filterMap fun n => if n.name == t then some n.origin else none
    (t, ((index.1.getD last [] ++ (if last.contains '-' then index.1.getD (last.takeWhile (· != '-')) [] else []) ++ index.2).filter fun x => !own.contains x.1.name && writesIn t x.2).map (·.1)))
  let waits := waitLinks nodes
  let reads := readLinks nodes
  let folded := (nodes.map (·.name)).foldl (fun (m : Std.HashMap String (List String)) x => m.insert x.toLower (x :: m.getD x.toLower [])) {}
  users.flatMap fun (n, os) =>
    let before := reads.from n.declaredDeps
    let used := usedOf made os
    let ts := ((n.name :: n.declaredDeps).filter fun t => !n.beside.contains t).eraseDups
    hiddenNote n ts used ((strangers before n unclear).map (·.name)) ++
    ((used.flatMap fun o => (strangers before n ((made.of o).map (·.entry))).map fun x => madeWarning n o x.name (turnOf waits nodes n x)) ++
      (((n.name :: n.declaredDeps).eraseDups.flatMap fun t => ((folded.getD t.toLower []).filter (· != t)).eraseDups.map fun x =>
        ({ code := "table_name_differs_in_case", subject := t ++ ", used by " ++ n.name ++ ", and " ++ x, confirm := casePremise, node := n.name } : Warning)) ++
      ts.flatMap fun t => (strangers before n (written.getD t [])).map fun x =>
        { code := "table_written_elsewhere", subject := t ++ ", used by " ++ n.name ++ ", written by " ++ x.name, confirm := writtenPremise (inputs.contains t) (turnOf waits nodes n x), node := n.name }))

/-- **Whatever entry of the project can make, change or drop what a node uses is named, unless it is verified with the node.** It makes no difference whether it is an operation, a hook before or after all
models, the hook of a model or a function of dbt, whether it creates or drops, whether the node uses the object itself or through a view or a function, and when the entry runs. An entry whose doings are not
all seen in its text is named as well; its warning carries everything the node uses and prints what `Made.told` lets through.

題名: プロジェクトの作り手のうち、ノードが依存先として読まないものは、ノードの使うことになりうるものを作りうるなら、警告がそのものと作り手を挙げ、することのすべては文字列に無いなら、警告が作り手を挙げ、使うことになりうるもののすべてを持つ

「使うことになりうるもの」（`Uses`）は、使う関数の本体や、読むビューが、また使うものを含む。「作りうる」（`Maker.Makes`）は、文の種類によらない。

述べていないこと: 2 つ目の警告の文に書く名前は、持つもののうち `Made.told` を満たすものだけである。ビューと、データセットの書かれていない関数の名前と、GoogleSQL の名前空間（`NET`、`ML` など）と同じ名前のデータセットの、2 つの部分だけの名前は、書かない。
また、警告は、SQL の字面が挙げる名前（`usesOfTexts`）について述べる。断るかどうかも、同じ一覧で決める（`Translate.makers_ordered`）。

変数:
* `writers` — 成果物のすべての要素が送る SQL
* `sources` — 外部の入力テーブルの名前
* `nodes` — プロジェクトのノード
* `n` — 使うノード
* `x` — 作り手。例: `DROP FUNCTION p.ds.fn1` を送る `on-run-end` のフック
* `o` — 使うことになりうるもの。例: 関数 `p.ds.fn1` -/
theorem makers_told (writers : List Writer) (sources : List String) {nodes : List RawNode} {n : RawNode} (hn : n ∈ nodes) {x : Maker} (hx : x ∈ makers writers nodes)
    (ho : x.entry.name ≠ n.origin) (hb : ¬Reads nodes n x.entry.name) :
    (∀ o, Uses (makers writers nodes) (n.usesOf (viewNames nodes) fun _ => []) o → x.Makes o → ∃ t, madeWarning n o x.entry.name t ∈ makerWarnings writers sources nodes) ∧
    (x.entry ∈ writers → x.entry.unclear = true → ∃ ts os es, hiddenWarning n ts os es ∈ makerWarnings writers sources nodes ∧ x.entry.name ∈ es ∧
      ts = ((n.name :: n.declaredDeps).filter fun t => !n.beside.contains t).eraseDups ∧ ∀ o, Uses (makers writers nodes) (n.usesOf (viewNames nodes) fun _ => []) o → o ∈ os) := by
  have hu := List.mem_map_of_mem (f := fun n : RawNode => (n, n.usesOf (viewNames nodes) fun _ => [])) hn
  have hb : ((readLinks nodes).from n.declaredDeps).contains x.entry.name = false := by
    rw [← Bool.not_eq_true, Std.HashSet.contains_iff_mem]; exact fun h => hb (from_reached h)
  constructor
  · intro o hs hm
    unfold makerWarnings
    obtain ⟨y, hy, e⟩ := mem_strangers (n := n) (before := (readLinks nodes).from n.declaredDeps) (List.mem_map_of_mem (f := Maker.entry) (Index.mem_of
      (indexOf (makers writers nodes) (Std.HashSet.ofList ((nodes.map fun n : RawNode => (n, n.usesOf (viewNames nodes) fun _ => [])).flatMap (·.2) ++ (makers writers nodes).flatMap (·.uses))).toList) makers_lists hx hm)) ho hb
    exact ⟨turnOf (waitLinks nodes) nodes n y, List.mem_flatMap.2 ⟨_, hu, List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨o, mem_usedOf _ makers_lists hs, List.mem_map.2 ⟨y, hy, by rw [e]⟩⟩))⟩⟩
  · intro hw hc
    obtain ⟨y, hy, e⟩ := mem_strangers (n := n) (before := (readLinks nodes).from n.declaredDeps) (List.mem_filter.2 ⟨hw, hc⟩) ho hb
    have he : x.entry.name ∈ (strangers ((readLinks nodes).from n.declaredDeps) n (writers.filter (·.unclear))).map (·.name) := List.mem_map.2 ⟨y, hy, e⟩
    have note : ∀ {es : List String}, x.entry.name ∈ es → ∀ ts os, hiddenWarning n ts os es ∈ hiddenNote n ts os es := fun {es} he ts os => by
      rw [hiddenNote, ite_eq_right (by rw [List.isEmpty_iff]; exact List.ne_nil_of_mem he)]
      exact List.mem_singleton.2 rfl
    unfold makerWarnings
    exact ⟨_, _, _, List.mem_flatMap.2 ⟨_, hu, List.mem_append_left _ (note he _ _)⟩, he, rfl, fun o hs => mem_usedOf _ makers_lists hs⟩

end Flowtract.Adapter
