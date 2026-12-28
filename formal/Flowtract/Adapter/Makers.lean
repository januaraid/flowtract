import Flowtract.Adapter.Logs
import Flowtract.Adapter.Past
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

**A node that makes the object itself** has no name before it: there the order of its statements decides. What a statement uses is then taken from the answer of the analyzer and never from the text, whose
forms of a call are many (`(x).(f)()`), together with what the statements before it surely made (`Index.ownLate?`; `GoogleSql.Tree.Scope.met`).

**That an entry can make an object does not say that this run made it.** A table that is updated has several kinds of run, and one of them can make the object while another does not. So in every kind of run
that uses the object it has to be made before the use, and an entry that runs before the node has to make it in every kind of its own runs (`Provides`).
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
  let texts := withImmediate immediateDepth texts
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

/-- 意味: `FUNCTION` か `PROCEDURE` の後に書かれた名前の、最後の部分（小文字）。要素がツールに定義させるものも含む。名前を読めない所があるか、データセットを消すか戻す文があれば「なし」（どの名前でもありうる）。 -/
def routineEnds (xs : List Writer) : Option (Std.HashSet String) := do
  let named ← (xs.flatMap (·.wordLists)).mapM fun ws => if anyPlace (fun before w _ => w.is "schema" && !before.head?.any fun v => ["create", "alter", "on"].any (v.is ·)) [] ws then none else (suffixes ws).mapM fun
    | w :: r => if w.is "function" || w.is "procedure" then
        match pathAt (pastIf r) with
        | some (n, _) => if GoogleSql.hidden (GoogleSql.routineParts n) then none else some [n]
        | none => some []
      else some []
    | [] => some []
  some (Std.HashSet.ofList ((named.flatten.flatten ++ xs.flatMap (·.defines)).filterMap fun n => (GoogleSql.routineParts n).getLast?))

/-- 意味: 語の並びの、名前が始まりうるそれぞれの場所から後の部分。`.` のすぐ後の語は、前から続く名前の途中なので除く（`p.d.f` の中の `d.f` は、別の名前ではない）。`dot` は、すぐ前の語が `.` かどうか。 -/
def nameStarts : (dot : Bool) → List Word → List (List Word)
  | _, [] => []
  | dot, w :: ws => (if dot then [] else [w :: ws]) ++ nameStarts (w == .sign '.') ws

/-- 意味: SQL の文字列のどこかに書かれた、2 つ以上の部分から成る名前のすべて。使う形（`f(x)`、`(x).(f)()`、列）は問わない。 -/
def dottedIn (text : String) : List String := ((nameStarts false (wordsOf text)).filterMap fun ws => (pathAt ws).bind fun (n, _) => if 1 < (GoogleSql.routineParts n).length then some n else none).eraseDups

/-- **In a text that is not converted, every place of a name may be a call.** A call has several forms (`f(x)`, `(x).(f)()`), and only the analyzer knows all of them. So a name of two parts or more
counts wherever it stands, if its end is the end of a name the project makes a function or a procedure of (`ends`). A table of this name counts too: a refusal too many, never one too few.

意味: 要素の文のどこかに書かれた名前のうち、プロジェクトの作る関数か手続きを指しうるもの。1 つの部分だけの名前は、文がデータセットを決めうるときだけ。 -/
def Writer.mayCall (ends : Option (Std.HashSet String)) (x : Writer) : List Made :=
  if ends.any (·.isEmpty) then [] else
    let texts := withImmediate immediateDepth (x.texts ++ x.bodies)
    let alone := setsDataset texts
    (texts.flatMap fun t => (nameStarts false (wordsOf t)).filterMap fun ws => (pathAt ws).bind fun (n, _) =>
      let ps := GoogleSql.routineParts n
      if ends.all (fun e => ps.getLast?.any e.contains) || GoogleSql.hidden ps then (if 1 < ps.length then some (.routine n) else if alone then some (.answered n) else none) else none).eraseDups

/-- 意味: プロジェクトの要素とノードについての `routineEnds`。 -/
def madeEnds (writers : List Writer) (nodes : List RawNode) : Option (Std.HashSet String) := routineEnds (writers ++ nodes.map fun n => { name := n.origin, texts := n.ownTexts, defines := n.routines })

/-- 意味: ノードの使うもののうち、警告のために成果物の文字列から分かるもの。字面の挙げるもの、文のどこかに書かれた、プロジェクトの作る関数の名前（`Writer.mayCall`。呼び出しの書き方を問わない）、読むビュー。 -/
def RawNode.usesShown (writers : List Writer) (nodes : List RawNode) (n : RawNode) : List Made :=
  n.usesOf (viewNames nodes) fun _ => Writer.mayCall (madeEnds writers nodes) { name := n.origin, texts := n.runs.sqls.map (·.2) ++ n.callers }

/-- **Every entry and every node, whatever the framework.** A node counts beside its entry, so a routine that a node defines has a maker also where the list of the entries does not show it (`makers_cover`).

意味: プロジェクトの作り手のすべて。成果物のすべての要素と、すべてのノード。`known` は、ノードの名前ごとの、変換が知った使うもの（文の答えが挙げる関数など）。要素の使うものには、文のどこかに書かれた、プロジェクトの作る関数の名前も数える（`Writer.mayCall`）。 -/
def makers (writers : List Writer) (nodes : List RawNode) (known : String → List Made := fun _ => []) : List Maker :=
  let views := viewNames nodes
  let first := Std.HashSet.ofList ((writers.filter (·.first)).map (·.name))
  let ends := madeEnds writers nodes
  writers.map (fun x => { entry := x, lists := x.wordLists, uses := x.uses ++ x.mayCall ends }) ++ nodes.map (·.maker views known first)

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

theorem Uses.mono {ms : List Maker} {own own' : List Made} (h : ∀ p ∈ own, p ∈ own') {o : Made} (ho : Uses ms own o) : Uses ms own' o := by
  induction ho with
  | own h1 => exact .own (h _ h1)
  | through _ hx hm hp ih => exact .through ih hx hm hp

/-- **An edge that only puts a modelled content behind its table is no waiting.** The node of what an unordered reader finds in `t` (`t (seen by r)`) depends on `t` in the model, and `t` may end after `r` in a run
(`awaited`). Whoever reads the edge as an order would take what the maker of `t` makes for something that is there before `r`.

意味: ノードが、実行で、読むために待つものの名前。宣言された依存から、順序の決まっていない読み取りの見る内容を表すノードの、もとのテーブルへの依存を除いたもの。 -/
def RawNode.waitsFor (n : RawNode) : List String := awaited n.name n.declaredDeps

/-- 意味: ノードが、実行で待つものの名前。読むために待つもの（`RawNode.waitsFor`）と、順序だけの依存。 -/
def RawNode.behind (n : RawNode) : List String := n.waitsFor ++ n.ordering

/-- 意味: `a` が、宣言された依存（順序だけのものを含む）をたどって、`b` を待つこと。 -/
inductive WaitsOn (nodes : List RawNode) : String → String → Prop
  | direct {n : RawNode} {b : String} : n ∈ nodes → b ∈ n.behind → WaitsOn nodes n.name b
  | through {a b c : String} : WaitsOn nodes a b → WaitsOn nodes b c → WaitsOn nodes a c

/-- 意味: 作り手 `x` が、ノード `n` よりも先に終わること。`x` がどのモデルよりも先に動く（dbt の `on-run-start`）か、`n` が `x` を待つこと。`n` 自身の文については、何も言わない（`Index.ownLate?`）。無効にされた要素への依存は、
ノードが無いので、その先へはたどらない。 -/
def Before (nodes : List RawNode) (n : RawNode) (x : Maker) : Prop :=
  x.entry.first = true ∨ x.entry.name ∈ n.behind ∨ ∃ d ∈ n.behind, WaitsOn nodes d x.entry.name

/-! ## The statements of one node, in the order it sends them

A node can make an object itself and use it. Then the names of the nodes say nothing, and the places of the statements decide. The places are those of `RawNode.runs`, for every kind of run. -/

/-- 意味: SQL の文字列の文を、送る順に並べたもの。1 つの要素は、1 つの文と、その中の、定数だけから作る `EXECUTE IMMEDIATE` の文（`keyStatements`）の、語の並び。 -/
def sentAt (t : String) : List (List (List Word)) := (keyStatements immediateDepth t).map (·.2)

/-- **The body of a procedure runs when it is called.** Its statements get a second place, after all others, because the place of the call is not looked for.

意味: 文の並びのうち、手続きの本体の中の文（`bodyStatements`）。手続きを作る文は、`BEGIN` から残す。`d` は、いま居る本体の、開いたままの数で、0 なら本体の外。 -/
def bodiesIn (d : Nat) (gs : List (List (List Word))) : List (List (List Word)) := bodyStatements id (·.map (·.dropWhile (!·.is "begin"))) d gs

/-- The second procedure and the function stand outside the bodies; a condition and a CASE end nothing. -/
example : (bodiesIn 0 (sentAt "create procedure d.p() begin if a then select case when b then 1 end; end if; select 2; end; create function d.f() as (1); create procedure d.q() begin select 3; end; call d.p()")).map
    (fun g => (g.headD []).head?) = ["begin", "end", "select", "end", "begin", "end"].map (some ∘ Word.word) := by decide +kernel

/-- **The one way from texts to statements.** Nodes, hooks and every other entry go through it, so that no text of several statements counts as one.

意味: 送る SQL の文字列の並びの文を、送る順に並べたもの（`sentAt`）。手続きの本体の文は、書かれた所のほかに、すべての文の後にも置く（`bodiesIn`）。 -/
def sentStatements (texts : List String) : List (List (List Word)) := texts.flatMap sentAt ++ texts.flatMap fun t => bodiesIn 0 (sentAt t)

/-- 意味: ノードが、1 つの種類の実行で送る SQL の文字列を、送る順に並べたもの。本体の文の場所には、増分更新なら更新の文の前の `sql_header`（`RawNode.updateHeader`）と、作者の書いたものでその種類の実行の文に入るもの（`RawNode.writtenOn`）を置く。
`on-run-start` のフックのように、書かれた文をそのまま送るノードでは、それが文の並びである。ほかの操作の定義（`Role.library`）は、このノードの文ではないので、除く。 -/
def RawNode.textsOn (n : RawNode) (path : RunPath) : List String := (n.runs.on path).flatten.flatMap fun
  | .main => (match path with | .incremental => n.updateHeader | .create | .refresh => []) ++ n.writtenOn path
  | .sql r s => if r = .library then [] else [s]

/-- 意味: ノードが、1 つの種類の実行で送る文を、送る順に並べたもの。 -/
def RawNode.sends (n : RawNode) (path : RunPath) : List (List (List Word)) := sentStatements (n.textsOn path)

/-- 意味: 語の並び `ws` のどこかで、`o` を作るか、変えるか、消しうること。`o` を名指すか、`o` のデータセットを中のものごと変えうること。 -/
def MadeIn (o : Made) (ws : List Word) : Prop := NamedIn o ws ∨ ∃ a w b, ws = a ++ w :: b ∧ (∀ v, o ≠ .view v) ∧ mayChangeAll o.dataset a.reverse w b = true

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

/-- **After a closed block the next statement runs, whatever the block did**, unless a statement of it ends the script. A block that LEAVE, BREAK or CONTINUE can leave stands around it and is closed too.

意味: 文が、スクリプトを終わらせる `RETURN` か、失敗を受け止める `EXCEPTION` を含みうること。`.` の後の語は、名前である。 -/
def mayTurn (g : List (List Word)) : Bool := g.any (anyPlace (fun before w _ => (w.is "return" || w.is "exception") && before.head? != some (.sign '.')) [])

/-- 意味: 深さ `d` の所の文 `g` の後の、開いたままの部分の数（`openBlocks`）。0 なら、分岐、繰り返し、`BEGIN`、手続きの本体の、どの外でもある。 -/
def depthStep (d : Nat) (g : List (List Word)) : Nat := openBlocks d none (g.headD [])

/-- 意味: 文の並びの後の、開いたままの部分の数。 -/
def blockDepth (l : List (List (List Word))) : Nat := l.foldl depthStep 0

/-- A closed IF counts as passed; what stands inside one, behind a RETURN or in the body of a procedure, does not. -/
example : (["declare a int64; if a = 1 then set a = if(a > 1, 2, 3); end if", "begin select case when a then 1 end", "if a then select 1", "create procedure d.p() begin select 1"].map fun t =>
    blockDepth (sentAt t)) = [0, 1, 1, 1] := by decide +kernel

/-- 意味: 文の並び `l` の後に、`o` が、そこで作られたものとして在ること。`o` を作る文が、分岐、繰り返し、`BEGIN`、手続きの本体の外にあり（前のものは閉じている）、その前に、スクリプトを終わらせうる文が無く、その後に、`o` を作るか、変えるか、消しうる文が無い。 -/
def Settled (o : Made) (l : List (List (List Word))) : Prop :=
  ∃ c g d, l = c ++ g :: d ∧ makesSurely o g = true ∧ (∀ k ∈ c, mayTurn k = false) ∧ blockDepth c = 0 ∧ ∀ k ∈ d, ∀ ws ∈ k, ¬MadeIn o ws

/-- 意味: 名前 `o` のものを、ノードが、どの種類の実行でも作ること。ツールが定義するもの（dbt の `functions`）か、作成、全件更新、増分更新のそれぞれで送る文の後に、`Settled` であるもの。 -/
def RawNode.Leaves (n : RawNode) (o : Made) : Prop := (∃ f ∈ n.defined, o.spelt f = true) ∨ ∀ path, Settled o (n.sends path)

/-- 意味: 要素の送る文を、送る順に並べたもの。 -/
def Writer.sends (x : Writer) : List (List (List Word)) := sentStatements x.texts

/-- **A maker that ends before the node has made the object in this run.** Which kind of run of the maker goes with which kind of run of the user is not known, so every kind counts.

意味: 先に終わる作り手 `x` が、どの種類の実行でも `o` を作ること。ビューは、そのノードがいつも作る。どのモデルよりも先に動く要素（`on-run-start`）で、ノードとしては無いものは、どの実行でも同じ文を送るので、その文による。 -/
def Provides (nodes : List RawNode) (x : Maker) (o : Made) : Prop :=
  (∃ v, o = .view v) ∨ ((∃ k ∈ nodes, k.origin = x.entry.name) ∧ ∀ k ∈ nodes, k.origin = x.entry.name → k.Leaves o) ∨
    (x.entry.first = true ∧ (∀ k ∈ nodes, k.origin ≠ x.entry.name) ∧ Settled o x.entry.sends)

/-- 意味: 名前の並び `made` の、確かに作られた関数と手続きに、`o` があること。モデルとビューは、この並びには無い。 -/
def Made.among (o : Made) (made : List String) : Bool := match o with
  | .routine _ | .answered _ => made.any o.spelt
  | .model _ | .view _ => false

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

/-- 意味: プロジェクトのノードが、宣言された依存（順序だけのものを含む）で待つものの表（`RawNode.behind`）。 -/
def waitLinks (nodes : List RawNode) : Links := linksOf (nodes.map fun n => (n.name, n.behind))

/-- 意味: プロジェクトのノードが、宣言された依存で読むために待つものの表（`RawNode.waitsFor`）。順序だけの依存（アサーションを通るもの）は、入らない。 -/
def readLinks (nodes : List RawNode) : Links := linksOf (nodes.map fun n => (n.name, n.waitsFor))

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

theorem waits_reached {nodes : List RawNode} {start : List String} {b : String} (h : Reached (nodes.map fun n => (n.name, n.behind)) start b) : b ∈ start ∨ ∃ d ∈ start, WaitsOn nodes d b := by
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

theorem isBefore_sound {nodes : List RawNode} {n : RawNode} {x : Maker} (h : isBefore ((waitLinks nodes).from (n.behind)) x = true) : Before nodes n x := by
  simp only [isBefore, Bool.or_eq_true, Std.HashSet.contains_iff_mem] at h
  rcases h with h | h
  · exact .inl h
  · exact .inr (waits_reached (from_reached h))

/-- 意味: 使われるものごとの、それを作りうる作り手のすべて。 -/
abbrev Index (ms : List Maker) := Std.DHashMap Made fun o => { l : List Maker // l = ms.filter (·.makes o) }

/-! ### The table of makers

Whether a maker can make an object is asked of every text of the maker. So the makers are first sorted by the last part of the names they can make (`Maker.keys`), and only those with the key of the
object are asked. That none is lost is `lookIn`, whose answer carries the proof. -/

/-- 意味: 作るものを探す鍵。ビューは、名前。ほかは、名前の最後の部分（小文字）。`Bool` は、ビューかどうか。 -/
def Made.key : Made → Bool × String
  | .view v => (true, v)
  | o => (false, (GoogleSql.routineParts o.name).getLast?.getD "")

/-- 意味: 書かれた名前 `n` の指しうるものの鍵。`none` は、どれでもありうること。 -/
def keyOfName (n : String) : Option (List (Bool × String)) :=
  let ps := GoogleSql.routineParts n
  if GoogleSql.hidden ps then none else some [(false, ps.getLast?.getD "")]

/-- 意味: 2 か所の鍵を合わせたもの。 -/
def bothKeys : Option (List (Bool × String)) → Option (List (Bool × String)) → Option (List (Bool × String))
  | some a, some b => some (a ++ b)
  | _, _ => none

/-- 意味: 前の語 `before` と後の語 `after` に挟まれた語 `w` の所で作りうるものの鍵（`makesAt`、`mayChangeAll`）。 -/
def keysAt (before : List Word) (w : Word) (after : List Word) : Option (List (Bool × String)) :=
  if w.is "schema" && !before.head?.any fun v => ["create", "alter", "on"].any (v.is ·) then none
  else if (w.is "model" || w.is "function" || w.is "procedure") && !onlyUsed before then match pathAt (pastIf after) with
    | some (n, _) => keyOfName n
    | none => if notName after then some [] else none
  else some []

/-- 意味: 語の並びのどこかで作りうるものの鍵。`before` は、並びの前の語（近い順）。 -/
def keysOf : (before : List Word) → List Word → Option (List (Bool × String))
  | _, [] => some []
  | before, w :: ws => bothKeys (keysAt before w ws) (keysOf (w :: before) ws)

/-- 意味: 作り手が作りうるものの鍵。`none` は、どれでもありうること。 -/
def Maker.keys (x : Maker) : Option (List (Bool × String)) :=
  bothKeys (some (x.view.toList.map (true, ·))) (bothKeys (x.entry.defines.foldr (fun f => bothKeys (keyOfName f)) (some [])) (x.lists.foldr (fun ws => bothKeys (keysOf [] ws)) (some [])))

theorem bothKeys_left {a b : Option (List (Bool × String))} {k : Bool × String} (h : a.all (·.contains k) = true) : (bothKeys a b).all (·.contains k) = true := by
  cases a <;> cases b <;> simp_all [bothKeys]

theorem bothKeys_right {a b : Option (List (Bool × String))} {k : Bool × String} (h : b.all (·.contains k) = true) : (bothKeys a b).all (·.contains k) = true := by
  cases a <;> cases b <;> simp_all [bothKeys]

theorem foldKeys {α : Type} {f : α → Option (List (Bool × String))} {k : Bool × String} {l : List α} {x : α} (hx : x ∈ l) (h : (f x).all (·.contains k) = true) :
    (l.foldr (fun x => bothKeys (f x)) (some [])).all (·.contains k) = true := by
  induction l with
  | nil => cases hx
  | cons y l ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact bothKeys_left h
    · exact bothKeys_right (ih hx)

theorem named_key {o : Made} {n : String} (hv : ∀ v, o ≠ .view v) (ho : GoogleSql.hidden (GoogleSql.routineParts o.name) = false) (h : o.named n = true) : (keyOfName n).all (·.contains o.key) = true := by
  have hk : o.key = (false, (GoogleSql.routineParts o.name).getLast?.getD "") := by cases o <;> first | rfl | exact absurd rfl (hv _)
  unfold keyOfName
  dsimp only
  split
  · rfl
  · rename_i hn
    have hl : (GoogleSql.routineParts n).getLast? = (GoogleSql.routineParts o.name).getLast? := by
      simp only [Bool.not_eq_true] at hn
      simp only [Made.named, GoogleSql.mayName, GoogleSql.mayParts, GoogleSql.hiddenName, ho, hn, Bool.or_eq_true, Bool.and_eq_true, Bool.false_and, beq_iff_eq, Bool.false_eq_true, ite_false, false_or] at h
      rcases h with h | ⟨-, h⟩
      · unfold GoogleSql.sameParts at h
        split at h <;> simp_all
      · exact h
    simp [hk, hl]

theorem keysOf_any {f : List Word → Word → List Word → Bool} {k : Bool × String} (hf : ∀ b w a, f b w a = true → (keysAt b w a).all (·.contains k) = true) :
    ∀ {ws before : List Word}, anyPlace f before ws = true → (keysOf before ws).all (·.contains k) = true
  | [], _, h => by cases h
  | w :: ws, before, h => by
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact bothKeys_left (hf _ _ _ h)
    · exact bothKeys_right (keysOf_any hf h)

theorem Maker.makes_key {x : Maker} {o : Made} (ho : (∃ v, o = .view v) ∨ GoogleSql.hidden (GoogleSql.routineParts o.name) = false) (h : x.makes o = true) : x.keys.all (·.contains o.key) = true := by
  by_cases hv : ∃ v, o = .view v
  · obtain ⟨v, rfl⟩ := hv
    have h : x.view = some v := by simpa [Maker.makes] using h
    exact bothKeys_left (by simp [h, Made.key])
  · have ho := ho.resolve_left hv
    have hv : ∀ v, o ≠ .view v := fun v e => hv ⟨v, e⟩
    have h : x.entry.definesIt o = true ∨ x.lists.any (makesIn o) = true := by
      cases o <;> first | exact absurd rfl (hv _) | exact Bool.or_eq_true_iff.1 h
    refine bothKeys_right ?_
    rcases h with h | h
    · have : ∃ f ∈ x.entry.defines, o.named f = true := by cases o <;> simp_all [Writer.definesIt]
      obtain ⟨f, hf, hn⟩ := this
      exact bothKeys_left (foldKeys hf (named_key hv ho hn))
    · obtain ⟨ws, hw, h⟩ := List.any_eq_true.1 h
      refine bothKeys_right (foldKeys hw (keysOf_any (fun b w a h => ?_) h))
      unfold keysAt
      split
      · rfl
      · rename_i hs
        rcases Bool.or_eq_true_iff.1 h with h | h
        · simp only [makesAt, Bool.and_eq_true] at h
          have hw : (w.is "model" || w.is "function" || w.is "procedure") = true := by
            have := h.1.1
            cases o <;> simp only [Made.word, Bool.or_eq_true, Bool.false_eq_true] at this ⊢
            · exact .inl (.inl this)
            all_goals exact this.elim (fun h => .inl (.inr h)) .inr
          rw [hw, h.1.2]
          have h := h.2
          simp only [Bool.and_self, ite_true]
          split at h
          · exact named_key hv ho h
          · rw [Bool.not_eq_true'] at h; simp [h]
        · refine absurd ?_ hs
          simp only [mayChangeAll, Bool.and_eq_true] at h
          rw [h.1.1]
          have h := h.1.2
          cases b <;> simp_all

/-- 意味: `o` を作りうる作り手のすべて。鍵の表 `g` から引く。`o` の名前の値が分からなければ、すべての作り手を調べる。 -/
def lookIn {ms : List Maker} (g : { g : Assess.Lookup.Grouped (Bool × String) Maker // g = Assess.Lookup.grouped Maker.keys ms }) (o : Made) : { l : List Maker // l = ms.filter (·.makes o) } :=
  if h : ((match o with | .view _ => true | _ => false) || !GoogleSql.hidden (GoogleSql.routineParts o.name)) = true then
    ⟨(g.1.find o.key).filter (·.makes o), by
      rw [g.2, Assess.Lookup.grouped_find, List.filter_filter]
      refine List.filter_congr fun x _ => ?_
      cases hm : x.makes o with
      | false => rfl
      | true => rw [Maker.makes_key (by cases o <;> simp_all) hm]; rfl⟩
  else ⟨ms.filter (·.makes o), rfl⟩

/-- 意味: 使われるもの `os` について、作り手を 1 度だけ探した表。 -/
def indexOf (ms : List Maker) (os : List Made) : Index ms :=
  let g : { g // g = Assess.Lookup.grouped Maker.keys ms } := ⟨_, rfl⟩
  os.foldl (fun m o => if m.contains o then m else m.insert o (lookIn g o)) {}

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

/-- 意味: `front` と、それを作りうる作り手（`look`）が使うもののうち、残すもの（`keep`）で、`seen` にまだ無いものを、増えなくなるまで加えたもの。どれも 1 度だけ開く。`fuel` は段数。 -/
def openUses (look : Made → List Maker) (keep : Made → Bool) : (fuel : Nat) → (seen : Std.HashSet Made) → (front : List Made) → List Made
  | 0, _, front => front
  | _ + 1, _, [] => []
  | fuel + 1, seen, front =>
    let next := (front.flatMap fun o => (look o).flatMap fun x => x.uses.filter keep).foldl (fun s p => if s.1.contains p then s else (s.1.insert p, p :: s.2)) (seen, [])
    front ++ openUses look keep fuel next.1 next.2.reverse

/-- 意味: 使うもの `os` に、それを作りうる作り手（`look`）が使うもののうち、残すもの（`keep`。プロジェクトの作るもの）を、増えなくなるまで加えたもの（`openUses`）。`fuel` は段数。 -/
def allUses (look : Made → List Maker) (keep : Made → Bool) (fuel : Nat) (os : List Made) : List Made := openUses look keep fuel (Std.HashSet.ofList os) (Assess.Lookup.once os)

/-- 意味: 使うもの `os` が、作り手（`look`）の使うものを、すべて含むこと。残さないものは除く。 -/
def closedUses (look : Made → List Maker) (keep : Made → Bool) (os : List Made) : Bool :=
  let set := Std.HashSet.ofList os
  os.all fun o => (look o).all fun x => x.uses.all fun p => !keep p || set.contains p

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
  let set := Std.HashSet.ofList os
  let os := if closedUses m.of m.has os && own.all set.contains then os else own ++ ms.flatMap (·.uses)
  Assess.Lookup.once (os ++ os.flatMap fun o => (m.of o).flatMap (·.uses))

theorem Index.mem_of {ms : List Maker} (m : Index ms) (hl : ∀ x ∈ ms, x.lists = x.entry.wordLists) {o : Made} {x : Maker} (hx : x ∈ ms) (hm : x.Makes o) : x ∈ m.of o := by
  rw [m.of_eq]; exact List.mem_filter.2 ⟨hx, Maker.makes_of (hl _ hx) hm⟩

theorem Index.has_of {ms : List Maker} (m : Index ms) (hl : ∀ x ∈ ms, x.lists = x.entry.wordLists) {o : Made} {x : Maker} (hx : x ∈ ms) (hm : x.Makes o) : m.has o = true := by
  rw [Index.has, Bool.not_eq_true', List.isEmpty_eq_false_iff]; exact List.ne_nil_of_mem (m.mem_of hl hx hm)

theorem mem_usedOf {ms : List Maker} (m : Index ms) (hl : ∀ x ∈ ms, x.lists = x.entry.wordLists) {own : List Made} {o : Made} (ho : Uses ms own o) : o ∈ usedOf m own := by
  unfold usedOf
  dsimp only
  generalize ho' : (if (closedUses m.of m.has (allUses m.of m.has (ms.length + 1) own) && own.all (Std.HashSet.ofList (allUses m.of m.has (ms.length + 1) own)).contains) = true then allUses m.of m.has (ms.length + 1) own else own ++ ms.flatMap (·.uses)) = os
  rw [Assess.Lookup.mem_once]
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

/-- 意味: `p` を使うと、ノード `skip` のほかの作り手を通して、使うことになりうるもの。プロジェクトの作らないものは、除くことがある。たどり終えなければ「なし」。 -/
def Index.reach {ms : List Maker} (m : Index ms) (skip : String) (p : Made) : Option (List Made) :=
  let look := fun q => (m.of q).filter (·.entry.name != skip)
  let os := allUses look m.has (ms.length + 1) [p]
  if closedUses look m.has os && os.contains p then some os else none

theorem Index.reach_mem {ms : List Maker} (m : Index ms) (hl : ∀ x ∈ ms, x.lists = x.entry.wordLists) {n : RawNode} {p o : Made} {os : List Made} (h : m.reach n.origin p = some os)
    (hu : Uses (others ms n) [p] o) {x : Maker} (hx : x ∈ ms) (hm : x.Makes o) : o ∈ os := by
  simp only [Index.reach] at h
  split at h
  · rename_i hc
    cases h
    obtain ⟨hc, hs⟩ := Bool.and_eq_true_iff.1 hc
    exact closed_mem hc (own := [p]) (ms := others ms n) (fun q hq _ => by obtain rfl := List.mem_singleton.1 hq; simpa using hs)
      (fun q y hy hm => by
        obtain ⟨hy, ho⟩ := List.mem_filter.1 hy
        exact ⟨List.mem_filter.2 ⟨m.mem_of hl hy hm, ho⟩, m.has_of hl hy hm⟩) hu (m.has_of hl hx hm)
  · cases h

/-- **What a statement uses and the node makes itself was made before that statement.** Each use comes with the names that the statements before it surely made.

意味: `met`（使うものと、その文より前に、同じ実行の中で確かに作られた関数と手続きの名前の組）のうち、使うと、ノード `n` 自身の文が作りうるものを使うことになりうるのに、それが、確かに作られたものの中に無いものの、初めのもの。たどり終えなければ、使うものそのもの。無ければ「なし」。 -/
def Index.ownLate? {ms : List Maker} (m : Index ms) (n : RawNode) (met : List (Made × List String)) : Option Made := met.findSome? fun u => match m.reach n.origin u.1 with
  | none => some u.1
  | some os => os.find? fun o => (m.of o).any (·.entry.name == n.origin) && !o.among u.2

theorem ownLate_none {ms : List Maker} {m : Index ms} (hl : ∀ x ∈ ms, x.lists = x.entry.wordLists) {n : RawNode} {met : List (Made × List String)} (h : m.ownLate? n met = none)
    {u : Made × List String} (hu : u ∈ met) {o : Made} (ho : Uses (others ms n) [u.1] o) {x : Maker} (hx : x ∈ ms) (hn : x.entry.name = n.origin) (hm : x.Makes o) : o.among u.2 = true := by
  have h := List.findSome?_eq_none_iff.1 h u hu
  split at h
  · cases h
  · rename_i os hr
    have := List.find?_eq_none.1 h o (m.reach_mem hl hr ho hx hm)
    exact (by simpa using this : ∀ x ∈ m.of o, x.entry.name = n.origin → o.among u.2 = true) x (m.mem_of hl hx hm) hn

/-- 意味: `Settled` を、文を順に見て決める。組は、後の文を動かさないことのありうる文を見たことと、いまの所で `Settled` であることと、手続きの本体の深さ。 -/
def settleStep (o : Made) (s : Bool × Bool × Nat) (g : List (List Word)) : Bool × Bool × Nat :=
  (s.1 || mayTurn g, if g.any (makesIn o) then makesSurely o g && (!s.1 && s.2.2 == 0) else s.2.1, depthStep s.2.2 g)

/-- 意味: `Settled` の判定。 -/
def isSettled (o : Made) (l : List (List (List Word))) : Bool := (l.foldl (settleStep o) (false, false, 0)).2.1

theorem isSettled_sound {o : Made} {l : List (List (List Word))} (h : isSettled o l = true) : Settled o l := by
  have key : ∀ r : List (List (List Word)), ((r.reverse.foldl (settleStep o) (false, false, 0)).1 = false → ∀ k ∈ r.reverse, mayTurn k = false) ∧
      ((r.reverse.foldl (settleStep o) (false, false, 0)).2.1 = true → Settled o r.reverse) ∧ (r.reverse.foldl (settleStep o) (false, false, 0)).2.2 = blockDepth r.reverse := by
    intro r
    induction r with
    | nil => exact ⟨fun _ _ h => (by simp at h), fun h => (by simp at h), rfl⟩
    | cons g r ih =>
      rw [List.reverse_cons, List.foldl_append]
      generalize r.reverse.foldl (settleStep o) (false, false, 0) = s at ih
      simp only [List.foldl_cons, List.foldl_nil, settleStep]
      refine ⟨fun h k hk => ?_, fun h => ?_, by rw [ih.2.2, blockDepth, blockDepth, List.foldl_append]; rfl⟩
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
  (match o with | .view _ => true | _ => false) || if nodes.any (·.origin == x.entry.name) then nodes.all fun k => k.origin != x.entry.name || k.leaves o else x.entry.first && isSettled o x.entry.sends

theorem provides_sound {nodes : List RawNode} {x : Maker} {o : Made} (h : provides nodes x o = true) : Provides nodes x o := by
  simp only [provides, Bool.or_eq_true] at h
  rcases h with h | h
  · cases o <;> first | exact .inl ⟨_, rfl⟩ | cases h
  · split at h
    · rename_i h1
      refine .inr (.inl ⟨by simpa using List.any_eq_true.1 h1, fun k hk e => leaves_sound ?_⟩)
      simpa [e] using List.all_eq_true.1 h k hk
    · rename_i h1
      obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.1 h
      exact .inr (.inr ⟨h2, fun k hk e => h1 (List.any_eq_true.2 ⟨k, hk, beq_iff_eq.2 e⟩), isSettled_sound h3⟩)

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

/-- 意味: ノード `n` の使うもの `own` から始めて、使うことになりうるもの `os` のうち、`n` 自身のほかの作り手のどれかが、`n` より先に終わるとは決まっていないものと、その作り手。
`none` は、無いこと。`links` は、`waitLinks`。`os` が閉じていなければ、それ自体を挙げる。`n` 自身の文は、`Index.ownLate?` が見る。 -/
def lateMaker? {ms : List Maker} (m : Index ms) (links : Links) (n : RawNode) (own : List Made) : Option (Made × Option Maker) :=
  match own.filter m.has with
  | [] => none
  | o :: r =>
    let before := links.from (n.behind)
    let os := allUses m.of m.has (ms.length + 1) (o :: r)
    if closedUses m.of m.has os && (o :: r).all os.contains then
      os.findSome? fun o => ((m.of o).find? fun x => !(x.entry.name == n.origin || isBefore before x)).map fun x => (o, some x)
    else some (o, none)

/-- 題名: 断る理由が無ければ、ノードの使うことになりうるどのものについても、それを作りうる、そのノードとは別のどの作り手も、先に終わる

「使うことになりうるもの」は、直接に使うものと、使う関数の本体や、読むビューが、また使うものである。深さは問わない（`Uses`）。「作りうる」は、探し方によらずに述べてある（`Maker.Makes`）。

変数:
* `ms` — プロジェクトの作り手のすべて
* `m` — 作り手を探した表
* `nodes` — プロジェクトのノード
* `n` — 使うノード
* `own` — それが直接に使うもの
* `o` — 使うことになりうるもの。例: モデル `p.ml.churn`
* `x` — 作り手。例: `CREATE OR REPLACE MODEL p.ml.churn` を送る操作 -/
theorem makers_before {ms : List Maker} {m : Index ms} {nodes : List RawNode} {n : RawNode} {own : List Made} (h : lateMaker? m (waitLinks nodes) n own = none)
    (hl : ∀ x ∈ ms, x.lists = x.entry.wordLists) {o : Made} (ho : Uses ms own o) {x : Maker} (hx : x ∈ ms) (hm : x.Makes o) (hn : x.entry.name ≠ n.origin) : Before nodes n x := by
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
      simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, beq_iff_eq] at h1
      exact isBefore_sound (h1.resolve_left hn)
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
def Reads (nodes : List RawNode) (n : RawNode) (b : String) : Prop := Reached (nodes.map fun m => (m.name, m.waitsFor)) n.waitsFor b

/-- 意味: プロジェクトのノードが、宣言された依存（順序だけのものを含む）で直接に待つことの並び。待たれるものと、待つノードの名前の組。 -/
def waitedBy (nodes : List RawNode) : List (String × String) := nodes.flatMap fun n => n.behind.map (·, n.name)

/-- 意味: プロジェクトのどのノードについても順を答えるための表。鍵のための、要素どうしの順（`turnsOf`）とは、見る側が違う。1 度だけ作る。`links` は、待つもの、`back` は、待たれるものから待つノードへの表、`makers` は、要素の名前から、その要素のノードの名前への表。 -/
structure NodeTurns where
  links : Links
  back : Std.HashMap String (List String)
  size : Nat
  makers : List (String × String)

def NodeTurns.of (nodes : List RawNode) : NodeTurns :=
  ⟨waitLinks nodes, edges (waitedBy nodes), nodes.length, nodes.map fun m => (m.origin, m.name)⟩

/-- 意味: ノード 1 つから見た順。`before` は、それが待つもののすべて、`after` は、それを待つノードだけからなる要素の名前。 -/
structure Around where
  before : Std.HashSet String
  after : Std.HashSet String

/-- 意味: ノード `n` から見た順。いくつかのノードからなる要素は、そのどれもが `n` を待つときだけ、後とする。 -/
def NodeTurns.at (t : NodeTurns) (n : RawNode) : Around :=
  let later := reached t.back (t.size + 1) [n.name] {}
  ⟨t.links.from n.behind, (t.makers.filter fun m => !later.contains m.2).foldl (fun s m => s.erase m.1) (Std.HashSet.ofList ((t.makers.filter fun m => later.contains m.2).map (·.1)))⟩

/-- **The one notion of when another entry runs, seen from a node.** The warnings and the refusals about what an entry makes or writes all ask this.

意味: 要素 `x` の、`a` のノードから見た順。 -/
def turnOf (a : Around) (x : Writer) : Turn :=
  if x.first then .first else if a.before.contains x.name then .ordered else if x.last || a.after.contains x.name then .after else .unknown

/-- 意味: 要素 `x` が、`a` のノードよりも必ず先に終わること。どのモデルよりも先に動くか、ノードがそれを待つ。 -/
def leads (a : Around) (x : Writer) : Bool := x.first || a.before.contains x.name

/-- 意味: 要素 `x` が、ノード `n` よりも必ず先に終わること。`x` がどのモデルよりも先に動く（dbt の `on-run-start`）か、`n` が、宣言された依存（順序だけのものを含む）をたどって、`x` のノードを待つこと。 -/
def Leads (nodes : List RawNode) (n : RawNode) (x : Writer) : Prop :=
  x.first = true ∨ Reached (nodes.map fun m => (m.name, m.behind)) n.behind x.name

/-- 意味: 要素 `x` が、ノード `n` よりも必ず後に動くこと。`x` がどのモデルよりも後に動く（dbt の `on-run-end`）か、`x` のどのノードも、宣言された依存（順序だけのものを含む）をたどって `n` を待つこと。 -/
def After (nodes : List RawNode) (n : RawNode) (x : Writer) : Prop :=
  x.last = true ∨ (∃ m ∈ nodes, m.origin = x.name) ∧ ∀ m ∈ nodes, m.origin = x.name → WaitsOn nodes m.name n.name

theorem waitedBy_waits {nodes : List RawNode} {a b : String} (h : Earlier (waitedBy nodes) a b) : WaitsOn nodes a b := by
  have one : ∀ {a b : String}, (b, a) ∈ waitedBy nodes → WaitsOn nodes a b := fun h => by
    obtain ⟨n, hn, h⟩ := List.mem_flatMap.1 h
    obtain ⟨c, hc, e⟩ := List.mem_map.1 h
    cases e
    exact .direct hn hc
  induction h with
  | dep h => exact one h
  | step h _ ih => exact .through ih (one h)

private theorem mem_erased {x : String} : ∀ {l : List (String × String)} {s : Std.HashSet String}, x ∈ l.foldl (fun s m => s.erase m.1) s → x ∈ s ∧ ∀ m ∈ l, m.1 ≠ x
  | [], _, h => ⟨h, nofun⟩
  | m :: l, s, h => by
    obtain ⟨h1, h2⟩ := mem_erased (l := l) h
    obtain ⟨h3, h4⟩ := Std.HashSet.mem_erase.1 h1
    exact ⟨h4, fun k hk => (List.mem_cons.1 hk).elim (fun e => e ▸ by simpa using h3) (h2 k)⟩

/-- 題名: 後に動くと答えた要素は、宣言された依存から、ノードより必ず後に動く

変数:
* `nodes` — プロジェクトのノード
* `n` — 見るノード
* `x` — 要素 -/
theorem turn_after {nodes : List RawNode} {n : RawNode} {x : Writer} (h : turnOf ((NodeTurns.of nodes).at n) x = .after) : After nodes n x := by
  have h : (x.last || ((NodeTurns.of nodes).at n).after.contains x.name) = true := by
    cases hc : x.last || ((NodeTurns.of nodes).at n).after.contains x.name with
    | true => rfl
    | false => simp only [turnOf, hc, Bool.false_eq_true, ite_false] at h; split at h; cases h; split at h <;> cases h
  simp only [Bool.or_eq_true, Std.HashSet.contains_iff_mem] at h
  refine h.imp id fun h => ?_
  obtain ⟨h1, h2⟩ := mem_erased h
  have h1 : x.name ∈ ((nodes.map fun m => (m.origin, m.name)).filter fun m => (reached (edges (waitedBy nodes)) (nodes.length + 1) [n.name] {}).contains m.2).map (·.1) := by
    simpa [NodeTurns.of] using h1
  obtain ⟨k, hk, e⟩ := List.mem_map.1 h1
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hk).1
  refine ⟨⟨m, hm, e⟩, fun m hm e => ?_⟩
  have h3 : (reached (edges (waitedBy nodes)) (nodes.length + 1) [n.name] {}).contains m.name = true := by
    refine Bool.not_eq_false _ ▸ fun hc => h2 (m.origin, m.name) (List.mem_filter.2 ⟨List.mem_map_of_mem hm, ?_⟩) e
    simpa [NodeTurns.of] using hc
  exact waitedBy_waits (reached_sound _ _ _ (fun a ha => .inl (List.mem_singleton.1 ha)) (by simp) _ h3)

theorem leads_sound {nodes : List RawNode} {n : RawNode} {x : Writer} (h : leads ((NodeTurns.of nodes).at n) x = true) : Leads nodes n x :=
  (Bool.or_eq_true_iff.1 h).imp id fun h => from_reached (Std.HashSet.contains_iff_mem.1 h)

/-- 意味: 使うものを、`n` の依存閉包に入らない要素が作ることについて、外で確認する事実。 -/
def makerPremise (t : Turn) : String :=
  "This node uses the object, itself or through a view it reads or a function it calls, and the named entry of the project, which is not among the nodes that this node depends on, makes, changes or drops an object of this name (compared without regard to letter case). " ++
    match t with
    | .first => "The entry runs before every node. To be confirmed outside Flowtract: what it leaves is the object that was verified (the definition in the dependency closure, or what the external contract states), in every kind of run, also in one whose compile result was not given (dbt renders a hook anew for every run)."
    | .ordered => "The entry runs before this node, which waits for it through an assertion only, so that nothing of it is verified. To be confirmed outside Flowtract: what it leaves is the object that was verified (the definition in the dependency closure, or what the external contract states)."
    | .after => "The entry runs after this node: in a first run the object is not there yet, and in a later run the node uses the one that the run before left. A target whose closure uses the object in this way is refused; make the object before the node and declare the dependency."
    | .unknown => "No declared dependency says which of the two runs first: in a first run the object may not be there, and in a later run it may be the one of an earlier run. A target whose closure uses the object in this way is refused; declare the entry as a dependency of the node."

/-- 意味: 先に動く要素が、無ければ作るだけのときに、最初の実行で見つかるものの説明。 -/
def emptyFirst : String := "Where it only makes the table if it is missing (CREATE TABLE IF NOT EXISTS), the node finds a table without rows in a first run. "

/-- 意味: ノードの読むか作るテーブルを、プロジェクトの別の要素も書くことについて、外で確認する事実。`input` は、外部の入力テーブルであること。`live` は、その要素が、この名前を、ビューか外部テーブルにしうること（`Writer.shows`）。
後に動く要素についてだけ、文が変わる。 -/
def writtenPremise (input : Bool) (t : Turn) (live : Bool := false) : String :=
  "The node reads or makes this table, and the named entry of the project, which is not among the nodes that this node depends on, names it, or a table that this wildcard name covers, in a way that can write, make, replace or drop it. " ++
    (match t with
    | .first => "The entry runs before every node. " ++ emptyFirst
    | .ordered => emptyFirst ++ "The entry runs before this node, which waits for it through an assertion only, so that nothing of it is verified. "
    | .after => if live then "The entry runs after this node, but it can make a view or an external table of this name. From the second run on the node then reads through what the run before made, and finds what that shows at this moment: also rows that this run has already written elsewhere. In a first run there may be nothing of this name, and that run fails. "
      else "The entry runs after this node: the node meets what the run before left, and in a first run what was there without the entry. If only the entry makes the table or view, there is none in a first run, and that run fails. " ++
        "The order holds in a run that executes every element between the two (named with the entry, if there are any); a run of selected elements that leaves one of them out can lose it. "
    | .unknown => "No declared dependency says which of the two runs first: the node can meet the rows that an earlier run left, the rows this run writes, or a state between two statements of the entry; if only the entry makes the table or view, there may be none in a first run, and that run fails. ") ++
    (if input then "Flowtract assumes of the rows only what the specification states of the input table. To be confirmed outside Flowtract: the table is there, with the declared columns, and these premises hold whenever the node reads it, whichever of these states it meets, also in the first run"
      else "To be confirmed outside Flowtract: the table has the rows that the nodes of the dependency closure make, whenever a node reads it and at the end of the run") ++
    "; or make the table or view a node of the project (a model), or declare the entry as a dependency, so that it is verified as well."

/-- 意味: することのすべては文字列に無い要素が、使うものを変えうることについて、外で確認する事実。 -/
def hiddenPremise : String :=
  "The named entries of the project, which are not among the nodes that this node depends on, do things that their text does not show (a statement built at run time, the call of a procedure, a program, or no text in the artifact). To be confirmed outside Flowtract: none of them makes, changes, replaces or drops one of the listed objects or tables, whenever this node runs, also in the first run, and none has left there a view over what this run writes; or declare the dependency and write the statements out."

/-- 意味: 大文字と小文字だけが違う名前のテーブルを、プロジェクトの別のノードが作ることについて、外で確認する事実。 -/
def casePremise : String :=
  "The node reads or makes this table, and another node of the project makes a table whose name differs from it in letter case only. BigQuery takes the two for two tables unless the dataset was created with is_case_insensitive; then they are one table, which both nodes write. To be confirmed outside Flowtract: the dataset tells letter case apart; or give one of the two another name."

/-- 意味: 語の並びが、どの名前でもありうる語か、データセットを変える文を含むこと。 -/
def anyName (ws : List Word) : Bool := ws.any fun w => w.hides || w.is "schema"

/-- 意味: テーブルに書く要素を探す表。`ending` は、名前の最後の部分（小文字）から、それを語の終わりに持つ、要素と語の並びへの表。`hidden` は、`anyName` のもの。`all` は、すべて。 -/
structure Mentions where
  ending : Std.HashMap (List Char) (List (Writer × List Word))
  hidden : List (Writer × List Word)
  all : List (Writer × List Word)

/-- 意味: 要素 `writers` の文から作る `Mentions`。 -/
def mentions (writers : List Writer) : Mentions :=
  let all := writers.flatMap fun x => x.runs.map fun t => (x, wordsOf t)
  ⟨(all.filter fun x => !anyName x.2).foldl (fun m x => (Std.HashSet.ofList (x.2.filterMap (·.parts.getLast?))).toList.foldl (fun m k => m.insert k (x :: m.getD k [])) m) {}, all.filter fun x => anyName x.2, all⟩

/-- **The one search for who writes a table**, or makes it without rows where it is missing. A wildcard table has no single last part, so every text is looked at.

意味: テーブル `t` に書きうるか、行の無いものとして作りうる要素（`Writer.touches`）。`index` は、`mentions`。 -/
def writersOf (index : Mentions) (t : String) : List Writer :=
  let last := (Word.name t).parts.getLast?.getD []
  ((if anyShard last then index.all else index.ending.getD last [] ++ (if last.contains '-' then index.ending.getD (last.takeWhile (· != '-')) [] else []) ++ index.hidden).filter fun x => touchesIn t x.2).map (·.1)

/-- The search answers only entries that were asked about. -/
theorem writersOf_mem {writers : List Writer} {x : Writer} {t : String} (h : x ∈ writersOf (mentions writers) t) : x ∈ writers := by
  obtain ⟨⟨y, ws⟩, hy, rfl⟩ := List.mem_map.1 h
  have all : ∀ {p : Writer × List Word}, p ∈ (mentions writers).all → p.1 ∈ writers := fun hp => by
    obtain ⟨z, hz, hp⟩ := List.mem_flatMap.1 hp
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hp
    exact hz
  have inner : ∀ {p : Writer × List Word} (x : Writer × List Word) (ks : List (List Char)) (m : Std.HashMap (List Char) (List (Writer × List Word))) (k : List Char),
      p ∈ (ks.foldl (fun m k => m.insert k (x :: m.getD k [])) m).getD k [] → p = x ∨ ∃ k, p ∈ m.getD k [] := by
    intro p x ks
    induction ks with
    | nil => intro m k h; exact .inr ⟨k, h⟩
    | cons c ks ih =>
      intro m k h
      rcases ih _ _ h with h | ⟨k, h⟩
      · exact .inl h
      · rw [Std.HashMap.getD_insert] at h
        split at h
        · exact (List.mem_cons.1 h).imp id fun h => ⟨_, h⟩
        · exact .inr ⟨_, h⟩
  have ending : ∀ {p : Writer × List Word} (l : List (Writer × List Word)) (m : Std.HashMap (List Char) (List (Writer × List Word))) (k : List Char),
      p ∈ (l.foldl (fun m x => (Std.HashSet.ofList (x.2.filterMap (·.parts.getLast?))).toList.foldl (fun m k => m.insert k (x :: m.getD k [])) m) m).getD k [] → p ∈ l ∨ ∃ k, p ∈ m.getD k [] := by
    intro p l
    induction l with
    | nil => intro m k h; exact .inr ⟨k, h⟩
    | cons c l ih =>
      intro m k h
      rcases ih _ _ h with h | ⟨k, h⟩
      · exact .inl (List.mem_cons_of_mem _ h)
      · exact (inner _ _ _ _ h).imp (fun (e : _ = _) => List.mem_cons.2 (.inl e)) id
  have look : ∀ {p : Writer × List Word} {k}, p ∈ (mentions writers).ending.getD k [] → p.1 ∈ writers := fun h => by
    rcases ending _ _ _ h with h | ⟨_, h⟩
    · exact all (List.mem_filter.1 h).1
    · simp at h
  have hy := (List.mem_filter.1 hy).1
  split at hy
  · exact all hy
  rcases List.mem_append.1 hy with hy | hy
  · rcases List.mem_append.1 hy with hy | hy
    · exact look hy
    · split at hy
      · exact look hy
      · cases hy
  · exact all (List.mem_filter.1 hy).1

private theorem keys_kept {x y : Writer × List Word} {k : List Char} : ∀ {ks : List (List Char)} {m : Std.HashMap (List Char) (List (Writer × List Word))},
    (y ∈ m.getD k [] ∨ (y = x ∧ k ∈ ks)) → y ∈ (ks.foldl (fun m k => m.insert k (x :: m.getD k [])) m).getD k []
  | [], m, h => h.elim id fun h => by cases h.2
  | c :: ks, m, h => by
    refine keys_kept (ks := ks) ?_
    rw [Std.HashMap.getD_insert]
    rcases h with h | ⟨rfl, h⟩
    · left; split
      · rename_i e; exact List.mem_cons_of_mem _ (beq_iff_eq.1 e ▸ h)
      · exact h
    · rcases List.mem_cons.1 h with rfl | h
      · left; simp
      · exact .inr ⟨rfl, h⟩

private theorem index_kept {y : Writer × List Word} {k : List Char} : ∀ {l : List (Writer × List Word)} {m : Std.HashMap (List Char) (List (Writer × List Word))},
    (y ∈ m.getD k [] ∨ (y ∈ l ∧ k ∈ y.2.filterMap (·.parts.getLast?))) →
      y ∈ (l.foldl (fun m x => (Std.HashSet.ofList (x.2.filterMap (·.parts.getLast?))).toList.foldl (fun m k => m.insert k (x :: m.getD k [])) m) m).getD k []
  | [], _, h => h.elim id fun h => by cases h.1
  | x :: l, m, h => by
    refine index_kept (l := l) ?_
    rcases h with h | ⟨h, hk⟩
    · exact .inl (keys_kept (.inl h))
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inl (keys_kept (.inr ⟨rfl, by simpa using hk⟩))
      · exact .inr ⟨h, hk⟩

/-- **The table of the search loses nobody.**

題名: 要素の送る文のどこかに、テーブルに書きうるか、行の無いものとして作りうる所があれば、書く要素を探す表は、その要素を答える

変数:
* `writers` — 成果物のすべての要素が送る SQL
* `x` — 要素
* `t` — テーブル。例: `p.raw.log` -/
theorem writersOf_all {writers : List Writer} {x : Writer} (hx : x ∈ writers) {t : String} (h : x.touches t = true) : x ∈ writersOf (mentions writers) t := by
  obtain ⟨s, hs, hw⟩ := List.any_eq_true.1 h
  have ha : (x, wordsOf s) ∈ writers.flatMap fun x => x.runs.map fun t => (x, wordsOf t) := List.mem_flatMap.2 ⟨x, hx, List.mem_map_of_mem hs⟩
  refine List.mem_map.2 ⟨(x, wordsOf s), List.mem_filter.2 ⟨?_, hw⟩, rfl⟩
  split
  · exact ha
  rename_i hsh
  cases hn : anyName (wordsOf s) with
  | true => exact List.mem_append_right _ (List.mem_filter.2 ⟨ha, hn⟩)
  | false =>
    refine List.mem_append_left _ ?_
    have look : ∀ {k}, k ∈ (wordsOf s).filterMap (·.parts.getLast?) → (x, wordsOf s) ∈ (mentions writers).ending.getD k [] := fun hk =>
      index_kept (.inr ⟨List.mem_filter.2 ⟨ha, by simp [hn]⟩, hk⟩)
    have hlast : (Word.name t).parts.reverse.headD [] = (Word.name t).parts.getLast?.getD [] := by rw [List.headD_eq_head?_getD, List.head?_reverse]
    -- Whichever of the two it is, some word ends as the name does.
    have hp : ∃ w ∈ wordsOf s, w.mayEnd ((Word.name t).parts.getLast?.getD []) = true ∧ w.hides = false := by
      rw [← hlast]
      rcases Bool.or_eq_true_iff.1 hw with hw | hw
      · obtain ⟨a, w, hm, c, hp⟩ := anyPlace_some hw
        have hf := List.any_eq_false.1 hn w hm
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hf
        simp only [mayChange, mayChangeAll, hf.2, Bool.false_and, Bool.or_false, Bool.and_eq_true] at hp
        exact ⟨w, hm, hp.1.1, hf.1⟩
      · obtain ⟨a, w, hm, c, hp⟩ := anyPlace_some hw
        have hf := List.any_eq_false.1 hn w hm
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hf
        simp only [Bool.and_eq_true] at hp
        exact ⟨w, hm, hp.1.1, hf.1⟩
    obtain ⟨w, hm, hp, hf⟩ := hp
    generalize (Word.name t).parts.getLast?.getD [] = last at hp hsh ⊢
    simp only [Word.mayEnd, hf, Bool.false_or, Bool.or_eq_true, Option.any_eq_true, sameEnd, hsh, Bool.false_and, Bool.or_false, beq_iff_eq] at hp
    rcases hp with ⟨u, hu, e⟩ | e
    · exact List.mem_append_left _ (look (List.mem_filterMap.2 ⟨w, hm, e ▸ hu⟩))
    · cases w with
      | word v =>
        have e : v.toList.map Char.toLower = last.takeWhile (· != '-') := by simpa using e
        have hk := look (List.mem_filterMap.2 ⟨.word v, hm, by rw [Word.parts, List.getLast?_singleton, e]⟩)
        cases hc : last.contains '-' with
        | true => exact List.mem_append_right _ (by simpa using hk)
        | false =>
          refine List.mem_append_left _ ?_
          have : last.takeWhile (· != '-') = last := by
            have hd := List.takeWhile_append_dropWhile (p := (· != '-')) (l := last)
            cases he : last.dropWhile (· != '-') with
            | nil => rw [he, List.append_nil] at hd; exact hd
            | cons d r =>
              have h1 : (last.dropWhile (· != '-')).head? = some d := by rw [he]; rfl
              have h2 := List.head?_dropWhile_not (p := (· != '-')) last
              rw [h1] at h2
              have h3 : d = '-' := by simpa using h2
              have : last.contains '-' = true := by rw [List.contains_iff_mem, ← hd, he, h3]; simp
              rw [this] at hc; cases hc
          rwa [this] at hk
      | _ => simp at e

/-- 意味: 要素 `ws` のうち、ノード `n` 自身のものでも、`seen` の名前でもないものの、順 `turns` に動くもの。名前ごとに 1 つ。 -/
def turning (a : Around) (n : RawNode) (seen : Std.HashSet String) (turns : List Turn) (ws : List Writer) : List String :=
  namesOnce (ws.filter fun x => x.name != n.origin && !seen.contains x.name && turns.contains (turnOf a x))

/-- **What the tool itself makes under a name that a wildcard table covers.** The statement that makes a model is in no text of the artifact, so it is counted by its name. A seed is loaded by `dbt build`, in no declared
order with a node that reads it by a wildcard only. A disabled table is written by no run: its rows are from before every run, and a warning names it (`wildcard_covers_input`).

意味: 名前 `t` がワイルドカードテーブルのものなら、`t` に覆われるテーブルかビューを、文が成果物に無いまま作る、閉包 `closure` の外の要素。ノード、dbt のシード、ツールがノードのほかに書くビュー（`Reading.pointers`）。
2 つ目は、作るものがビューであること。無効にされたテーブルは、どの実行も書かないので、入らない。

例: `raw.events_*` について、ノード `raw.events_new`。 -/
def Reading.shards (r : Reading) (closure : List String) (t : String) : List (Writer × Bool) :=
  let w : Schema.Table := { table := t, columns := [] }
  if !w.wildcard then [] else
    ((r.extraction.content.nodes.filter fun n => !closure.contains n.name && w.covers n.name).map fun n => ({ name := n.origin, texts := [] }, n.kind.computed)) ++
    ((r.fileTables.filter fun f => w.covers f.name).map fun f => ({ name := f.name, texts := [] }, false)) ++
    (r.pointers.filter fun p => w.covers p.1).map fun p => ({ name := p.1, texts := [] }, true)

/-- **Who else writes what a node reads or keeps, and when.** One list for every table: the inputs of the pipeline, the tables that statements write beside their own, and what a node finds in its own table. The
nodes of the closure are left out, because the conversion sees their statements, and so are the entries that run after the node, unless they can make a view or an external table of the name: a later run then
reads through it what it has itself written (`Writer.shows`).

意味: `closure` にある、ノード `nodes` のそれぞれと、外部の入力 `inputs`、その `beside` のテーブル、自分のテーブルごとに、プロジェクトのほかの要素で、そのノードより先に書くものと、この実行の行を見せるかもしれないもの（先に書くかもしれないものと、後に動くが、名前をビューか外部テーブルにしうるもの）。`writers` は、
成果物のすべての要素が送る SQL。「書く」には、無いときに、行の無いものとして作ることも数える（`Writer.touches`）。`unseen`（実行するもののすべては見えないもの）は、`beside` のテーブルでだけ挙げる。ほかのテーブルでは、警告（`hiddenWarning`）が挙げる。`reader`（対象のビューを実行の後に読む者）には、どの要素も先である。
`shards` は、ワイルドカードテーブルの名前から、その名前に覆われるテーブルを作る要素（`Reading.shards`）への対応。
シードはノードではないので、ノードが読むものでも、先かどうかは分からない（`dbt run` は、シードを作り直さない）。例は `audited`。 -/
def writersBeside (writers : List Writer) (nodes : List RawNode) (closure inputs : List String) (reader : String) (shards : String → List (Writer × Bool) := fun _ => []) : List (String × BesideWriters) :=
  let mine := nodes.filter fun n => closure.contains n.name
  let seen := Std.HashSet.ofList (mine.map (·.origin))
  let some := Std.HashSet.ofList (nodes.map (·.origin))
  let index := mentions (senders writers)
  let turns := NodeTurns.of nodes
  let who := ((Std.HashSet.ofList (inputs ++ mine.flatMap fun n => n.name :: n.beside)).toList.map fun t => (t, (writersOf index t ++ (shards t).map (·.1)).reverse)).filter (!·.2.isEmpty)
  let table := Std.HashMap.ofList who
  let ins := inputs.filter table.contains
  let unclear := writers.filter fun x => x.hidden || (!seen.contains x.name && x.unclear)
  (ins.map fun t => (reader, ⟨t, [], namesOnce ((table.getD t []).filter (!seen.contains ·.name)), [], []⟩)) ++
  mine.flatMap fun n =>
    let ts := (ins ++ n.beside ++ if table.contains n.name then [n.name] else []).eraseDups
    if ts.isEmpty then [] else
    let a := turns.at n
    ts.map fun t =>
      let ws := table.getD t []
      let own := n.beside.contains t
      -- An entry that is no node (a seed) is not part of every run, also where the node depends on it.
      let known := (turning a n seen [.unknown, .ordered] ws).filter fun x => !(a.before.contains x && some.contains x)
      (n.name, ⟨t, if own && n.shared.contains t then ((n.sharedBy.lookup t).getD []).filter (· != n.name) else [], (turning a n seen [.first, .ordered] ws).filter fun x => !known.contains x,
        known ++ turning a n seen [.after] (ws.filter fun x => x.shows t || (shards t).any fun y => y.2 && y.1.name == x.name),
        if own then (turning a n {} [.unknown] unclear).filter (!known.contains ·) else []⟩)

theorem namesOnce_mem {ws : List Writer} {x : Writer} (h : x ∈ ws) : x.name ∈ namesOnce ws := by
  have key : ∀ (l : List Writer) (acc : List String × Std.HashSet String), (∀ y, acc.2.contains y = true → y ∈ acc.1) → (x.name ∈ acc.1 ∨ x ∈ l) →
      x.name ∈ (l.foldl (fun (acc : List String × Std.HashSet String) x => if acc.2.contains x.name then acc else (x.name :: acc.1, acc.2.insert x.name)) acc).1 := by
    intro l
    induction l with
    | nil => intro acc _ h; exact h.elim id nofun
    | cons z l ih =>
      intro acc hs h
      rw [List.foldl_cons]
      cases hc : acc.2.contains z.name with
      | true =>
        rw [ite_eq_left rfl]
        exact ih _ hs (h.elim .inl fun h => (List.mem_cons.1 h).elim (fun e => .inl (e ▸ hs _ hc)) .inr)
      | false =>
        rw [ite_eq_right Bool.false_ne_true]
        refine ih _ (fun y hy => ?_) (h.elim (fun h => .inl (List.mem_cons_of_mem _ h)) fun h => (List.mem_cons.1 h).elim (fun e => .inl (e ▸ List.mem_cons_self)) .inr)
        rcases Std.HashSet.mem_insert.1 (Std.HashSet.contains_iff_mem.1 hy) with e | hy
        · exact beq_iff_eq.1 e ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hs y (Std.HashSet.contains_iff_mem.2 hy))
  exact List.mem_reverse.2 (key ws _ (by simp) (.inr h))

/-- **Nobody who writes what a node reads, or makes it without rows, is left out, unless it runs after the node and leaves stored rows there.**

題名: 閉包のノードが読む入力か、そのノード自身のテーブルに書くか、それを行の無いものとして作る、閉包の外の要素は、宣言された依存からそのノードより必ず後に動き、その名前をビューにも外部テーブルにもしないか、先に書くものか、この実行の行を見せるかもしれないものとして挙げられ、対象を実行の後に読む者には、どれも先に書くものとして挙げられる

変数:
* `writers` — 成果物のすべての要素が送る SQL
* `nodes` — プロジェクトのノード
* `closure`、`inputs`、`reader` — 閉包のノードの名前、外部の入力の名前、対象を実行の後に読む者の名前
* `shards` — ワイルドカードテーブルの名前から、覆われるテーブルを作る要素への対応。2 つ目は、作るものがビューであること
* `x` — 要素か、要素の作る手続きを呼ぶもの（`senders`）か、`shards` の要素。例: `INSERT INTO p.raw.log` を送る操作
* `t` — それが書くテーブル。例: `p.raw.log` -/
theorem writersBeside_all {writers : List Writer} {nodes : List RawNode} {closure inputs : List String} {reader : String} {shards : String → List (Writer × Bool)} {x : Writer} {t : String}
    (hx : x ∈ senders writers ∧ x.touches t = true ∨ ∃ v, (x, v) ∈ shards t) (hc : ∀ m ∈ nodes, m.name ∈ closure → m.origin ≠ x.name) :
    (t ∈ inputs → ∃ b, (reader, b) ∈ writersBeside writers nodes closure inputs reader shards ∧ b.table = t ∧ x.name ∈ b.before) ∧
    ∀ n ∈ nodes, n.name ∈ closure → t ∈ inputs ∨ t = n.name → (After nodes n x ∧ x.shows t = false ∧ (x, true) ∉ shards t) ∨ ∃ b, (n.name, b) ∈ writersBeside writers nodes closure inputs reader shards ∧ b.table = t ∧ x.name ∈ b.before ++ b.perhaps := by
  have hseen : (Std.HashSet.ofList ((nodes.filter fun n => closure.contains n.name).map (·.origin))).contains x.name = false := by
    rw [Std.HashSet.contains_ofList, Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
    intro h
    obtain ⟨m, hm, e⟩ := List.mem_map.1 h
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hm
    exact hc m h1 (by simpa using h2) e
  have found : ∀ {ts : List String}, t ∈ ts → ∃ l, (Std.HashMap.ofList (((Std.HashSet.ofList ts).toList.map fun t => (t, (writersOf (mentions (senders writers)) t ++ (shards t).map (·.1)).reverse)).filter (!·.2.isEmpty)))[t]? = some l ∧ x ∈ l := by
    intro ts ht
    have hl : x ∈ (writersOf (mentions (senders writers)) t ++ (shards t).map (·.1)).reverse := List.mem_reverse.2 (List.mem_append.2 (hx.imp (fun h => writersOf_all h.1 h.2) fun ⟨v, h⟩ => List.mem_map_of_mem h))
    refine ⟨_, Std.HashMap.getElem?_ofList_of_mem (beq_self_eq_true t) ?_ (List.mem_filter.2 ⟨List.mem_map_of_mem (by simpa using ht), ?_⟩), hl⟩
    · refine List.Pairwise.filter _ (List.pairwise_map.2 ?_)
      exact Std.HashSet.distinct_toList.imp fun h => h
    · cases e : (writersOf (mentions (senders writers)) t ++ (shards t).map (·.1)).reverse with
      | nil => rw [e] at hl; cases hl
      | cons => rfl
  constructor
  · intro ht
    obtain ⟨l, hl, hxl⟩ := found (List.mem_append_left ((nodes.filter fun n => closure.contains n.name).flatMap fun n => n.name :: n.beside) ht)
    unfold writersBeside
    refine ⟨_, List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.2 ⟨ht, ?_⟩)), rfl, ?_⟩
    · rw [Std.HashMap.contains_eq_isSome_getElem?, hl]; rfl
    · dsimp only
      rw [Std.HashMap.getD_eq_getD_getElem?, hl]
      exact namesOnce_mem (List.mem_filter.2 ⟨hxl, by rw [hseen]; rfl⟩)
  · intro n hn hnc ht
    have hmine : n ∈ nodes.filter fun n => closure.contains n.name := List.mem_filter.2 ⟨hn, by simpa using hnc⟩
    obtain ⟨l, hl, hxl⟩ := found (ts := inputs ++ (nodes.filter fun n => closure.contains n.name).flatMap fun n => n.name :: n.beside) (by
      rcases ht with ht | rfl
      · exact List.mem_append_left _ ht
      · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨n, hmine, List.mem_cons_self⟩))
    by_cases ha : turnOf ((NodeTurns.of nodes).at n) x = .after ∧ (x.shows t || (shards t).any fun y => y.2 && y.1.name == x.name) = false
    · obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.1 ha.2
      exact .inl ⟨turn_after ha.1, h1, fun h => List.any_eq_false.1 h2 _ h (by simp)⟩
    right
    have hts : t ∈ ((inputs.filter (Std.HashMap.ofList (((Std.HashSet.ofList (inputs ++ (nodes.filter fun n => closure.contains n.name).flatMap fun n => n.name :: n.beside)).toList.map fun t =>
        (t, (writersOf (mentions (senders writers)) t ++ (shards t).map (·.1)).reverse)).filter (!·.2.isEmpty))).contains) ++ n.beside ++
        if (Std.HashMap.ofList (((Std.HashSet.ofList (inputs ++ (nodes.filter fun n => closure.contains n.name).flatMap fun n => n.name :: n.beside)).toList.map fun t =>
        (t, (writersOf (mentions (senders writers)) t ++ (shards t).map (·.1)).reverse)).filter (!·.2.isEmpty))).contains n.name then [n.name] else []).eraseDups := by
      refine List.mem_eraseDups.2 ?_
      rcases ht with ht | rfl
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.2 ⟨ht, by rw [Std.HashMap.contains_eq_isSome_getElem?, hl]; rfl⟩))
      · refine List.mem_append_right _ ?_
        rw [Std.HashMap.contains_eq_isSome_getElem?, hl]
        exact List.mem_singleton.2 rfl
    have hturn : ∀ {turns : List Turn} {l' : List Writer}, x ∈ l' → turns.contains (turnOf ((NodeTurns.of nodes).at n) x) = true →
        x.name ∈ turning ((NodeTurns.of nodes).at n) n (Std.HashSet.ofList ((nodes.filter fun n => closure.contains n.name).map (·.origin))) turns l' := fun hxl h =>
      namesOnce_mem (List.mem_filter.2 ⟨hxl, by rw [hseen, h, Bool.not_false, Bool.and_true, Bool.and_true]; exact bne_iff_ne.2 (hc n hn hnc).symm⟩)
    unfold writersBeside
    refine ⟨?b, List.mem_append_right _ (List.mem_flatMap.2 ⟨n, hmine, ?h1⟩), ?h2⟩
    case h1 =>
      dsimp only
      rw [ite_eq_right (by rw [List.isEmpty_iff]; exact List.ne_nil_of_mem hts)]
      exact List.mem_map_of_mem hts
    case h2 =>
      refine ⟨rfl, ?_⟩
      dsimp only
      rw [Std.HashMap.getD_eq_getD_getElem?, hl, Option.getD_some, List.mem_append]
      generalize hk : List.filter _ (turning _ n _ [.unknown, .ordered] l) = known
      by_cases hm : x.name ∈ known
      · exact .inr (List.mem_append_left _ hm)
      · cases hq : turnOf ((NodeTurns.of nodes).at n) x with
        | first | ordered => exact .inl (List.mem_filter.2 ⟨hturn hxl (by rw [hq]; decide), by simpa using hm⟩)
        | after =>
          cases hs : (x.shows t || (shards t).any fun y => y.2 && y.1.name == x.name) with
          | false => exact absurd ⟨hq, hs⟩ ha
          | true => exact .inr (List.mem_append_right _ (hturn (List.mem_filter.2 ⟨hxl, hs⟩) (by rw [hq]; decide)))
        | unknown =>
          refine absurd (hk ▸ List.mem_filter.2 ⟨hturn hxl (by rw [hq]; decide), ?_⟩) hm
          have : ((NodeTurns.of nodes).at n).before.contains x.name = false := by
            cases hb : ((NodeTurns.of nodes).at n).before.contains x.name with
            | false => rfl
            | true => simp only [turnOf, hb, ite_true] at hq; split at hq <;> cases hq
          rw [this]; rfl

/-- Six models with one audit hook, a hook before every model and one after: `m3` waits for `m2` through `v`, `m4` waits for `m3`, `m5` stands apart, the seed is read. The entry `py`
cannot be seen; `m5` writes the table only in the second of two compile results. -/
private def auditWriters : List Writer :=
  let writer (n : String) : Writer := { name := n, texts := ["insert into p.l.runs (a) values (1)"] }
  [{ writer "start" with first := true }, { writer "end" with last := true }, { name := "p.m.py", texts := [], hidden := true }, { name := "p.m.m5", texts := ["create table if not exists p.l.runs (a int64)"] }] ++
    ["p.m.m2", "p.m.m3", "p.m.m4", "p.m.m5", "p.m.seed", "p.m.m5"].map writer
private def audited : List RawNode :=
  let node (n : String) (deps : List String) (hook : String := "insert into p.l.runs (a) values (1)") : RawNode :=
    { name := n, aliases := [], kind := .table, compiledSql := "", declaredDeps := deps, runs := .always [[.main, .sql .after hook]] }
  besideNodes [] [] auditWriters
    [node "p.m.m2" [], { node "p.m.v" ["p.m.m2"] with runs := .always [[.main]] }, node "p.m.m3" ["p.m.v", "p.m.seed"], node "p.m.m4" ["p.m.m3"], node "p.m.m5" []]

#guard writersBeside auditWriters audited ["p.m.m2", "p.m.v", "p.m.m3"] [] "" =
  [("p.m.m2", ⟨"p.l.runs", ["start", "end", "p.m.m5", "p.m.m3", "p.m.m4", "p.m.seed"], ["start"], ["p.m.m5", "p.m.seed"], ["p.m.py"]⟩),
    ("p.m.m3", ⟨"p.l.runs", ["start", "end", "p.m.m5", "p.m.m2", "p.m.m4", "p.m.seed"], ["start"], ["p.m.m5", "p.m.seed"], ["p.m.py"]⟩)]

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

/-- 意味: ノード `n` の読むか作るテーブル `t` に、依存閉包に入らない要素 `name` が、順 `turn` で書くことの警告。`input` は、外部の入力テーブルであること。`live` は、その要素が、この名前を、ビューか外部テーブルにしうること。
`mid` は、`n` とその要素の間に、宣言された順序で入る要素。 -/
def writtenWarning (n : RawNode) (t name : String) (input : Bool) (turn : Turn) (live : Bool) (mid : List String) : Warning :=
  { code := "table_written_elsewhere", confirm := writtenPremise input turn live, node := n.name
    subject := t ++ ", used by " ++ n.name ++ ", written by " ++ name ++ if mid.isEmpty then "" else ", in an order that goes through " ++ ", ".intercalate mid }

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

/-- 意味: ノード `n` の読むか作るテーブル `t` に書きうる要素 `ws` のうち、`n` 自身のものでも、`n` の待つもの `before` でもないものについての警告。`around` は、`n` から見た順。 -/
def writtenNotes (nodes : List RawNode) (n : RawNode) (t : String) (input : Bool) (before : Std.HashSet String) (around : Unit → Around) (ws : List Writer) : List Warning :=
  (strangers before n ws).map fun x =>
    let turn := turnOf (around ()) x
    writtenWarning n t x.name input turn (ws.any fun y => y.name == x.name && y.shows t)
      (if turn == .after && !x.last then elementsBetween nodes [n] ((nodes.filter (·.origin == x.name)).map (·.name)) else [])

theorem writtenNotes_mem {nodes : List RawNode} {n : RawNode} {t : String} {input : Bool} {before : Std.HashSet String} {around : Unit → Around} {ws : List Writer} {y : Writer} (h : y ∈ strangers before n ws) :
    ∃ turn live mid, writtenWarning n t y.name input turn live mid ∈ writtenNotes nodes n t input before around ws :=
  ⟨_, _, _, List.mem_map_of_mem h⟩

/-- 意味: ノードの使うものと、読むか作るテーブルを、依存閉包に入らない要素のどれが作るか書くかについての、警告。`sources` は、外部の入力テーブルの名前。 -/
def makerWarnings (writers : List Writer) (sources : List String) (nodes : List RawNode) : List Warning :=
  let views := viewNames nodes
  let ends := madeEnds writers nodes
  let users := nodes.map fun n => (n, n.usesOf views fun _ => Writer.mayCall ends { name := n.origin, texts := n.runs.sqls.map (·.2) ++ n.callers })
  let ms := makers writers nodes
  let made := indexOf ms (Std.HashSet.ofList (users.flatMap (·.2) ++ ms.flatMap (·.uses))).toList
  let unclear := writers.filter (·.unclear)
  let inputs := Std.HashSet.ofList sources
  let index := mentions (senders writers)
  let turns := NodeTurns.of nodes
  let tables := (Std.HashSet.ofList (users.flatMap fun u => u.1.name :: u.1.declaredDeps)).toList
  let written := Std.HashMap.ofList (tables.map fun t =>
    let own := nodes.filterMap fun n => if n.name == t then some n.origin else none
    (t, (writersOf index t).filter fun x => !own.contains x.name))
  let reads := readLinks nodes
  let folded := (nodes.map (·.name)).foldl (fun (m : Std.HashMap String (List String)) x => m.insert x.toLower (x :: m.getD x.toLower [])) {}
  users.flatMap fun (n, os) =>
    let before := reads.from n.waitsFor
    let around := Thunk.mk fun _ => turns.at n
    let used := usedOf made os
    let ts := ((n.name :: n.declaredDeps).filter fun t => !n.beside.contains t).eraseDups
    hiddenNote n ts used ((strangers before n unclear).map (·.name)) ++
    ((used.flatMap fun o => (strangers before n ((made.of o).map (·.entry))).map fun x => madeWarning n o x.name (turnOf around.get x)) ++
      (((n.name :: n.declaredDeps).eraseDups.flatMap fun t => ((folded.getD t.toLower []).filter (· != t)).eraseDups.map fun x =>
        ({ code := "table_name_differs_in_case", subject := t ++ ", used by " ++ n.name ++ ", and " ++ x, confirm := casePremise, node := n.name } : Warning)) ++
      ts.flatMap fun t => writtenNotes nodes n t (inputs.contains t) before (fun _ => around.get) (written.getD t [])))

/-- **Whatever entry of the project can make, change or drop what a node uses is named, unless it is verified with the node.** It makes no difference whether it is an operation, a hook before or after all
models, the hook of a model or a function of dbt, whether it creates or drops, whether the node uses the object itself or through a view or a function, and when the entry runs. An entry whose doings are not
all seen in its text is named as well; its warning carries everything the node uses and prints what `Made.told` lets through.

題名: プロジェクトの作り手のうち、ノードが依存先として読まないものは、ノードの使うことになりうるものを作りうるなら、警告がそのものと作り手を挙げ、することのすべては文字列に無いなら、警告が作り手を挙げ、使うことになりうるもののすべてを持つ

「使うことになりうるもの」（`Uses`）は、使う関数の本体や、読むビューが、また使うものを含む。「作りうる」（`Maker.Makes`）は、文の種類によらない。

述べていないこと: 2 つ目の警告の文に書く名前は、持つもののうち `Made.told` を満たすものだけである。ビューと、データセットの書かれていない関数の名前と、GoogleSQL の名前空間（`NET`、`ML` など）と同じ名前のデータセットの、2 つの部分だけの名前は、書かない。
また、使うものは、SQL の文字列から取る（`RawNode.usesShown`）。名前がどこかに書かれていれば、呼び出しの書き方によらず数える。解析器の答えが挙げるものとの照らし合わせは、断る側（`Translate.makers_ordered`）だけがする。

変数:
* `writers` — 成果物のすべての要素が送る SQL
* `sources` — 外部の入力テーブルの名前
* `nodes` — プロジェクトのノード
* `n` — 使うノード
* `x` — 作り手。例: `DROP FUNCTION p.ds.fn1` を送る `on-run-end` のフック
* `o` — 使うことになりうるもの。例: 関数 `p.ds.fn1` -/
theorem makers_told (writers : List Writer) (sources : List String) {nodes : List RawNode} {n : RawNode} (hn : n ∈ nodes) {x : Maker} (hx : x ∈ makers writers nodes)
    (ho : x.entry.name ≠ n.origin) (hb : ¬Reads nodes n x.entry.name) :
    (∀ o, Uses (makers writers nodes) (n.usesShown writers nodes) o → x.Makes o → ∃ t, madeWarning n o x.entry.name t ∈ makerWarnings writers sources nodes) ∧
    (x.entry ∈ writers → x.entry.unclear = true → ∃ ts os es, hiddenWarning n ts os es ∈ makerWarnings writers sources nodes ∧ x.entry.name ∈ es ∧
      ts = ((n.name :: n.declaredDeps).filter fun t => !n.beside.contains t).eraseDups ∧ ∀ o, Uses (makers writers nodes) (n.usesShown writers nodes) o → o ∈ os) := by
  have hu := List.mem_map_of_mem (f := fun n : RawNode => (n, n.usesShown writers nodes)) hn
  have hb : ((readLinks nodes).from n.waitsFor).contains x.entry.name = false := by
    rw [← Bool.not_eq_true, Std.HashSet.contains_iff_mem]; exact fun h => hb (from_reached h)
  constructor
  · intro o hs hm
    unfold makerWarnings
    obtain ⟨y, hy, e⟩ := mem_strangers (n := n) (before := (readLinks nodes).from n.waitsFor) (List.mem_map_of_mem (f := Maker.entry) (Index.mem_of
      (indexOf (makers writers nodes) (Std.HashSet.ofList ((nodes.map fun n : RawNode => (n, n.usesShown writers nodes)).flatMap (·.2) ++ (makers writers nodes).flatMap (·.uses))).toList) makers_lists hx hm)) ho hb
    exact ⟨turnOf ((NodeTurns.of nodes).at n) y, List.mem_flatMap.2 ⟨_, hu, List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨o, mem_usedOf _ makers_lists hs, List.mem_map.2 ⟨y, hy, by rw [e]; rfl⟩⟩))⟩⟩
  · intro hw hc
    obtain ⟨y, hy, e⟩ := mem_strangers (n := n) (before := (readLinks nodes).from n.waitsFor) (List.mem_filter.2 ⟨hw, hc⟩) ho hb
    have he : x.entry.name ∈ (strangers ((readLinks nodes).from n.waitsFor) n (writers.filter (·.unclear))).map (·.name) := List.mem_map.2 ⟨y, hy, e⟩
    have note : ∀ {es : List String}, x.entry.name ∈ es → ∀ ts os, hiddenWarning n ts os es ∈ hiddenNote n ts os es := fun {es} he ts os => by
      rw [hiddenNote, ite_eq_right (by rw [List.isEmpty_iff]; exact List.ne_nil_of_mem he)]
      exact List.mem_singleton.2 rfl
    unfold makerWarnings
    exact ⟨_, _, _, List.mem_flatMap.2 ⟨_, hu, List.mem_append_left _ (note he _ _)⟩, he, rfl, fun o hs => mem_usedOf _ makers_lists hs⟩

/-- **Whoever writes a table that a node reads or makes, or makes it without rows, is named, unless it is verified with the node.** Left out are the tables that the node writes beside its own: there the names of the readings say it
(`writersBeside_all`).

題名: ノードの読むか作るテーブルに書きうるか、それを行の無いものとして作りうる、プロジェクトの要素のうち、ノードが依存先として読まないものは、警告がテーブルと要素を挙げる

述べていないこと: 文からは書くと分からない要素（`makers_told` が挙げる）。

変数:
* `writers` — 成果物のすべての要素が送る SQL
* `sources` — 外部の入力テーブルの名前
* `nodes` — プロジェクトのノード
* `n` — 読むか作るノード
* `x` — 書く要素。例: `INSERT INTO p.raw.log` を送る操作
* `t` — テーブル。例: `p.raw.log`。`hm`: `x` は、`t` という名前のノードの要素ではない -/
theorem written_told {writers : List Writer} {sources : List String} {nodes : List RawNode} {n : RawNode} (hn : n ∈ nodes) {x : Writer} (hx : x ∈ senders writers) {t : String}
    (ht : t ∈ n.name :: n.declaredDeps) (hs : n.beside.contains t = false) (hw : x.touches t = true) (hm : ∀ m ∈ nodes, m.name = t → m.origin ≠ x.name) (ho : x.name ≠ n.origin) (hb : ¬Reads nodes n x.name) :
    ∃ turn live mid, writtenWarning n t x.name (sources.contains t) turn live mid ∈ makerWarnings writers sources nodes := by
  have hu := List.mem_map_of_mem (f := fun n : RawNode => (n, n.usesShown writers nodes)) hn
  have hb : ((readLinks nodes).from n.waitsFor).contains x.name = false := by
    rw [← Bool.not_eq_true, Std.HashSet.contains_iff_mem]; exact fun h => hb (from_reached h)
  have hf : x ∈ (writersOf (mentions (senders writers)) t).filter fun x => !(nodes.filterMap fun n => if n.name == t then some n.origin else none).contains x.name := by
    refine List.mem_filter.2 ⟨writersOf_all hx hw, ?_⟩
    rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
    intro h
    obtain ⟨m, h1, h2⟩ := List.mem_filterMap.1 h
    split at h2
    · rename_i e; exact hm m h1 (beq_iff_eq.1 e) (Option.some.inj h2)
    · cases h2
  obtain ⟨y, hy, e⟩ := mem_strangers hf ho hb
  have hts : t ∈ ((n.name :: n.declaredDeps).filter fun t => !n.beside.contains t).eraseDups := List.mem_eraseDups.2 (List.mem_filter.2 ⟨ht, by rw [hs]; rfl⟩)
  obtain ⟨turn, live, mid, h⟩ := writtenNotes_mem (nodes := nodes) (t := t) (input := sources.contains t) (around := fun _ => (NodeTurns.of nodes).at n) hy
  refine ⟨turn, live, mid, ?_⟩
  unfold makerWarnings
  refine List.mem_flatMap.2 ⟨_, hu, List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨t, hts, ?_⟩)))⟩
  dsimp only
  rw [Std.HashSet.contains_ofList, Std.HashMap.getD_ofList_of_mem (v := (writersOf (mentions (senders writers)) t).filter fun x => !(nodes.filterMap fun n => if n.name == t then some n.origin else none).contains x.name) (beq_self_eq_true t)
      (List.pairwise_map.2 (Std.HashSet.distinct_toList.imp fun h => h)) (List.mem_map.2 ⟨t, ?_, rfl⟩)]
  · exact e ▸ h
  · rw [Std.HashSet.mem_toList, Std.HashSet.mem_ofList, List.contains_iff_mem]
    exact List.mem_flatMap.2 ⟨_, hu, ht⟩

end Flowtract.Adapter
