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

/-- 意味: 要素の SQL の字面が使うもの。定数だけから作る `EXECUTE IMMEDIATE` の文と、関数の本体も読む。 -/
def Writer.uses (x : Writer) : List Made :=
  (x.runs ++ x.bodies).flatMap usesIn

/-- 意味: ノードの SQL の字面から分かる、使うもの。先に置いた関数の定義（`Runs.behind`）の本体も読む。 -/
def RawNode.usesByName (n : RawNode) : List Made := ((n.runs.sqls.map (·.2) ++ n.callers).eraseDups.flatMap usesIn).eraseDups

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

/-- **A view is evaluated by whoever reads it**, so what its query uses counts for the readers, at their time. An operation makes a view by a statement that says VIEW; one that says the word anywhere is
counted as one that may.

意味: ノードが、ビューかマテリアライズドビューであるか、`VIEW` という語を含む文を送る操作であること。 -/
def RawNode.mayShow (n : RawNode) : Bool :=
  n.kind.computed || (n.kind == .operation && ({ name := n.origin, texts := n.ownTexts } : Writer).sent.any fun ws => ws.any (·.is "view"))

/-- 意味: 作り手としてのノード。`first` は、最初に動く要素の名前。 -/
def RawNode.maker (views : Std.HashSet String) (known : String → List Made) (first : Std.HashSet String) (n : RawNode) : Maker :=
  let entry : Writer := { name := n.origin, texts := n.ownTexts, first := first.contains n.origin, defines := n.routines }
  { entry, lists := entry.wordLists, view := if n.mayShow then some n.name else none, uses := n.usesOf views known }

/-- 意味: プロジェクトのノードのうち、ビューでありうるもの（`RawNode.mayShow`）の名前。 -/
def viewNames (nodes : List RawNode) : Std.HashSet String := Std.HashSet.ofList ((nodes.filter (·.mayShow)).map (·.name))

/-- **Every entry and every node, whatever the framework.** A node counts beside its entry, so a routine that a node defines has a maker also where the list of the entries does not show it (`makers_cover`).

意味: プロジェクトの作り手のすべて。成果物のすべての要素と、すべてのノード。`known` は、ノードの名前ごとの、変換が知った使うもの（契約が答えた呼び出しなど）。 -/
def makers (writers : List Writer) (nodes : List RawNode) (known : String → List Made := fun _ => []) : List Maker :=
  let views := viewNames nodes
  let first := Std.HashSet.ofList ((writers.filter (·.first)).map (·.name))
  writers.map (fun x => { entry := x, lists := x.wordLists, uses := x.uses }) ++ nodes.map (·.maker views known first)

/-! ## What makes an object, stated without the search

These statements do not mention the search. What they rest on is how a name is read and compared: `wordsOf` (the words of a text), `Made.word` (the word before the name of a new object), `pathAt` (the name at
a place) and `Made.named` (whether a written name can be the object). -/

/-- 意味: 語の並び `ws` のどこかに、`o` の種類の語と、それに続いて `o` を指しうる名前が書かれていて、前の語から、使われるだけだとは分からないこと。文の種類は問わない。 -/
def NamedIn (o : Made) (ws : List Word) : Prop :=
  ∃ a w b n r, ws = a ++ w :: b ∧ o.word w = true ∧ onlyUsed a.reverse = false ∧ pathAt (pastIf b) = some (n, r) ∧ o.named n = true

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
inductive Awaits (nodes : List RawNode) : String → String → Prop
  | direct {n : RawNode} {b : String} : n ∈ nodes → b ∈ n.declaredDeps ++ n.ordering → Awaits nodes n.name b
  | through {a b c : String} : Awaits nodes a b → Awaits nodes b c → Awaits nodes a c

/-- 意味: 作り手 `x` が、ノード `n` よりも先に終わるか、`n` 自身であること。`x` がどのモデルよりも先に動く（dbt の `on-run-start`）か、`n` が `x` を待つこと。無効にされた要素への依存は、
ノードが無いので、その先へはたどらない。 -/
def Before (nodes : List RawNode) (n : RawNode) (x : Maker) : Prop :=
  x.entry.first = true ∨ x.entry.name = n.origin ∨ x.entry.name ∈ n.declaredDeps ++ n.ordering ∨ ∃ d ∈ n.declaredDeps ++ n.ordering, Awaits nodes d x.entry.name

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
    obtain ⟨a, w, b, n, r, rfl, hw, hu, hp, hn⟩ := hn
    refine Maker.makes_list hl (fun v hv => by subst hv; cases hw) ht ?_ (by simp [makesAt, hw, hu, hp, hn])
    cases o <;> simp only [Made.word, Bool.or_eq_true, Bool.false_eq_true] at hw ⊢
    · exact .inl (.inl (.inl hw))
    all_goals exact .inl (hw.elim (fun h => .inl (.inr h)) .inr)

/-! ## The search -/

/-- 意味: ノードの依存先に、順序だけの依存（アサーションを通るもの）も加えたもの。 -/
def RawNode.awaiting (n : RawNode) : RawNode := { n with declaredDeps := n.declaredDeps ++ n.ordering }

/-- 意味: プロジェクトのノードの依存先を、順序だけの依存も含めて、名前で引けるようにしたもの。プロジェクトに 1 回作る。 -/
def awaitsOf (nodes : List RawNode) : Adapter.Waits := waitsOf (nodes.map (·.awaiting))

/-- 意味: ノード `n` が待つもののすべて。順序だけの依存もたどる。`every` は `awaitsOf`。 -/
def allBefore (every : Adapter.Waits) (n : RawNode) : Std.HashSet String := every.before n.awaiting.declaredDeps

/-- 題名: 順序だけの依存も含めて「待つもの」を、一度に引けるようにした依存先から求めた答えは、毎回すべてのノードを見て求めたものと同じである

変数:
* `nodes` — プロジェクトのノード
* `n` — 待つノード
* `x` — 名前。例: `p.mart.orders` -/
theorem allBefore_eq (nodes : List RawNode) (n : RawNode) (x : String) :
    (allBefore (awaitsOf nodes) n).contains x = (waitsFor (nodes.map (·.awaiting)) nodes.length (n.declaredDeps ++ n.ordering).eraseDups).contains x := by
  rw [allBefore, awaitsOf, before_eq, List.length_map]; rfl

theorem waitsFor_awaits {nodes : List RawNode} {b : String} : ∀ (fuel : Nat) {seen : List String}, b ∈ waitsFor (nodes.map (·.awaiting)) fuel seen → b ∈ seen ∨ ∃ d ∈ seen, Awaits nodes d b
  | 0, _, h => .inl h
  | fuel + 1, seen, h => by
    simp only [waitsFor] at h
    split at h
    · exact .inl h
    have step : ∀ y ∈ (seen ++ ((nodes.map (·.awaiting)).filter fun n => seen.contains n.name).flatMap (·.declaredDeps)).eraseDups, y ∈ seen ∨ ∃ d ∈ seen, Awaits nodes d y := fun y hy => by
      rcases List.mem_append.1 (List.mem_eraseDups.1 hy) with hy | hy
      · exact .inl hy
      · obtain ⟨m, hn, hy⟩ := List.mem_flatMap.1 hy
        obtain ⟨hn, hs⟩ := List.mem_filter.1 hn
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hn
        exact .inr ⟨k.name, by simpa [RawNode.awaiting] using hs, .direct hk hy⟩
    rcases waitsFor_awaits fuel h with h | ⟨d, hd, hw⟩
    · exact step b h
    · rcases step d hd with hd | ⟨e, he, hw'⟩
      · exact .inr ⟨d, hd, hw⟩
      · exact .inr ⟨e, he, .through hw' hw⟩

/-- 意味: `Before` の判定。`before` は、`n` が待つもの（`allBefore`）。 -/
def isBefore (before : Std.HashSet String) (n : RawNode) (x : Maker) : Bool := x.entry.first || x.entry.name == n.origin || before.contains x.entry.name

theorem isBefore_sound {nodes : List RawNode} {n : RawNode} {x : Maker} (h : isBefore (allBefore (awaitsOf nodes) n) n x = true) : Before nodes n x := by
  simp only [isBefore, allBefore_eq, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  rcases h with (h | h) | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ((waitsFor_awaits _ h).imp List.mem_eraseDups.1 fun ⟨d, hd, hw⟩ => ⟨d, List.mem_eraseDups.1 hd, hw⟩))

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

/-- 意味: 使うもの `os` に、それを作りうる作り手が使うもののうち、プロジェクトの作るものを、増えなくなるまで加えたもの。作り手の無いものは、除いてよい。`fuel` は段数。 -/
def allUses {ms : List Maker} (m : Index ms) : Nat → List Made → List Made
  | 0, os => os
  | fuel + 1, os =>
    let next := (os ++ os.flatMap fun o => (m.of o).flatMap fun x => x.uses.filter fun p => !(m.of p).isEmpty).eraseDups
    if next.length = os.eraseDups.length then os else allUses m fuel next

/-- 意味: 使うもの `os` が、作り手の使うものを、すべて含むこと。作り手の無いものは除く。 -/
def closedUses {ms : List Maker} (m : Index ms) (os : List Made) : Bool :=
  os.all fun o => (m.of o).all fun x => x.uses.all fun p => (m.of p).isEmpty || os.contains p

/-- 意味: `own` を直接に使うものが、使うことになりうるもののすべて。作り手の無いものも含む。`allUses` が閉じなければ、どの作り手の使うものも、すべて加える。 -/
def usedOf {ms : List Maker} (m : Index ms) (own : List Made) : List Made :=
  let os := allUses m (ms.length + 1) own
  let os := if closedUses m os && own.all os.contains then os else own ++ ms.flatMap (·.uses)
  (os ++ os.flatMap fun o => (m.of o).flatMap (·.uses)).eraseDups

theorem Index.mem_of {ms : List Maker} (m : Index ms) (hl : ∀ x ∈ ms, x.lists = x.entry.wordLists) {o : Made} {x : Maker} (hx : x ∈ ms) (hm : x.Makes o) : x ∈ m.of o := by
  rw [m.of_eq]; exact List.mem_filter.2 ⟨hx, Maker.makes_of (hl _ hx) hm⟩

theorem mem_usedOf {ms : List Maker} (m : Index ms) (hl : ∀ x ∈ ms, x.lists = x.entry.wordLists) {own : List Made} {o : Made} (ho : Uses ms own o) : o ∈ usedOf m own := by
  unfold usedOf
  dsimp only
  generalize ho' : (if (closedUses m (allUses m (ms.length + 1) own) && own.all (allUses m (ms.length + 1) own).contains) = true then allUses m (ms.length + 1) own else own ++ ms.flatMap (·.uses)) = os
  rw [List.mem_eraseDups]
  have start : ∀ p ∈ own, p ∈ os := fun p hp => by
    subst ho'
    split
    · rename_i h
      simpa using List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).2 p hp
    · exact List.mem_append_left _ hp
  have all : ∀ {p}, Uses ms own p → ∀ y ∈ ms, y.Makes p → p ∈ os := fun hp => by
    induction hp with
    | own h => exact fun _ _ _ => start _ h
    | @through q p x _ hx hm hp ih =>
      intro y hy hy'
      have hq := ih x hx hm
      subst ho'
      split
      · rename_i h
        rw [ite_eq_left h] at hq
        have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).1 _ hq) _ (m.mem_of hl hx hm)) _ hp
        have hne : (m.of p).isEmpty = false := by rw [List.isEmpty_eq_false_iff]; exact List.ne_nil_of_mem (m.mem_of hl hy hy')
        simpa [hne] using this
      · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨x, hx, hp⟩)
  cases ho with
  | own h => exact List.mem_append_left _ (start _ h)
  | through hu hx hm hp => exact List.mem_append_right _ (List.mem_flatMap.2 ⟨_, all hu _ hx hm, List.mem_flatMap.2 ⟨_, m.mem_of hl hx hm, hp⟩⟩)

/-- 意味: ノード `n` の使うもの `own` から始めて、使うことになりうるもの `os` のうち、作り手のどれかが、`n` より先に終わると決まっていないものと、その作り手。`every` は `awaitsOf`。`none` は、無いこと。`os` が閉じていなければ、それ自体を挙げる。 -/
def lateMaker? {ms : List Maker} (m : Index ms) (every : Adapter.Waits) (n : RawNode) (own : List Made) : Option (Made × Option Maker) :=
  let own := own.filter fun o => !(m.of o).isEmpty
  match own with
  | [] => none
  | o :: _ =>
    let before := allBefore every n
    let os := allUses m (ms.length + 1) own
    if closedUses m os && own.all os.contains then os.findSome? fun o => ((m.of o).find? fun x => !isBefore before n x).map fun x => (o, some x)
    else some (o, none)

/-- 題名: 断る理由が無ければ、ノードの使うことになりうるどのものについても、それを作りうるどの作り手も、そのノードより先に終わる

「使うことになりうるもの」は、直接に使うものと、使う関数の本体や、読むビューが、また使うものである。深さは問わない（`Uses`）。「作りうる」は、探し方によらずに述べてある（`Maker.Makes`）。

変数:
* `ms` — プロジェクトの作り手のすべて
* `m` — 作り手を探した表
* `nodes` — プロジェクトのノード
* `n` — 使うノード
* `own` — それが直接に使うもの
* `o` — 使うことになりうるもの。例: モデル `p.ml.churn`
* `x` — 作り手。例: `CREATE OR REPLACE MODEL p.ml.churn` を送る操作 -/
theorem makers_before {ms : List Maker} {m : Index ms} {nodes : List RawNode} {n : RawNode} {own : List Made} (h : lateMaker? m (awaitsOf nodes) n own = none) (hl : ∀ x ∈ ms, x.lists = x.entry.wordLists)
    {o : Made} (ho : Uses ms own o) {x : Maker} (hx : x ∈ ms) (hm : x.Makes o) : Before nodes n x := by
  have mem : ∀ {o x}, x ∈ ms → x.Makes o → x ∈ m.of o := fun hx hm => by
    rw [m.of_eq]; exact List.mem_filter.2 ⟨hx, Maker.makes_of (hl _ hx) hm⟩
  have some : ∀ {o x}, x ∈ ms → x.Makes o → (m.of o).isEmpty = false := fun hx hm => by
    rw [List.isEmpty_eq_false_iff]; exact List.ne_nil_of_mem (mem hx hm)
  unfold lateMaker? at h
  dsimp only at h
  split at h
  · rename_i he
    have none : ∀ p ∈ own, ∀ x ∈ ms, ¬ x.Makes p := fun p hp x hx hm => by
      have := List.filter_eq_nil_iff.1 he p hp
      simp [some hx hm] at this
    have : ∀ {p}, Uses ms own p → p ∈ own := fun hp => by
      induction hp with
      | own h => exact h
      | through _ hx hm _ ih => exact absurd hm (none _ ih _ hx)
    exact absurd hm (none _ (this ho) _ hx)
  · split at h
    · rename_i hc
      obtain ⟨hc, hin⟩ := Bool.and_eq_true_iff.1 hc
      have all : ∀ {p}, Uses ms own p → ∀ y ∈ ms, y.Makes p → p ∈ allUses m (ms.length + 1) (own.filter fun o => !(m.of o).isEmpty) := fun hp => by
        induction hp with
        | own h => exact fun y hy hm => by simpa using List.all_eq_true.1 hin _ (List.mem_filter.2 ⟨h, by simp [some hy hm]⟩)
        | through _ hx hm hp ih =>
          intro y hy hy'
          have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 hc _ (ih _ hx hm)) _ (mem hx hm)) _ hp
          simpa [some hy hy'] using this
      have h1 := List.find?_eq_none.1 (Option.map_eq_none_iff.1 (List.findSome?_eq_none_iff.1 h o (all ho x hx hm))) x (mem hx hm)
      exact isBefore_sound (by simpa using h1)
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
      (n.mayShow = true → x.Makes (.view n.name)) ∧ x.uses = n.usesOf (viewNames nodes) known :=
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

意味: `n` が、宣言された依存だけをたどって待つもの。どれも、検証の対象の依存閉包に入り、変換される。順序だけの依存（アサーションを通るもの）は、たどらない。`waits` は `waitsOf`。 -/
def readBefore (waits : Adapter.Waits) (n : RawNode) : Std.HashSet String := waits.before n.declaredDeps

/-- 意味: 要素 `x` の、ノード `n` から見た順。`n` の依存閉包に入らないもの（`readBefore`）について述べる。`every` は `awaitsOf`。 -/
def turnOf (every : Adapter.Waits) (nodes : List RawNode) (n : RawNode) (x : Writer) : Turn :=
  if x.first then .first else if (allBefore every n).contains x.name then .ordered else
  if x.last || nodes.any (fun m => m.origin == x.name && let b := allBefore every m; b.contains n.name || b.contains n.origin) then .after else .unknown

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
  let waits := waitsOf nodes
  let every := awaitsOf nodes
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
  let folded := (nodes.map (·.name)).foldl (fun (m : Std.HashMap String (List String)) x => m.insert x.toLower (x :: m.getD x.toLower [])) {}
  users.flatMap fun (n, os) =>
    let before := readBefore waits n
    let used := usedOf made os
    let ts := ((n.name :: n.declaredDeps).filter fun t => !n.beside.contains t).eraseDups
    hiddenNote n ts used ((strangers before n unclear).map (·.name)) ++
    ((used.flatMap fun o => (strangers before n ((made.of o).map (·.entry))).map fun x => madeWarning n o x.name (turnOf every nodes n x)) ++
      (((n.name :: n.declaredDeps).eraseDups.flatMap fun t => ((folded.getD t.toLower []).filter (· != t)).eraseDups.map fun x =>
        ({ code := "table_name_differs_in_case", subject := t ++ ", used by " ++ n.name ++ ", and " ++ x, confirm := casePremise, node := n.name } : Warning)) ++
      ts.flatMap fun t => (strangers before n (written.getD t [])).map fun x =>
        { code := "table_written_elsewhere", subject := t ++ ", used by " ++ n.name ++ ", written by " ++ x.name, confirm := writtenPremise (inputs.contains t) (turnOf every nodes n x), node := n.name }))

/-- **Whatever entry of the project can make, change or drop what a node uses is named, unless it is verified with the node.** It makes no difference whether it is an operation, a hook before or after all
models, the hook of a model or a function of dbt, whether it creates or drops, whether the node uses the object itself or through a view or a function, and when the entry runs. An entry whose doings are not
all seen in its text is named as well, together with everything the node uses.

題名: プロジェクトの作り手のうち、ノードが依存先として読まないものは、ノードの使うことになりうるものを作りうるなら、警告がそのものと作り手を挙げ、することのすべては文字列に無いなら、警告が作り手と、使うことになりうるもののすべてを挙げる

「使うことになりうるもの」（`Uses`）は、使う関数の本体や、読むビューが、また使うものを含む。「作りうる」（`Maker.Makes`）は、文の種類によらない。

述べていないこと: 警告は、SQL の字面が挙げる名前について述べる。変換だけが知る呼び出しは、`Translate.makers_ordered` が扱う。

変数:
* `writers` — 成果物のすべての要素が送る SQL
* `sources` — 外部の入力テーブルの名前
* `nodes` — プロジェクトのノード
* `n` — 使うノード
* `x` — 作り手。例: `DROP FUNCTION p.ds.fn1` を送る `on-run-end` のフック
* `o` — 使うことになりうるもの。例: 関数 `p.ds.fn1` -/
theorem makers_told (writers : List Writer) (sources : List String) {nodes : List RawNode} {n : RawNode} (hn : n ∈ nodes) {x : Maker} (hx : x ∈ makers writers nodes)
    (ho : x.entry.name ≠ n.origin) (hb : (readBefore (waitsOf nodes) n).contains x.entry.name = false) :
    (∀ o, Uses (makers writers nodes) (n.usesOf (viewNames nodes) fun _ => []) o → x.Makes o → ∃ t, madeWarning n o x.entry.name t ∈ makerWarnings writers sources nodes) ∧
    (x.entry ∈ writers → x.entry.unclear = true → ∃ ts os es, hiddenWarning n ts os es ∈ makerWarnings writers sources nodes ∧ x.entry.name ∈ es ∧
      ts = ((n.name :: n.declaredDeps).filter fun t => !n.beside.contains t).eraseDups ∧ ∀ o, Uses (makers writers nodes) (n.usesOf (viewNames nodes) fun _ => []) o → o ∈ os) := by
  have hu := List.mem_map_of_mem (f := fun n : RawNode => (n, n.usesOf (viewNames nodes) fun _ => [])) hn
  constructor
  · intro o hs hm
    unfold makerWarnings
    obtain ⟨y, hy, e⟩ := mem_strangers (n := n) (before := readBefore (waitsOf nodes) n) (List.mem_map_of_mem (f := Maker.entry) (Index.mem_of
      (indexOf (makers writers nodes) (Std.HashSet.ofList ((nodes.map fun n : RawNode => (n, n.usesOf (viewNames nodes) fun _ => [])).flatMap (·.2) ++ (makers writers nodes).flatMap (·.uses))).toList) makers_lists hx hm)) ho hb
    exact ⟨turnOf (awaitsOf nodes) nodes n y, List.mem_flatMap.2 ⟨_, hu, List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨o, mem_usedOf _ makers_lists hs, List.mem_map.2 ⟨y, hy, by rw [e]⟩⟩))⟩⟩
  · intro hw hc
    obtain ⟨y, hy, e⟩ := mem_strangers (n := n) (before := readBefore (waitsOf nodes) n) (List.mem_filter.2 ⟨hw, hc⟩) ho hb
    have he : x.entry.name ∈ (strangers (readBefore (waitsOf nodes) n) n (writers.filter (·.unclear))).map (·.name) := List.mem_map.2 ⟨y, hy, e⟩
    have note : ∀ {es : List String}, x.entry.name ∈ es → ∀ ts os, hiddenWarning n ts os es ∈ hiddenNote n ts os es := fun {es} he ts os => by
      rw [hiddenNote, ite_eq_right (by rw [List.isEmpty_iff]; exact List.ne_nil_of_mem he)]
      exact List.mem_singleton.2 rfl
    unfold makerWarnings
    exact ⟨_, _, _, List.mem_flatMap.2 ⟨_, hu, List.mem_append_left _ (note he _ _)⟩, he, rfl, fun o hs => mem_usedOf _ makers_lists hs⟩

end Flowtract.Adapter
