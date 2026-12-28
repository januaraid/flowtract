import Flowtract.Adapter.Makers

/-!
# Flowtract.Adapter.OneName — a table or view and a model do not have one name

In one dataset BigQuery keeps no table or view beside a model of the same name. Observed on 2026-12-28, each statement once, with invented names: where a model stands, `CREATE TABLE` ends with
"Already Exists" and `CREATE OR REPLACE TABLE` with "is not allowed for this operation because it currently has type MODEL"; where a table stands, `CREATE MODEL` and `CREATE OR REPLACE MODEL` end
with "is not allowed for this operation because it is currently a table". A finite observation and no guarantee of the documentation; what follows from it here is a refusal, never an acceptance.
A view was not tried; it is refused in the same way.

So a project in which entries make both, or in which a node uses a model where an entry makes a table, has a run that fails, or a run in which the node meets the other object.
Everything about this rule is in this file, except its call (`Translate.makerFault?`).
-/

namespace Flowtract.Adapter

/-- 意味: 近い順に並べた前の語が、`CREATE`、`CREATE OR REPLACE` と、`MATERIALIZED`、`EXTERNAL`、`SNAPSHOT` だけの続きであること。`TEMP` のあるものは、スクリプトとともに消えるので、除く。 -/
def afterCreate (before : List Word) : Bool :=
  (before.dropWhile fun w => ["or", "replace", "materialized", "external", "snapshot"].any (w.is ·)).head?.any (·.is "create")

/-- 意味: 語の並びの中の `CREATE` の文が、`kinds` の語の後に書く名前。`before` は、並びの前の語（近い順）。 -/
def createdIn (kinds : List String) : (before : List Word) → List Word → List String
  | _, [] => []
  | before, w :: ws => (if kinds.any (w.is ·) && afterCreate before then ((pathAt (pastIf ws)).map (·.1)).toList else []) ++ createdIn kinds (w :: before) ws

theorem createdIn_mem {kinds : List String} {w : Word} {b : List Word} {n : String} {r : List Word} (hk : kinds.any (w.is ·) = true) (hn : pathAt (pastIf b) = some (n, r)) :
    ∀ {a before : List Word}, afterCreate (a.reverse ++ before) = true → n ∈ createdIn kinds before (a ++ w :: b)
  | [], before, h => by
    have h : afterCreate before = true := by simpa using h
    simp [createdIn, hk, h, hn]
  | c :: a, before, h => List.mem_append_right _ (createdIn_mem (a := a) hk hn (by simpa using h))

/-- 意味: 要素の送る文が、`CREATE` で、`kinds` の語の後に名前を書いて作るもの。 -/
def Writer.creates (x : Writer) (kinds : List String) : List String := x.sent.flatMap (createdIn kinds [])

/-- 意味: ノードが作るテーブルとビューの名前。操作では、`CREATE` の文が書くものだけ。操作の名前は、モデルの名前でもありうる。 -/
def RawNode.tablesMade (n : RawNode) : List String :=
  (if n.kind = .operation then [] else [n.name]) ++ ({ name := n.origin, texts := n.ownTexts } : Writer).creates ["table", "view"]

/-- 意味: 使うものがモデルなら、その名前で書かれうるもののうち、`names` にある初めのもの。 -/
def clashOf (names : List String) (o : Made) : Option (String × String) := match o with
  | .model m => (names.find? (Made.model m).named).map (m, ·)
  | _ => none

/-- 意味: ノード `n`（直接に使うものは `own`）の使うことになりうるモデルと同じ名前のテーブルかビューを、プロジェクトの要素が作るか、`n` の作るテーブルかビューと同じ名前のモデルを、プロジェクトの要素が作るとき、
モデルの名前と、テーブルの名前。`tables` と `models` は、プロジェクトの作るものの名前。無ければ「なし」。 -/
def twoKinds? {ms : List Maker} (m : Index ms) (tables models : List String) (n : RawNode) (own : List Made) : Option (String × String) :=
  ((usedOf m own).findSome? (clashOf tables)).or (n.tablesMade.findSome? fun t => (clashOf models (.model t)).map Prod.swap)

/-- 意味: プロジェクトの要素とノードが作るテーブルとビューの名前。 -/
def tablesOf (ms : List Maker) (nodes : List RawNode) : List String := nodes.flatMap RawNode.tablesMade ++ ms.flatMap (·.entry.creates ["table", "view"])

/-- 意味: プロジェクトの要素が、`CREATE MODEL` で作るモデルの名前と、変換が読んだ文の後に在るモデルの名前。 -/
def modelsMade (ms : List Maker) : List String := ms.flatMap fun x => x.entry.creates ["model"] ++ (x.models.filter (·.2)).map (·.1)

theorem clashOf_none {names : List String} {m : String} (h : clashOf names (.model m) = none) : ∀ t ∈ names, (Made.model m).named t = false := fun t ht => by
  simpa using List.find?_eq_none.1 (Option.map_eq_none_iff.1 h) t ht

/-- 題名: 断る理由が無ければ、ノードの使うことになりうるモデルの名前では、プロジェクトのどの要素もテーブルもビューも作らず、ノードの作るテーブルとビューの名前では、どの要素もモデルを作らない

述べていないこと: `CREATE` の文に書かれない作り方（`LOAD DATA`、名前の変更、プログラム、実行時に作る文）。プロジェクトの外の作るもの。

変数:
* `ms` — プロジェクトの作り手のすべて
* `i` — 作り手を探した表
* `nodes` — プロジェクトのノード
* `n` — ノード
* `own` — それが直接に使うもの
* `m` — 使うことになりうるモデル、または、要素の作るモデル。例: `p.ml.churn`
* `t` — テーブルかビューの名前 -/
theorem kinds_apart {ms : List Maker} {i : Index ms} {nodes : List RawNode} {n : RawNode} {own : List Made} (h : twoKinds? i (tablesOf ms nodes) (modelsMade ms) n own = none)
    (hl : ∀ x ∈ ms, x.lists = x.entry.wordLists) :
    (∀ m, Uses ms own (.model m) → ∀ t ∈ tablesOf ms nodes, (Made.model m).named t = false) ∧ ∀ t ∈ n.tablesMade, ∀ m ∈ modelsMade ms, (Made.model t).named m = false := by
  obtain ⟨h1, h2⟩ := Option.or_eq_none_iff.1 h
  exact ⟨fun m hu => clashOf_none (List.findSome?_eq_none_iff.1 h1 _ (mem_usedOf i hl hu)), fun t ht => clashOf_none (Option.map_eq_none_iff.1 (List.findSome?_eq_none_iff.1 h2 t ht))⟩

/-- 題名: 作られるテーブルとモデルの一覧には、どの要素の送る `CREATE` の文の名前もあり、操作でないノードの名前もある

変数:
* `ms` — プロジェクトの作り手のすべて
* `nodes` — プロジェクトのノード
* `x` — 作り手
* `a`、`w`、`b` — その送る文の語。`w` は、名前の前の語。例: `CREATE OR REPLACE TABLE p.ml.churn` の `TABLE`
* `t` — 書かれた名前
* `r` — その後の語
* `n` — ノード -/
theorem created_listed {ms : List Maker} {nodes : List RawNode} :
    (∀ x ∈ ms, ∀ a w b t r, (a ++ w :: b) ∈ x.entry.sent → afterCreate a.reverse = true → pathAt (pastIf b) = some (t, r) →
      ((w.is "table" || w.is "view") = true → t ∈ tablesOf ms nodes) ∧ (w.is "model" = true → t ∈ modelsMade ms)) ∧
    ∀ n ∈ nodes, n.kind ≠ .operation → n.name ∈ tablesOf ms nodes := by
  refine ⟨fun x hx a w b t r hs ha hp => ⟨fun hw => ?_, fun hw => ?_⟩, fun n hn hk => ?_⟩
  · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨x, hx, List.mem_flatMap.2 ⟨_, hs, createdIn_mem (by simpa using hw) hp (by simpa using ha)⟩⟩)
  · exact List.mem_flatMap.2 ⟨x, hx, List.mem_append_left _ (List.mem_flatMap.2 ⟨_, hs, createdIn_mem (by simpa using hw) hp (by simpa using ha)⟩)⟩
  · exact List.mem_append_left _ (List.mem_flatMap.2 ⟨n, hn, by simp [RawNode.tablesMade, hk]⟩)

end Flowtract.Adapter
