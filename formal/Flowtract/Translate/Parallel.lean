import Flowtract.Translate.Graph
import Flowtract.ParallelSeen

/-!
# Flowtract.Translate.Parallel — a delivered closure, run in parallel

The conversion evaluates the nodes of the closure one after another. `step_settled` says that the closure it delivers has what this needs: whenever a node writes a table that another one reads, also
through views, or writes, the declared dependencies say which is first. So the theorems of `Flowtract.Parallel` apply to it.

This is about the order of the nodes only. What a statement computes is a parameter here; that the statements of a node compute what the conversion says is the subject of the theorems about one run
after another (`Verify.verified_run`). A temporary or intermediate table of a node, and a script variable, count as tables that no other node touches (`Private`).
-/

namespace Flowtract.Translate

open Flowtract.Adapter (Earlier)
open Flowtract.Parallel

/-- The definition of a view is read when a statement that names the view runs.

意味: ノード `n` の文が、テーブル `t` を読むこと。自分の名前で挙げるか、挙げたビューの定義を開いて読む。 -/
inductive Delivered.Sees (d : Delivered) (n : CoreNode) : String → Prop
  | reads {t} : t ∈ n.reads → d.Sees n t
  | through {v : CoreNode} {t} : v ∈ d.nodes → d.Sees n v.name → t ∈ v.reads → d.Sees n t

/-- 意味: `js` のうち、`j` のほかのノードの文が、どれも、テーブル `t` を読みも書きもしないこと。例: 一時テーブル、ツールが更新の前に作る途中のテーブル。 -/
def Private {V : Type} (js : List (Job V)) (j : Job V) (t : String) : Prop := ∀ k ∈ js, k.name ≠ j.name → ∀ u ∈ k.stmts, t ∉ u.reads ∧ t ∉ u.writes

/-- What the statements of a node may do. The tables it only writes beside its own (`RawNode.beside`) are left out, if another node touches them.

意味: 名前と依存先と文を持つ `j` が、変換のノード `n` を表すこと。名前と依存先が同じで、どの文も、書くのは、自分のテーブルと、自分が残すほかのテーブルだけで、読むのは、それらと、`n` の文がビューを開いて読むテーブル
だけである。ほかに、並び `js` のどのノードも触れないテーブル（`Private`）は、読んでも書いてもよい。 -/
structure Delivered.Plays {V : Type} (d : Delivered) (js : List (Job V)) (n : CoreNode) (j : Job V) : Prop where
  name : j.name = n.name
  deps : j.deps = n.dependencies
  writes : ∀ u ∈ j.stmts, ∀ t ∈ u.writes, (t = n.name ∨ t ∈ (n.source.others n.name).map (·.1)) ∨ Private js j t
  reads : ∀ u ∈ j.stmts, ∀ t ∈ u.reads, (d.Sees n t ∨ t = n.name ∨ t ∈ (n.source.others n.name).map (·.1)) ∨ Private js j t

/-- 意味: 変換のノードの並びを、同じ順に並ぶ、文の並びを持つノードが、1 つずつ表すこと（`Delivered.Plays`）。`all` は、並行に動くもの全部。 -/
inductive Delivered.Played {V : Type} (d : Delivered) (all : List (Job V)) : List CoreNode → List (Job V) → Prop
  | nil : d.Played all [] []
  | cons {n ns j js} : d.Plays all n j → d.Played all ns js → d.Played all (n :: ns) (j :: js)

section
variable {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d)
include h

/-- **Nothing is lost by evaluating the nodes one after another.**

題名: 渡された変換のノードを、宣言された順序だけを守って並行に実行しても、終わりの内容は、並びのとおりに 1 つずつ実行して得られるもののどれかであり、並行な実行が失敗しうるなら、1 つずつの実行も失敗しうる

前提とすること: 文は、始まった時点の内容を読み、書いたものは、終わったときに一度に現れる。文の結果は、読むテーブルの内容だけで決まる。文が値を読む変数も、ほかのノードが触れないテーブルとして数える。

述べていないこと: ノードの前後の文が自分のテーブルのほかに書くテーブル（`RawNode.beside`）で、ほかのノードも読むか書くもの。それは、読むたびに、どの行が在ってもよいとして変換されている。それぞれの文の計算することが、変換の言うとおりであること（証明目標についての定理が、1 つずつの実行について述べる）。閉包の外の
ものが、閉包の読むテーブルに書かないこと（外部で確認する前提）。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `V` — テーブルの内容の型
* `js` — 変換のノードを並びのとおりに表す、文の並びを持つノード
* `s` — 実行の前の内容
* `c` — 並行な実行のどこかの状態 -/
theorem step_parallel {V : Type} {js : List (Job V)} (hj : d.Played js d.nodes js) {s : Contents V} {c : State V} (hr : Reaches js s c) :
    (c.complete js → Serial (inTurn js) s c.now) ∧ (c.breaks js → SerialFails (inTurn js) s) := by
  suffices hs : Settled js from ⟨parallel_serial hs hr, parallel_fails hs hr⟩
  obtain ⟨_, _, _, _, hread⟩ := step_reads_declared h
  obtain ⟨-, before⟩ := step_needed h
  have hnd : (d.nodes.map (·.name)).Nodup := (step_apart h).1
  have back : ∀ {ns : List CoreNode} {ks : List (Job V)}, d.Played js ns ks → ks.map (fun j => (j.name, j.deps)) = ns.map (fun n => (n.name, n.dependencies)) ∧
      ∀ j ∈ ks, ∃ n ∈ ns, d.Plays js n j := by
    intro ns ks h
    induction h with
    | nil => exact ⟨rfl, fun _ h => by cases h⟩
    | cons h1 _ ih =>
      refine ⟨by rw [List.map_cons, List.map_cons, ih.1, h1.name, h1.deps], fun j hj => ?_⟩
      rcases List.mem_cons.1 hj with rfl | hj
      · exact ⟨_, List.mem_cons_self, h1⟩
      · obtain ⟨n, hn, hp⟩ := ih.2 j hj
        exact ⟨n, List.mem_cons_of_mem _ hn, hp⟩
  obtain ⟨hpair, hplay⟩ := back hj
  have hnames : js.map (·.name) = d.nodes.map (·.name) := by
    have := congrArg (List.map (·.1)) hpair
    simpa [Function.comp_def] using this
  have edge : ∀ {x t}, (x, t) ∈ waits js ↔ ∃ n ∈ d.nodes, n.name = x ∧ t ∈ n.dependencies := by
    intro x t
    rw [mem_waits]
    constructor
    · rintro ⟨j, hj, rfl, ht⟩
      obtain ⟨n, hn, hp⟩ := hplay j hj
      exact ⟨n, hn, hp.name.symm, hp.deps ▸ ht⟩
    · rintro ⟨n, hn, rfl, ht⟩
      have := hpair ▸ List.mem_map.2 ⟨n, hn, rfl⟩
      obtain ⟨j, hj, e⟩ := List.mem_map.1 this
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      exact ⟨j, hj, e1, e2 ▸ ht⟩
  -- a chain of dependencies between nodes goes up in the list
  have up : ∀ {a b}, Earlier (waits js) a b → a ∈ d.nodes.map (·.name) → (d.nodes.map (·.name)).idxOf a < (d.nodes.map (·.name)).idxOf b := by
    intro a b hab ha
    induction hab with
    | dep h1 =>
      obtain ⟨n, hn, rfl, ht⟩ := edge.1 h1
      exact before n hn _ ht ha
    | @step b k h1 h2 ih =>
      obtain ⟨n, hn, rfl, ht⟩ := edge.1 h1
      have : ∃ y, (k, y) ∈ waits js := by cases h2 with | dep h => exact ⟨_, h⟩ | step h _ => exact ⟨_, h⟩
      obtain ⟨y, hy⟩ := this
      obtain ⟨m, hm, rfl, -⟩ := edge.1 hy
      exact Nat.lt_trans ih (before n hn _ ht (List.mem_map_of_mem hm))
  have dep : ∀ {n t}, n ∈ d.nodes → t ∈ n.reads → Earlier (waits js) t n.name := by
    intro n t hn ht
    obtain ⟨raw, -, -, e, hr, -⟩ := hread n hn
    exact .dep (edge.2 ⟨n, hn, rfl, e ▸ (hr t ht).1⟩)
  have waited : ∀ {a b}, Waits (d.nodes.map fun m => (m.name, m.dependencies)) a b → a = b ∨ Earlier (waits js) a b := by
    intro a b hw
    induction hw with
    | self => exact .inl rfl
    | step h1 h2 _ ih =>
      obtain ⟨n, hn, e⟩ := List.mem_map.1 h1
      cases e
      have he := edge.2 ⟨n, hn, rfl, Adapter.awaited_sub h2⟩
      exact .inr (ih.elim (fun e => e ▸ .dep he) (.step he))
  -- what a node leaves is before every node that names it, and that node is another one
  have left : ∀ {m n t}, m ∈ d.nodes → n ∈ d.nodes → t = m.name ∨ t ∈ (m.source.others m.name).map (·.1) → t ∈ n.reads → Earlier (waits js) m.name n.name := by
    intro m n t hm hn hw ht
    rcases hw with rfl | hw
    · exact dep hn ht
    · obtain ⟨-, h2, -, h4, -⟩ := step_operations h m hm t hw
      obtain ⟨raw, -, -, e, hr, -⟩ := hread n hn
      refine (waited (h2 n hn (e ▸ (hr t ht).1))).resolve_left fun e => h4 ?_
      rwa [GoogleSql.Tree.unique_of_nodup hnd hm hn e]
  have sees : ∀ {n x}, n ∈ d.nodes → d.Sees n x → x ∈ n.reads ∨ ∃ v ∈ d.nodes, Earlier (waits js) v.name n.name ∧ x ∈ v.reads := by
    intro n x hn hx
    induction hx with
    | reads ht => exact .inl ht
    | through hv _ ht ih =>
      rcases ih with ih | ⟨w, hw, h1, h2⟩
      · exact .inr ⟨_, hv, dep hn ih, ht⟩
      · exact .inr ⟨_, hv, (dep hw h2).trans h1, ht⟩
  -- two nodes never write the same table
  have once : ∀ {m n t}, m ∈ d.nodes → n ∈ d.nodes → t = m.name ∨ t ∈ (m.source.others m.name).map (·.1) → t = n.name ∨ t ∈ (n.source.others n.name).map (·.1) → m.name = n.name := by
    intro m n t hm hn h1 h2
    rcases h1 with rfl | h1 <;> rcases h2 with h2 | h2
    · exact h2
    · exact absurd rfl ((step_operations h n hn _ h2).1 m hm)
    · exact absurd h2.symm ((step_operations h m hm _ h1).1 n hn)
    · exact (step_operations h n hn _ h2).2.2.1 m hm h1
  refine ⟨hnames ▸ hnd, ?_, fun a ha b hb hne u hu v hv t ht hv' => ?_, fun a ha hd => ?_⟩
  · refine List.pairwise_iff_getElem.2 fun x y hx hy hxy hab => ?_
    have hlen : js.length = d.nodes.length := by simpa using congrArg List.length hnames
    have e : ∀ (z : Nat) (hz : z < js.length), (js[z]).name = (d.nodes.map (·.name))[z]'(by simpa [← hlen] using hz) := fun z hz => by
      rw [← List.getElem_map (f := Job.name) (h := by simpa using hz)]; exact List.getElem_of_eq hnames _
    have hi : ∀ (z : Nat) (hz : z < js.length), (d.nodes.map (·.name)).idxOf (js[z]).name = z := fun z hz => by
      rw [e z hz]; exact hnd.idxOf_getElem z _
    have := up hab (by rw [e y hy]; exact List.getElem_mem _)
    rw [hi x hx, hi y hy] at this
    omega
  · obtain ⟨m, hm, pm⟩ := hplay a ha
    obtain ⟨n, hn, pn⟩ := hplay b hb
    rcases pm.writes u hu t ht with hw | hw
    case inr => exact absurd hv' (not_or.2 (hw b hb (Ne.symm hne) v hv))
    have hne' : m.name ≠ n.name := by rw [← pm.name, ← pn.name]; exact hne
    rw [pm.name, pn.name]
    have own : ¬(t = n.name ∨ t ∈ (n.source.others n.name).map (·.1)) := fun h2 => hne' (once hm hn hw h2)
    rcases hv' with hv' | hv'
    · rcases pn.reads v hv t hv' with (h1 | h1) | h1
      · rcases sees hn h1 with h1 | ⟨w, hw', h1, h2⟩
        · exact .inl (left hm hn hw h1)
        · exact .inl ((left hm hw' hw h2).trans h1)
      · exact absurd h1 own
      · exact absurd ht (h1 a ha hne u hu).2
    · rcases pn.writes v hv t hv' with h1 | h1
      · exact absurd h1 own
      · exact absurd ht (h1 a ha hne u hu).2
  · obtain ⟨n, hn, hp⟩ := hplay a ha
    have := up (.dep (mem_waits.2 ⟨a, ha, rfl, hd⟩)) (hp.name ▸ List.mem_map_of_mem hn)
    omega

end

/-- **What a node reads as left by earlier runs is what the run began with.** The order is the one of the whole project, so that the node that writes the table may lie outside the closure.

題名: 前までの実行が残した内容を読むとされるノードの文を実行するノードが終わるまで、プロジェクトのどのノードを並行に実行していても、そのテーブルの内容は、実行の始まりの内容か、無いテーブルを行の無いものとして作っただけのものである。作る文がどれか 1 つでも終わっていれば、必ず、作った後のものである

前提とすること: ツールが、宣言された順序を守ること。テーブルへ書くプロジェクトの要素が、テーブルを作るノードか、書くと読み取った要素（`writers`）であること。読むノードを待たない要素の、`AS` の無い CREATE TABLE IF NOT EXISTS が、
無いテーブルを行の無いものとして作るだけのこと（閉包の中では、変換が確かめる。`GoogleSql.Tree.begun_script`）。

述べていないこと: プロジェクトの外の何かがテーブルに書き込まないこと（外部で確認する前提に挙げる）。始まりの内容がどのようなものか（作者の前提による）。

変数:
* `sources` — 宣言されたソース
* `writers` — プロジェクトの要素の送る SQL
* `declared` — 作者の宣言
* `nodes` — プロジェクトのノード
* `n` — 読むノード。ビューでもよい
* `t` — 読むテーブル。例: `p.d.t`
* `V` — テーブルの内容の型
* `f` — 無いテーブルを、行の無いテーブルにし、在るテーブルをそのままにする変え方
* `js` — プロジェクトのノードを表す、文の並びを持つノード
* `j` — そのうち、`n` の問い合わせを実行するもの（`RunsFor`）。`n` がビューでなければ、`n` を表すもの
* `s` — 実行の前の内容
* `c` — 並行な実行のどこかの状態
* `m`、`k`、`u` — 書くノードと、その文の番号と、その文 -/
theorem past_untouched {sources : List String} {writers : List Adapter.Writer} {declared : List Schema.Table} {nodes : List Adapter.RawNode} {n : Adapter.RawNode} {t : String}
    (h : t ∈ (n.withPast (n.pastReads (Adapter.Order.of nodes sources) writers nodes declared)).past)
    {V : Type} {f : V → V} (hf : ∀ v, f (f v) = f v) {js : List (Job V)} (hn : (js.map (·.name)).Nodup) (hedge : ∀ e ∈ Adapter.orderEdges nodes, e ∈ waits js)
    (hw : ∀ m ∈ js, ∀ u ∈ m.stmts, t ∈ u.writes → m.name = t ∨ (∃ w ∈ writers, w.name = m.name ∧ w.writes t = true) ∨
      ∃ w ∈ writers, w.name = m.name ∧ w.fills t = true ∧ ∀ r o, u.run r o → o t = f (r t))
    {j : Job V} (hj : j ∈ js) (hrun : Adapter.RunsFor nodes n j.name) {s : Contents V} {c : State V} (hr : Reaches js s c) (hx : c.ended j.name ≠ j.stmts.length) :
    (c.now t = s t ∨ c.now t = f (s t)) ∧ ∀ m ∈ js, ∀ k < c.ended m.name, ∀ u, m.stmts[k]? = some u → t ∈ u.writes → c.now t = f (s t) := by
  obtain ⟨h1, h2⟩ := (Adapter.past_sound h).1 _ hrun
  have more : ∀ {a b}, Earlier (Adapter.orderEdges nodes) a b → Earlier (waits js) a b := by
    intro a b h
    induction h with
    | dep h => exact .dep (hedge _ h)
    | step h _ ih => exact .step (hedge _ h) ih
  refine filled hn hr hj hf (fun m hm u hu ht => ?_) hx
  rcases hw m hm u hu ht with e | ⟨w, hw, e, h3⟩ | ⟨w, -, -, -, h4⟩
  · exact .inl (e ▸ more h1)
  · exact .inl (e ▸ more ((h2 w hw).2.1 h3))
  · exact .inr h4

end Flowtract.Translate
