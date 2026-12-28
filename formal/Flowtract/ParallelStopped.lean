import Flowtract.ParallelDrawn

/-!
# Flowtract.ParallelStopped — what a parallel run leaves when it stops

A run can stop anywhere: a failure of a statement, a missing permission, an interruption. A statement writes all it writes or nothing (`Step`), so what stands afterwards is the content of a state the run could reach.

* `stopped_serial`: that content is the one that some statements give one after another: of every node the first ones, and of a node that has begun every one of the nodes before it.
* `kept_across_stops`: what every such partial run keeps, a relation between several tables among it, holds after every sequence of runs, those that stopped among them.

Nothing here says that the statements of a delivered translation compute what its queries say, and no goal about such partial runs is made for the author of a proof.
-/

namespace Flowtract.Parallel

variable {V : Type}

/-- 意味: ノードごとに終えた文の数 `ended` が、途中まで進んだ実行のものでありうること。文の数を超えず、1 つでも文を終えたノードの依存先は、どれも、文をすべて終えている。 -/
structure Partway (js : List (Job V)) (ended : String → Nat) : Prop where
  upto : ∀ j ∈ js, ended j.name ≤ j.stmts.length
  closed : ∀ j ∈ js, 0 < ended j.name → ∀ m ∈ js, m.name ∈ j.deps → ended m.name = m.stmts.length

/-- 意味: ノードを、並びのとおりに、終えた数の文だけ 1 つずつ実行するときの、文の並び。 -/
def inTurnUpTo (js : List (Job V)) (ended : String → Nat) : List (Stmt V) := js.flatMap fun j => j.stmts.take (ended j.name)

/-- **What a run leaves where it stops, some statements give one after another.**

題名: 書き込みと読み書きの重なるノードに宣言された順序があれば、並行に動く実行がどこで止まっても、残る内容は、依存先から順に途中まで、文を 1 つずつ実行したものである

止まったときに動いていた文は、何も書いていないとする。後から書き終えるなら、書き終えた後の状態が、残る内容である。

変数:
* `js` — ノードの並び
* `s` — 実行の前の内容
* `c` — 実行が止まったときの状態 -/
theorem stopped_serial {js : List (Job V)} (hs : Settled js) {s : Contents V} {c : State V} (h : Reaches js s c) : Partway js c.ended ∧ Serial (inTurnUpTo js c.ended) s c.now := by
  have h' : Reaches ((js.map Job.script).map Script.job) s c := by rwa [scripts_jobs]
  obtain ⟨a, D, hk⟩ := h'.kept hs.placed
  have hc := hk.closed
  rw [scripts_jobs] at hc
  refine ⟨⟨fun j hj => ?_, fun j hj h0 => hc j hj (.inl h0)⟩, ?_⟩
  · have := h'.ended_le hs.placed.names j.script (List.mem_map_of_mem hj)
    simpa [Job.script] using this
  · have hr := hk.done.runs
    have e : ((js.map Job.script).flatMap fun j => j.texts.take (c.ended j.name)) = (inTurnUpTo js c.ended).map Stmt.text := by
      simp [inTurnUpTo, List.flatMap_map, List.map_flatMap, Job.script, List.map_take]
    rw [e] at hr
    exact hk.now ▸ hr.serial

/-- **What stands after some runs, of which any may have stopped.** `runs`: the lists of nodes a run may have; they differ from run to run, because an incremental node creates its table or changes it. `between`: what may change
from the end of a run to the start of the next one, such as the input tables.

意味: 何回かの実行の後に、全部のテーブルが持ちうる内容。どの実行も、途中で止まってよい。 -/
inductive After (runs : Contents V → List (Job V) → Prop) (between : Contents V → Contents V → Prop) (start : Contents V → Prop) : Contents V → Prop
  | given {s} : start s → After runs between start s
  | next {s s' js c} : After runs between start s → between s s' → runs s' js → Reaches js s' c → After runs between start c.now

/-- **A relation between tables survives runs that stop, if every partial run keeps it.**

題名: 依存先から順に途中まで進めたどの実行も保つ性質は、テーブルの間の性質でも、途中で止まった実行を含めて、何回実行した後にも成り立つ

述べていないこと: 実行と実行が重ならないこと。前の実行の文が、次の実行の始まった後に書き終えないこと。1 つの文が、すべて書くか、何も書かないこと。

変数:
* `runs` — 内容ごとの、実行しうるノードの並び。例: テーブルが無ければ作成の文、在れば更新の文
* `between` — 前の実行の終わりから、次の実行の始まりまでに起こりうる変化。例: 入力テーブルに行が増える
* `start` — 最初の実行の前の内容についての条件
* `inv` — 全部のテーブルの内容の性質。例: 集計のどの注文も、記録のテーブルにある
* `hr` — 途中まで進めたどの実行も、性質を保つこと -/
theorem kept_across_stops {runs : Contents V → List (Job V) → Prop} {between : Contents V → Contents V → Prop} {start inv : Contents V → Prop} (hs : ∀ s js, runs s js → Settled js)
    (h0 : ∀ s, start s → inv s) (hb : ∀ s s', inv s → between s s' → inv s')
    (hr : ∀ s js ended s', inv s → runs s js → Partway js ended → Serial (inTurnUpTo js ended) s s' → inv s') : ∀ {s}, After runs between start s → inv s := by
  intro s h
  induction h with
  | given h => exact h0 _ h
  | next _ h1 h2 h3 ih =>
    obtain ⟨p, q⟩ := stopped_serial (hs _ _ h2) h3
    exact hr _ _ _ _ (hb _ _ ih h1) h2 p q

end Flowtract.Parallel
