import Flowtract.Adapter.PartCopies
import Flowtract.Verify.KeptRows

/-!
# Flowtract.Verify.Stopped — the run after one that stopped

A goal supposes of the content before a run only that its rows have the declared shape, and what the author assumes. It does not suppose that a complete run left it. Here
that is said for the states in which only some partitions are replaced: the run after such a stop is one the goals speak about (`stopped_admissible`), and a
property that every run keeps holds through stops too, if a stop keeps it (`Program.after_stopped_runs`).
-/

namespace Flowtract.Verify

open Flowtract.GoogleSql.Core
open Flowtract.Adapter (Partly partly_mem partly_each)
open Flowtract.Translate (StepInput Delivered step outputTable)

private theorem node_once {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → ∀ {a b}, a ∈ l → b ∈ l → f a = f b → a = b
  | _ :: _, h, a, b, ha, hb, e => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd (List.mem_map.2 ⟨b, hb', e.symm⟩) h1
    · exact absurd (List.mem_map.2 ⟨a, ha', e⟩) h1
    · exact node_once h2 ha' hb' e

/-- The columns of a delivered node are of types BigQuery has. -/
theorem step_types {sha : ByteArray → String} {si : StepInput} {format : Cli.Format} {toFile : Bool} {T : Delivered} (h : step sha si = .done format toFile T) :
    ∀ n ∈ T.nodes, ∀ c ∈ n.columns, c.2.exists = true := by
  obtain ⟨f, p, cs, -, ⟨_, _, _, rfl⟩, hlen, -, hout, -⟩ := Translate.run_assembled (Translate.step_done h)
  intro n hn c hc
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hn
  have hk' : k < cs.length := by simp [Translate.assembled] at hk; omega
  exact Translate.outputFault_types (hout cs[k] (List.getElem_mem hk')) c (by simpa [Translate.assembled, Translate.coreNode] using hc)

theorem step_goal_states {sha : ByteArray → String} {si : StepInput} {format : Cli.Format} {toFile : Bool} {T : Delivered} (h : step sha si = .done format toFile T) :
    T.goal.states = T.states ∧ ((T.goal.inputs ++ T.goal.states).map (·.table)).Nodup := by
  obtain ⟨cs, hcs, -⟩ := Translate.step_contracts h
  have hs := Translate.step_separate h hcs
  refine ⟨?_, hs.tables (Translate.step_tables h)⟩
  rcases hs.goal with ⟨-, e⟩ | ⟨-, -, -, -, -, e, -⟩
  · rw [e]
  · exact e

/-- 題名: 更新が途中で止まり、一部のパーティションだけが置き換わった内容から始まる次の実行は、作成者の前提がその内容で成り立つ限り、証明の対象になる実行である

次の実行は、別の時点の、別の内容の入力を読んでよい。対象のテーブルのほかは、上流の増分更新のテーブルも含めて、どの内容でもよい。対象の行が、期待するスキーマに合うことは、仮定ではない。止まった実行の
前の行は、その実行の入力だったので合い、終わりまで行ったなら残した行は、対象を作る文の出力の列に合う（`Program.left_fits`）。残るのは、ほかの入力が宣言に合うことと、作成者の前提で、前提は、混ざった
内容についても成り立たなければならない。

述べていないこと: 作成者の前提が、混ざった内容で成り立つこと（`ha`）。続く実行の入力 `db'` が、場合 `p` のものであること（内容を持ち越すほかのテーブルが、`p` の言うとおりに、在るか無いか）。それは `Program.Matches` が言うことで、`Admissible` は言わない。大きさと時点についての前提は、次の実行についての前提なので、ここには現れない。対象でない、上流のテーブルの更新が止まったときに、
その行が期待するスキーマに合うことは、ほかの入力と同じく仮定である（`hi`）。

変数:
* `sha`、`si`、`format`、`toFile` — 変換の段の引数と、出力の指定
* `T` — 渡された変換
* `ts` — 要件の文だけが名前を挙げる、宣言されたテーブル
* `all` — プロジェクトの契約の定数
* `as` — 作成者の前提
* `part` — 行のパーティション
* `db`、`s` — 止まった実行の前の入力と、そのときの対象の内容
* `t` — 止まった実行が、終わりまで行ったなら残した内容
* `now` — 止まったときの内容
* `db'`、`p` — 次の実行の入力と、その場合 -/
theorem stopped_admissible {sha : ByteArray → String} {si : StepInput} {format : Cli.Format} {toFile : Bool} {T : Delivered} (h : step sha si = .done format toFile T)
    {ts : List Schema.Table} {all : List GoogleSql.Core.Contract} (hw : (modelOf T ts).WellTyped all) (hts : ∀ u ∈ ts, u.table ∉ (T.goal.inputs ++ T.goal.states).map (·.table))
    {as : List AssumptionDef} {β : Type} [DecidableEq β] {part : Row → β} {db db' : Database} {s t now : Table} (hk : T.target ∈ T.states.map (·.table))
    (hl : (modelOf T ts).Leaves all as db t) (hs : db T.target = some s) (hp : Partly part s t now) {p : Case} [RunMoment]
    (hi : ∀ u ∈ ((modelOf T ts).at p).inputs, u.table ≠ T.target → schemaHolds u db') (hn : db' T.target = some now) (ha : ∀ a ∈ as, a.holds db') :
    Admissible ((modelOf T ts).at p) as db' := by
  obtain ⟨hst, hnd⟩ := step_goal_states h
  obtain ⟨u, hu, hut⟩ := List.mem_map.1 hk
  have hu' : u ∈ (modelOf T ts).states := by show u ∈ T.goal.states; rw [hst]; exact hu
  have cols : ∃ cols, u = outputTable u.table cols ∧ ∀ c ∈ cols, c.2.exists = true := by
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hu
    exact ⟨n.columns, rfl, step_types h n (List.mem_filter.1 hn).1⟩
  have ht := Program.left_fits hw hu' hut cols hl
  have hs : ∀ r ∈ s, InputRow u r := by
    obtain ⟨q, E, st, hm, hr, -, -⟩ := hl
    have : u ∈ ((modelOf T ts).at q).inputs := List.mem_append_right _ (List.mem_filter.2 ⟨hu', by rw [hm u hu', hut, hs]; rfl⟩)
    obtain ⟨rows, h1, h2⟩ := hr.input.1 u this
    rw [hut, hs] at h1; cases h1; exact h2
  refine ⟨fun v hv => ?_, ha⟩
  by_cases e : v.table = T.target
  · have : v = u := by
      rcases List.mem_append.1 hv with h1 | h1
      · exfalso
        have hg : T.target ∈ T.goal.states.map (·.table) := hst ▸ hk
        rcases List.mem_append.1 h1 with h1 | h1
        · rw [List.map_append] at hnd
          exact (List.nodup_append.1 hnd).2.2 _ (List.mem_map_of_mem h1) _ hg e
        · exact hts v h1 (by rw [e, List.map_append]; exact List.mem_append_right _ hg)
      · have h1 := (List.mem_filter.1 h1).1
        have hnd' : (T.goal.states.map (·.table)).Nodup := by rw [List.map_append] at hnd; exact (List.nodup_append.1 hnd).2.1
        exact node_once hnd' h1 hu' (e.trans hut.symm)
    subst this
    exact ⟨now, by rw [e]; exact hn, fun r hr => (partly_mem hp r hr).elim (hs r) (ht r)⟩
  · exact hi v hv e

/-- **What a table can hold after some runs, of which some stopped in the middle.** `stop s t now`: a run that found `s` and would have left `t` may leave `now` when it stops.

意味: 何回かの実行の後に、テーブル `n` に入っていうる行。実行のどれかは、途中で止まってもよい。`stop` は、始めの内容と、終わりまで行ったなら残した内容から、止まったときに
残りうる内容を決める。どの実行も、終わりまで行ったなら成功する、前提 `as` を満たすものである。最初の実行の前には、テーブルが無いか、`start` を満たす内容がある。 -/
inductive Program.ReachedStopping (P : Program) (all : List GoogleSql.Core.Contract) (as : List AssumptionDef) (n : String) (start : Table → Prop)
    (stop : Table → Table → Table → Prop) : Table → Prop
  | given {t} : start t → P.ReachedStopping all as n start stop t
  | created {db t} : db n = none → P.Leaves all as db t → P.ReachedStopping all as n start stop t
  | updated {db s t} : P.ReachedStopping all as n start stop s → db n = some s → P.Leaves all as db t → P.ReachedStopping all as n start stop t
  | stopped {db s t now} : P.ReachedStopping all as n start stop s → db n = some s → P.Leaves all as db t → stop s t now → P.ReachedStopping all as n start stop now

section
variable {P : Program} {all : List GoogleSql.Core.Contract} {rd : ReqDef} {as : List AssumptionDef}

/-- 題名: 初回の作成で成り立ち、更新で保たれ、途中で止まった実行でも失われない性質は、止まった実行を含めて何回実行した後にも成り立つ

止まった実行が残す内容について、証明が仮定するのは `hstop` だけである。前の実行が終わりまで行ったことは、仮定しない。

述べていないこと: 途中で止まった実行が、`stop` の述べる内容だけを残すこと。どの実行も、`as` の前提を満たすこと。テーブルが、パイプラインの外から書き換えられないこと。

変数:
* `inv` — テーブルの内容の性質
* `start` — 最初の実行の前にある内容についての条件
* `stop` — 止まった実行が残しうる内容
* `hg` — 実行の前の内容が `inv` を満たすなら、実行の後の内容も満たす、という証明目標の証明。テーブルが無い場合を含む
* `hstop` — 始めの内容と、終わりまで行ったなら残した内容が `inv` を満たすなら、止まったときの内容も満たすこと -/
theorem Program.after_stopped_runs {n : String} {inv start : Table → Prop} {stop : Table → Table → Table → Prop} (hs : ∀ t, start t → inv t)
    (hg : P.postGoal all rd (stateSatisfies n inv :: as)) (hi : ∀ [RunMoment] db t, rd.post db t → inv t)
    (hstop : ∀ s t now, inv s → inv t → stop s t now → inv now) : ∀ {t}, P.ReachedStopping all as n start stop t → inv t := by
  -- One run is a sequence of runs that starts with what it finds.
  have one : ∀ {db s t}, inv s → db n = some s → P.Leaves all as db t → inv t := fun h1 h2 h3 =>
    Program.after_every_run (start := inv) (fun _ h => h) hg hi (.updated (.given h1) h2 h3)
  intro t h
  induction h with
  | given h => exact hs _ h
  | created h hl => exact Program.after_every_run hs hg hi (.created h hl)
  | updated _ h hl ih => exact one ih h hl
  | stopped _ h hl hw ih => exact hstop _ _ _ ih (one ih h hl) hw

/-- 題名: パーティション 1 つずつについての性質は、パーティションを 1 つずつ置き換える更新が途中で止まることがあっても、何回実行した後にも成り立つ

止まった実行の次の実行は、一部のパーティションだけが置き換わった内容から始まる。

述べていないこと: いくつかのパーティションにまたがる性質。例えば、テーブル全体でのキーの一意性は、止まった実行の後に成り立つとは限らない（`partly_repeats_key`）。置き換えの前か後に同じテーブルを変える
文があるときの、途中の内容。どの実行も、`as` の前提を満たすこと。テーブルが、パイプラインの外から書き換えられないこと。

変数:
* `part` — 行のパーティション。例: 日付の列の日
* `Q` — パーティション 1 つと、その行についての性質。例: 「その日の行に、同じ注文 ID が 2 度は無い」
* `hQ` — 性質が、行の並ぶ順序に依らないこと
* `start` — 最初の実行の前にある内容についての条件
* `hg` — 実行の前の内容のどのパーティションも性質を満たすなら、実行の後の内容のどのパーティションも満たす、という証明目標の証明 -/
theorem Program.after_partial_copies {β : Type} [DecidableEq β] {part : Row → β} {Q : β → Table → Prop} (hQ : ∀ p l l', l.Perm l' → Q p l → Q p l')
    {n : String} {start : Table → Prop} (hs : ∀ t, start t → ∀ p, Q p (t.filter fun r => part r = p))
    (hg : P.postGoal all rd (stateSatisfies n (fun t => ∀ p, Q p (t.filter fun r => part r = p)) :: as))
    (hi : ∀ [RunMoment] db t, rd.post db t → ∀ p, Q p (t.filter fun r => part r = p)) :
    ∀ {t}, P.ReachedStopping all as n start (Partly part) t → ∀ p, Q p (t.filter fun r => part r = p) :=
  Program.after_stopped_runs (inv := fun t => ∀ p, Q p (t.filter fun r => part r = p)) hs hg hi fun _ _ _ h1 h2 h3 => partly_each h3 hQ h1 h2

end

end Flowtract.Verify
