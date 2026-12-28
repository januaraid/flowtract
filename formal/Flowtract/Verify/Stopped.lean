import Flowtract.Adapter.PartCopies
import Flowtract.Verify.Unheld

/-!
# Flowtract.Verify.Stopped — the run after one that stopped

A goal supposes of the content before a run only that its rows have the declared shape, and what the author assumes. It does not suppose that a complete run left it. Here
that is said for the states in which only some partitions are replaced: the run after such a stop is one the goals speak about (`stopped_admissible`), and a
property that every run keeps holds through stops too, if a stop keeps it (`Program.after_stopped_runs`).
-/

namespace Flowtract.Verify

open Flowtract.GoogleSql.Core
open Flowtract.Adapter (Partly partly_mem partly_each)

/-- 題名: 更新が途中で止まり、一部のパーティションだけが置き換わった内容から始まる実行も、作成者の前提がその内容で成り立つ限り、証明の対象になる入力である

入力テーブルと実行の前の状態が宣言に合うという前提は、行の形だけを述べるので、更新の前の行と後の行が混ざっていても成り立つ。残るのは、作成者がそのテーブルについて置いた前提だけで、それは混ざった内容についても成り立たなければならない。

述べていないこと: 更新の後の行が宣言に合うこと（`ht`）。作成者の前提が、混ざった内容で成り立つこと（`ha`）。大きさと時点についての前提は、次の実行についての前提なので、ここには現れない。

変数:
* `m` — 形式モデル
* `as` — 作成者の前提
* `n` — 更新が途中で止まったテーブル。例: `mart.daily_sales`
* `db` — 止まった実行の前の入力
* `part` — 行のパーティション
* `s`、`t` — 止まった実行の前の内容と、終わりまで行ったなら残した内容
* `now` — 止まったときの内容 -/
theorem stopped_admissible [RunMoment] {β : Type} [DecidableEq β] {part : Row → β} {m : Model} {as : List AssumptionDef} {n : String} {db : Database}
    {s t now : Table} (h : Admissible m as db) (hs : db n = some s) (ht : ∀ u ∈ m.inputs, u.table = n → ∀ r ∈ t, InputRow u r) (hp : Partly part s t now)
    (ha : ∀ a ∈ as, n ∈ a.tables → a.holds (holding db n (some now))) : Admissible m as (holding db n (some now)) := by
  refine ⟨fun u hu => ?_, fun a hm => ?_⟩
  · obtain ⟨rows, h1, h2⟩ := h.1 u hu
    by_cases e : u.table = n
    · refine ⟨now, by simp only [holding, e, ↓reduceIte], fun r hr => ?_⟩
      rw [e, hs] at h1; cases h1
      exact (partly_mem hp r hr).elim (h2 r) (ht u hu e r)
    · exact ⟨rows, by simp only [holding, e, ↓reduceIte]; exact h1, h2⟩
  · by_cases e : n ∈ a.tables
    · exact ha a hm e
    · have same : ∀ x ∈ a.tables, holding db n (some now) x = db x := fun x hx => by
        have : x ≠ n := fun h => e (h ▸ hx)
        simp only [holding, this, ↓reduceIte]
      have e1 : restrictTo (holding db n (some now)) a.tables = restrictTo db a.tables := by
        funext x
        unfold restrictTo
        split
        · exact same x ‹_›
        · rfl
      unfold AssumptionDef.holds
      rw [e1]
      exact fun there => h.2 a hm fun x hx => by have := there x hx; rwa [same x hx] at this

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
