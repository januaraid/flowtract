import Flowtract.Verify.CaseParts

/-!
# Flowtract.Verify.Halted — runs that stop between two statements

`Program.after_every_run` speaks of sequences of runs that succeed. A proof of normal execution excludes the failures of the model, not a missing permission, a quota or an interruption: such a run stops, what its
finished statements wrote stays, and the next run reads it.

* `Program.Halts`: what the table of the target can hold when a run stops after some of its statements.
* `Program.after_every_stop`: a property that every run keeps, however far it comes, holds after every sequence of runs, those that stop among them.
* `Program.halt_of_post`: where one statement writes the target, and writes it last, the goal about runs that succeed is enough. No new goal is needed.

Not covered: a target that several statements write one after another (each of its contents needs the property, `Program.haltGoal`), and a property that relates several tables, of which a stopped run leaves some old and some
new. An assumption about another table that keeps its content has to hold before every run, also before one that follows a stopped run.
-/

namespace Flowtract.Verify

open Flowtract.GoogleSql.Core

section
variable {P : Program} {all : List GoogleSql.Core.Contract} {rd : ReqDef} {as : List AssumptionDef}

/-- 意味: 文の並び `done` を終えたときの、テーブル `n` の内容。`vers` は、`n` に書く文が作る内容の、モデルの中での名前。終えた文に `n` に書くものが無ければ、実行の前の内容 `db n`、あれば、その最後のものが書いた内容。`now` は、文を終えた後の、モデルのデータベース。 -/
def heldAfter (n : String) (vers : List String) (done : Closure) (db now : Database) : Option Table :=
  match (done.filter fun x => vers.contains x.1).getLast? with
  | none => db n
  | some x => now x.1

/-- 意味: 前提を満たす入力 `db` に対する実行が、初めのいくつかの文を終えたところで止まったとき、テーブル `n` に行 `t` が残っていること。止まる理由は問わない。1 つも終えずに止まることも、すべて終えることも含む。 -/
def Program.Halts (P : Program) (all : List GoogleSql.Core.Contract) (as : List AssumptionDef) (n : String) (vers : List String) (db : Database) (t : Table) : Prop :=
  ∃ p E st k, P.Matches p db ∧ Runs (P.at p) all as E db st ∧ (Closure.runNodes E [] ((P.at p).nodes.take k) st db).ok = true ∧
    heldAfter n vers ((P.at p).nodes.take k) db (Closure.runNodes E [] ((P.at p).nodes.take k) st db).db = some t

/-- **What a table can hold after some runs, of which any may have stopped.** A run that stops before it makes a missing table leaves none, and the next one creates it.

意味: 何回かの実行の後に、テーブル `n` に入っていうる行。どの実行も、途中で止まってよい。最初の実行の前には、テーブルが無いか、`start` を満たす内容がある。どの実行でも、`n` 以外の入力は変わってよい。どの実行も、前提 `as` を満たす。 -/
inductive Program.ReachedHalting (P : Program) (all : List GoogleSql.Core.Contract) (as : List AssumptionDef) (n : String) (vers : List String) (start : Table → Prop) : Table → Prop
  | given {t} : start t → P.ReachedHalting all as n vers start t
  | created {db t} : db n = none → P.Leaves all as db t ∨ P.Halts all as n vers db t → P.ReachedHalting all as n vers start t
  | updated {db s t} : P.ReachedHalting all as n vers start s → db n = some s → P.Leaves all as db t ∨ P.Halts all as n vers db t → P.ReachedHalting all as n vers start t

/-- 意味: 前提を満たすどの実行も、どこで止まっても、テーブル `n` に、`inv` を満たす内容を残すこと。 -/
def Program.haltGoal (P : Program) (all : List GoogleSql.Core.Contract) (as : List AssumptionDef) (n : String) (vers : List String) (inv : Table → Prop) : Prop :=
  ∀ db t, P.Halts all as n vers db t → inv t

/-- **What the creation establishes and every run keeps, however far it comes, holds after every sequence of runs**, those that stopped among them.

題名: 初回の作成で成り立ち、更新で保たれ、どこで止まった実行の後にも残る性質は、途中で止まった実行を含めて、何回実行した後にも成り立つ

述べていないこと: どの実行も、止まった実行の次の実行も、`as` の前提を満たすこと。テーブルが、パイプラインの外から書き換えられないこと。1 つの文が、すべて書くか、何も書かないこと。止まった実行の文が、次の実行の始まった後に書き終えないこと。`vers` が、`n` に書く文の
すべてを挙げること。

変数:
* `n` — テーブル。例: `p.mart.sales`
* `vers` — `n` に書く文が作る内容の、モデルの中での名前。例: 1 つの文だけが書く更新のテーブルなら、`p.mart.sales@after` だけ
* `inv` — テーブルの内容の性質。例: 「注文 ID は重複しない」
* `start` — 最初の実行の前にある内容についての条件。例: 何も無いなら、常に偽
* `hg` — 実行の前の内容が `inv` を満たすなら、成功した実行の後の内容も満たす、という証明目標の証明
* `hh` — 同じ仮定のもとで、どこで止まった実行の後の内容も満たすことの証明 -/
theorem Program.after_every_stop {n : String} {vers : List String} {inv start : Table → Prop} (hs : ∀ t, start t → inv t)
    (hg : P.postGoal all rd (stateSatisfies n inv :: as)) (hi : ∀ [RunMoment] db t, rd.post db t → inv t) (hh : P.haltGoal all (stateSatisfies n inv :: as) n vers inv) :
    ∀ {t}, P.ReachedHalting all as n vers start t → inv t := by
  have more : ∀ {db : Database} {m : Model} {E : RunWorld} {st : Nat → Step}, (∀ s, db n = some s → inv s) → Runs m all as E db st → Runs m all (stateSatisfies n inv :: as) E db st := by
    intro db m E st hn hr
    refine ⟨hr.world, ⟨hr.input.1, fun a ha => ?_⟩, hr.absent, hr.sizes, hr.clock, hr.named⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · exact stateSatisfies_holds.2 hn
    · exact hr.input.2 a ha
  have step : ∀ {db t}, (∀ s, db n = some s → inv s) → P.Leaves all as db t ∨ P.Halts all as n vers db t → inv t := by
    rintro db t hn (⟨p, E, st, -, hr, hok, rfl⟩ | ⟨p, E, st, k, hm, hr, h⟩)
    · letI : RunMoment := P.moment E
      exact hi db _ (hg p E db st (more hn hr) hok)
    · exact hh db t ⟨p, E, st, k, hm, more hn hr, h⟩
  intro t h
  induction h with
  | given h => exact hs _ h
  | created h hl => exact step (fun s hs => by rw [h] at hs; cases hs) hl
  | updated _ h hl ih => exact step (fun s hs => by rw [h] at hs; cases hs; exact ih) hl

/-- 意味: ノード `n` の処理が、どの場合にも、1 つの問い合わせの結果を、名前 `v` の内容として書くだけであること。 -/
def oneContent (n v : String) : Stage → Bool
  | .result .. => n == v
  | .kept u => (u.create :: u.update :: (u.refresh.toList ++ u.rebuild.toList)).all fun s => s.map (·.1) == [v]
  | .view .. | .script .. | .cached .. => false

theorem oneContent_closure {n v : String} {x : Stage} (h : oneContent n v x = true) (b : Branch) : ∃ q cols, x.closure n b = [(v, .result q cols)] := by
  cases x with
  | result q cols => exact ⟨q, cols, by rw [← beq_iff_eq.1 h]; rfl⟩
  | view | script | cached => cases h
  | kept u =>
    have one : ∀ s ∈ u.create :: u.update :: (u.refresh.toList ++ u.rebuild.toList), ∃ q cols, s.closure = [(v, Node.result q cols)] := by
      intro s hs
      have e := beq_iff_eq.1 (List.all_eq_true.1 h s hs)
      match s, e with
      | [(m, x)], e => cases e; exact ⟨x.rel, x.delivery, rfl⟩
    refine one (u.segment b) ?_
    unfold Update.segment
    have usual : (if b.present then u.update else u.create) ∈ u.create :: u.update :: (u.refresh.toList ++ u.rebuild.toList) := by split <;> simp
    dsimp only
    split
    · cases e : u.refresh with
      | none =>
        rw [e] at usual
        exact usual
      | some r =>
        simp only [Option.elim]
        split
        · cases e2 : u.rebuild <;> simp
        · simp
    · exact usual

/-- 意味: パイプラインの最後のノードが対象で、どの場合にも 1 つの文がその内容を書き、前のどのノードも、その内容の名前を使わないこと。 -/
def Program.writtenOnce (P : Program) : Bool :=
  match P.nodes.reverse with
  | [] => false
  | (m, x) :: pre => m == P.target && oneContent m (P.nodes.final P.target) x && pre.all fun y => !(y.2.names y.1).contains (P.nodes.final P.target)

theorem Program.writtenOnce_closure (h : P.writtenOnce = true) (p : Case) : ∃ pre q cols, (P.at p).nodes = pre ++ [((P.at p).target, .result q cols)] ∧ (P.at p).target ∉ pre.map (·.1) := by
  unfold Program.writtenOnce at h
  split at h
  · cases h
  · rename_i m x pre e
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨-, h1⟩, h2⟩ := h
    obtain ⟨q, cols, hx⟩ := oneContent_closure h1 (p m)
    have e : P.nodes = pre.reverse ++ [(m, x)] := by rw [← List.reverse_reverse P.nodes, e, List.reverse_cons]
    refine ⟨Stages.closure pre.reverse p, q, cols, ?_, fun hm => ?_⟩
    · show P.nodes.closure p = _
      conv => lhs; rw [e]
      simp only [Stages.closure, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact congrArg _ hx
    · obtain ⟨z, hz, ez⟩ := List.mem_map.1 hm
      obtain ⟨y, hy, hz⟩ := List.mem_flatMap.1 hz
      have := (Stage.closure_names y.1 (p y.1) y.2 z.1 (List.mem_map_of_mem hz)).1
      have hn := List.all_eq_true.1 h2 y (List.mem_reverse.1 hy)
      rw [ez] at this
      simp only [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at hn
      exact hn this

/-- **A target that one statement writes is, after a stopped run, what it was or what a run that succeeds leaves.**

題名: 対象を、最後の 1 つの文だけが書くパイプラインなら、どこで止まった実行の後の内容も性質を満たすことは、成功した実行についての証明目標から従う

だから、途中で止まる実行のために、新しい証明目標は要らない。対象に書いた後で、同じ実行のほかの所（閉包の外）が失敗した場合も含む。

変数:
* `inv` — テーブルの内容の性質。例: 「注文 ID は重複しない」
* `h1` — 対象を、最後の 1 つの文だけが書くこと。生成されたパイプラインについては、計算で決まる -/
theorem Program.halt_of_post {inv : Table → Prop} (h1 : P.writtenOnce = true) (hg : P.postGoal all rd (stateSatisfies P.target inv :: as)) (hi : ∀ [RunMoment] db t, rd.post db t → inv t) :
    P.haltGoal all (stateSatisfies P.target inv :: as) P.target [P.nodes.final P.target] inv := by
  rintro db t ⟨p, E, st, k, -, hr, hok, ht⟩
  letI : RunMoment := P.moment E
  obtain ⟨pre, q, cols, e, hn⟩ := Program.writtenOnce_closure h1 p
  have none' : ∀ l : Closure, (∀ x ∈ l, x ∈ pre) → (l.filter fun x => [P.nodes.final P.target].contains x.1) = [] := fun l hl =>
    List.filter_eq_nil_iff.2 fun x hx hc => hn (List.mem_map.2 ⟨x, hl x hx, List.mem_singleton.1 (List.contains_iff_mem.1 hc)⟩)
  by_cases hk : k ≤ pre.length
  · have e2 : (P.at p).nodes.take k = pre.take k := by rw [e, List.take_append_of_le_length hk]
    rw [e2] at ht
    unfold heldAfter at ht
    rw [none' _ fun x hx => List.mem_of_mem_take hx] at ht
    exact stateSatisfies_holds.1 (hr.input.2 _ List.mem_cons_self) t ht
  · have e2 : (P.at p).nodes.take k = (P.at p).nodes := List.take_of_length_le (by rw [e]; simp; omega)
    rw [e2] at ht hok
    have ht : (Closure.runNodes E [] (P.at p).nodes st db).db (P.at p).target = some t := by
      unfold heldAfter at ht
      rw [e, List.filter_append, none' _ fun _ hx => hx] at ht
      have hq : [P.nodes.final P.target].contains (P.at p).target = true := List.contains_iff_mem.2 (List.mem_singleton.2 rfl)
      simp only [List.nil_append, List.filter_cons, hq, ↓reduceIte, List.filter_nil, List.getLast?_singleton] at ht
      rw [e]; exact ht
    have hrun : (P.at p).run E db st = ⟨t, true, (Closure.runNodes E [] (P.at p).nodes st db).errs⟩ := by
      have v1 : (P.at p).nodes.all (·.2.isView) = false := by rw [e]; simp [Node.isView]
      have v2 : Closure.hasTable (P.at p).nodes (P.at p).target = true := by
        conv => lhs; arg 1; rw [e]
        simp [Closure.hasTable, Node.isView]
      unfold Model.run Closure.run
      simp only [v1, v2, Bool.false_eq_true, ↓reduceIte, ht, hok]
    have := hg p E db st hr (by rw [hrun])
    rw [hrun] at this
    exact hi db t this

/-- 題名: 対象を、最後の 1 つの文だけが書くパイプラインなら、初回の作成で成り立ち、更新で保たれる性質は、途中で止まった実行を含めて、何回実行した後にも成り立つ

求めるものは、成功した実行だけについての `Program.after_every_run` と同じ証明と、書く文が 1 つであることだけである。述べていないことは、`Program.after_every_stop` と同じ。

変数:
* `inv` — テーブルの内容の性質。例: 「注文 ID は重複しない」
* `start` — 最初の実行の前にある内容についての条件。例: 何も無いなら、常に偽 -/
theorem Program.after_every_stop_once {inv start : Table → Prop} (h1 : P.writtenOnce = true) (hs : ∀ t, start t → inv t) (hg : P.postGoal all rd (stateSatisfies P.target inv :: as))
    (hi : ∀ [RunMoment] db t, rd.post db t → inv t) : ∀ {t}, P.ReachedHalting all as P.target [P.nodes.final P.target] start t → inv t :=
  Program.after_every_stop hs hg hi (Program.halt_of_post h1 hg hi)

end

end Flowtract.Verify
