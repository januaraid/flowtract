import Flowtract.Adapter.Order

/-!
# Flowtract.Parallel — runs in which several nodes work at the same time

Dataform and dbt start a node as soon as what it depends on has ended, so nodes without an order between them run at the same time and in any order. The formal model of a pipeline
evaluates its nodes one after another. This file says what a parallel run is. That nothing is lost by the evaluation one after another is proved in `Flowtract.ParallelDrawn` (`parallel_serial`, `parallel_fails`): **if two nodes of which one
writes what the other reads or writes always have a declared order, every parallel run ends with the contents of a run one after another, and where a parallel run can fail, a run one after another
can fail.** What is proved of every run one after another then holds of every parallel run.

What is assumed of a statement: it sees the contents of the moment it starts, its result depends on nothing but the tables it reads, and what it writes appears at once when it ends. The first
is documented for BigQuery; that a script is no unit is taken into account, since its statements are single steps here.
-/

namespace Flowtract.Parallel

open Flowtract.Adapter (Earlier)

/-! ## Statements and nodes -/

/-- 意味: ある時点の、すべてのテーブルの内容。`V` は、1 つのテーブルの内容で、テーブルが無いことも表す。 -/
abbrev Contents (V : Type) := String → V

/-- One statement. A statement that changes some rows of a table reads the table, too.

意味: 1 つの文。`run s o` は、始まった時点の内容が `s` のとき、`o` を書いて終わりうること、`fails s` は、失敗しうること。どちらも、読むテーブルの内容だけで決まる。必ず終わるか、失敗する。
一部の行だけを書き換える文は、そのテーブルを読む文でもある。 -/
structure Stmt (V : Type) where
  reads : List String
  writes : List String
  run : Contents V → Contents V → Prop
  fails : Contents V → Prop
  run_reads : ∀ {s s' o}, (∀ t ∈ reads, s t = s' t) → run s o → run s' o
  fails_reads : ∀ {s s'}, (∀ t ∈ reads, s t = s' t) → fails s → fails s'
  ends : ∀ s, fails s ∨ ∃ o, run s o

variable {V : Type}

/-- 意味: 内容 `now` のうち、文の書くテーブルだけを `o` の内容にしたもの。 -/
def Stmt.write (u : Stmt V) (now o : Contents V) : Contents V := fun t => if t ∈ u.writes then o t else now t

/-- 意味: ノード。名前、宣言された依存先、順に送る文。テーブルを作らないアサーションも、文を 1 つ持つ。 -/
structure Job (V : Type) where
  name : String
  deps : List String
  stmts : List (Stmt V)
  nonempty : stmts ≠ []

/-- 意味: ノードの並びの、宣言された順序の辺。 -/
def waits (js : List (Job V)) : List (String × String) := js.flatMap fun j => j.deps.map (j.name, ·)

/-! ## Parallel runs -/

/-- 意味: 実行の途中の状態。いまの内容、ノードごとの終わった文の数、動いている文が始まった時点の内容。 -/
structure State (V : Type) where
  now : Contents V
  ended : String → Nat
  running : String → Option (Contents V)

/-- 意味: 実行の始まりの状態。 -/
def State.start (s : Contents V) : State V := ⟨s, fun _ => 0, fun _ => none⟩

/-- 意味: `f` の、`x` での値だけを `v` にしたもの。 -/
def put {α : Type} (f : String → α) (x : String) (v : α) : String → α := fun y => if y = x then v else f y

/-- One step of a run. Any node may take the next one: nothing but the declared dependencies restricts the order.

意味: 実行の 1 歩。`begins` は、依存先がすべて終わっているノードの、次の文が始まること。`finishes` は、動いている文が、始まった時点の内容から決まるものを書いて終わること。 -/
inductive Step (js : List (Job V)) : State V → State V → Prop
  | begins {c : State V} {j : Job V} : j ∈ js → c.running j.name = none → c.ended j.name < j.stmts.length →
      (∀ m ∈ js, m.name ∈ j.deps → c.ended m.name = m.stmts.length) → Step js c { c with running := put c.running j.name (some c.now) }
  | finishes {c : State V} {j : Job V} {s o : Contents V} {u : Stmt V} : j ∈ js → c.running j.name = some s → j.stmts[c.ended j.name]? = some u → u.run s o →
      Step js c ⟨u.write c.now o, put c.ended j.name (c.ended j.name + 1), put c.running j.name none⟩

/-- 意味: 内容 `s` から始まる実行が、状態 `c` に着きうること。 -/
inductive Reaches (js : List (Job V)) (s : Contents V) : State V → Prop
  | start : Reaches js s (.start s)
  | step {c c'} : Reaches js s c → Step js c c' → Reaches js s c'

/-- 意味: すべてのノードが終わっていること。 -/
def State.complete (js : List (Job V)) (c : State V) : Prop := ∀ j ∈ js, c.ended j.name = j.stmts.length

/-- 意味: 動いている文が、始まった時点の内容から、失敗しうること。 -/
def State.breaks (js : List (Job V)) (c : State V) : Prop :=
  ∃ j ∈ js, ∃ s u, c.running j.name = some s ∧ j.stmts[c.ended j.name]? = some u ∧ u.fails s

/-! ## Runs one after another -/

/-- 意味: 文を 1 つずつ、前の文が終わってから始めて、内容 `s` から `s'` になること。 -/
inductive Serial : List (Stmt V) → Contents V → Contents V → Prop
  | nil {s} : Serial [] s s
  | cons {u us s o s'} : u.run s o → Serial us (u.write s o) s' → Serial (u :: us) s s'

/-- 意味: 文を 1 つずつ実行するとき、どれかが失敗しうること。 -/
inductive SerialFails : List (Stmt V) → Contents V → Prop
  | here {u us s} : u.fails s → SerialFails (u :: us) s
  | later {u us s o} : u.run s o → SerialFails us (u.write s o) → SerialFails (u :: us) s

/-- 意味: ノードを、並びのとおりに 1 つずつ実行するときの、文の並び。 -/
def inTurn (js : List (Job V)) : List (Stmt V) := js.flatMap (·.stmts)

/-! ## What the declared order has to give -/

/-- **The condition on a pipeline.** The list of the nodes is one order that the declared one permits, and whenever one node writes what another one reads or writes, the declared order says which is first.

意味: ノードの並びが宣言された順序を守り、名前が互いに異なり、一方の書くテーブルを他方が読むか書くどの 2 つのノードにも、宣言された順序があること。自分自身を依存先に挙げるノードは無いこと。 -/
structure Settled (js : List (Job V)) : Prop where
  names : (js.map (·.name)).Nodup
  listed : js.Pairwise fun a b => ¬Earlier (waits js) b.name a.name
  ordered : ∀ a ∈ js, ∀ b ∈ js, a.name ≠ b.name → ∀ u ∈ a.stmts, ∀ v ∈ b.stmts, ∀ t ∈ u.writes, t ∈ v.reads ∨ t ∈ v.writes →
    Earlier (waits js) a.name b.name ∨ Earlier (waits js) b.name a.name
  own : ∀ j ∈ js, j.name ∉ j.deps

theorem write_other {u : Stmt V} {s o : Contents V} {t : String} (h : t ∉ u.writes) : u.write s o t = s t := by simp [Stmt.write, h]

/-! ## What holds at every moment of a parallel run -/

/-- 意味: ノードの文が、もう始まっていること。 -/
def State.begun (c : State V) (x : String) : Prop := 0 < c.ended x ∨ (c.running x).isSome

theorem job_unique {js : List (Job V)} (h : (js.map (·.name)).Nodup) {a b : Job V} (ha : a ∈ js) (hb : b ∈ js) (e : a.name = b.name) : a = b := by
  induction js with
  | nil => cases ha
  | cons j js ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 ha with ha' | ha <;> rcases List.mem_cons.1 hb with hb' | hb
    · exact ha'.trans hb'.symm
    · exact absurd (List.mem_map.2 ⟨b, hb, e.symm.trans (congrArg _ ha')⟩) h.1
    · exact absurd (List.mem_map.2 ⟨a, ha, e.trans (congrArg _ hb')⟩) h.1
    · exact ih h.2 ha hb

theorem mem_waits {js : List (Job V)} {x d : String} : (x, d) ∈ waits js ↔ ∃ j ∈ js, j.name = x ∧ d ∈ j.deps := by
  constructor
  · intro h
    obtain ⟨j, hj, h⟩ := List.mem_flatMap.1 h
    obtain ⟨d', hd, h⟩ := List.mem_map.1 h
    cases h
    exact ⟨j, hj, rfl, hd⟩
  · rintro ⟨j, hj, rfl, hd⟩
    exact List.mem_flatMap.2 ⟨j, hj, List.mem_map.2 ⟨d, hd, rfl⟩⟩

/-- What a begun node waits for has ended, along any chain. -/
theorem closed_chain {js : List (Job V)} {c : State V} (hc : ∀ j ∈ js, c.begun j.name → ∀ m ∈ js, m.name ∈ j.deps → c.ended m.name = m.stmts.length)
    {x y : String} (h : Earlier (waits js) x y) : c.begun y → ∀ m ∈ js, m.name = x → c.ended m.name = m.stmts.length := by
  induction h with
  | dep h =>
    intro hb m hm e
    obtain ⟨j, hj, rfl, hd⟩ := mem_waits.1 h
    exact hc j hj hb m hm (e ▸ hd)
  | @step b k h h' ih =>
    intro hb m hm e
    obtain ⟨j, hj, rfl, hd⟩ := mem_waits.1 h
    -- the node in between has itself dependencies, so it is one of the nodes
    have : ∃ d, (k, d) ∈ waits js := by cases h' with | dep h => exact ⟨_, h⟩ | step h _ => exact ⟨_, h⟩
    obtain ⟨_, h2⟩ := this
    obtain ⟨i, hi, rfl, -⟩ := mem_waits.1 h2
    refine ih (.inl ?_) m hm e
    rw [hc j hj hb i hi hd]
    exact List.length_pos_iff.2 i.nonempty

theorem pairwise_mem {α : Type} {R S : α → α → Prop} {l : List α} (h : l.Pairwise R) (hi : ∀ a ∈ l, ∀ b ∈ l, R a b → S a b) : l.Pairwise S :=
  (List.pairwise_iff_forall_sublist.2 fun {a b} hs => hi a (hs.subset (by simp)) b (hs.subset (by simp)) (List.pairwise_iff_forall_sublist.1 h hs))

/-- **What is surely earlier has ended.** This needs no condition on the reads and writes.

題名: ノードが始まっているなら、宣言された依存をたどって先に来るどのノードも、文をすべて終えている

変数:
* `js` — ノードの並び
* `s` — 実行の前の内容
* `c` — 実行のどこかの状態
* `m` — 先に来るノード
* `x` — 始まっているノードの名前 -/
theorem ended_before {js : List (Job V)} (hn : (js.map (·.name)).Nodup) {s : Contents V} {c : State V} (h : Reaches js s c) {m : Job V} (hm : m ∈ js) {x : String}
    (ho : Earlier (waits js) m.name x) (hx : c.begun x) : c.ended m.name = m.stmts.length := by
  refine closed_chain (c := c) ?_ ho hx m hm rfl
  clear ho hx
  induction h with
  | start => intro j _ hb; rcases hb with hb | hb <;> simp [State.start] at hb
  | @step c c' _ hstep ih =>
    cases hstep with
    | @begins j hj hr hlt hd =>
      intro x hx hb
      by_cases e : x.name = j.name
      · obtain rfl := job_unique hn hx hj e; exact hd
      · exact ih x hx (hb.imp id fun h => by simpa [put, e] using h)
    | @finishes j r o u hj hr hu hrun =>
      intro x hx hb m hm hd
      have hx' : c.begun x.name := by
        by_cases e : x.name = j.name
        · rw [e]; exact .inr (by rw [hr]; rfl)
        · simpa [State.begun, put, e] using hb
      have hm' := ih x hx hx' m hm hd
      have hlt : c.ended j.name < j.stmts.length := (List.getElem?_eq_some_iff.1 hu).1
      have e : m.name ≠ j.name := fun e => by
        obtain rfl := job_unique hn hm hj e; omega
      simpa [put, e] using hm'

/-- **What is surely later has changed nothing, and what may be earlier has only filled the gap.** `f` is what `CREATE TABLE IF NOT EXISTS` does with a table: one that is missing
becomes one without rows, any other one stays as it is.

題名: テーブルを書くどの文も、あるノードが終わるのを待つノードのものか、内容を `f` で変えるだけのものなら、そのノードが終わるまで、内容は、実行の前のままか、それを `f` で変えたものである。後のほうの文がどれか 1 つでも終わっていれば、必ず `f` で変えたものである

変数:
* `js` — ノードの並び
* `s` — 実行の前の内容
* `c` — 実行のどこかの状態
* `j` — テーブルを読むノード
* `t` — テーブル
* `f` — 内容の変え方。2 度変えても、1 度変えたのと同じ。例: 無いテーブルを、行の無いテーブルにし、在るテーブルはそのままにする
* `m`、`k`、`u` — 書くノードと、その文の番号と、その文 -/
theorem filled {js : List (Job V)} (hn : (js.map (·.name)).Nodup) {s : Contents V} {c : State V} (h : Reaches js s c) {j : Job V} (hj : j ∈ js) {t : String} {f : V → V}
    (hf : ∀ v, f (f v) = f v) (hw : ∀ m ∈ js, ∀ u ∈ m.stmts, t ∈ u.writes → Earlier (waits js) j.name m.name ∨ ∀ r o, u.run r o → o t = f (r t))
    (hx : c.ended j.name ≠ j.stmts.length) :
    (c.now t = s t ∨ c.now t = f (s t)) ∧ ∀ m ∈ js, ∀ k < c.ended m.name, ∀ u, m.stmts[k]? = some u → t ∈ u.writes → c.now t = f (s t) := by
  suffices key : (c.now t = s t ∨ c.now t = f (s t)) ∧ (∀ m ∈ js, ∀ k < c.ended m.name, ∀ u, m.stmts[k]? = some u → t ∈ u.writes → c.now t = f (s t)) ∧
      ∀ x r, c.running x = some r → r t = s t ∨ r t = f (s t) from ⟨key.1, key.2.1⟩
  induction h with
  | start => exact ⟨.inl rfl, fun _ _ _ hk => absurd hk (Nat.not_lt_zero _), fun _ _ h => by cases h⟩
  | @step c c' h' hstep ih =>
    cases hstep with
    | @begins i hi _ _ _ =>
      obtain ⟨h1, h2, h3⟩ := ih hx
      refine ⟨h1, h2, fun x r hr => ?_⟩
      by_cases e : x = i.name
      · simp only [put, e, ite_true, Option.some.injEq] at hr; exact hr ▸ h1
      · simp only [put, e, ite_false] at hr; exact h3 x r hr
    | @finishes i r o u hi hr hu hrun =>
      have hlt := (List.getElem?_eq_some_iff.1 hu).1
      have hx' : c.ended j.name ≠ j.stmts.length := fun hd => hx (by
        have e : j.name ≠ i.name := fun e => by
          obtain rfl := job_unique hn hj hi e; omega
        simpa [put, e] using hd)
      obtain ⟨h1, h2, h3⟩ := ih hx'
      have wrote : t ∈ u.writes → u.write c.now o t = f (s t) := fun ht => by
        have h4 := (hw i hi u (List.mem_of_getElem? hu) ht).resolve_left fun ho => hx' (ended_before hn h' hj ho (.inr (by rw [hr]; rfl)))
        rw [show u.write c.now o t = o t by simp [Stmt.write, ht], h4 r o hrun]
        rcases h3 _ _ hr with e | e <;> rw [e]
        exact hf _
      refine ⟨?_, fun m hm k hk v hv ht => ?_, fun x r' hr' => ?_⟩
      · by_cases ht : t ∈ u.writes
        · exact .inr (wrote ht)
        · rw [show State.now _ t = c.now t from write_other ht]; exact h1
      · by_cases ht' : t ∈ u.writes
        · exact wrote ht'
        · rw [show State.now _ t = c.now t from write_other ht']
          by_cases e : m.name = i.name
          · obtain rfl := job_unique hn hm hi e
            simp only [put, ite_true] at hk
            by_cases hk' : k = c.ended m.name
            · subst hk'; cases hu.symm.trans hv; exact absurd ht ht'
            · exact h2 m hm k (by omega) v hv ht
          · simp only [put, e, ite_false] at hk; exact h2 m hm k hk v hv ht
      · by_cases e : x = i.name
        · simp [put, e] at hr'
        · simp only [put, e, ite_false] at hr'; exact h3 x r' hr'

/-! ## A part of a project -/

/-- 意味: 並び `js` のどれかの文が、テーブル `t` を読むか書くこと。 -/
def touches (js : List (Job V)) (t : String) : Prop := ∃ j ∈ js, ∃ v ∈ j.stmts, t ∈ v.reads ∨ t ∈ v.writes

/-- The dependencies of the part may be written down in another way, as long as each is an order that the project keeps.

意味: プロジェクトの全体 `ps` のうちの一部 `js` で、どのノードも同じ文を送り、`js` に書いた依存先は、どれも、全体の宣言された依存をたどって先に来るもので、ほかのノードは、`js` の文が読むテーブルにも書くテーブルにも書かないこと。 -/
structure Part (ps js : List (Job V)) : Prop where
  names : (ps.map (·.name)).Nodup
  mine : (js.map (·.name)).Nodup
  same : ∀ j ∈ js, ∃ p ∈ ps, p.name = j.name ∧ p.stmts = j.stmts
  order : ∀ j ∈ js, ∀ m ∈ js, m.name ∈ j.deps → Earlier (waits ps) m.name j.name
  others : ∀ p ∈ ps, p.name ∉ js.map (·.name) → ∀ u ∈ p.stmts, ∀ t ∈ u.writes, ¬touches js t

/-- 意味: 全体の実行の状態 `c` と、一部の実行の状態 `c'` が、一部のノードの進み具合と、一部の文が読み書きするテーブルの内容で、同じこと。 -/
structure Agrees (js : List (Job V)) (c c' : State V) : Prop where
  ended : ∀ j ∈ js, c'.ended j.name = c.ended j.name
  running : ∀ j ∈ js, (c.running j.name = none ∧ c'.running j.name = none) ∨
    ∃ r r', c.running j.name = some r ∧ c'.running j.name = some r' ∧ ∀ t, touches js t → r t = r' t
  now : ∀ t, touches js t → c.now t = c'.now t

/-- **A run of the project is, on the nodes of the closure, a run of the closure.**

題名: プロジェクトの全体の、並行に動く実行は、ほかのノードが読み書きするテーブルに書かない一部のノードについて見れば、その一部だけの、並行に動く実行である

変数:
* `ps` — プロジェクトのすべてのノード。アサーションを含む
* `js` — その一部。例: 対象の依存閉包
* `s` — 実行の前の内容
* `c` — 全体の実行のどこかの状態 -/
theorem part_reaches {ps js : List (Job V)} (hp : Part ps js) {s : Contents V} {c : State V} (h : Reaches ps s c) : ∃ c', Reaches js s c' ∧ Agrees js c c' := by
  induction h with
  | start => exact ⟨.start s, .start, fun _ _ => rfl, fun _ _ => .inl ⟨rfl, rfl⟩, fun _ _ => rfl⟩
  | @step c d h hstep ih =>
    obtain ⟨c', h', a⟩ := ih
    have hd := Reaches.step h hstep
    cases hstep with
    | @begins p hpm hr hlt hdeps =>
      by_cases hin : p.name ∈ js.map (·.name)
      · obtain ⟨j, hj, e⟩ := List.mem_map.1 hin
        obtain ⟨p', hp', e1, e2⟩ := hp.same j hj
        obtain rfl := job_unique hp.names hp' hpm (e1.trans e)
        have hr' : c'.running j.name = none := by
          rcases a.running j hj with h | ⟨r, r', h, -⟩
          · exact h.2
          · rw [e, hr] at h; cases h
        refine ⟨_, .step h' (.begins hj hr' (by rw [a.ended j hj, e, ← e2]; exact hlt) fun m hm hmd => ?_), a.ended, fun x hx => ?_, a.now⟩
        · obtain ⟨q, hq, e3, e4⟩ := hp.same m hm
          rw [a.ended m hm, ← e4, ← e3]
          exact ended_before (x := p'.name) hp.names hd hq (e3 ▸ e ▸ hp.order j hj m hm hmd) (.inr (by simp [put]))
        · by_cases ex : x.name = j.name
          · refine .inr ⟨c.now, c'.now, by simp [put, ex, e], by simp [put, ex], a.now⟩
          · simpa [put, ex, ← e] using a.running x hx
      · refine ⟨c', h', a.ended, fun x hx => ?_, a.now⟩
        have ex : x.name ≠ p.name := fun ex => hin (ex ▸ List.mem_map_of_mem hx)
        simpa [put, ex] using a.running x hx
    | @finishes p r o u hpm hr hu hrun =>
      by_cases hin : p.name ∈ js.map (·.name)
      · obtain ⟨j, hj, e⟩ := List.mem_map.1 hin
        obtain ⟨p', hp', e1, e2⟩ := hp.same j hj
        obtain rfl := job_unique hp.names hp' hpm (e1.trans e)
        obtain ⟨r', hr', hs⟩ : ∃ r', c'.running j.name = some r' ∧ ∀ t, touches js t → r t = r' t := by
          rcases a.running j hj with h | ⟨r0, r', h1, h2, h3⟩
          · rw [e, hr] at h; cases h.1
          · rw [e, hr] at h1; cases h1; exact ⟨r', h2, h3⟩
        have hu' : j.stmts[c'.ended j.name]? = some u := by rw [a.ended j hj, ← e2, e]; exact hu
        have hmem := List.mem_of_getElem? hu'
        refine ⟨_, .step h' (.finishes hj hr' hu' (u.run_reads (fun t ht => hs t ⟨j, hj, u, hmem, .inl ht⟩) hrun)), fun x hx => ?_, fun x hx => ?_, fun t ht => ?_⟩
        · by_cases ex : x.name = j.name
          · have := a.ended j hj
            rw [e] at this
            simp [put, ex, e, this]
          · simpa [put, ex, ← e] using a.ended x hx
        · by_cases ex : x.name = j.name
          · exact .inl ⟨by simp [put, ex, e], by simp [put, ex]⟩
          · simpa [put, ex, ← e] using a.running x hx
        · by_cases hw : t ∈ u.writes
          · simp [Stmt.write, hw]
          · simpa [Stmt.write, hw] using a.now t ht
      · refine ⟨c', h', fun x hx => ?_, fun x hx => ?_, fun t ht => ?_⟩
        · have ex : x.name ≠ p.name := fun ex => hin (ex ▸ List.mem_map_of_mem hx)
          simpa [put, ex] using a.ended x hx
        · have ex : x.name ≠ p.name := fun ex => hin (ex ▸ List.mem_map_of_mem hx)
          simpa [put, ex] using a.running x hx
        · exact (write_other fun hw => hp.others p hpm hin u (List.mem_of_getElem? hu) t hw ht).trans (a.now t ht)

end Flowtract.Parallel
