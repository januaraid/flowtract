import Flowtract.ParallelSeen

/-!
# Flowtract.ParallelBegun — a table that is made where it is missing, before anybody looks at it

`CREATE TABLE IF NOT EXISTS` writes a table that another node makes, so that two nodes write it. The model has no such statement: it says of the first run that the table is there without rows when the run begins. This
file says why this is right. If every node that reads or writes the table waits for the node that sends the statement, a run with the statement ends as one without it does whose table was there from the beginning
(`begun_first`).
-/

namespace Flowtract.Parallel

open Flowtract.Adapter (Earlier)

variable {V : Type}

/-- 意味: 文が、テーブル `t` だけを、`f t` で変えて書き、失敗しないこと。例: `f t` が、無いテーブルを行の無いものにし、在るものをそのままにするなら、`AS` の無い CREATE TABLE IF NOT EXISTS。 -/
structure Begins (f : String → V → V) (t : String) (v : Stmt V) : Prop where
  writes : v.writes = [t]
  run : ∀ {r o}, v.run r o → o t = f t (r t)
  never : ∀ r, ¬v.fails r

/-- 意味: 何も読まず、何も書かず、失敗しない文。 -/
structure Idle (u : Stmt V) : Prop where
  reads : u.reads = []
  writes : u.writes = []
  never : ∀ r, ¬u.fails r

/-- 意味: 文 `u` が、文 `v` と同じか、`v` が `ts` のどれかのテーブルを無ければ作る文で、`u` がその所の、何もしない文であること。 -/
def Eased (f : String → V → V) (ts : List String) (v u : Stmt V) : Prop := v = u ∨ ∃ t ∈ ts, Begins f t v ∧ Idle u

/-- 意味: ノード `k` が、ノード `j` と、`ts` のどのテーブルについても無ければ作る文を送ることのほかは、同じであること。`j` では、その文の所に、何もしない文がある。 -/
structure Eases (f : String → V → V) (ts : List String) (k j : Job V) : Prop where
  name : k.name = j.name
  deps : k.deps = j.deps
  length : k.stmts.length = j.stmts.length
  stmts : ∀ (i : Nat) v u, k.stmts[i]? = some v → j.stmts[i]? = some u → Eased f ts v u
  sends : ∀ t ∈ ts, ∃ v ∈ k.stmts, Begins f t v

open Classical in
/-- 意味: 内容 `s` のうち、`js` のどれかのノードが、無ければ作るテーブル（`st`）を、`f` で変えたもの。 -/
noncomputable def readied (f : String → V → V) (st : String → List String) (js : List (Job V)) (s : Contents V) : Contents V :=
  fun x => if ∃ m ∈ js, x ∈ st m.name then f x (s x) else s x

/-- What holds between a run with the statements and the same run without them. -/
private structure Keeps (f : String → V → V) (st : String → List String) (js : List (Job V)) (g : Job V → Job V) (s : Contents V) (c c' : State V) : Prop where
  reach : Reaches js (readied f st js s) c'
  ended : c'.ended = c.ended
  idle : ∀ x, c.running x = none → c'.running x = none
  run : ∀ j ∈ js, ∀ r, c.running j.name = some r → ∃ r', c'.running j.name = some r' ∧ ∀ v u, (g j).stmts[c.ended j.name]? = some v → j.stmts[c.ended j.name]? = some u →
    (v = u ∧ ∀ x ∈ v.reads, r x = r' x) ∨ ∃ t ∈ st j.name, Begins f t v ∧ Idle u ∧ (r t = s t ∨ r t = f t (s t))
  off : ∀ x, (¬∃ m ∈ js, x ∈ st m.name) → c.now x = c'.now x
  on : ∀ x, (∃ m ∈ js, x ∈ st m.name) → c.now x = c'.now x ∨ (c.now x = s x ∧ c'.now x = f x (s x) ∧ ∀ j ∈ js, ∀ (i : Nat) v, (g j).stmts[i]? = some v → Begins f x v → c.ended j.name ≤ i)
  wait : ∀ m ∈ js, ∀ t ∈ st m.name, c.ended m.name ≠ m.stmts.length → c'.now t = f t (s t)

/-- **Before anybody looks at the table, it is as if it had been there from the beginning.**

題名: テーブルを無ければ作る文を送るノードの後にだけ、そのテーブルを読むか書くノードがあるなら、並行な実行のどの終わりも、その文を何もしない文に替え、テーブルが始まりから、行の無いものとして在った実行の終わりであり、失敗しうる実行は、替えた実行でも失敗しうる

変数:
* `js` — 替えた後のノードの並び
* `g` — 替えた後のノードから、実際のノードを得る関数
* `f` — 内容の変え方。2 度変えても、1 度変えたのと同じ。例: 無いテーブルを、行の無いテーブルにし、在るテーブルはそのままにする
* `st` — ノードの名前ごとの、無ければ作るテーブル
* `s` — 実行の前の内容
* `c` — 実際の実行のどこかの状態
* `m`、`j` — 作る文を送るノードと、テーブルを読むか書くノード
* `t`、`u` — テーブルと文 -/
theorem begun_first {js : List (Job V)} (hn : (js.map (·.name)).Nodup) {g : Job V → Job V} {f : String → V → V} (hf : ∀ t v, f t (f t v) = f t v) {st : String → List String}
    (hg : ∀ j ∈ js, Eases f (st j.name) (g j) j) (ho : ∀ m ∈ js, ∀ t ∈ st m.name, ∀ j ∈ js, ∀ u ∈ j.stmts, t ∈ u.reads ∨ t ∈ u.writes → Earlier (waits js) m.name j.name)
    {s : Contents V} {c : State V} (hr : Reaches (js.map g) s c) :
    ∃ c', Reaches js (readied f st js s) c' ∧ (c.complete (js.map g) → c'.complete js ∧ c'.now = c.now) ∧ (c.breaks (js.map g) → c'.breaks js) := by
  have len : ∀ j ∈ js, (g j).stmts.length = j.stmts.length := fun j hj => (hg j hj).length
  have other : ∀ {j : Job V}, j ∈ js → ∀ {i : Nat} {v}, (g j).stmts[i]? = some v → ∃ u, j.stmts[i]? = some u := by
    intro j hj i v hv
    have := (List.getElem?_eq_some_iff.1 hv).1
    exact ⟨j.stmts[i]'(len j hj ▸ this), List.getElem?_eq_getElem _⟩
  suffices key : ∃ c', Keeps f st js g s c c' by
    obtain ⟨c', k⟩ := key
    refine ⟨c', k.reach, fun hc => ?_, fun ⟨j', hj', r, v, h1, h2, h3⟩ => ?_⟩
    · have hc : ∀ j ∈ js, c.ended j.name = j.stmts.length := fun j hj => by
        have := hc (g j) (List.mem_map_of_mem hj)
        rwa [(hg j hj).name, len j hj] at this
      refine ⟨fun j hj => k.ended ▸ hc j hj, funext fun x => ?_⟩
      by_cases hx : ∃ m ∈ js, x ∈ st m.name
      · rcases k.on x hx with h | ⟨-, -, h⟩
        · exact h.symm
        · obtain ⟨m, hm, ht⟩ := hx
          obtain ⟨v, hv, hb⟩ := (hg m hm).sends x ht
          obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hv
          have h1 := h m hm i v hi hb
          have h2 := (List.getElem?_eq_some_iff.1 hi).1
          rw [hc m hm, ← len m hm] at h1
          omega
      · exact (k.off x hx).symm
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hj'
      rw [(hg j hj).name] at h1 h2
      obtain ⟨u, hu⟩ := other hj h2
      obtain ⟨r', h4, h5⟩ := k.run j hj r h1
      rcases h5 v u h2 hu with ⟨rfl, h5⟩ | ⟨t, -, hb, -⟩
      · exact ⟨j, hj, r', v, h4, by rw [k.ended]; exact hu, v.fails_reads h5 h3⟩
      · exact absurd h3 (hb.never r)
  induction hr with
  | start =>
    refine ⟨.start (readied f st js s), .start, rfl, fun _ _ => rfl, fun _ _ _ h => (by cases h), fun x hx => ?_, fun x hx => ?_, fun m hm t ht _ => ?_⟩
    · simp only [State.start, readied, hx, ite_false]
    · exact .inr ⟨rfl, by simp only [State.start, readied, hx, ite_true], fun _ _ _ _ _ _ => Nat.zero_le _⟩
    · have : ∃ m ∈ js, t ∈ st m.name := ⟨m, hm, ht⟩
      simp only [State.start, readied, this, ite_true]
  | @step c d hc hstep ih =>
    obtain ⟨c', k⟩ := ih
    -- a node that looks at the table has begun only if the ones that make it have ended
    have first : ∀ {m j u t}, m ∈ js → t ∈ st m.name → j ∈ js → c'.begun j.name → u ∈ j.stmts → t ∈ u.reads ∨ t ∈ u.writes → c.ended m.name = m.stmts.length := by
      intro m j u t hm ht hj hb hu hw
      rw [← k.ended]
      exact ended_before hn k.reach hm (ho m hm t ht j hj u hu hw) hb
    cases hstep with
    | @begins j' hj' hrun hlt hdeps =>
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hj'
      rw [(hg j hj).name] at hrun hlt ⊢
      rw [len j hj] at hlt
      have hdeps' : ∀ m ∈ js, m.name ∈ j.deps → c'.ended m.name = m.stmts.length := fun m hm hd => by
        have := hdeps (g m) (List.mem_map_of_mem hm) (by rw [(hg m hm).name, (hg j hj).deps]; exact hd)
        rwa [(hg m hm).name, len m hm, ← k.ended] at this
      have hstep : Step js c' { c' with running := put c'.running j.name (some c'.now) } := .begins hj (k.idle _ hrun) (k.ended ▸ hlt) hdeps'
      have hreach := k.reach.step hstep
      refine ⟨_, hreach, k.ended, fun x hx => ?_, fun i hi r hr => ?_, k.off, k.on, k.wait⟩
      · by_cases e : x = j.name
        · simp [put, e] at hx
        · simp only [put, e, ite_false] at hx ⊢; exact k.idle x hx
      · by_cases e : i.name = j.name
        · obtain rfl := job_unique hn hi hj e
          simp only [put, ite_true, Option.some.injEq] at hr ⊢
          subst hr
          refine ⟨_, rfl, fun v u hv hu => ?_⟩
          rcases (hg i hi).stmts _ v u hv hu with rfl | ⟨t, ht, hb, hz⟩
          · refine .inl ⟨rfl, fun x hx => ?_⟩
            by_cases hx' : ∃ m ∈ js, x ∈ st m.name
            · refine (k.on x hx').resolve_right fun ⟨_, _, h3⟩ => ?_
              obtain ⟨m, hm, ht⟩ := hx'
              have hd := ended_before hn hreach hm (ho m hm x ht i hi v (List.mem_of_getElem? hu) (.inl hx)) (.inr (by simp [put]))
              have hd : c.ended m.name = m.stmts.length := k.ended ▸ hd
              obtain ⟨w, hw, hb⟩ := (hg m hm).sends x ht
              obtain ⟨n, hn'⟩ := List.mem_iff_getElem?.1 hw
              have h1 := h3 m hm n w hn' hb
              have h2 := (List.getElem?_eq_some_iff.1 hn').1
              rw [len m hm] at h2
              omega
            · exact k.off x hx'
          · refine .inr ⟨t, ht, hb, hz, ?_⟩
            rcases k.on t ⟨i, hi, ht⟩ with h | ⟨h, -⟩
            · exact .inr (h.trans (k.wait i hi t ht (by omega)))
            · exact .inl h
        · simp only [put, e, ite_false] at hr ⊢
          exact k.run i hi r hr
    | @finishes j' r o v hj' hrun hv hdone =>
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hj'
      rw [(hg j hj).name] at hrun hv ⊢
      have hlt := (List.getElem?_eq_some_iff.1 hv).1
      rw [len j hj] at hlt
      obtain ⟨u, hu⟩ := other hj hv
      obtain ⟨r', hr', hcase⟩ := k.run j hj r hrun
      have hb' : c'.begun j.name := .inr (by rw [hr']; rfl)
      -- the parts that do not speak of the contents
      have runs : ∀ {now now' : Contents V}, ∀ i ∈ js, ∀ r0, (put c.running j.name none) i.name = some r0 → ∃ r1, (put c'.running j.name none) i.name = some r1 ∧
          ∀ v u, (g i).stmts[(put c.ended j.name (c.ended j.name + 1)) i.name]? = some v → i.stmts[(put c.ended j.name (c.ended j.name + 1)) i.name]? = some u →
            (v = u ∧ ∀ x ∈ v.reads, r0 x = r1 x) ∨ ∃ t ∈ st i.name, Begins f t v ∧ Idle u ∧ (r0 t = s t ∨ r0 t = f t (s t)) := by
        intro _ _ i hi r0 h0
        by_cases e : i.name = j.name
        · simp [put, e] at h0
        · simp only [put, e, ite_false] at h0 ⊢
          exact k.run i hi r0 h0
      have idles : ∀ x, (put c.running j.name none) x = none → (put c'.running j.name none) x = none := by
        intro x hx
        by_cases e : x = j.name
        · simp [put, e]
        · simp only [put, e, ite_false] at hx ⊢; exact k.idle x hx
      -- a statement that ended and wrote nothing of `x` leaves it open whether `x` was made
      have open' : ∀ {x}, x ∉ v.writes → (∀ i ∈ js, ∀ (n : Nat) w, (g i).stmts[n]? = some w → Begins f x w → c.ended i.name ≤ n) →
          ∀ i ∈ js, ∀ (n : Nat) w, (g i).stmts[n]? = some w → Begins f x w → (put c.ended j.name (c.ended j.name + 1)) i.name ≤ n := by
        intro x hx h i hi n w hw hb
        have h1 := h i hi n w hw hb
        by_cases e : i.name = j.name
        · obtain rfl := job_unique hn hi hj e
          simp only [put, ite_true]
          by_cases e : n = c.ended i.name
          · subst e; cases hv.symm.trans hw
            exact absurd (by rw [hb.writes]; exact List.mem_singleton.2 rfl) hx
          · omega
        · simpa only [put, e, ite_false] using h1
      -- a node that has not ended had not ended before
      have before : ∀ m ∈ js, (put c.ended j.name (c.ended j.name + 1)) m.name ≠ m.stmts.length → c.ended m.name ≠ m.stmts.length := by
        intro m hm h
        by_cases e : m.name = j.name
        · obtain rfl := job_unique hn hm hj e; omega
        · simpa only [put, e, ite_false] using h
      rcases hcase v u hv hu with ⟨rfl, hreads⟩ | ⟨t, ht, hb, hz, hrt⟩
      · refine ⟨_, k.reach.step (.finishes hj hr' (k.ended ▸ hu) (v.run_reads hreads hdone)), by rw [k.ended], idles, runs (now := c.now) (now' := c.now), fun x hx => ?_, fun x hx => ?_, fun m hm t ht hd => ?_⟩
        · by_cases hw : x ∈ v.writes
          · simp [Stmt.write, hw]
          · simp only [Stmt.write, hw, ite_false]; exact k.off x hx
        · by_cases hw : x ∈ v.writes
          · exact .inl (by simp [Stmt.write, hw])
          · simp only [Stmt.write, hw, ite_false]
            exact (k.on x hx).imp id fun ⟨h1, h2, h3⟩ => ⟨h1, h2, open' hw h3⟩
        · have hd := before m hm hd
          have hw : t ∉ v.writes := fun hw => hd (first hm ht hj hb' (List.mem_of_getElem? hu) (.inr hw))
          simp only [Stmt.write, hw, ite_false]
          exact k.wait m hm t ht hd
      · obtain ⟨o', ho'⟩ := (u.ends r').resolve_left (hz.never r')
        have same : u.write c'.now o' = c'.now := funext fun x => write_other (by rw [hz.writes]; exact List.not_mem_nil)
        have hstep := k.reach.step (.finishes hj hr' (k.ended ▸ hu) ho')
        rw [same] at hstep
        have made : c'.now t = f t (s t) := k.wait j hj t ht (by omega)
        refine ⟨_, hstep, by rw [k.ended], idles, runs (now := c.now) (now' := c.now), fun x hx => ?_, fun x hx => ?_, fun m hm x hx hd => k.wait m hm x hx (before m hm hd)⟩
        · have hw : x ∉ v.writes := by rw [hb.writes, List.mem_singleton]; rintro rfl; exact hx ⟨j, hj, ht⟩
          simp only [Stmt.write, hw, ite_false]; exact k.off x hx
        · by_cases hw : x ∈ v.writes
          · obtain rfl : x = t := by rw [hb.writes] at hw; exact List.mem_singleton.1 hw
            refine .inl ?_
            simp only [Stmt.write, hw, ite_true]
            rw [hb.run hdone, made]
            rcases hrt with e | e <;> rw [e]
            exact hf _ _
          · simp only [Stmt.write, hw, ite_false]
            exact (k.on x hx).imp id fun ⟨h1, h2, h3⟩ => ⟨h1, h2, open' hw h3⟩

end Flowtract.Parallel
