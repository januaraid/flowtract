import Flowtract.GoogleSql.Tree.Script.Worlds
import Flowtract.GoogleSql.Tree.Script.Instants
import Flowtract.GoogleSql.Tree.Script.Targets

/-!
# Flowtract.GoogleSql.Tree.Script.Staged — the statements that were read, and the list that is written for them

`Script.among_worn` and `Script.worn_ev` speak of blocks and turns with their moments; `planOf` and `onCopies` write commands. `Staged` says that the first are the reading of the
second: the statements of the turns are those that were read, in their order (`Staged.reads`), and what is added to them, with its moments, is the list that is written
(`Staged.written`). `staged_exists`: there is always such a reading. `Staged.ev`: whatever it can do in a world where rows go and others write, the written list can do.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err SqlType Each World)

/-- 意味: `leavesCopies` が確かめることと、行を変える対象が直せるもの（`nodes_targets`）であることから、写しに替えられる。 -/
theorem Command.plain_of {ws : List String} {c : Command} (h : c.leavesCopies ws = true) (ht : ∀ u, c.target? = some u → u.Sound) : c.Plain ws := by
  simp only [Command.leavesCopies, Bool.and_eq_true, List.all_eq_true, Option.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, h2, fun n m p e => h3 _ e, h4, ht⟩

/-- **The statements of a script, as they were read, with what goes on between them.**

意味: `before`、`ts`、`tail` が、読んだ文の並び `cs` の、時点の付いた実行の段取りであること。`ts` と `tail` の文は、`cs` のとおりに、この順に並ぶ（`reads`）。
書き加えるものは、消えうる行のどれが消えることも、ほかの者も書くテーブルの写しも、書いた並びの、名前 `ms` を持つ文のとおりである（`written`、`frames`、`first`）。`W` は、名前ごとの、文を行う時点。

変数:
* `ws` — ほかの者も書くテーブル
* `names`、`age` — スクリプトの作るか変えるテーブルと、その期限
* `outs` — 読むだけのテーブルの、消えうる行
* `k` — 最初の文の前に分かっていること -/
structure Staged (D : Decls) (W : String → World) (ws names : List String) (age : String → Schema.Expiry) (outs : List Fading) (k : Known) (cs : List Command) (ms : List String)
    (before : List Loss) (ts : List Turn) (tail : List Block) : Prop where
  reads : Turn.reads ts tail = cs
  rest : ∀ b ∈ tail, b.Plain ws
  first : before.map (fun x => (x.table, x.fading)) = addedFirst names age k.table
  written : ∃ as, Turns.Written ws ts as ∧ (as ++ tail).map Block.frame = planOf (aside ws) names age outs k (onCopies ws [] cs) ∧
    ∀ S, before.map (·.written D S) ++ (as ++ tail).flatMap (·.written D S) = withMoment S (fun m => meaning D (W m) m) ms (plannedOf ws names age outs k cs)

theorem Target.fading_table {t : Target} {g : Fading} {e : Schema.Expiry} (h : t.fading e = some g) : g.table = t.name := by
  unfold Target.fading Fading.of at h
  split at h <;> cases h <;> rfl

theorem aside_iff {ws : List String} {n : String} : n ∈ aside ws ↔ n ∈ ws ∨ noCopy ws n = false := by
  simp only [aside, List.mem_append, List.mem_map, noCopy, List.all_eq_false, bne_iff_ne, ne_eq, Classical.not_not]
  exact or_congr .rfl ⟨fun ⟨w, h, e⟩ => ⟨w, h, e.symm⟩, fun ⟨w, h, e⟩ => ⟨w, h, e.symm⟩⟩

section
variable {D : Decls} {W : String → World} {ws names : List String} {age : String → Schema.Expiry} {outs : List Fading} {k : Known} {cs : List Command} {ms : List String}

/-- What `planOf` adds to each statement. -/
theorem planOf_mem {f : Frame} : ∀ {cs : List Command} {k : Known}, (∀ n, Calls n (k.table n)) → (∀ n ∈ ws, k.used n = false) → f ∈ planOf ws names age outs k cs →
    ∃ k', (∀ n, Calls n (k'.table n)) ∧ (∀ n ∈ ws, k'.used n = false) ∧ f.within = [addedIn names age outs k'] ∧ f.after = addedAfter names age k' f.read
  | c :: cs, k, hc, hu, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨k, hc, hu, rfl, rfl⟩
    · exact planOf_mem (fun n => (hc n).leaves c) (fun n hn => by simp [Known.after, hu n hn, hn]) h

/-- **There is such a reading of every list the conversion writes.**

題名: 書いた並びのどの文がどの時点を持つとしても、それは、読んだ文を順に行い、その間に行が消え、ほかの者がテーブルを変える実行の段取りである

文と消えることのそれぞれに付く名前は、時点によらず決まり、並べれば `ms` である。

変数:
* `W0` — 初めに置く時点。どれでもよい
* `h1` — 名前は、書いた文のそれぞれにある
* `hn`、`hu` — 最初の文の前に分かっているテーブルは、その名前のもので、`ws` のテーブルと写しは、まだ書かれていない
* `hw`、`ha` — `ws` のどのテーブルの写しも、`outs` で、もとのテーブルと同じ期限を持つ
* `hs`、`hp` — `names` は `ws` のテーブルでも写しでもなく、読んだ文は写しの名前を使わない -/
theorem staged_exists (W0 : String → World) (h1 : ms.length = (plannedOf ws names age outs k cs).length) (hn : ∀ n, Calls n (k.table n)) (hu : ∀ n ∈ aside ws, k.used n = false)
    (hw : ∀ w ∈ ws, Mirrors [outs] w) (ha : ∀ f ∈ outs, f.table ≠ Core.workName) (hs : ∀ n ∈ names, noCopy ws n = true ∧ n ∉ ws ∧ n ≠ Core.workName) (hp : ∀ c ∈ cs, c.Plain ws) :
    ∃ (before : List Loss) (ts : List Turn) (tail as : List Block), (∀ D W, Staged D W ws names age outs k cs ms (before.map (·.at W)) (ts.map (·.at W)) (tail.map (·.at W))) ∧
      Turns.Written ws ts as ∧ (∀ b ∈ tail, b.Plain ws ∧ b.read.isBeside = true) ∧ before.map (·.node) ++ (as ++ tail).flatMap Block.names = ms := by
  unfold plannedOf at h1
  have away : ∀ n ∈ names, n ∉ aside ws := fun n h e => (aside_iff.1 e).elim (hs n h).2.1 fun e => by rw [(hs n h).1] at e; cases e
  generalize hG : addedFirst names age k.table = G at h1
  obtain ⟨bs, h2, h0, h3⟩ := Frame.timed W0 (fs := planOf (aside ws) names age outs k (onCopies ws [] cs)) (ms := ms.drop G.length) (by simp at h1 ⊢; omega)
  have hl : (ms.take G.length).length = G.length := by simp at h1 ⊢; omega
  have h4 := fun D W S => timedLosses_written (D := D) (W := W) (S := S) hl
  -- what is added to a block
  have own : ∀ {k' : Known}, (∀ n, Calls n (k'.table n)) → ∀ f ∈ names.flatMap (fun n => ((k'.table n).bind (Target.fading (age n))).toList), f.table ∈ names := by
    intro k' h f hf
    obtain ⟨n, hm, hf⟩ := List.mem_flatMap.1 hf
    obtain ⟨t, ht, h5⟩ := Option.bind_eq_some_iff.1 (Option.mem_toList.1 hf)
    rw [Target.fading_table h5, h n t ht]; exact hm
  have h5 : ∀ b ∈ bs, Placings ws (bs.map (·.within)) b := by
    have each := fun b (hb : b ∈ bs) => planOf_mem hn hu (h2 ▸ List.mem_map_of_mem hb : b.frame ∈ _)
    intro b hb
    obtain ⟨k', c1, c2, c3, c4⟩ := each b hb
    have c3 : b.within = [addedIn names age outs k'] := c3
    have c4 : b.after.map (fun x => (x.table, x.fading)) = addedAfter names age k' b.read := c4
    have flat : ∀ f, f ∈ b.within.flatten → f.table ∈ names ∨ f ∈ outs := fun f hf => by
      rw [c3] at hf
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, addedIn, List.mem_append] at hf
      exact hf.imp (own c1 f) fun h => (List.mem_filter.1 h).1
    refine ⟨fun w h => ?_, fun f hf => ?_, fun f hf hfw ess hess => ?_, List.mem_map_of_mem hb, fun x hx => ?_, fun h => ?_⟩
    · have := hw w h
      simp only [Mirrors, List.flatten_cons, List.flatten_nil, List.append_nil] at this
      have none : ∀ m ∈ aside ws, (addedIn names age outs k').filter (·.table = m) = outs.filter (·.table = m) := fun m hm => by
        rw [addedIn, List.filter_append, List.filter_eq_nil_iff.2, List.nil_append, List.filter_filter]
        · refine List.filter_congr fun f _ => ?_
          by_cases e : f.table = m
          · simp [e, c2 m hm]
          · simp [e]
        · intro f hf e; exact away _ (own c1 f hf) (by simpa using (by simpa using e : f.table = m) ▸ hm)
      simp only [Mirrors, c3, List.flatten_cons, List.flatten_nil, List.append_nil]
      rw [none _ (List.mem_append_left _ h), none _ (List.mem_append_right _ (List.mem_map_of_mem h)), this]
    · rcases flat f hf with h | h
      · exact (hs _ h).2.2
      · exact ha f h
    · obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hess
      obtain ⟨k2, -, d2, d3, -⟩ := each b' hb'
      have d3 : b'.within = [addedIn names age outs k2] := d3
      rcases flat f hf with h | h
      · exact absurd hfw (hs _ h).2.1
      · rw [d3]
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil, addedIn, List.mem_append]
        exact .inr (List.mem_filter.2 ⟨h, by simp [d2 _ (List.mem_append_left _ hfw)]⟩)
    · have : (x.table, x.fading) ∈ addedAfter names age k' b.read := c4 ▸ List.mem_map_of_mem hx
      unfold addedAfter at this
      split at this
      · cases this
      · obtain ⟨n, hm, h⟩ := List.mem_flatMap.1 this
        have e : x.table.name = n := (((c1 n).leaves b.read).goes h).2.1
        rw [e]; exact ⟨(hs n hm).1, (hs n hm).2.1⟩
    · rw [addedAfter, ite_eq_left h] at c4; exact List.map_eq_nil_iff.1 c4
  have h6 : bs.map (·.read) = onCopies ws [] cs := by rw [← planOf_read (ws := aside ws) (names := names) (age := age) (outs := outs) (onCopies ws [] cs) k, ← h2, List.map_map]; rfl
  obtain ⟨ts, tail, as, h7, rfl, h8, h9⟩ := onCopies_turns h6 nofun hp h5
  refine ⟨timedLosses W0 (ms.take G.length) G, ts, tail, as, fun D W => ?_, h7, h8, by rw [timedLosses_names hl, h0, List.take_append_drop]⟩
  rw [timedLosses_at]
  refine ⟨by rw [Turn.at_reads, h9, List.nil_append], fun b hb => ?_, (h4 ⟨fun _ => none, [], [], [], false⟩ W fun _ _ _ => True).2.trans hG.symm, as.map (·.at W), h7.at, ?_, fun S => ?_⟩
  · obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb; exact (h8 b' hb').1.at
  · rw [← List.map_append, List.map_map, ← h2]; exact List.map_congr_left fun b _ => b.at_frame
  · rw [(h4 D W S).1, ← List.map_append, h3 D W S, plannedOf, hG, withMoment_append h1, List.length_map]

/-- **What can happen while the statements run, the written list permits.**

題名: 読んだ文を順に行い、その間に、期限で行が消え、ほかの者がテーブルを変える実行の結果は、書いた並びに許される。写しのほかのどのテーブルも、同じ行を持つ -/
theorem Staged.ev (hD : Aging.Free D) (hk : noCopy ws Core.workName = true) (hw : ∀ w ∈ ws, w ≠ Core.workName) {before : List Loss} {ts : List Turn} {tail : List Block}
    (h : Staged D W ws names age outs k cs ms before ts tail) {E : String → Option Bool} {S : String → Tables} {st1 : State} {res : State × Option Err}
    (h1 : Losses D S [] before st1) (h2 : Script.Among D E S ws tail st1 ts res) :
    ∃ st, Script.EvAt E [] (withMoment S (fun m => meaning D (W m) m) ms (plannedOf ws names age outs k cs)) (st, res.2) ∧ SameBut ws res.1 st := by
  obtain ⟨as, h3, -, h4⟩ := h.written
  obtain ⟨st, h5, h6⟩ := Script.among_worn hk hw h.rest h2 h3 (fun _ _ => rfl)
  exact ⟨st, h4 S ▸ Script.worn_ev hD h1 h5, h6⟩
end

/-! ## An invariant -/

/-! ## One table after another -/

theorem calls_none (n : String) : Calls n none := nofun

end Flowtract.GoogleSql.Tree
