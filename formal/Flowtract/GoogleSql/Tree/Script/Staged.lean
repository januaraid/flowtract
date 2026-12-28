import Flowtract.GoogleSql.Tree.Script.Worlds
import Flowtract.GoogleSql.Tree.Script.Instants
import Flowtract.GoogleSql.Tree.Script.Targets

/-!
# Flowtract.GoogleSql.Tree.Script.Staged — the statements that were read, and the list that is written for them

`Script.among_worn` and `Script.worn_ev` speak of blocks and turns with their moments; `withLoss` and `onCopies` write commands. `Staged` says that the first are the reading of the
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
* `es` — 読むだけのテーブルの、消えうる行
* `e`、`n`、`now` — スクリプトのテーブルの期限と名前と、最初の文の前のそのテーブル -/
structure Staged (D : Decls) (W : String → World) (ws : List String) (es : List Fading) (e : Schema.Expiry) (n : String) (now : Option Target) (cs : List Command) (ms : List String)
    (before : List Loss) (ts : List Turn) (tail : List Block) : Prop where
  reads : Turn.reads ts tail = cs
  rest : ∀ b ∈ tail, b.Plain ws
  first : before.map (fun x => (x.table, x.fading)) = goes e now
  written : ∃ as, Turns.Written ws ts as ∧ (as ++ tail).map Block.frame = framesOf es e n now (onCopies ws [] cs) ∧
    ∀ S, before.map (·.written D S) ++ (as ++ tail).flatMap (·.written D S) = withMoment S (fun m => meaning D (W m) m) ms (lossNow e now ++ withLoss es e n now (onCopies ws [] cs))

section
variable {D : Decls} {W : String → World} {ws : List String} {es : List Fading} {e : Schema.Expiry} {n : String} {now : Option Target} {cs : List Command} {ms : List String}

/-- What `framesOf` adds to each statement. -/
theorem framesOf_mem {f : Frame} : ∀ {cs : List Command} {now : Option Target}, Calls n now → f ∈ framesOf es e n now cs →
    (∃ now', Calls n now' ∧ f.within = [(now'.bind (Target.fading e)).toList ++ es]) ∧ (∀ x ∈ f.after, x.1.name = n) ∧ (f.read.isBeside = true → f.after = [])
  | c :: cs, now, hn, h => by
    rcases List.mem_cons.1 h with rfl | h
    · refine ⟨⟨now, hn, rfl⟩, fun x hx => ?_, fun hb => by simp only at hb; simp only [hb, ite_true]⟩
      dsimp only at hx
      split at hx
      · cases hx
      · exact ((hn.leaves c).goes hx).2.1
    · exact framesOf_mem (hn.leaves c) h

theorem Target.fading_table {t : Target} {g : Fading} (h : t.fading e = some g) : g.table = t.name := by
  unfold Target.fading Fading.of at h
  split at h <;> cases h <;> rfl

/-- **There is such a reading of every list the conversion writes.**

題名: 書いた並びのどの文がどの時点を持つとしても、それは、読んだ文を順に行い、その間に行が消え、ほかの者がテーブルを変える実行の段取りである

文と消えることのそれぞれに付く名前は、時点によらず決まり、並べれば `ms` である。

変数:
* `W0` — 初めに置く時点。どれでもよい
* `h1` — 名前は、書いた文のそれぞれにある
* `hn` — 最初の文の前に在るテーブルは、`n` である
* `hw`、`ha` — `ws` のどのテーブルの写しも、`es` で、もとのテーブルと同じ期限を持つ
* `hs`、`hk`、`hp` — `n` は `ws` のテーブルでも写しでもなく、読んだ文は写しの名前を使わない -/
theorem staged_exists (W0 : String → World) (h1 : ms.length = (lossNow e now ++ withLoss es e n now (onCopies ws [] cs)).length) (hn : Calls n now)
    (hw : ∀ w ∈ ws, Mirrors [es] w) (ha : ∀ f ∈ es, f.table ≠ Core.workName) (hnw : n ≠ Core.workName) (hs : n ∉ ws) (hk : noCopy ws n = true) (hp : ∀ c ∈ cs, c.Plain ws) :
    ∃ (before : List Loss) (ts : List Turn) (tail as : List Block), (∀ D W, Staged D W ws es e n now cs ms (before.map (·.at W)) (ts.map (·.at W)) (tail.map (·.at W))) ∧
      Turns.Written ws ts as ∧ (∀ b ∈ tail, b.Plain ws ∧ b.read.isBeside = true) ∧ before.map (·.node) ++ (as ++ tail).flatMap Block.names = ms := by
  have ho : ∀ w ∈ ws, n ≠ w ∧ n ≠ copyName w := fun w h => ⟨fun e => hs (e ▸ h), by simpa using List.all_eq_true.1 hk w h⟩
  rw [← withLoss_frames, ← goes_written] at h1
  obtain ⟨bs, h2, h0, h3⟩ := Frame.timed W0 (fs := framesOf es e n now (onCopies ws [] cs)) (ms := ms.drop (goes e now).length) (by simp at h1 ⊢; omega)
  have hl : (ms.take (goes e now).length).length = (goes e now).length := by simp at h1 ⊢; omega
  have h4 := fun D W S => timedLosses_written (D := D) (W := W) (S := S) hl
  -- what is added to a block
  have h5 : ∀ b ∈ bs, Placings ws (bs.map (·.within)) b := by
    have within : ∀ b ∈ bs, ∃ now', Calls n now' ∧ b.within = [(now'.bind (Target.fading e)).toList ++ es] := fun b hb =>
      (framesOf_mem hn (h2 ▸ List.mem_map_of_mem hb : b.frame ∈ _)).1
    have own : ∀ {now' : Option Target}, Calls n now' → ∀ f ∈ (now'.bind (Target.fading e)).toList, f.table = n := by
      intro now' h f hf
      obtain ⟨t, ht, h5⟩ := Option.bind_eq_some_iff.1 (Option.mem_toList.1 hf)
      rw [Target.fading_table h5, h t ht]
    intro b hb
    obtain ⟨-, h6, h7⟩ := framesOf_mem hn (h2 ▸ List.mem_map_of_mem hb : b.frame ∈ _)
    obtain ⟨now', h8, h9⟩ := within b hb
    refine ⟨fun w h => ?_, fun f hf => ?_, fun f hf hfw ess hess => ?_, List.mem_map_of_mem hb, fun x hx => ?_, fun h => ?_⟩
    · have := hw w h
      simp only [Mirrors, List.flatten_cons, List.flatten_nil, List.append_nil] at this
      have none : ∀ m, m ≠ n → (now'.bind (Target.fading e)).toList.filter (·.table = m) = [] := fun m hm =>
        List.filter_eq_nil_iff.2 fun f hf => by simpa [own h8 f hf] using fun e => hm e.symm
      simp only [Mirrors, h9, List.flatten_cons, List.flatten_nil, List.append_nil, List.filter_append, none w (ho w h).1.symm, none _ (ho w h).2.symm, List.nil_append, this]
    · rw [h9] at hf
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append] at hf
      rcases hf with hf | hf
      · rw [own h8 f hf]; exact hnw
      · exact ha f hf
    · obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hess
      obtain ⟨now2, -, h10⟩ := within b' hb'
      rw [h9] at hf
      rw [h10]
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append] at hf ⊢
      rcases hf with hf | hf
      · rw [own h8 f hf] at hfw; exact absurd hfw hs
      · exact .inr hf
    · have : x.table.name = n := h6 (x.table, x.fading) (List.mem_map_of_mem hx)
      rw [this]; exact ⟨hk, hs⟩
    · exact List.map_eq_nil_iff.1 (h7 h)
  have h6 : bs.map (·.read) = onCopies ws [] cs := by rw [← framesOf_read (es := es) (e := e) (n := n) (onCopies ws [] cs) now, ← h2, List.map_map]; rfl
  obtain ⟨ts, tail, as, h7, rfl, h8, h9⟩ := onCopies_turns h6 nofun hp h5
  refine ⟨timedLosses W0 (ms.take (goes e now).length) (goes e now), ts, tail, as, fun D W => ?_, h7, h8, by rw [timedLosses_names hl, h0, List.take_append_drop]⟩
  rw [timedLosses_at]
  refine ⟨by rw [Turn.at_reads, h9, List.nil_append], fun b hb => ?_, (h4 ⟨fun _ => none, [], [], [], false⟩ W fun _ _ _ => True).2, as.map (·.at W), h7.at, ?_, fun S => ?_⟩
  · obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb; exact (h8 b' hb').1.at
  · rw [← List.map_append, List.map_map, ← h2]; exact List.map_congr_left fun b _ => b.at_frame
  · rw [(h4 D W S).1, ← List.map_append, h3 D W S, goes_written, withLoss_frames, withMoment_append (by rw [← goes_written, ← withLoss_frames, h1]), ← goes_written, List.length_map]

/-- **What can happen while the statements run, the written list permits.**

題名: 読んだ文を順に行い、その間に、期限で行が消え、ほかの者がテーブルを変える実行の結果は、書いた並びに許される。写しのほかのどのテーブルも、同じ行を持つ -/
theorem Staged.ev (hD : Aging.Free D) (hk : noCopy ws Core.workName = true) (hw : ∀ w ∈ ws, w ≠ Core.workName) {before : List Loss} {ts : List Turn} {tail : List Block}
    (h : Staged D W ws es e n now cs ms before ts tail) {E : String → Option Bool} {S : String → Tables} {st1 : State} {res : State × Option Err}
    (h1 : Losses D S [] before st1) (h2 : Script.Among D E S ws tail st1 ts res) :
    ∃ st, Script.EvAt E [] (withMoment S (fun m => meaning D (W m) m) ms (lossNow e now ++ withLoss es e n now (onCopies ws [] cs))) (st, res.2) ∧ SameBut ws res.1 st := by
  obtain ⟨as, h3, -, h4⟩ := h.written
  obtain ⟨st, h5, h6⟩ := Script.among_worn hk hw h.rest h2 h3 (fun _ _ => rfl)
  exact ⟨st, h4 S ▸ Script.worn_ev hD h1 h5, h6⟩
end

/-! ## An invariant -/

/-! ## One table after another -/

theorem calls_none (n : String) : Calls n none := nofun

end Flowtract.GoogleSql.Tree
