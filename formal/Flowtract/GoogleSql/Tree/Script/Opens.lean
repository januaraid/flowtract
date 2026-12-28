import Flowtract.GoogleSql.Tree.Script.Naming
import Flowtract.GoogleSql.Tree.Script.OnlyTrue

/-!
# Flowtract.GoogleSql.Tree.Script.Opens — what is there before the first statement, and the whole run

`Opens` is the state in which the first statement finds the table of a script, without anything Flowtract writes. `Script.free_opens`: a run from there, of the statements as they were read
(`Script.Free`), is one of the list that is written, copies and losses included.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err SqlType Each World)

/-- 意味: 最初の文の前の状態と、テーブルの列。スクリプトのテーブル `own` が在ると分かっていて、行が期限 `e` で消えうるなら、時点 `k` に外に在る内容から、消えうる行のいくつかを除いたものを持つ。
そうでなければ、状態には何も無く、文は、外に在る内容を読む。`k` は、`ms` の名前で、どの文の時点でもない。 -/
inductive Opens (W : String → World) (S : String → Tables) (e : Schema.Expiry) (own : String) (there : Option Target) (k : String) : State → Shapes → Prop
  | outside : there.bind (·.fading e) = none → Opens W S e own there k [] fun _ => none
  | worn {u f rows rows'} : there = some u → u.fading e = some f → HeldBy u.types (S k own) rows → f.Full (rows.map store) →
      Lost (fun r => f.May (W k).env.now (store r)) rows rows' → Opens W S e own there k [(own, some rows')] fun n => if n = own then some (u.cols.map fun c => (c.name, c.type)) else none

/-- 意味: 名前 `k` が、`ms` に在り、`xs` のどの文の時点でもないこと。 -/
def Spare (ms : List String) (xs : List Timed) (k : String) : Prop := k ∈ ms ∧ ∀ x ∈ xs, k ≠ x.node ∧ (∀ n, x.gap n ≠ some k) ∧ k ∉ x.also

theorem Fading.of_some {n : String} {cols : List (String × Ty)} {e : Schema.Expiry} (h : Fading.of n cols e = none) : e = .never := by
  unfold Fading.of at h; split at h <;> first | rfl | cases h

section
variable {D : Decls} {W : String → World} {E : String → Option Bool} {S : String → Tables} {A : Wear} {es : List Fading} {e : Schema.Expiry} {n : String} {now : Option Target} {k : String}
  {before : List Loss} {st : State} {C : Shapes}

/-- 題名: 最初の文の前の状態は、初めに書いた DELETE が残しうるもので、分かっていることに合う

変数:
* `now` — 在ると分かっている、スクリプトのテーブル。`h1` から `h5`: 変換が確かめること -/
theorem Opens.losses (hA : A.One e n es) (h : Opens W S e n now k st C) (hc : Calls n now) (hb : before.map (fun x => (x.table, x.fading)) = goes e now)
    (hk : ∀ l ∈ before, l.node = k ∧ l.world = W k) (h1 : ∀ t, now = some t → E n = some true) (h2 : now = none → e ≠ .never → E n ≠ some true) (h3 : A.out n = none) (h4 : n ∉ A.shared)
    (h5 : (goes e now).all (·.1.sound) = true) :
    Losses D S [] before st ∧ Knows A E ⟨fun m => if m = n then now else none, fun _ => false, E⟩ C st := by
  have own : ∀ {m}, A.age m ≠ .never → m = n := fun {m} hm => Classical.byContradiction fun h => hm (hA.other m h)
  have calls : ∀ m, Calls m (if m = n then now else none) := fun m => by
    split
    · rename_i e; exact e ▸ hc
    · exact calls_none _
  cases h with
  | outside h0 =>
    have hg : goes e now = [] := by simp only [goes]; cases now <;> simp_all
    rw [hg] at hb
    cases List.map_eq_nil_iff.1 hb
    have never : ∀ t, now = some t → e = .never := fun t ht => by rw [ht] at h0; exact Fading.of_some h0
    have look0 : ∀ m : String, List.lookup m ([] : State) = none := fun _ => rfl
    refine ⟨.nil, ?_⟩
    refine { tracks := fun m hm => tracks_start fun t ht => ?_, calls := calls, shape := fun m rows t _ hl => ?_, still := fun m t _ ht => ?_, start := fun m hm hE _ => ?_, has := fun m _ _ => ?_, used := fun m _ => ?_, shared := fun m _ _ => look0 m }
    · dsimp only at ht; rw [own hm] at ht ⊢; exact h1 t (by simpa using ht)
    · rw [look0] at hl; cases hl
    · dsimp only at ht
      split at ht
      · rename_i em
        rw [Wear.goes, hc t ht, hA.own, never t ht]; exact Fading.of_never ..
      · cases ht
    · dsimp only
      rw [own hm] at hE ⊢
      rw [ite_eq_left rfl]
      exact fun h => h2 h (hA.own ▸ own hm ▸ hm) hE
    · rw [look0]; rfl
    · rw [look0]; exact ⟨fun _ => rfl, fun _ => rfl⟩
  | @worn u f rows rows' hu hf hh hfull hl =>
    subst hu
    have hg : goes e (some u) = [(u, f)] := by simp [goes, hf]
    rw [hg] at hb h5
    have hun : u.name = n := hc u rfl
    have sound : u.Sound := Target.sound_iff.1 (by simpa using h5)
    obtain ⟨l, rfl, b1, b2⟩ : ∃ l, before = [l] ∧ l.table = u ∧ l.fading = f := by
      cases before with
      | nil => simp at hb
      | cons l ls =>
        simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq, List.map_eq_nil_iff] at hb
        exact ⟨l, by rw [hb.2], hb.1⟩
    clear hb
    obtain ⟨b3, b4⟩ := hk l (.head _)
    have hT : State.tables (S l.node) [] l.table.name (.ok (rows.map store)) := by
      simp only [State.tables, List.lookup, b1, b3, hun]; exact (hh.only _).2 rfl
    have hm : l.Meets rows := ⟨b1 ▸ sound, ⟨e, by rw [b1, b2]; exact hf⟩, by rw [b1]; exact fun v hv => (hh.typed v hv).2, by rw [b2]; exact hfull⟩
    have := hm.leaves (D := D) hT (rows' := rows') (by rw [b2, b4]; exact hl)
    have key : Losses D S [] [l] [(n, some rows')] := by
      have h := Losses.cons this .nil
      rwa [b1, hun] at h
    have look : ∀ m, List.lookup m [(n, some rows')] = if m = n then some (some rows') else none := fun m => by
      rw [List.lookup_cons]
      by_cases e : m = n
      · simp [e]
      · rw [beq_eq_false_iff_ne.2 e, ite_eq_right e]; rfl
    refine ⟨key, fun m hm => ?_, calls, fun m r t hm hr ht => ?_, fun m t hr ht => ?_, fun m hm _ hr => ?_, fun m _ hs => ?_, fun m hm => ?_, fun m hs _ => ?_⟩
    · cases own hm
      refine ⟨fun r hr => ⟨u, by simp, fun v hv => ?_⟩, fun hr => ?_, fun t _ p => ?_⟩
      · rw [look, ite_eq_left rfl] at hr; cases hr
        exact (hh.typed v (hl.mem hv)).2
      · rw [look, ite_eq_left rfl] at hr; cases hr
      · simp [State.has, look]
    · cases own hm
      simp only [ite_true, Option.some.injEq] at ht ⊢
      rw [ht]
    · rw [look] at hr
      dsimp only at ht
      split at hr
      · cases hr
      · rename_i e; rw [ite_eq_right e] at ht; cases ht
    · dsimp only
      rw [look] at hr
      split at hr
      · cases hr
      · rename_i e; exact absurd (own hm) e
    · rw [look]
      by_cases em : m = n
      · subst em; simp [h1 u rfl]
      · simp [em]
    · rw [look, ite_eq_right (fun e : m = n => hm (by rw [e]; exact h3))]; simp
    · rw [look, ite_eq_right (fun e : m = n => h4 (by rw [← e]; exact hs))]
end

/-! ## The whole run of a script -/

theorem Turn.allTimed_reads (ts : List Turn) (tail : List Block) : (Turn.allTimed ts tail).map (·.read) = Turn.reads ts tail := by
  unfold Turn.allTimed Turn.reads Turn.timed
  rw [List.map_append, List.map_flatMap, List.map_flatMap, List.map_map]
  simp only [List.map_map]
  rfl

/-- What a list of turns says of its statements. -/
theorem Turns.Written.plain {ws : List String} {ts : List Turn} {bs : List Block} (h : Turns.Written ws ts bs) :
    ∀ t ∈ ts, (∀ b ∈ t.parts, b.Plain ws ∧ b.read.isBeside = true) ∧ t.main.Plain ws := by
  induction h with
  | nil => exact fun _ h => by cases h
  | cons _ h2 h3 _ _ ih =>
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨fun b hb => ⟨h2 b (List.mem_append_left _ hb), (h3 b hb).1⟩, h2 _ (List.mem_append_right _ (.head _))⟩
    · exact ih t ht

theorem goes_one {e : Schema.Expiry} {now : Option Target} : (goes e now).length ≤ 1 := by
  unfold goes; cases (now.bind fun t => (t.fading e).map (t, ·)) <;> simp

theorem head_one {α : Type} {l : List α} {x : α} (h : l.length ≤ 1) (hx : x ∈ l) : l.head? = some x := by
  cases l with
  | nil => cases hx
  | cons a l => cases l with
    | nil => rw [List.mem_singleton.1 hx]; rfl
    | cons => simp at h

/-- **A script, wherever rows go and whatever the others write.** The names of the written statements belong to the statements that were read, whatever happens; and each run of these is one of the written list.

題名: スクリプトの読んだ文に、書いた並びの名前を付けることができ、行がどこで消えてもよく、ほかの者がテーブルを変えてよいどの実行も、書いた並びに許される

写しのほかのどのテーブルも、後に同じ行を持ち、エラーで終わる実行には、同じエラーで終わる実行がある。

変数:
* `ws` — 文と文の間で内容が変わりうるテーブル。`es`: 読むだけのテーブルの消えうる行
* `e`、`n`、`now` — スクリプトのテーブルの期限、名前、最初の文の前のもの
* `cs` — 読んだ文。`ms`: 書いた文のそれぞれの名前
* `hf` — 変換が、書き加えるものが足りるために確かめたこと
* `W0` — どの時点でもよい -/
theorem script_free (W0 : String → World) {ws : List String} {es : List Fading} {e : Schema.Expiry} {n : String} {now : Option Target} {cs : List Command} {ms : List String} {E : String → Option Bool}
    (h1 : ms.length = (lossNow e now ++ withLoss es e n now (onCopies ws [] cs)).length) (hu : ms.Nodup) (hn : Calls n now) (hw : ∀ w ∈ ws, Mirrors [es] w) (ha : ∀ f ∈ es, f.table ≠ Core.workName)
    (hnw : n ≠ Core.workName) (hs : n ∉ ws) (hk : noCopy ws n = true) (hp : ∀ c ∈ cs, c.Plain ws) (hkw : noCopy ws Core.workName = true) (hww : ∀ w ∈ ws, w ≠ Core.workName) (hww2 : ∀ w ∈ ws, noCopy ws w = true)
    (hf : scriptFits ws es e n E ⟨fun m => if m = n then now else none, fun _ => false, E⟩ cs = true) (hg : (goes e now).all (·.1.sound) = true)
    (he1 : ∀ t, now = some t → E n = some true) (he2 : now = none → e ≠ .never → E n ≠ some true) :
    ∃ xs k, NamesOf ms cs xs ∧ Grouped xs ∧ (now.bind (·.fading e) ≠ none → Spare ms xs k) ∧
      ∀ (D : Decls) (W : String → World) (S : String → Tables) (A : Wear), Aging.Free D → A.shared = ws → A.One e n es → A.out n = none → A.Fair S →
        ∀ {st C res}, Opens W S e n now k st C → Script.Free D W E S A st C xs res →
          ∃ s, Script.EvAt E [] (withMoment S (fun m => meaning D (W m) m) ms (lossNow e now ++ withLoss es e n now (onCopies ws [] cs))) (s, res.2) ∧ SameBut ws res.1 s := by
  obtain ⟨before, ts, tail, as, hS, hT, hb, hm⟩ := staged_exists W0 h1 hn hw ha hnw hs hk hp
  rw [← hm] at hu
  obtain ⟨-, u2, u3⟩ := List.nodup_append.1 hu
  obtain ⟨n1, n2, n3⟩ := hT.names (fun b h => (hb b h).2) u2
  have hr : Turn.reads ts tail = cs := by
    have := (hS ⟨fun _ => none, [], [], [], false⟩ W0).reads
    rwa [Turn.at_reads] at this
  have hlen : before.length = (goes e now).length := by
    have := congrArg List.length (hS ⟨fun _ => none, [], [], [], false⟩ W0).first
    simpa using this
  have hone : before.length ≤ 1 := hlen ▸ goes_one
  have mem : ∀ {m}, m ∈ (as ++ tail).flatMap Block.names → m ∈ ms := fun h => hm ▸ List.mem_append_right _ h
  refine ⟨Turn.allTimed ts tail, (before.head?.map (·.node)).getD "", ⟨(Turn.allTimed_reads ..).trans hr, fun x hx => ?_, n1⟩, n2, fun h => ?_, fun D W S A hD hAs hA hAo hAf st C res ho hrun => ?_⟩
  · obtain ⟨a, b, c, -⟩ := n3 x hx
    exact ⟨mem a, fun n m h => ⟨mem (b n m h).1, (b n m h).2⟩, c⟩
  · obtain ⟨l, hl⟩ : ∃ l, before.head? = some l := by
      cases before with
      | cons l => exact ⟨l, rfl⟩
      | nil =>
        have h2 : goes e now = [] := List.length_eq_zero_iff.1 hlen.symm
        refine absurd ?_ h
        simp only [goes] at h2
        cases now with
        | none => rfl
        | some t => cases h3 : t.fading e <;> simp_all
    have hl' : l ∈ before := List.mem_of_mem_head? hl
    rw [hl]
    refine ⟨hm ▸ List.mem_append_left _ (List.mem_map_of_mem hl'), fun x hx => ?_⟩
    obtain ⟨a, b, -, d⟩ := n3 x hx
    have no := u3 l.node (List.mem_map_of_mem hl')
    exact ⟨no _ a, fun n h => no _ (b n _ h).1 rfl, fun h => no _ (d _ h) rfl⟩
  · subst hAs
    have hSW := hS D W
    obtain ⟨o1, o2⟩ := ho.losses (D := D) (E := E) (before := before.map (·.at W)) hA hn hSW.first (fun l hl => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
      rw [head_one hone hx]; exact ⟨rfl, rfl⟩) he1 he2 hAo hs hg
    obtain ⟨as', w1, w2, -⟩ := hSW.written
    have enough := turns_enough (E := E) (k := ⟨fun m => if m = n then now else none, fun _ => false, E⟩) hA hs w1 ⟨_, by dsimp only; rw [ite_eq_left rfl]; exact w2⟩ (fun m => by
      dsimp only; split
      · rename_i e; exact e ▸ hn
      · exact calls_none _) (fun _ _ _ => rfl) (by simpa using hg) (by rw [hSW.reads]; exact hf)
    have hpl := hT.plain
    obtain ⟨s, r1, r2⟩ := Script.free_among hD hAf (fun b h => by
        obtain ⟨b, h', rfl⟩ := List.mem_map.1 h
        exact ⟨b.at_on, (hb b h').1.reads, (hb b h').2⟩) o2 enough (fun t h => by
        obtain ⟨t, h', rfl⟩ := List.mem_map.1 h
        obtain ⟨p1, p2⟩ := hpl t h'
        refine ⟨fun b h => ?_, t.main.at_on, p2.reads, fun l h => ?_⟩
        · obtain ⟨b, h', rfl⟩ := List.mem_map.1 (show b ∈ t.parts.map _ from h)
          exact ⟨b.at_on, (p1 b h').1.reads, (p1 b h').2⟩
        · obtain ⟨l, -, rfl⟩ := List.mem_map.1 (show l ∈ t.before.map _ from h); rfl) hww2 ((Turn.at_allTimed (W := W) ts tail).symm ▸ hrun)
    obtain ⟨s', q1, q2⟩ := hSW.ev hD hkw hww o1 r1
    exact ⟨s', q1, fun m hm => (q2 m hm).trans (r2 m)⟩

/-! ## The whole run of an operation -/

theorem planOf_has {names : List String} {age : String → Schema.Expiry} {outs : List Fading} : ∀ {cs : List Command} {k k' : Known}, k.table = k'.table → k.used = k'.used → planOf names age outs k cs = planOf names age outs k' cs
  | [], _, _, _, _ => rfl
  | c :: cs, k, k', h1, h2 => by
    rw [planOf, planOf, h1, h2, planOf_has (cs := cs) (k := k.after [] c) (k' := k'.after [] c)]
    · funext n; simp only [Known.after, h1]
    · funext n; simp only [Known.after, h2]

/-- **An operation, wherever rows go.**

題名: 操作の読んだ文に、書いた並びの名前を付けることができ、行がどこで消えてもよいどの実行も、書いた並びに許される

変数:
* `names`、`age` — 期限のあるかもしれないテーブルと、その期限。`outs`: 読むだけのテーブルの消えうる行
* `cs` — 読んだ文。`ms`: 書いた文のそれぞれの名前
* `hf` — 変換が、書き加えるものが足りるために確かめたこと
* `W0` — どの時点でもよい -/
theorem plan_free (W0 : String → World) {names : List String} {age : String → Schema.Expiry} {outs : List Fading} {cs : List Command} {ms : List String} {E : String → Option Bool}
    (h1 : ms.length = ((planOf names age outs ⟨fun _ => none, fun _ => false, fun _ => none⟩ cs).flatMap Frame.written).length) (hu : ms.Nodup)
    (hf : planFits names outs E ⟨fun _ => none, fun _ => false, E⟩ (planOf names age outs ⟨fun _ => none, fun _ => false, fun _ => none⟩ cs) = true)
    (hw : (∀ n ∈ names, n ≠ Core.workName) ∧ ∀ f ∈ outs, f.table ≠ Core.workName) (he : ∀ n ∈ names, E n ≠ some true) :
    ∃ xs, NamesOf ms cs xs ∧ (∀ x ∈ xs, x.changes = none ∧ x.also = []) ∧
      ∀ (D : Decls) (W : String → World) (S : String → Tables) (A : Wear), Aging.Free D → A.shared = [] → A.Lists names outs → (∀ n ∈ names, A.age n = age n) → A.Fair S →
        ∀ {res}, Script.Free D W E S A [] (fun _ => none) xs res →
          ∃ s, Script.EvAt E [] (withMoment S (fun m => meaning D (W m) m) ms ((planOf names age outs ⟨fun _ => none, fun _ => false, fun _ => none⟩ cs).flatMap Frame.written)) (s, res.2) ∧ SameState res.1 s := by
  have hh : planOf names age outs ⟨fun _ => none, fun _ => false, fun _ => none⟩ cs = planOf names age outs ⟨fun _ => none, fun _ => false, E⟩ cs := planOf_has rfl rfl
  obtain ⟨bs, b1, b2, b3⟩ := Frame.timed W0 h1
  rw [← b2] at hu
  obtain ⟨n1, n2⟩ := Block.all_apart (c := none) (a := []) hu
  have reads : bs.map (·.read) = cs := by rw [← planOf_read (names := names) (age := age) (outs := outs) cs, ← b1, List.map_map]; rfl
  refine ⟨bs.map (·.timed none []), ⟨by rw [List.map_map]; exact reads, fun x hx => ?_, n1⟩, fun x hx => ?_, fun D W S A hD hs hA ha hF res hrun => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
    obtain ⟨k1, k2⟩ := Block.own_names (c := none) (a := []) (n2 b hb)
    exact ⟨b2 ▸ List.mem_flatMap.2 ⟨b, hb, .head _⟩, fun n m h => ⟨b2 ▸ List.mem_flatMap.2 ⟨b, hb, Block.timed_names h⟩, k1 n m h⟩, k2⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx; exact ⟨rfl, rfl⟩
  · have look0 : ∀ m : String, List.lookup m ([] : State) = none := fun _ => rfl
    have start : Knows A E ⟨fun _ => none, fun _ => false, E⟩ (fun _ => none) [] := {
      tracks := fun _ _ => tracks_start fun t ht => (by cases ht)
      calls := fun _ => calls_none _
      shape := fun m rows t _ hl _ => absurd hl (by simp [look0])
      still := fun m t _ ht => (by cases ht)
      start := fun m hm hE _ => absurd hE (he m (hA.age m hm))
      has := fun m _ _ => by rw [look0]; rfl
      used := fun m _ => ⟨fun _ => look0 m, fun _ => rfl⟩
      shared := fun m _ _ => look0 m }
    have frames : (bs.map (·.at W)).map Block.frame = planOf names age outs ⟨fun _ => none, fun _ => false, E⟩ cs := by
      rw [List.map_map, ← hh, ← b1]; exact List.map_congr_left fun b _ => b.at_frame
    obtain ⟨s, r1, r2⟩ := Script.free_worn hD hF start (plan_enough hA hs ha hw frames (fun _ => calls_none _) (hh ▸ hf)) (fun b hb => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hb
      refine ⟨b.at_on, by rw [hs]; exact Command.only_true _, ?_⟩
      unfold Wear.shares; rw [hs]; cases (b.at W).read.target? <;> rfl) (res := res) (by
        rw [List.map_map]
        rw [show bs.map ((·.timed none []) ∘ (·.at W)) = bs.map (·.timed none []) from List.map_congr_left fun b _ => b.at_timed _ _]
        exact hrun)
    exact ⟨s, b3 D W S ▸ Script.worn_ev hD (before := []) .nil r1, r2⟩

end Flowtract.GoogleSql.Tree
