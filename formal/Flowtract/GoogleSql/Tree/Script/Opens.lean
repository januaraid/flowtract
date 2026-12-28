import Flowtract.GoogleSql.Tree.Script.Naming
import Flowtract.GoogleSql.Tree.Script.OnlyTrue

/-!
# Flowtract.GoogleSql.Tree.Script.Opens — what is there before the first statement, and the whole run

`Opens` is the state in which the first statement finds the table of a script, without anything Flowtract writes. `Script.free_opens`: a run from there, of the statements as they were read
(`Script.Free`), is one of the list that is written, copies and losses included.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err SqlType Each World)

/-- 意味: 最初の文の前の状態と、テーブルの列。`there` は、在ると分かっているテーブル、`age` は、その期限。在って、行が期限で消えうるテーブル `n` は、時点 `k n` に外に在る内容から、消えうる行のいくつかを除いたものを持つ。
ほかのテーブルについては、状態には何も無く、文は、外に在る内容を読む。 -/
def Opens (W : String → World) (S : String → Tables) (age : String → Schema.Expiry) (there : String → Option Target) (k : String → String) (st : State) (C : Shapes) : Prop :=
  ∀ n, ((there n).bind (·.fading (age n)) = none ∧ st.lookup n = none ∧ C n = none) ∨
    ∃ u f rows rows', there n = some u ∧ u.fading (age n) = some f ∧ HeldBy u.types (S (k n) n) rows ∧ f.Full (rows.map store) ∧
      Lost (fun r => f.May (W (k n)).env.now (store r)) rows rows' ∧ st.lookup n = some (some rows') ∧ C n = some (u.cols.map fun c => (c.name, c.type))

/-- 意味: 名前 `k` が、`ms` に在り、`xs` のどの文の時点でもないこと。 -/
def Spare (ms : List String) (xs : List Timed) (k : String) : Prop := k ∈ ms ∧ ∀ x ∈ xs, k ≠ x.node ∧ (∀ n, x.gap n ≠ some k) ∧ k ∉ x.also

theorem Fading.of_some {n : String} {cols : List (String × Ty)} {e : Schema.Expiry} (h : Fading.of n cols e = none) : e = .never := by
  unfold Fading.of at h; split at h <;> first | rfl | cases h

section
variable {D : Decls} {W : String → World} {E : String → Option Bool} {S : String → Tables} {A : Wear} {names : List String} {age : String → Schema.Expiry} {outs : List Fading}
  {there : String → Option Target} {k : String → String} {before : List Loss} {st : State} {C : Shapes}

theorem map_inj {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → ∀ {a b}, a ∈ l → b ∈ l → f a = f b → a = b
  | x :: l, h, a, b, ha, hb, e => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    rcases List.mem_cons.1 ha with e1 | ha <;> rcases List.mem_cons.1 hb with e2 | hb
    · exact e1.trans e2.symm
    · exact absurd (List.mem_map.2 ⟨b, hb, e1 ▸ e.symm⟩) h1
    · exact absurd (List.mem_map.2 ⟨a, ha, e2 ▸ e⟩) h1
    · exact map_inj h2 ha hb e

theorem goes_mem {e : Schema.Expiry} {now : Option Target} {x : Target × Fading} : x ∈ goes e now ↔ now = some x.1 ∧ x.1.fading e = some x.2 := by
  simp only [goes, Option.mem_toList, Option.bind_eq_some_iff, Option.map_eq_some_iff]
  exact ⟨fun ⟨a, b, c, d, e⟩ => by cases e; exact ⟨b, d⟩, fun ⟨a, b⟩ => ⟨x.1, a, x.2, b, rfl⟩⟩

/-- One DELETE after another, each of another table, take away what may be gone. -/
theorem Losses.each {T : String → Option (List (List Value))} : ∀ {ls : List Loss} {st : State}, (ls.map (·.table.name)).Nodup → (∀ l ∈ ls, st.lookup l.table.name = none) →
    (∀ l ∈ ls, ∃ rows rows', HeldBy l.table.types (S l.node l.table.name) rows ∧ l.Meets rows ∧ Lost (fun r => l.fading.May l.world.env.now (store r)) rows rows' ∧ T l.table.name = some rows') →
    ∃ st', Losses D S st ls st' ∧ ∀ n, st'.lookup n = if n ∈ ls.map (·.table.name) then (T n).map some else st.lookup n
  | [], st, _, _, _ => ⟨st, .nil, fun _ => rfl⟩
  | l :: ls, st, hu, hs, h => by
    obtain ⟨rows, rows', h1, h2, h3, h4⟩ := h l (.head _)
    obtain ⟨u1, u2⟩ := List.nodup_cons.1 hu
    have hT : st.tables (S l.node) l.table.name (.ok (rows.map store)) := by
      simp only [State.tables, hs l (.head _)]; exact (h1.only _).2 rfl
    have other : ∀ m, m ≠ l.table.name → ((l.table.name, some rows') :: st).lookup m = st.lookup m := fun m hm => by rw [List.lookup_cons, beq_eq_false_iff_ne.2 hm]
    obtain ⟨st', k1, k2⟩ := Losses.each (T := T) (ls := ls) (st := (l.table.name, some rows') :: st) u2 (fun x hx => by
      rw [other _ fun e => u1 (List.mem_map.2 ⟨x, hx, e⟩)]; exact hs x (.tail _ hx)) fun x hx => h x (.tail _ hx)
    refine ⟨st', .cons (h2.leaves (D := D) hT h3) k1, fun n => ?_⟩
    rw [k2, List.map_cons]
    by_cases e : n = l.table.name
    · subst e; rw [ite_eq_right u1, ite_eq_left (.head _), h4]; simp [List.lookup]
    · rw [other n e]
      by_cases h : n ∈ ls.map (·.table.name)
      · rw [ite_eq_left h, ite_eq_left (.tail _ h)]
      · rw [ite_eq_right h, ite_eq_right fun h' => (List.mem_cons.1 h').elim e h]

/-- 題名: 最初の文の前の状態は、初めに書いた DELETE が残しうるもので、分かっていることに合う

変数:
* `there` — 在ると分かっている、スクリプトのテーブル。`h1` から `h7`: 変換が確かめること -/
theorem Opens.losses {ws : List String} (hA : A.Matches ws names age outs) (h : Opens W S age there k st C) (hc : ∀ n, Calls n (there n)) (hb : before.map (fun x => (x.table, x.fading)) = addedFirst names age there)
    (hk : ∀ l ∈ before, l.node = k l.table.name ∧ l.world = W l.node) (h1 : ∀ n t, there n = some t → E n = some true) (h2 : ∀ n ∈ names, there n = none → age n ≠ .never → E n ≠ some true)
    (h3 : ∀ n, A.out n ≠ none → there n ≠ none → age n ≠ .never) (h4 : ∀ n, there n ≠ none → n ∈ names) (h5 : (addedFirst names age there).all (·.1.sound) = true) (h6 : names.Nodup) :
    ∃ st', Losses D S [] before st' ∧ SameState st st' ∧ Knows A E (.first there E) C st := by
  have aged : ∀ n, there n ≠ none → A.age n = age n := fun n hn => hA.ages n (h4 n hn)
  have fades : ∀ {n t}, there n = some t → (t.fading (age n) = none ↔ age n = .never) := fun {n t} _ => ⟨Fading.of_some, fun e => by rw [e]; exact Fading.of_never ..⟩
  have mem : ∀ l ∈ before, there l.table.name = some l.table ∧ l.table.fading (age l.table.name) = some l.fading ∧ l.table.Sound := fun l hl => by
    have : (l.table, l.fading) ∈ addedFirst names age there := hb ▸ List.mem_map_of_mem hl
    obtain ⟨n, hn, h⟩ := List.mem_flatMap.1 this
    obtain ⟨a, b, c⟩ := (hc n).goes h
    subst b
    exact ⟨a, c, Target.sound_iff.1 (List.all_eq_true.1 h5 _ this)⟩
  have tables : (before.map (·.table.name)).Nodup := by
    have e : before.map (·.table.name) = (addedFirst names age there).map (·.1.name) := by rw [← hb, List.map_map]; rfl
    rw [e]
    have : ∀ ns : List String, ns.Nodup → ((addedFirst ns age there).map (·.1.name)).Nodup ∧ ∀ x ∈ (addedFirst ns age there).map (·.1.name), x ∈ ns := by
      intro ns hu
      induction ns with
      | nil => exact ⟨.nil, nofun⟩
      | cons n ns ih =>
        obtain ⟨a, b⟩ := List.nodup_cons.1 hu
        obtain ⟨c, d⟩ := ih b
        have g : ∀ x ∈ (goes (age n) (there n)).map (·.1.name), x = n := fun x hx => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact ((hc n).goes hy).2.1
        have gu : ((goes (age n) (there n)).map (·.1.name)).Nodup := by
          unfold goes; cases (there n).bind fun t => (t.fading (age n)).map (t, ·) <;> simp
        simp only [addedFirst, List.flatMap_cons, List.map_append] at c d ⊢
        refine ⟨List.nodup_append.2 ⟨gu, c, fun x hx y hy e => a (g x hx ▸ e ▸ d y hy)⟩, fun x hx => ?_⟩
        rcases List.mem_append.1 hx with hx | hx
        · rw [g x hx]; exact .head _
        · exact .tail _ (d x hx)
    exact (this names h6).1
  obtain ⟨st', l1, l2⟩ := Losses.each (D := D) (S := S) (T := fun n => (st.lookup n).join) (ls := before) (st := []) tables (fun _ _ => rfl) fun l hl => by
    obtain ⟨a, b, c⟩ := mem l hl
    obtain ⟨d, e⟩ := hk l hl
    rcases h l.table.name with ⟨x, -⟩ | ⟨u, f, rows, rows', x1, x2, x3, x4, x5, x6, -⟩
    · rw [a] at x; exact absurd (b.symm.trans x) nofun
    · cases a.symm.trans x1
      cases b.symm.trans x2
      refine ⟨rows, rows', d ▸ x3, ⟨c, ⟨_, b⟩, fun v hv => (x3.typed v hv).2, x4⟩, ?_, by rw [x6]; rfl⟩
      rw [e, d]; exact x5
  have same : SameState st st' := fun n => by
    rw [l2]
    rcases h n with ⟨x, y, -⟩ | ⟨u, f, rows, rows', x1, x2, -, -, -, x6, -⟩
    · rw [ite_eq_right fun hm => ?_, y]; rfl
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hm
      obtain ⟨a, b, -⟩ := mem l hl
      rw [a] at x; exact absurd (b.symm.trans x) nofun
    · have hn := hc n u x1
      have : (u, f) ∈ addedFirst names age there := List.mem_flatMap.2 ⟨n, h4 n (by rw [x1]; nofun), goes_mem.2 ⟨x1, x2⟩⟩
      rw [← hb] at this
      obtain ⟨l, hl, e⟩ := List.mem_map.1 this
      cases e
      rw [ite_eq_left (hn ▸ List.mem_map_of_mem hl), x6]; rfl
  refine ⟨st', l1, same, ?_⟩
  exact {
    tracks := fun n hn => by
      rcases h n with ⟨x, y, -⟩ | ⟨u, f, rows, rows', x1, x2, x3, x4, x5, x6, -⟩
      · refine ⟨fun r hr => (by rw [y] at hr; cases hr), fun hr => (by rw [y] at hr; cases hr), fun t ht p => ?_⟩
        simp only [State.has, y]; rw [h1 n t ht]; rfl
      · refine ⟨fun r hr => ⟨u, x1, fun v hv => ?_⟩, fun hr => (by rw [x6] at hr; cases hr), fun t _ p => by simp [State.has, x6]⟩
        rw [x6] at hr; cases hr; exact (x3.typed v (x5.mem hv)).2
    calls := hc
    shape := fun n r t _ hr ht => by
      rcases h n with ⟨x, y, -⟩ | ⟨u, f, rows, rows', x1, x2, x3, x4, x5, x6, x7⟩
      · rw [y] at hr; cases hr
      · cases (show there n = some t from ht).symm.trans x1; exact x7
    still := fun n t hr ht => by
      have ht : there n = some t := ht
      rcases h n with ⟨x, y, -⟩ | ⟨u, f, rows, rows', x1, x2, x3, x4, x5, x6, x7⟩
      · rw [ht] at x; rw [Wear.goes, hc n t ht, aged n (by rw [ht]; nofun)]; exact x
      · rw [x6] at hr; cases hr
    start := fun n hn hE _ => fun e => h2 n (hA.lists.age n hn) e (hA.ages n (hA.lists.age n hn) ▸ hn) hE
    has := fun n _ _ => by
      rcases h n with ⟨x, y, -⟩ | ⟨u, f, rows, rows', x1, x2, x3, x4, x5, x6, x7⟩
      · rw [y]; rfl
      · rw [x6]; exact (h1 n u x1).symm
    used := fun n ho => by
      show (there n).isSome = false ↔ _
      rcases h n with ⟨x, y, -⟩ | ⟨u, f, rows, rows', x1, x2, x3, x4, x5, x6, x7⟩
      · refine ⟨fun _ => y, fun _ => ?_⟩
        cases ht : there n with
        | none => rfl
        | some t => rw [ht] at x; exact absurd ((fades ht).1 x) (h3 n ho (by rw [ht]; nofun))
      · rw [x1, x6]; exact ⟨nofun, nofun⟩
    shared := fun n hs _ => by
      rcases h n with ⟨x, y, -⟩ | ⟨u, f, rows, rows', x1, x2, x3, x4, x5, x6, x7⟩
      · exact y
      · exact absurd (hA.shared ▸ hs) (hA.apart n (h4 n (by rw [x1]; nofun))).2.1 }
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

/-- The list before the first statement has one entry per table. -/
theorem addedFirst_one {age : String → Schema.Expiry} {there : String → Option Target} (hn : ∀ n, Calls n (there n)) {ls : List Loss} {ns : List String} (hu : ns.Nodup)
    (h : ls.map (fun x => (x.table, x.fading)) = addedFirst ns age there) : ∀ x ∈ ls, ∀ y ∈ ls, x.table.name = y.table.name → x = y := by
  revert hu h
  induction ns generalizing ls with
  | nil => intro _ h x hx; rw [List.map_eq_nil_iff.1 h] at hx; cases hx
  | cons n ns ih =>
    intro hu h x hx y hy e
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hu
    obtain ⟨l1, l2, rfl, h3, h4⟩ := List.map_eq_append_iff.1 (show ls.map _ = goes (age n) (there n) ++ addedFirst ns age there from h)
    have in1 : ∀ x ∈ l1, x.table.name = n := fun x hx => ((hn n).goes (h3 ▸ List.mem_map_of_mem hx)).2.1
    have in2 : ∀ x ∈ l2, x.table.name ∈ ns := fun x hx => by
      have : (x.table, x.fading) ∈ addedFirst ns age there := h4 ▸ List.mem_map_of_mem hx
      obtain ⟨m, hm, h⟩ := List.mem_flatMap.1 this
      have e : x.table.name = m := ((hn m).goes h).2.1
      rw [e]; exact hm
    rcases List.mem_append.1 hx with hx | hx <;> rcases List.mem_append.1 hy with hy | hy
    · have : l1.length ≤ 1 := by
        have := congrArg List.length h3
        rw [List.length_map] at this
        rw [this]; unfold goes; cases (there n).bind fun t => (t.fading (age n)).map (t, ·) <;> simp
      cases l1 with
      | nil => cases hx
      | cons a l1 => cases l1 with
        | nil => rw [List.mem_singleton.1 hx, List.mem_singleton.1 hy]
        | cons => simp at this
    · exact absurd (in1 x hx ▸ e ▸ in2 y hy) h1
    · exact absurd (in1 y hy ▸ e.symm ▸ in2 x hx) h1
    · exact ih h2 h4 x hx y hy e

/-- **A script, wherever rows go and whatever the others write.** The names of the written statements belong to the statements that were read, whatever happens; and each run of these is one of the written list.

題名: スクリプトの読んだ文に、書いた並びの名前を付けることができ、行がどこで消えてもよく、ほかの者がテーブルを変えてよいどの実行も、書いた並びに許される

写しのほかのどのテーブルも、後に同じ行を持ち、エラーで終わる実行には、同じエラーで終わる実行がある。

変数:
* `ws` — ほかの者も書くテーブル。`outs`: 読むだけのテーブルの消えうる行
* `names`、`age`、`there` — スクリプトの作るか変えるテーブルと、その期限と、最初の文の前に在るもの
* `cs` — 読んだ文。`ms`: 書いた文のそれぞれの名前
* `k` — 最初の文の前に行が消える時点の名前。テーブルごとに違う
* `hf` — 変換が、書き加えるものが足りるために確かめたこと
* `W0` — どの時点でもよい -/
theorem script_free (W0 : String → World) {ws names : List String} {age : String → Schema.Expiry} {outs : List Fading} {there : String → Option Target} {cs : List Command} {ms : List String} {E : String → Option Bool}
    (h1 : ms.length = (plannedOf ws names age outs (.first there E) cs).length) (hu : ms.Nodup) (hn : ∀ n, Calls n (there n)) (hw : ∀ w ∈ ws, Mirrors [outs] w) (ha : ∀ f ∈ outs, f.table ≠ Core.workName)
    (hs : ∀ n ∈ names, noCopy ws n = true ∧ n ∉ ws ∧ n ≠ Core.workName) (hp : ∀ c ∈ cs, c.Plain ws) (hkw : noCopy ws Core.workName = true) (hww : ∀ w ∈ ws, w ≠ Core.workName) (hww2 : ∀ w ∈ ws, noCopy ws w = true)
    (hf : planFits ws names age outs E (.first there E) cs = true) (hg : (addedFirst names age there).all (·.1.sound) = true) (hnn : names.Nodup) (hin : ∀ n, there n ≠ none → n ∈ names)
    (he1 : ∀ n t, there n = some t → E n = some true) (he2 : ∀ n ∈ names, there n = none → age n ≠ .never → E n ≠ some true) :
    ∃ xs k, NamesOf ms cs xs ∧ Grouped xs ∧ (∀ n, (there n).bind (·.fading (age n)) ≠ none → Spare ms xs (k n) ∧ ∀ m, (there m).bind (·.fading (age m)) ≠ none → k n = k m → n = m) ∧
      ∀ (D : Decls) (W : String → World) (S : String → Tables) (A : Wear), Aging.Free D → A.Matches ws names age outs → (∀ n, A.out n ≠ none → there n ≠ none → age n ≠ .never) → A.Fair S →
        ∀ {st C res}, Opens W S age there k st C → Script.Free D W E S A st C xs res →
          ∃ s, Script.EvAt E [] (withMoment S (fun m => meaning D (W m) m) ms (plannedOf ws names age outs (.first there E) cs)) (s, res.2) ∧ SameBut ws res.1 s := by
  have hun : ∀ n ∈ aside ws, (Known.first there E).used n = false := fun n h => by
    show (there n).isSome = false
    cases ht : there n with
    | none => rfl
    | some t =>
      obtain ⟨a, b, -⟩ := hs n (hin n (by rw [ht]; nofun))
      exact (aside_iff.1 h).elim (fun h => absurd h b) fun h => absurd (a.symm.trans h) nofun
  obtain ⟨before, ts, tail, as, hS, hT, hb, hm⟩ := staged_exists W0 h1 hn hun hw ha hs hp
  rw [← hm] at hu
  obtain ⟨u1, u2, u3⟩ := List.nodup_append.1 hu
  obtain ⟨n1, n2, n3⟩ := hT.names (fun b h => (hb b h).2) u2
  have hr : Turn.reads ts tail = cs := by
    have := (hS ⟨fun _ => none, [], [], [], false⟩ W0).reads
    rwa [Turn.at_reads] at this
  have first : before.map (fun x => (x.table, x.fading)) = addedFirst names age there := by
    have := (hS ⟨fun _ => none, [], [], [], false⟩ W0).first
    rwa [List.map_map] at this
  have mem : ∀ {m}, m ∈ (as ++ tail).flatMap Block.names → m ∈ ms := fun h => hm ▸ List.mem_append_right _ h
  -- the moment at which the rows of a table go before the first statement
  let k : String → String := fun n => ((before.find? fun l => l.table.name = n).map (·.node)).getD ""
  have found : ∀ n, (there n).bind (·.fading (age n)) ≠ none → ∃ l ∈ before, l.table.name = n ∧ k n = l.node := fun n hne => by
    obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.1 hne
    obtain ⟨u, hu, hf⟩ := Option.bind_eq_some_iff.1 hf
    have : (u, f) ∈ addedFirst names age there := List.mem_flatMap.2 ⟨n, hin n (by rw [hu]; nofun), goes_mem.2 ⟨hu, hf⟩⟩
    rw [← first] at this
    obtain ⟨l, hl, e⟩ := List.mem_map.1 this
    cases e
    cases hx : before.find? fun l => l.table.name = n with
    | none => exact absurd (List.find?_eq_none.1 hx l hl) (by simpa using hn n _ hu)
    | some x => exact ⟨x, List.mem_of_find?_eq_some hx, by simpa using List.find?_some hx, by simp only [k, hx]; rfl⟩
  have named : ∀ l ∈ before, l.node = k l.table.name := fun l hl => by
    have h0 : (l.table, l.fading) ∈ addedFirst names age there := first ▸ List.mem_map_of_mem hl
    obtain ⟨n, hm, h⟩ := List.mem_flatMap.1 h0
    obtain ⟨a, b, c⟩ := (hn n).goes h
    subst b
    obtain ⟨x, hx, e1, e2⟩ := found l.table.name (by rw [a]; exact fun h => absurd (c.symm.trans h) nofun)
    rw [e2]
    rw [addedFirst_one hn hnn first l hl x hx e1.symm]
  refine ⟨Turn.allTimed ts tail, k, ⟨(Turn.allTimed_reads ..).trans hr, fun x hx => ?_, n1⟩, n2, fun n h => ?_, fun D W S A hD hA hAo hAf st C res ho hrun => ?_⟩
  · obtain ⟨a, b, c, -⟩ := n3 x hx
    exact ⟨mem a, fun n m h => ⟨mem (b n m h).1, (b n m h).2⟩, c⟩
  · obtain ⟨l, hl', e1, e2⟩ := found n h
    refine ⟨?_, fun m hm' e => ?_⟩
    · rw [e2]
      refine ⟨hm ▸ List.mem_append_left _ (List.mem_map_of_mem hl'), fun x hx => ?_⟩
      obtain ⟨a, b, -, d⟩ := n3 x hx
      have no := u3 l.node (List.mem_map_of_mem hl')
      exact ⟨no _ a, fun n h => no _ (b n _ h).1 rfl, fun h => no _ (d _ h) rfl⟩
    · obtain ⟨l', hl2, e3, e4⟩ := found m hm'
      rw [← e1, ← e3]
      exact congrArg (fun l : Loss => l.table.name) (map_inj u1 hl' hl2 (e2.symm.trans (e.trans e4)))
  · have hAs := hA.shared
    subst hAs
    have hSW := hS D W
    obtain ⟨st0, o1, o0, o2⟩ := ho.losses (D := D) (E := E) (before := before.map (·.at W)) hA hn (by rw [List.map_map]; exact first) (fun l hl => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
      exact ⟨named x hx, rfl⟩) he1 he2 hAo hin hg hnn
    obtain ⟨as', w1, w2, -⟩ := hSW.written
    have enough := turns_enough (E := E) (k := .first there E) hA hSW.rest w1 w2 ⟨fun _ _ => rfl, fun _ _ => rfl⟩ hn (fun n hm => List.all_eq_true.2 fun x hx =>
      List.all_eq_true.1 hg x (List.mem_flatMap.2 ⟨n, hm, hx⟩)) (by rw [hSW.reads]; exact hf)
    have hpl := hT.plain
    obtain ⟨s1, r3, r4⟩ := o0.run hrun
    obtain ⟨s, r1, r2⟩ := Script.free_among hD hAf (fun b h => by
        obtain ⟨b, h', rfl⟩ := List.mem_map.1 h
        exact ⟨b.at_on, (hb b h').1.reads, (hb b h').2⟩) (o2.same o0) enough (fun t h => by
        obtain ⟨t, h', rfl⟩ := List.mem_map.1 h
        obtain ⟨p1, p2⟩ := hpl t h'
        refine ⟨fun b h => ?_, t.main.at_on, p2.reads, fun l h => ?_⟩
        · obtain ⟨b, h', rfl⟩ := List.mem_map.1 (show b ∈ t.parts.map _ from h)
          exact ⟨b.at_on, (p1 b h').1.reads, (p1 b h').2⟩
        · obtain ⟨l, -, rfl⟩ := List.mem_map.1 (show l ∈ t.before.map _ from h); rfl) hww2 ((Turn.at_allTimed (W := W) ts tail).symm ▸ r3)
    obtain ⟨s', q1, q2⟩ := hSW.ev hD hkw hww o1 r1
    exact ⟨s', q1, fun m hm => (q2 m hm).trans ((r2 m).trans (r4 m))⟩

/-! ## The whole run of an operation -/

theorem planOf_has {names : List String} {age : String → Schema.Expiry} {outs : List Fading} : ∀ {cs : List Command} {k k' : Known}, k.table = k'.table → k.used = k'.used → planOf [] names age outs k cs = planOf [] names age outs k' cs
  | [], _, _, _, _ => rfl
  | c :: cs, k, k', h1, h2 => by
    rw [planOf, planOf, addedIn, addedIn, addedAfter, addedAfter, h1, h2, planOf_has (cs := cs) (k := k.after [] c) (k' := k'.after [] c)]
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
    (h1 : ms.length = ((planOf [] names age outs ⟨fun _ => none, fun _ => false, fun _ => none⟩ cs).flatMap Frame.written).length) (hu : ms.Nodup)
    (hf : planFits [] names age outs E ⟨fun _ => none, fun _ => false, E⟩ cs = true)
    (he : ∀ n ∈ names, E n ≠ some true) :
    ∃ xs, NamesOf ms cs xs ∧ (∀ x ∈ xs, x.changes = none ∧ x.also = []) ∧
      ∀ (D : Decls) (W : String → World) (S : String → Tables) (A : Wear), Aging.Free D → A.Matches [] names age outs → A.Fair S →
        ∀ {res}, Script.Free D W E S A [] (fun _ => none) xs res →
          ∃ s, Script.EvAt E [] (withMoment S (fun m => meaning D (W m) m) ms ((planOf [] names age outs ⟨fun _ => none, fun _ => false, fun _ => none⟩ cs).flatMap Frame.written)) (s, res.2) ∧ SameState res.1 s := by
  have hh : planOf [] names age outs ⟨fun _ => none, fun _ => false, fun _ => none⟩ cs = planOf [] names age outs ⟨fun _ => none, fun _ => false, E⟩ cs := planOf_has rfl rfl
  obtain ⟨bs, b1, b2, b3⟩ := Frame.timed W0 h1
  rw [← b2] at hu
  obtain ⟨n1, n2⟩ := Block.all_apart (c := none) (a := []) hu
  have reads : bs.map (·.read) = cs := by rw [← planOf_read (ws := []) (names := names) (age := age) (outs := outs) cs, ← b1, List.map_map]; rfl
  refine ⟨bs.map (·.timed none []), ⟨by rw [List.map_map]; exact reads, fun x hx => ?_, n1⟩, fun x hx => ?_, fun D W S A hD hA hF res hrun => ?_⟩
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
      start := fun m hm hE _ => absurd hE (he m (hA.lists.age m hm))
      has := fun m _ _ => by rw [look0]; rfl
      used := fun m _ => ⟨fun _ => look0 m, fun _ => rfl⟩
      shared := fun m _ _ => look0 m }
    have frames : (bs.map (·.at W)).map Block.frame = planOf [] names age outs ⟨fun _ => none, fun _ => false, E⟩ cs := by
      rw [List.map_map, ← hh, ← b1]; exact List.map_congr_left fun b _ => b.at_frame
    obtain ⟨s, r1, r2⟩ := Script.free_worn hD hF start (plan_enough hA frames (fun _ => calls_none _) hf) (fun b hb => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hb
      refine ⟨b.at_on, by rw [hA.shared]; exact Command.only_true _, ?_⟩
      unfold Wear.shares; rw [hA.shared]; cases (b.at W).read.target? <;> rfl) (res := res) (by
        rw [List.map_map]
        rw [show bs.map ((·.timed none []) ∘ (·.at W)) = bs.map (·.timed none []) from List.map_congr_left fun b _ => b.at_timed _ _]
        exact hrun)
    exact ⟨s, b3 D W S ▸ Script.worn_ev hD (before := []) .nil r1, r2⟩

end Flowtract.GoogleSql.Tree
