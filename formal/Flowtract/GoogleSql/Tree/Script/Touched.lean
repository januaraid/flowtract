import Flowtract.GoogleSql.Tree.Script.Plan
import Flowtract.GoogleSql.Tree.Script.Equiv
import Flowtract.GoogleSql.Tree.Script.Lossy
import Flowtract.GoogleSql.Tree.Script.Read

/-!
# Flowtract.GoogleSql.Tree.Script.Touched — the tables that a run of a script can change

`Script.outside` is what the translation uses to list the tables a script writes, and `Script.tables` gives them their last versions. Here both are compared with
something neither of them defines: the state a run leaves (`Script.Ev`). A table that a run changed was named by a statement that writes or drops it
(`run_touches`), every such name is a variable, a temporary table of the script, or in the list (`touches_outside`), and the version kept at the end is the last one
unless the last statement on the table is a DROP or a CREATE TABLE IF NOT EXISTS (`tables_last`).
-/

namespace Flowtract.GoogleSql.Tree

/-- 意味: 文 `c` が、名前 `w` のテーブルか変数に内容を書くか、それを消す文であること。 -/
def Command.Touches (w : String) (c : Command) : Prop := w ∈ c.writes ∨ w ∈ c.dropped

/-- 意味: 文 `c` が、変数 `w` に値を入れる文であること。条件の付いた文では、その中の文について言う。 -/
def Command.Assigns (w : String) : Command → Prop
  | .set ns _ => w ∈ ns
  | .gated _ c => c.Assigns w
  | .dml .. | .create .. | .empty .. | .drop .. | .assert _ | .query .. => False

/-- 意味: 文 `c` が、`w` を一時テーブルとして作る文であること。条件の付いた文では、その中の文について言う。 -/
def Command.MakesTemp (w : String) : Command → Prop
  | .create n _ p _ | .empty n _ p _ => n = w ∧ p = true
  | .gated _ c => c.MakesTemp w
  | .dml .. | .set .. | .drop .. | .assert _ | .query .. => False

/-- 意味: 並び `cs` のうち、テーブル `w` を書くか消す最後の文が、`DROP TABLE` か、`CREATE TABLE IF NOT EXISTS` であること。 -/
def EndsOpen (w : String) (cs : List Command) : Prop :=
  ∃ pre c post, cs = pre ++ c :: post ∧ (w ∈ c.dropped ∨ ∃ p, c.creates = some (w, .keep, p)) ∧ ∀ d ∈ post, ¬ d.Touches w

theorem lookup_zip_out {α : Type} {w : String} {l : List (String × α)} : ∀ {ns : List String} {rs : List α}, w ∉ ns → (ns.zip rs ++ l).lookup w = l.lookup w
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | n :: ns, r :: rs, h => by
    rw [List.zip_cons_cons, List.cons_append, List.lookup_cons, beq_eq_false_iff_ne.2 fun e => h (by rw [e]; exact .head _)]
    exact lookup_zip_out fun h1 => h (.tail _ h1)

theorem step_touches {M : Meaning} {E : String → Option Bool} {T : Tables} {st st' : State} {c : Command} {w : String} (h : Step.Ev M E T st c (.ok st'))
    (hw : ¬ c.Touches w) : st'.lookup w = st.lookup w := by
  cases h with
  | run => exact lookup_zip_out fun h => hw (.inl h)
  | keep => rfl
  | @drop n _ _ =>
    rw [List.lookup_cons, beq_eq_false_iff_ne.2 fun e => hw (.inr (by simp [Command.dropped, e]))]

/-- **What no statement names, no run changes.**

題名: 文の並びの実行の後で、前と内容か有無の違うテーブルか変数は、並びの中のどれかの文が、書くか消すものである

途中でエラーになって終わる実行についても言う。

変数:
* `E` — スクリプトの前にテーブルがあるかどうか
* `S` — スクリプトの前のテーブルの内容
* `st`、`st'` — 実行の前と後の、スクリプトが変えたもの
* `ws` — 使う関数の意味を付けた、文の並び
* `e` — 実行を終わらせたエラー。無ければ「なし」
* `w` — テーブルか変数の名前 -/
theorem run_touches {E : String → Option Bool} {S : Meaning → Tables} {ws : List (Meaning × Command)} {w : String} : ∀ {st : State} {st' : State} {e : Option Core.Err},
    Script.Ev E S st ws (st', e) → st'.lookup w ≠ st.lookup w → ∃ c ∈ ws.map (·.2), c.Touches w := by
  induction ws with
  | nil => intro st st' e h hn; cases h; exact absurd rfl hn
  | cons a ws ih =>
    intro st st' e h hn
    cases h with
    | next h1 h2 =>
      rename_i M c st1
      by_cases hc : c.Touches w
      · exact ⟨c, .head _, hc⟩
      · obtain ⟨d, hd, h3⟩ := ih h2 (by rw [step_touches h1 hc]; exact hn)
        exact ⟨d, .tail _ hd, h3⟩
    | stop => exact absurd rfl hn

theorem touches_command {w : String} {temps : List String} : ∀ {c : Command}, c.Touches w → c.Assigns w ∨ c.MakesTemp w ∨ w ∈ temps ∨ w ∈ c.outside temps
  | .dml t _, h => by
    rcases h with h | h
    · cases List.mem_singleton.1 h
      by_cases ht : t.name ∈ temps
      · exact .inr (.inr (.inl ht))
      · exact .inr (.inr (.inr (by simp [Command.outside, ht])))
    · cases h
  | .create n _ p _, h | .empty n _ p _, h => by
    rcases h with h | h
    · cases List.mem_singleton.1 h
      cases p with
      | true => exact .inr (.inl ⟨rfl, rfl⟩)
      | false => exact .inr (.inr (.inr (by simp [Command.outside])))
    · cases h
  | .drop n _, h => by
    rcases h with h | h
    · cases h
    · cases List.mem_singleton.1 h
      by_cases ht : w ∈ temps
      · exact .inr (.inr (.inl ht))
      · exact .inr (.inr (.inr (by simp [Command.outside, ht])))
  | .set .., h => by
    rcases h with h | h
    · exact .inl h
    · cases h
  | .assert _, h | .query .., h => by rcases h with h | h <;> cases h
  | .gated _ c, h => touches_command (c := c) h

theorem makesTemp_makes {w : String} : ∀ {c : Command}, w ∈ c.makesTemp → c.MakesTemp w
  | .create n _ p _, h | .empty n _ p _, h => by
    cases p with
    | true => exact ⟨(List.mem_singleton.1 h).symm, rfl⟩
    | false => cases h
  | .gated _ c, h => makesTemp_makes (c := c) h
  | .dml .., h | .drop .., h | .set .., h | .assert _, h | .query .., h => by cases h

/-- **The list of the tables a script writes leaves none out.**

題名: 文の並びの中のどれかの文が書くか消す名前は、値を入れる変数か、並びの中で作る一時テーブルか、書くテーブルとして数えたもの（`Script.outside`）である

変数:
* `cs` — 文の並び
* `temps` — 前に作った一時テーブル
* `c` — 並びの中の文
* `w` — テーブルか変数の名前 -/
theorem touches_outside {w : String} {c : Command} (h : c.Touches w) : ∀ {cs : List Command} {temps : List String}, c ∈ cs →
    (∃ d ∈ cs, d.Assigns w) ∨ (∃ d ∈ cs, d.MakesTemp w) ∨ w ∈ temps ∨ w ∈ Script.outside temps cs
  | a :: cs, temps, hc => by
    rcases List.mem_cons.1 hc with rfl | hc
    · rcases touches_command (temps := temps) h with h | h | h | h
      · exact .inl ⟨_, .head _, h⟩
      · exact .inr (.inl ⟨_, .head _, h⟩)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (List.mem_eraseDups.2 (List.mem_append_left _ h))))
    · rcases touches_outside h (temps := a.makesTemp ++ temps) hc with ⟨d, hd, h⟩ | ⟨d, hd, h⟩ | h | h
      · exact .inl ⟨d, .tail _ hd, h⟩
      · exact .inr (.inl ⟨d, .tail _ hd, h⟩)
      · rcases List.mem_append.1 h with h | h
        · exact .inr (.inl ⟨a, .head _, makesTemp_makes h⟩)
        · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (List.mem_eraseDups.2 (List.mem_append_right _ h))))

/-! ## The last version -/

theorem lookup_zip_map {α : Type} {w : String} {f : String → α} {l : List (String × α)} : ∀ {ns : List String}, w ∈ ns → (ns.zip (ns.map f) ++ l).lookup w = some (f w)
  | n :: ns, h => by
    rw [List.map_cons, List.zip_cons_cons, List.cons_append, List.lookup_cons]
    by_cases e : w = n
    · subst e; rw [beq_self_eq_true]
    · rw [beq_eq_false_iff_ne.2 e]
      exact lookup_zip_map ((List.mem_cons.1 h).resolve_left e)

theorem lookup_true {w : String} {l : List (String × Bool)} : ∀ {ns : List String}, w ∈ ns → (ns.map (·, true) ++ l).lookup w = some true
  | n :: ns, h => by
    rw [List.map_cons, List.cons_append, List.lookup_cons]
    by_cases e : w = n
    · subst e; rw [beq_self_eq_true]
    · rw [beq_eq_false_iff_ne.2 e]
      exact lookup_true ((List.mem_cons.1 h).resolve_left e)

theorem lookup_true_out {w : String} {l : List (String × Bool)} : ∀ {ns : List String}, w ∉ ns → (ns.map (·, true) ++ l).lookup w = l.lookup w
  | [], _ => rfl
  | n :: ns, h => by
    rw [List.map_cons, List.cons_append, List.lookup_cons, beq_eq_false_iff_ne.2 fun e => h (by rw [e]; exact .head _)]
    exact lookup_true_out fun h1 => h (.tail _ h1)

theorem write_after {may : List String} {s s' : Names} {version : String → String} {h : String} {c : Command} {ns : List Node} {m : String}
    (he : c.write may s version h = .ok (ns, m, s')) : ∃ new, s' = s.after c (c.writes.map version) new := by
  unfold Command.write at he
  simp only [bind, Except.bind, noScript, refuse] at he
  repeat' split at he
  all_goals first | (cases he; done) | (cases he; exact ⟨_, rfl⟩)

/-- What one statement makes known of a name. -/
theorem step_known {may : List String} {s s' : Names} {version : String → String} {h : String} {c : Command} {ns : List Node} {m : String}
    (he : c.step may s version h = .ok (ns, m, s')) (w : String) :
    (¬ c.Touches w → s'.cur.lookup w = s.cur.lookup w ∧ s'.has.lookup w = s.has.lookup w) ∧
    (c.Touches w → (s'.cur.lookup w = some (version w) ∧ s'.has.lookup w = some true) ∨ w ∈ c.dropped ∨ ∃ p, c.creates = some (w, .keep, p)) := by
  have wrote : ∀ {s'}, (∃ new, s' = s.after c (c.writes.map version) new) → 
      (¬ c.Touches w → s'.cur.lookup w = s.cur.lookup w ∧ s'.has.lookup w = s.has.lookup w) ∧
      (c.Touches w → (s'.cur.lookup w = some (version w) ∧ s'.has.lookup w = some true) ∨ w ∈ c.dropped ∨ ∃ p, c.creates = some (w, .keep, p)) := by
    rintro _ ⟨new, rfl⟩
    refine ⟨fun hn => ⟨lookup_zip_out fun h => hn (.inl h), lookup_true_out fun h => hn (.inl h)⟩, fun ht => ?_⟩
    rcases ht with ht | ht
    · exact .inl ⟨lookup_zip_map ht, lookup_true ht⟩
    · exact .inr (.inl ht)
  by_cases hd : ∃ n q, c = .drop n q
  · obtain ⟨n, q, rfl⟩ := hd
    refine ⟨fun hn => ?_, fun ht => .inr (.inl (ht.resolve_left nofun))⟩
    unfold Command.step at he
    dsimp only at he
    split at he
    · cases he
    · split at he
      · cases he
        exact ⟨rfl, by rw [List.lookup_cons, beq_eq_false_iff_ne.2 fun e => hn (.inr (by simp [Command.dropped, e]))]⟩
      · cases he
  · have key : (match c.creates with
        | some (n, m, p) =>
          if m = CreateMode.replace || s.there n p == some false then c.write may s version h
          else if m = CreateMode.keep && s.there n p == some true then .ok ([], h, s)
          else noScript "CREATE TABLE" n "OR REPLACE, or a table that is known not to exist"
        | none => c.write may s version h) = .ok (ns, m, s') := by
      cases c <;> first | exact absurd ⟨_, _, rfl⟩ hd | exact he
    split at key
    · rename_i n mode p hc
      split at key
      · exact wrote (write_after key)
      · split at key
        · rename_i hk
          cases key
          refine ⟨fun _ => ⟨rfl, rfl⟩, fun ht => .inr ?_⟩
          rcases ht with ht | ht
          · refine .inr ⟨p, ?_⟩
            have hm : mode = .keep := by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hk; exact hk.1
            subst hm
            have : w = n := by
              cases c <;> simp only [Command.creates, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hc
              all_goals (obtain ⟨rfl, -, -⟩ := hc; exact List.mem_singleton.1 ht)
            subst this; exact hc
          · exact .inl ht
        · cases key
    · exact wrote (write_after key)

theorem steps_last {may : List String} {others : List (String × String)} {target final w v : String} (hw : w ≠ target) (hv : others.lookup w = some v) :
    ∀ {cs : List Command} {i : Nat} {s s' : Names} {ns : List Node} {ms : List String}, Script.steps may others target final i s cs = .ok (ns, ms, s') →
      ((∀ c ∈ cs, ¬ c.Touches w) → s'.cur.lookup w = s.cur.lookup w ∧ s'.has.lookup w = s.has.lookup w) ∧
      ((∃ c ∈ cs, c.Touches w) → (s'.cur.lookup w = some v ∧ s'.has.lookup w = some true) ∨ EndsOpen w cs)
  | [], _, _, _, _, _, h => by cases h; exact ⟨fun _ => ⟨rfl, rfl⟩, fun ⟨_, h, _⟩ => (by cases h)⟩
  | c :: cs, i, s, s', ns, ms, h => by
    unfold Script.steps at h
    obtain ⟨⟨n1, m1, s1⟩, h1, h⟩ := bind_ok.1 h
    obtain ⟨⟨n2, m2, s2⟩, h2, h⟩ := bind_ok.1 h
    cases h
    obtain ⟨a1, a2⟩ := step_known h1 w
    obtain ⟨b1, b2⟩ := steps_last hw hv h2
    refine ⟨fun hn => ?_, fun ⟨d, hd, ht⟩ => ?_⟩
    · obtain ⟨e1, e2⟩ := b1 fun d hd => hn d (.tail _ hd)
      obtain ⟨e3, e4⟩ := a1 (hn c (.head _))
      exact ⟨e1.trans e3, e2.trans e4⟩
    · by_cases hr : ∃ d ∈ cs, d.Touches w
      · refine (b2 hr).imp_right ?_
        rintro ⟨pre, x, post, rfl, hx⟩
        exact ⟨c :: pre, x, post, rfl, hx⟩
      · have hr' : ∀ d ∈ cs, ¬ d.Touches w := fun d hd ht => hr ⟨d, hd, ht⟩
        have hc : c.Touches w := by
          rcases List.mem_cons.1 hd with rfl | hd
          · exact ht
          · exact absurd ht (hr' d hd)
        obtain ⟨e1, e2⟩ := b1 hr'
        rcases a2 hc with ⟨e3, e4⟩ | hx
        · refine .inl ⟨e1.trans (e3.trans ?_), e2.trans e4⟩
          have hl : (cs.any fun d => d.writes.contains w) = false := by
            rw [List.any_eq_false]
            exact fun d hd hx => hr' d hd (.inl (by simpa using hx))
          unfold Script.version
          simp only [hl, ite_eq_right hw, Bool.not_false, ite_true, hv, Option.getD_some]
        · exact .inr ⟨[], c, cs, rfl, hx, hr'⟩

/-- **The version that is kept is the last one.**

題名: いくつものテーブルを書くスクリプトの後では、書いてよいと挙げたテーブルのうち、どれかの文が書くか消すものは、最後の版がそのテーブルの内容だと分かっているか、それを書くか消す最後の文が `DROP TABLE` か `CREATE TABLE IF NOT EXISTS` である

変数:
* `others` — `target` のほかに、スクリプトが書いてよいテーブルと、その最後の版の名前
* `start`、`t` — スクリプトの前と後に分かっていること
* `target` — 途中の版の名前の頭に付ける名前
* `cs` — スクリプトの文
* `ns`、`ms` — 直したノードと、文ごとの、式を計算するノードの名前
* `w`、`v` — テーブルと、その最後の版の名前 -/
theorem tables_last {others : List (String × String)} {start t : Names} {target w v : String} {cs : List Command} {ns : List Node} {ms : List String}
    (h : Script.tables others start target cs = .ok (ns, ms, t)) (hw : w ≠ target) (hv : others.lookup w = some v) (hc : ∃ c ∈ cs, c.Touches w) :
    (t.cur.lookup w = some v ∧ t.has.lookup w = some true) ∨ EndsOpen w cs := by
  unfold Script.tables at h
  simp only [bind, Except.bind, noScript, refuse] at h
  split at h
  · cases h
  split at h
  · cases h
  · split at h
    · cases h
    rename_i x h2
    split at h <;> cases h
    exact (steps_last hw hv h2).2 hc

/-! ## Statements that are added to a script -/

/-- 意味: `xs` が、`cs` の文のそれぞれを、同じ名前を同じように書くか消す文に替え、間に、何も作らず消さない文を足したものであること。 -/
inductive Grown : List Command → List Command → Prop
  | nil : Grown [] []
  | same {c c' cs xs} : c'.writes = c.writes → c'.dropped = c.dropped → c'.creates = c.creates → Grown cs xs → Grown (c :: cs) (c' :: xs)
  | more {d cs xs} : d.dropped = [] → d.creates = none → Grown cs xs → Grown cs (d :: xs)

theorem Grown.refl : ∀ cs, Grown cs cs
  | [] => .nil
  | _ :: cs => .same rfl rfl rfl (Grown.refl cs)

theorem Grown.trans {a b c : List Command} (h1 : Grown a b) (h2 : Grown b c) : Grown a c := by
  induction h2 generalizing a with
  | nil => exact h1
  | same e1 e2 e3 _ ih =>
    cases h1 with
    | same f1 f2 f3 h => exact .same (e1.trans f1) (e2.trans f2) (e3.trans f3) (ih h)
    | more f1 f2 h => exact .more (e2.trans f1) (e3.trans f2) (ih h)
  | more e1 e2 _ ih => exact .more e1 e2 (ih h1)

theorem Grown.pre {cs xs : List Command} (h : Grown cs xs) : ∀ {ds : List Command}, (∀ d ∈ ds, d.dropped = [] ∧ d.creates = none) → Grown cs (ds ++ xs)
  | [], _ => h
  | d :: _, hd => .more (hd d (.head _)).1 (hd d (.head _)).2 (h.pre fun x hx => hd x (.tail _ hx))

theorem Grown.post {cs ds : List Command} (hd : ∀ d ∈ ds, d.dropped = [] ∧ d.creates = none) : Grown cs (cs ++ ds) := by
  induction cs with
  | nil => exact List.append_nil ds ▸ Grown.nil.pre hd
  | cons c cs ih => exact .same rfl rfl rfl ih

theorem Grown.touches {cs xs : List Command} (h : Grown cs xs) {w : String} (ht : ∃ c ∈ cs, c.Touches w) : ∃ c ∈ xs, c.Touches w := by
  induction h with
  | nil => exact ht
  | @same c c' cs xs e1 e2 _ _ ih =>
    obtain ⟨d, hd, ht⟩ := ht
    rcases List.mem_cons.1 hd with rfl | hd
    · exact ⟨c', .head _, by unfold Command.Touches; rw [e1, e2]; exact ht⟩
    · obtain ⟨x, hx, h⟩ := ih ⟨d, hd, ht⟩; exact ⟨x, .tail _ hx, h⟩
  | more _ _ _ ih => obtain ⟨x, hx, h⟩ := ih ht; exact ⟨x, .tail _ hx, h⟩

theorem Grown.endsOpen {cs xs : List Command} (h : Grown cs xs) {w : String} (ho : EndsOpen w xs) : EndsOpen w cs := by
  induction h with
  | nil => exact ho
  | @same c c' cs xs e1 e2 e3 hg ih =>
    obtain ⟨pre, x, post, he, hx, hp⟩ := ho
    cases pre with
    | nil =>
      cases he
      refine ⟨[], c, cs, rfl, by rw [← e2, ← e3]; exact hx, fun d hd ht => ?_⟩
      obtain ⟨y, hy, h⟩ := hg.touches ⟨d, hd, ht⟩
      exact hp y hy h
    | cons a pre =>
      cases he
      obtain ⟨pre, x, post, rfl, h⟩ := ih ⟨pre, x, post, rfl, hx, hp⟩
      exact ⟨c :: pre, x, post, rfl, h⟩
  | more e1 e2 _ ih =>
    obtain ⟨pre, x, post, he, hx, hp⟩ := ho
    cases pre with
    | nil =>
      cases he
      rcases hx with hx | ⟨_, hx⟩
      · rw [e1] at hx; cases hx
      · rw [e2] at hx; cases hx
    | cons a pre => cases he; exact ih ⟨pre, x, post, rfl, hx, hp⟩

theorem Command.lossy_same (es : List Fading) : ∀ c : Command, (c.lossy es).writes = c.writes ∧ (c.lossy es).dropped = c.dropped ∧ (c.lossy es).creates = c.creates
  | .gated _ c => ⟨(Command.lossy_same es c).1, (Command.lossy_same es c).2.1, rfl⟩
  | .dml .. | .create .. | .empty .. | .drop .. | .set .. | .assert _ | .query .. => ⟨rfl, rfl, rfl⟩

theorem Command.lossyAll_same : ∀ (ess : List (List Fading)) (c : Command), (c.lossyAll ess).writes = c.writes ∧ (c.lossyAll ess).dropped = c.dropped ∧ (c.lossyAll ess).creates = c.creates
  | [], _ => ⟨rfl, rfl, rfl⟩
  | es :: ess, c =>
    let ⟨a1, a2, a3⟩ := Command.lossyAll_same ess (c.lossy es)
    let ⟨b1, b2, b3⟩ := Command.lossy_same es c
    ⟨a1.trans b1, a2.trans b2, a3.trans b3⟩

/-- What is written into statements for rows that expire creates and drops nothing. -/
theorem frames_grown : ∀ fs : List Frame, Grown (fs.map (·.read)) (fs.flatMap Frame.written)
  | [] => .nil
  | f :: fs => by
    obtain ⟨h1, h2, h3⟩ := Command.lossyAll_same f.within f.read
    rw [List.flatMap_cons]
    refine .same h1 h2 h3 ((frames_grown fs).pre fun d hd => ?_)
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hd
    exact ⟨rfl, rfl⟩

end Flowtract.GoogleSql.Tree
