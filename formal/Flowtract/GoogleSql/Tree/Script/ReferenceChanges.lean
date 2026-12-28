import Flowtract.GoogleSql.Tree.Script.ReferenceWhole

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceChanges — a statement that changes rows has an outcome

The counterpart of `Stmt.outcome` for INSERT, UPDATE, DELETE, TRUNCATE and MERGE. The meaning of such a statement (`Dml.Ev`) is made of the outcomes of its queries and expressions; where one of these had none, the others would stand
there as if they were all. `Dml.Fits` asks of every expression and query, on every row it may be computed on, that it has an outcome; then the statement has one, whatever the values are.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each)

/-- 意味: 文のどの問い合わせと式にも、結果の無い書き方が無いこと。式は、対象のテーブルの行か、ソースの行か、その組で計算する。 -/
def Dml.Fits (M : Meaning) (T : Tables) (t : Target) : Dml → Prop
  | .insert src => ∀ s ∈ src, s.1.Fits M (.of T) [] ∧ ∀ e ∈ s.2, e.Fits M (.of T) [] s.1.head.ids
  | .update c sets => c.Fits M (.of T) [] t.scan.head.ids ∧ ∀ e, some e ∈ sets → e.Fits M (.of T) [] t.scan.head.ids
  | .delete c => c.Fits M (.of T) [] t.scan.head.ids
  | .truncate => True
  | .merge s on cs => s.Fits M (.of T) [] ∧ on.Fits M (.of T) [] (t.scan.head.ids ++ s.head.ids) ∧
      ∀ c ∈ cs, c.cond.Fits M (.of T) [] (t.scan.head.ids ++ s.head.ids) ∧ ∀ e ∈ c.values, e.Fits M (.of T) [] (t.scan.head.ids ++ s.head.ids)

/-- 意味: 対象のテーブルに内容かエラーがあり、列のどれにも値があること。 -/
def Target.Readable (M : Meaning) (T : Tables) (t : Target) : Prop := t.scan.Fits M (.of T) [] ∧ t.ids ⊆ t.scan.head.ids

variable {M : Meaning} {T : Tables}

theorem each_or {α β : Type} {R : α → β → Prop} {E : Prop} : ∀ {l : List α}, (∀ a ∈ l, (∃ b, R a b) ∨ E) → (∃ bs, Each R l bs) ∨ E
  | [], _ => .inl ⟨[], trivial⟩
  | a :: l, h => by
    rcases h a (.head _) with ⟨b, hb⟩ | e
    · rcases each_or (l := l) fun a ha => h a (.tail _ ha) with ⟨bs, hbs⟩ | e
      · exact .inl ⟨b :: bs, hb, hbs⟩
      · exact .inr e
    · exact .inr e

theorem each_vals {l : List Asn} {A B : List ColId} (hs : A ⊆ B) (h : ∀ r ∈ l, Supplied B r) : ∃ vs, Each (fun r v => r.vals A = some v) l vs :=
  (each_or (E := False) fun r hr => .inl (let ⟨v, hv, _⟩ := ((h r hr).mono hs).vals; ⟨v, hv⟩)).resolve_right id

/-- 意味: 列 `C` に値のあるどの行でも、式 `a` に結果かエラーがあること。 -/
private def Runs (M : Meaning) (T : Tables) (C : List ColId) (a : Expr) : Prop := ∀ r, Supplied C r → ∃ res, Expr.Ev M (.mk T []) .empty r a res

private theorem runs {C : List ColId} {a : Expr} (hm : a.Meets (.answered M T)) (h : a.Fits M (.of T) [] C) : Runs M T C a :=
  Expr.outcome (InSight.of_at T) (fun _ hi => absurd hi List.not_mem_nil) a hm h

private theorem scans {s : Scan} (hm : s.Meets (.answered M T)) (h : s.Fits M (.of T) []) : ∃ res, Scan.Ev M (.mk T []) .empty s res ∧ ∀ l, res = .ok l → ∀ r ∈ l, Supplied s.head.ids r :=
  (Scan.outcome (InSight.of_at T) (o := .empty) (fun _ hi => absurd hi List.not_mem_nil) s hm h).supplied

private theorem conds {C : List ColId} {c : Expr} (h : Runs M T C c) {ts : List Asn} (ht : ∀ r ∈ ts, Supplied C r) :
    (∃ vs, Each (fun r v => Expr.Ev M (.mk T []) .empty r c (.ok v)) ts vs) ∨ ∃ r ∈ ts, ∃ e, Expr.Ev M (.mk T []) .empty r c (.error e) := each_or fun r hr => by
  obtain ⟨res, h1⟩ := h r (ht r hr)
  cases res with
  | ok v => exact .inl ⟨v, h1⟩
  | error e => exact .inr ⟨r, hr, e, h1⟩

private theorem added {src : List (Scan × List Expr)} (hm : ∀ s ∈ src, s.1.Meets (.answered M T) ∧ ∀ e ∈ s.2, e.Meets (.answered M T))
    (h : ∀ s ∈ src, s.1.Fits M (.of T) [] ∧ ∀ e ∈ s.2, e.Fits M (.of T) [] s.1.head.ids) : ∃ res, Added.Ev M (.mk T []) src res := by
  induction src with
  | nil => exact ⟨_, .nil⟩
  | cons a src ih =>
    obtain ⟨s, es⟩ := a
    obtain ⟨m1, m2⟩ := hm _ (.head _)
    obtain ⟨f1, f2⟩ := h _ (.head _)
    obtain ⟨res, h1, h2⟩ := scans m1 f1
    cases res with
    | error e => exact ⟨_, .scanErr (.head _) h1⟩
    | ok l =>
      rcases each_or (R := fun r v => Exprs.Ev M (.mk T []) .empty r es (.ok v)) (E := ∃ res, Added.Ev M (.mk T []) ((s, es) :: src) res) (l := l) fun r hr => by
        obtain ⟨res, h3, _⟩ := exprs_run fun a ha => runs (m2 a ha) (f2 a ha) r (h2 l rfl r hr)
        cases res with
        | ok v => exact .inl ⟨v, h3⟩
        | error e => exact .inr ⟨_, .err (.head _) h1 hr h3⟩
        with ⟨new, h3⟩ | h3
      · obtain ⟨res, h4⟩ := ih (fun s hs => hm s (.tail _ hs)) fun s hs => h s (.tail _ hs)
        cases res with
        | ok more => exact ⟨_, .cons h1 h3 h4⟩
        | error e => cases h4 with
          | scanErr a b => exact ⟨_, .scanErr (.tail _ a) b⟩
          | err a b c d => exact ⟨_, .err (.tail _ a) b c d⟩
      · exact h3

private theorem chosen {C : List ColId} {r : Asn} (hr : Supplied C r) : ∀ {cs : List (Nat × Clause)}, (∀ c ∈ cs, Runs M T C c.2.cond) → ∃ res, Chosen.Ev M (.mk T []) r cs res
  | [], _ => ⟨_, .nil⟩
  | (n, c) :: cs, h => by
    obtain ⟨res, h1⟩ := h _ (.head _) r hr
    cases res with
    | error e => exact ⟨_, .err h1⟩
    | ok v =>
      by_cases hv : v = some (.bool true)
      · exact ⟨_, .hit (hv ▸ h1)⟩
      · obtain ⟨res, h2⟩ := chosen hr fun c hc => h c (.tail _ hc)
        exact ⟨_, .miss h1 hv h2⟩

private theorem hits_run {C D : List ColId} {on : Expr} (h : Runs M T (C ++ D) on) {a : Asn} (ha : Supplied C a) : ∀ {ss : List Asn}, (∀ b ∈ ss, Supplied D b) → ∃ res, OnEach.Ev M (.mk T []) .empty (some on) a ss res
  | [], _ => ⟨_, .nil⟩
  | b :: ss, hb => by
    obtain ⟨res, h1⟩ := h _ (ha.append (hb b (.head _)))
    cases res with
    | error e => exact ⟨_, .err (.head _) h1⟩
    | ok v =>
      obtain ⟨res, h2⟩ := hits_run h ha fun b hb' => hb b (.tail _ hb')
      cases res with
      | ok bs => exact ⟨_, .cons h1 h2⟩
      | error e => cases h2 with | err a b => exact ⟨_, .err (.tail _ a) b⟩

private theorem joined_supplied {ι : Type} {t s : Head} {ts : List (Asn × ι)} {ss : List Asn} {hits : List (List Bool)} (ht : ∀ a ∈ ts, Supplied t.ids a.1) (hs : ∀ b ∈ ss, Supplied s.ids b) :
    ∀ j ∈ joined t s ts ss hits, Supplied (t.ids ++ s.ids) j.row := by
  intro j hj
  rcases List.mem_append.1 hj with hj | hj
  · obtain ⟨a, ha, hj⟩ := List.mem_flatMap.1 hj
    have h1 := ht _ (List.of_mem_zip ha).1
    split at hj
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hj
      exact h1.append (hs _ (List.of_mem_zip (List.mem_filter.1 hb).1).1)
    · cases List.mem_singleton.1 hj; exact h1.append (null_supplied s)
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hj
    exact (null_supplied t).append (hs _ (List.fst_mem_of_mem_zipIdx (List.mem_filter.1 hb).1))

private theorem looked {α : Type} {n : Nat} {b : α} : ∀ {l : List (Nat × α)}, l.lookup n = some b → (n, b) ∈ l
  | (k, c) :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; rw [eq_of_beq e]; exact .head _
    · exact .tail _ (looked h)

private theorem Clash.twice {ι : Type} [DecidableEq ι] {cs : List Clause} {js : List (Joined ι)} {ns : List Nat} (h : Clash cs js ns) : Twice js ns := by
  obtain ⟨i, ⟨p, hp, h1, h2⟩, h3⟩ := h
  refine ⟨i, ⟨p, hp, h1, fun e => ?_⟩, Nat.le_trans h3 ?_⟩
  · obtain ⟨es, h2⟩ := Option.isSome_iff_exists.1 h2
    obtain ⟨c, h4, -⟩ := Option.bind_eq_some_iff.1 h2
    obtain ⟨q, _, e'⟩ := List.mem_map.1 (looked h4)
    have := congrArg Prod.fst e'
    simp only at this; omega
  · have : ∀ (js : List (Joined ι)) (ns : List Nat), ((js.zip ns).filter fun p => decide (p.1.target = some i) && decide (p.2 ≠ 0)).length ≤ (js.filter (·.target = some i)).length := by
      intro js
      induction js with
      | nil => intro ns; simp
      | cons j js ih =>
        intro ns
        cases ns with
        | nil => simp
        | cons n ns =>
          have := ih ns
          simp only [List.zip_cons_cons, List.filter_cons]
          by_cases h1 : j.target = some i <;> by_cases h2 : n = 0 <;> simp only [h1, h2, decide_true, decide_false, Bool.and_true, Bool.and_false, not_true_eq_false, not_false_eq_true, ne_eq, ite_true, Bool.false_eq_true, ite_false, List.length_cons] at this ⊢ <;> omega
    exact this js ns

/-- **A statement that changes rows, every part of which has a meaning, has an outcome.**

題名: 使うどの関数にも、どの引数の値でも結果があり、どの部分の書き方にも意味がある INSERT、UPDATE、DELETE、TRUNCATE、MERGE には、変えた後の行かエラーがある

変数:
* `M` — 関数の意味
* `T` — 読めるテーブルの内容
* `t` — 文が行を変えるテーブル
* `d` — 文 -/
theorem Dml.outcome {t : Target} {d : Dml} (ht : t.scan.Meets (.answered M T)) (hm : d.Meets (.answered M T)) (h : t.Readable M T) (hd : d.Fits M T t) : ∃ res, Dml.Ev M (.mk T []) t d res := by
  by_cases htr : d = .truncate
  · subst htr; exact ⟨_, .truncate⟩
  obtain ⟨res, h1, h2⟩ := scans ht h.1
  cases res with
  | error e => exact ⟨_, .scanErr htr h1⟩
  | ok ts =>
  have h2 := h2 ts rfl
  cases d with
  | truncate => exact absurd rfl htr
  | insert src =>
    obtain ⟨res, h3⟩ := added hm hd
    cases res with
    | error e => exact ⟨_, .insertErr h3⟩
    | ok new =>
      by_cases hf : ∀ r ∈ new, fitsAll t.limits r = true
      · obtain ⟨old, h4⟩ := each_vals h.2 h2
        exact ⟨_, .insert h1 h4 h3 hf (.refl _)⟩
      · simp only [Classical.not_forall, Bool.not_eq_true] at hf
        obtain ⟨r, hr, hf⟩ := hf
        exact ⟨_, .insertUnfit h3 hr hf⟩
  | delete c =>
    rcases conds (runs hm hd) h2 with ⟨vs, h3⟩ | ⟨r, hr, e, h3⟩
    · obtain ⟨kept, h4⟩ := each_vals (l := ((ts.zip vs).filter (·.2 ≠ some (.bool true))).map (·.1)) h.2 fun r hr => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
        exact h2 _ (List.of_mem_zip (List.mem_filter.1 hp).1).1
      exact ⟨_, .delete h1 h3 h4 (.refl _)⟩
    · exact ⟨_, .deleteCond h1 hr h3⟩
  | update c sets =>
    rcases conds (runs hm.1 hd.1) h2 with ⟨vs, h3⟩ | ⟨r, hr, e, h3⟩
    · rcases each_or (R := fun p r => Each (NewValue M (.mk T []) p.1 p.2) (t.cols.zip sets) r) (E := ∃ res, Dml.Ev M (.mk T []) t (.update c sets) res) (l := ts.zip vs) fun p hp => by
        have hr := (List.of_mem_zip hp).1
        refine each_or fun a ha => ?_
        obtain ⟨k, a⟩ := a
        obtain ⟨old, h4⟩ := h2 _ hr k.id (h.2 (List.mem_map_of_mem (List.of_mem_zip ha).1))
        cases a with
        | none => exact .inl ⟨old, h4⟩
        | some a =>
          by_cases hv : p.2 = some (.bool true)
          · obtain ⟨res, h5⟩ := runs (hm.2 a (List.of_mem_zip ha).2) (hd.2 a (List.of_mem_zip ha).2) _ (h2 _ hr)
            cases res with
            | ok v => exact .inl ⟨v, by simpa only [NewValue, ite_eq_left hv] using h5⟩
            | error e => exact .inr ⟨_, .updateErr (r := p.1) h1 h3 (hv ▸ hp) (List.mem_map_of_mem (f := (·.2)) ha) h5⟩
          · exact .inl ⟨old, by simpa only [NewValue, ite_eq_right hv] using h4⟩
        with ⟨new, h4⟩ | h4
      · by_cases hf : ∀ p ∈ vs.zip new, p.1 = some (.bool true) → fitsAll t.limits p.2 = true
        · exact ⟨_, .update h1 h3 h4 hf (.refl _)⟩
        · simp only [Classical.not_forall, Bool.not_eq_true] at hf
          obtain ⟨⟨v, r⟩, hp, rfl, hf⟩ := hf
          exact ⟨_, .updateUnfit h1 h3 h4 hp hf⟩
      · exact h4
    · exact ⟨_, .updateCond h1 hr h3⟩
  | merge s on cs =>
    obtain ⟨m1, m2, m3⟩ := hm
    obtain ⟨f1, f2, f3⟩ := hd
    by_cases hn : Core.InInt64 ts.length
    case neg => exact ⟨_, .mergeMany h1 hn⟩
    obtain ⟨res, h3, h4⟩ := scans m1 f1
    cases res with
    | error e => exact ⟨_, .mergeSource h1 h3⟩
    | ok l =>
    have hS : Source M (.mk T []) s (l.map (Asn.only s.head.ids)) := ⟨l, h3, rfl⟩
    have hs : ∀ b ∈ l.map (Asn.only s.head.ids), Supplied s.head.ids b := fun b hb => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hb
      intro i hi
      obtain ⟨v, hv⟩ := h4 l rfl r hr i hi
      exact ⟨v, by simp [Asn.only, hi, hv]⟩
    generalize l.map (Asn.only s.head.ids) = ss at hS hs
    rcases each_or (R := fun r bs => OnEach.Ev M (.mk T []) .empty (some on) r ss (.ok bs)) (E := ∃ res, Dml.Ev M (.mk T []) t (.merge s on cs) res) (l := ts) fun r hr => by
      obtain ⟨res, h5⟩ := hits_run (runs m2 f2) (h2 r hr) hs
      cases res with
      | ok bs => exact .inl ⟨bs, h5⟩
      | error e => exact .inr ⟨_, .mergeOn h1 hS hr h5⟩
      with ⟨hits, h5⟩ | h5
    case inr => exact h5
    have hj := joined_supplied (hits := hits) (fun a (ha : a ∈ ts.zipIdx) => h2 _ (List.fst_mem_of_mem_zipIdx ha)) hs
    rcases each_or (R := fun (j : Joined Nat) n => Chosen.Ev M (.mk T []) j.row (clausesFor j.side cs) (.ok n)) (E := ∃ res, Dml.Ev M (.mk T []) t (.merge s on cs) res) (l := joined t.scan.head s.head ts.zipIdx ss hits) fun j hj' => by
      obtain ⟨res, h6⟩ := chosen (cs := clausesFor j.side cs) (hj j hj') fun c hc => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hc).1
        have := List.fst_mem_of_mem_zipIdx hp
        exact runs (m3 _ this).1 (f3 _ this).1
      cases res with
      | ok n => exact .inl ⟨n, h6⟩
      | error e => exact .inr ⟨_, .mergeCond h1 hS h5 hj' h6⟩
      with ⟨ns, h6⟩ | h6
    case inr => exact h6
    rcases each_or (R := fun (p : Joined Nat × Nat) v => Wrote M (.mk T []) cs p.1.row p.2 v) (E := ∃ res, Dml.Ev M (.mk T []) t (.merge s on cs) res) (l := (joined t.scan.head s.head ts.zipIdx ss hits).zip ns) fun p hp => by
      cases hw : written cs p.2 with
      | none => exact .inl ⟨none, by simp only [Wrote, hw]⟩
      | some es =>
        obtain ⟨c, hc, rfl⟩ := written_mem hw
        obtain ⟨res, h7, _⟩ := exprs_run fun a ha => runs ((m3 c hc).2 a ha) ((f3 c hc).2 a ha) p.1.row (hj _ (List.of_mem_zip hp).1)
        cases res with
        | ok vs => exact .inl ⟨some vs, by simp only [Wrote, hw]; exact ⟨vs, rfl, h7⟩⟩
        | error e => exact .inr ⟨_, .mergeErr h1 hS h5 rfl h6 hp hw h7⟩
      with ⟨ws, h7⟩ | h7
    case inr => exact h7
    by_cases hc : Clash cs (joined t.scan.head s.head ts.zipIdx ss hits) ns
    · exact ⟨_, .mergeUnfit h1 hS h5 rfl h6 h7 (.inl ⟨hc.twice, rfl⟩)⟩
    by_cases hf : ∀ r ∈ ws.filterMap id, fitsAll t.limits r = true
    · obtain ⟨old, h8⟩ := each_vals (l := untouched ts.zipIdx (joined t.scan.head s.head ts.zipIdx ss hits) ns) h.2 fun r hr => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
        exact h2 _ (List.fst_mem_of_mem_zipIdx (List.mem_filter.1 hp).1)
      exact ⟨_, .merge h1 hn hS h5 rfl h6 h7 hc hf h8 (.refl _)⟩
    · simp only [Classical.not_forall, Bool.not_eq_true] at hf
      obtain ⟨r, hr, hf⟩ := hf
      exact ⟨_, .mergeUnfit h1 hS h5 rfl h6 h7 (.inr ⟨⟨r, hr, hf⟩, rfl⟩)⟩

end Flowtract.GoogleSql.Tree
