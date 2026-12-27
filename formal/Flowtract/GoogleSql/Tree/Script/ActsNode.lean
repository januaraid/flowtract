import Flowtract.GoogleSql.Tree.Script.Acts

/-!
# Flowtract.GoogleSql.Tree.Script.ActsNode — the second query of a MERGE

`acts_agree`: its rows are the rows of the join, each with the clause that applies and the values the clause writes; and exactly
when it may fail.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each)
open Build

variable {M : Meaning} {T : Tables} {t : Target} {x : Ctx} {o : Asn}

section Lists
variable {α β γ : Type}

/-- Two lists that correspond stand for each other in a third correspondence. -/
theorem each_through {S : α → β → Prop} {G : β → γ → Prop} {H : α → γ → Prop} (h : ∀ a b c, S a b → (G b c ↔ H a c)) :
    ∀ {l : List α} {m : List β} {n : List γ}, Each S l m → (Each G m n ↔ Each H l n)
  | [], [], [], _ | [], [], _ :: _, _ | _ :: _, _ :: _, [], _ => .rfl
  | [], _ :: _, [], h1 | [], _ :: _, _ :: _, h1 | _ :: _, [], [], h1 | _ :: _, [], _ :: _, h1 => h1.elim
  | _ :: _, _ :: _, _ :: _, h1 => and_congr (h _ _ _ h1.1) (each_through h h1.2)

theorem each_left {R : α → β → Prop} : ∀ {l : List α} {m : List β}, Each R l m → ∀ b ∈ m, ∃ a ∈ l, R a b
  | [], [], _, _, h => by cases h
  | [], _ :: _, h, _, _ => h.elim
  | a :: l, b :: m, h, c, hc => by
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨a, List.mem_cons_self, h.1⟩
    · obtain ⟨d, h1, h2⟩ := each_left h.2 c hc; exact ⟨d, List.mem_cons_of_mem _ h1, h2⟩

theorem each_comp {R : α → β → Prop} {S : β → γ → Prop} : ∀ {l : List α} {n : List γ},
    (∃ m, Each R l m ∧ Each S m n) ↔ Each (fun a c => ∃ b, R a b ∧ S b c) l n
  | [], [] => ⟨fun _ => trivial, fun _ => ⟨[], trivial, trivial⟩⟩
  | [], _ :: _ => ⟨fun ⟨m, h1, h2⟩ => by cases m; exact h2; exact h1, False.elim⟩
  | _ :: _, [] => ⟨fun ⟨m, h1, h2⟩ => by cases m; exact h1; exact h2, False.elim⟩
  | a :: l, c :: n => by
    constructor
    · rintro ⟨m, h1, h2⟩
      cases m with
      | nil => exact h1.elim
      | cons b m => exact ⟨⟨b, h1.1, h2.1⟩, each_comp.1 ⟨m, h1.2, h2.2⟩⟩
    · rintro ⟨⟨b, h1, h2⟩, h3⟩
      obtain ⟨m, h4, h5⟩ := each_comp.2 h3
      exact ⟨b :: m, ⟨h1, h4⟩, h2, h5⟩

theorem each_pick {Q : α → β → γ → Prop} {l : List α} {m : List γ} : Each (fun a c => ∃ b, Q a b c) l m →
    ∃ zs : List (α × β), zs.map (·.1) = l ∧ Each (fun z c => Q z.1 z.2 c) zs m := by
  induction l generalizing m with
  | nil => intro h; cases m with
    | nil => exact ⟨[], rfl, trivial⟩
    | cons => exact h.elim
  | cons a l ih =>
    intro h
    cases m with
    | nil => exact h.elim
    | cons c m =>
      obtain ⟨⟨b, h1⟩, h2⟩ := h
      obtain ⟨zs, rfl, h3⟩ := ih h2
      exact ⟨(a, b) :: zs, rfl, h1, h3⟩

theorem each_build {S : α → β → Prop} {A : β → γ → Prop} {B : α → γ → Prop} : ∀ {l : List α} {m : List β}, (∀ a ∈ l, ∀ b, S a b → ∃ c, A b c ∧ B a c) →
    Each S l m → ∃ n, Each A m n ∧ Each B l n
  | [], [], _, _ => ⟨[], trivial, trivial⟩
  | a :: _, b :: _, h, h1 => by
    obtain ⟨c, h2, h3⟩ := h a List.mem_cons_self b h1.1
    obtain ⟨n, h4, h5⟩ := each_build (fun a ha => h a (List.mem_cons_of_mem _ ha)) h1.2
    exact ⟨c :: n, ⟨h2, h4⟩, h3, h5⟩

end Lists

theorem plus_each {c : Col} {e : Expr} {i : Scan} {l' : List Asn} : Scan.Ev M x o (i.plus [(c, e)]) (.ok l') ↔ ∃ l, Scan.Ev M x o i (.ok l) ∧
    Each (fun r r' => ∃ v, Expr.Ev M x o r e (.ok v) ∧ r' = (r.with (.of [c.id] [v])).only (hd (i.head.all ++ [c])).ids) l l' := by
  unfold Scan.plus
  rw [project_ok]
  refine exists_congr fun l => and_congr_right fun _ => each_iff fun r r' => ⟨?_, ?_⟩
  · rintro ⟨vs, h, rfl⟩; obtain ⟨v, rfl, h'⟩ := exprs_one.1 h; exact ⟨v, h', rfl⟩
  · rintro ⟨v, h, rfl⟩; exact ⟨[v], exprs_one.2 ⟨v, rfl, h⟩, rfl⟩

theorem only_vals {r : Asn} : ∀ {is : List ColId} {vs : List Value}, r.vals is = some vs → r.only is = .of is vs
  | [], _, h => by cases h; funext i; simp [Asn.only, Asn.of, Asn.empty]
  | c :: is, _, h => by
    simp only [Asn.vals, List.mapM_cons] at h
    obtain ⟨u, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨us, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    have ih := only_vals (is := is) h2
    funext i
    have := congrFun ih i
    simp only [Asn.only, Asn.of, List.mem_cons] at this ⊢
    by_cases hi : i = c
    · subst hi; simp [h1]
    · simpa [hi] using this

/-! ## The rows of the join, with their clauses -/

/-- 意味: 結合の結果として許されるもの。テーブルの番号付きの行 `ts` は、どの順でもよい。 -/
def JoinOf (M : Meaning) (x : Ctx) (t : Target) (s : Scan) (on : Expr) (ts : List (Asn × Nat)) (js : List (Joined Nat)) : Prop :=
  ∃ qs ss hits, qs.Perm ts ∧ Source M x s ss ∧ Hits M x on qs ss hits ∧ js = joined t.scan.head s.head qs ss hits

/-- 意味: 結合の結果の行と、当てはまる句の番号と、句が書く行。 -/
abbrev Act := Joined Nat × Nat × Option (List Value)

def Act.Is (M : Meaning) (x : Ctx) (cs : List Clause) (z : Act) : Prop :=
  Chosen.Ev M x z.1.row (clausesFor z.1.side cs) (.ok z.2.1) ∧ Wrote M x cs z.1.row z.2.1 z.2.2

/-- 意味: 書く行があれば、列の制限に合うこと。 -/
def Act.Fits (t : Target) (z : Act) : Prop := ∀ v, z.2.2 = some v → fitsAll t.limits v = true

/-- 意味: 2 番目の問い合わせの結果の 1 行。 -/
def Act.line (t : Target) (z : Act) : List Value := (z.1.target.map fun (i : Nat) => .int (i + 1)) :: some (.int z.2.1) :: t.line z.2.2

/-- 意味: 結合の結果の行 `j` で、句の条件か、早く計算される部分がエラーになりうること。 -/
def CondErr (M : Meaning) (x : Ctx) (cs : List Clause) (j : Joined Nat) : Prop :=
  (∃ e, Chosen.Ev M x j.row (clausesFor j.side cs) (.error e)) ∨ ∃ c ∈ cs, ∃ p e, Apart M c.cond p ∧ Expr.Ev M x .empty j.row p (.error e)

/-- 意味: 句 `n` が当てはまる行 `j` で、書く値の式か、早く計算される部分がエラーになりうること。 -/
def ValErr (M : Meaning) (x : Ctx) (cs : List Clause) (j : Joined Nat) (n : Nat) : Prop :=
  (∃ es, written cs n = some es ∧ ∃ e, Exprs.Ev M x .empty j.row es (.error e)) ∨
  ∃ c ∈ cs, ∃ a ∈ c.values, ∃ p e, Apart M a p ∧ Expr.Ev M x .empty j.row p (.error e)

theorem Wrote.isSome {cs : List Clause} {r : Asn} {n : Nat} {w : Option (List Value)} (h : Wrote M x cs r n w) : w.isSome = (written cs n).isSome := by
  unfold Wrote at h
  split at h
  · rename_i hw; obtain ⟨vs, rfl, _⟩ := h; rw [hw]; rfl
  · rename_i hw; subst h; rw [hw]; rfl

/-- 意味: MERGE の式が、文の列だけを読み、書く句が、列ごとに式を 1 つ持つこと。 -/
structure ClausesOk (t : Target) (s : Scan) (cs : List Clause) : Prop where
  cond : ∀ c ∈ cs, ∀ i ∈ c.cond.reads, i ∈ t.ids ++ s.head.ids
  vals : ∀ c ∈ cs, ∀ a ∈ c.values, ∀ i ∈ a.reads, i ∈ t.ids ++ s.head.ids
  length : ∀ c ∈ cs, ∀ es, c.act = some es → es.length = t.cols.length

section
variable {s : Scan} {b : ColId}

theorem join_ids (ht : t.Sound) {old : String} {on : Expr} : (hd (joinScan (mergeCols b t) t old s on).head.all).ids =
    (t.ids ++ [b] ++ [b + 1]) ++ (s.head.ids ++ [b + 2]) := by
  have hl : ((oldRows (mergeCols b t) t old).plus [((mergeCols b t).inTable, yes)]).head.ids = t.ids ++ [b] ++ [b + 1] :=
    (ids_snoc (c := (mergeCols b t).inTable) rfl).trans (congrArg (· ++ [b + 1]) ((ids_snoc (c := (mergeCols b t).row) rfl).trans (by rw [ht.types.ids]; rfl)))
  have hr : (s.plus [((mergeCols b t).inSource, yes)]).head.ids = s.head.ids ++ [b + 2] := ids_snoc (c := (mergeCols b t).inSource) rfl
  show (hd (_ ++ _)).ids = _
  rw [ids_append]; exact congr (congrArg _ hl) hr

/-- 意味: 結合の結果の行に、句の番号の列を足したもの。 -/
def acted (k : MergeCols) (t : Target) (s : Scan) (old : String) (on : Expr) (r : Asn) (v : Value) : Asn :=
  (r.with (.of [k.act.id] [v])).only (hd ((joinScan k t old s on).head.all ++ [k.act])).ids

theorem acted_ev (hd3 : Apart3 t s b) (ht : t.Sound) {old : String} {on : Expr} {j : Joined Nat} {r : Asn} (h : Stands (mergeCols b t) t s j r) {v : Value} :
    acted (mergeCols b t) t s old on r v (b + 3) = some v ∧ acted (mergeCols b t) t s old on r v b = some (j.target.map fun (i : Nat) => .int (i + 1)) ∧
      Asn.Same (t.ids ++ s.head.ids) (acted (mergeCols b t) t s old on r v) j.row := by
  have hi : ∀ i, i ∈ (t.ids ++ [b] ++ [b + 1]) ++ (s.head.ids ++ [b + 2]) → i ∈ (hd ((joinScan (mergeCols b t) t old s on).head.all ++ [(mergeCols b t).act])).ids :=
    fun i h => mem_ids_append.2 (.inl (by rw [join_ids ht]; exact h))
  have hne : ∀ i : Nat, i < b + 3 → i ∉ [(mergeCols b t).act.id] := fun i hi h => by
    have : i = b + 3 := List.mem_singleton.1 h
    omega
  refine ⟨?_, ?_, fun i hm => ?_⟩
  · unfold acted
    rw [only_of (i := b + 3) (mem_ids_append.2 (.inr (mem_ids.2 ⟨(mergeCols b t).act, by simp, rfl, rfl⟩)))]
    simp [Asn.with, Asn.of, mergeCols, new]
  · unfold acted
    rw [only_of (hi b (by simp)), with_other (hne b (by omega))]
    exact h.row
  · unfold acted
    have hlt : i < b := by
      rcases List.mem_append.1 hm with h1 | h1
      · exact hd3.table i h1
      · obtain ⟨c, h2, rfl⟩ := head_mem h1; exact hd3.source c h2
    rw [only_of (hi i (by rcases List.mem_append.1 hm with h1 | h1 <;> simp [h1])), with_other (hne i (Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _)))]
    exact h.same i hm

/-- 意味: `Scan.settled` を使わない、MERGE の 2 番目の走査。 -/
theorem actScan_asIs (k : MergeCols) (t : Target) (old : String) (s : Scan) (on : Expr) (cs : List Clause) : actScan .asIs k t old s on cs =
    (Scan.project (hd (k.row :: k.act :: k.vals)) (k.vals.zip (t.cols.zipIdx.map (valueExpr k cs)))
      ((joinScan k t old s on).plus [(k.act, actExpr k cs)])).limited .asIs k.next (writesExpr k cs) k.vals t.limits := by
  simp only [actScan, Scan.asIs, ite_self]

/-- **The second query of a MERGE.**

意味: 結果の行は、結合の結果の行ごとの、当てはまる句の番号と書く値。エラーになりうるのは、ソース、結合の条件、句の条件、新しい値のどれかが
エラーになりうるときか、書く値が列の制限に合わないとき。 -/
theorem acts_agree (hP : Helpers M) (hd3 : Apart3 t s b) (ht : t.Sound) {old : String} {ts : List (Asn × Nat)} (hts : ∀ q ∈ ts, t.Has q.1) {R : List (List Value)}
    (hR : R.Perm (ts.map t.row)) (hT : ∀ r, T old r ↔ r = .ok (R.map store)) {on : Expr} (hon : ∀ i ∈ on.reads, i ∈ t.ids ++ s.head.ids)
    {cs : List Clause} (hc : ClausesOk t s cs) :
    let k := mergeCols b t
    let N := stmtOf (k.row :: k.act :: k.vals) (actScan .asIs k t old s on cs)
    (∀ rows, Stmt.Ev M T N (.ok rows) ↔ ∃ zs : List Act, JoinOf M (.mk T []) t s on ts (zs.map (·.1)) ∧ (∀ z ∈ zs, z.Is M (.mk T []) cs) ∧
      (∀ z ∈ zs, z.Fits t) ∧ rows.Perm (zs.map (Act.line t))) ∧
    ((∃ e, Stmt.Ev M T N (.error e)) ↔ (∃ e, Scan.Ev M (.mk T []) .empty s (.error e)) ∨
      (∃ ss, Source M (.mk T []) s ss ∧ ∃ q ∈ ts, ∃ e, OnEach.Ev M (.mk T []) .empty (some on) q.1 ss (.error e)) ∨
      (∃ js, JoinOf M (.mk T []) t s on ts js ∧ ∃ j ∈ js, CondErr M (.mk T []) cs j) ∨
      (∃ ps : List (Joined Nat × Nat), JoinOf M (.mk T []) t s on ts (ps.map (·.1)) ∧
        (∀ p ∈ ps, Chosen.Ev M (.mk T []) p.1.row (clausesFor p.1.side cs) (.ok p.2)) ∧ ∃ p ∈ ps, ValErr M (.mk T []) cs p.1 p.2) ∨
      ∃ zs : List Act, JoinOf M (.mk T []) t s on ts (zs.map (·.1)) ∧ (∀ z ∈ zs, z.Is M (.mk T []) cs) ∧ ∃ z ∈ zs, ¬ z.Fits t) := by
  intro k N
  have hN : N = stmtOf (k.row :: k.act :: k.vals) _ := congrArg (stmtOf _) (actScan_asIs k t old s on cs)
  rw [hN]
  clear hN N
  let x : Ctx := .mk T []
  let J := joinScan k t old s on
  let ps := k.vals.zip (t.cols.zipIdx.map (valueExpr k cs))
  let P := Scan.project (hd (k.row :: k.act :: k.vals)) ps (J.plus [(k.act, actExpr k cs)])
  have hj := join_ev (M := M) (x := x) hd3 ht hts hR hT hon
  have hk : AllKept k.vals := fresh_kept ht.types
  have hka : AllKept (k.row :: k.act :: k.vals) := by
    intro c hc; rcases List.mem_cons.1 hc with rfl | hc; rfl
    rcases List.mem_cons.1 hc with rfl | hc; rfl; exact hk c hc
  have hn : (k.vals.map (·.id)).Nodup := fresh_nodup
  have hvl : k.vals.length = t.cols.length := fresh_length
  have hel : (t.cols.zipIdx.map (valueExpr k cs)).length = k.vals.length := by simp [hvl]
  have hp1 : ps.map (·.2) = t.cols.zipIdx.map (valueExpr k cs) := zip_snd hel.symm
  have hp2 : ps.map (·.1.id) = k.vals.map (·.id) := by
    rw [show (fun p : Col × Expr => p.1.id) = (·.id) ∘ (·.1) from rfl, ← List.map_map, zip_fst hel.symm]
  have hids : (hd (k.row :: k.act :: k.vals)).ids = b :: (b + 3) :: k.vals.map (·.id) := hka.ids
  have hval : ∀ i ∈ k.vals.map (·.id), b + 7 ≤ i := fun i hi => by
    obtain ⟨d, h1, rfl⟩ := List.mem_map.1 hi; exact (mem_fresh h1).1.1
  have hnb : b ∉ k.vals.map (·.id) := fun h => absurd (hval _ h) (Nat.not_le.2 (Nat.lt_add_of_pos_right (by decide)))
  have hna : b + 3 ∉ k.vals.map (·.id) := fun h => absurd (hval _ h) (Nat.not_le.2 (Nat.add_lt_add_left (by decide) b))
  -- a row of the join, with the number of its clause
  have hact : ∀ {j r}, Stands k t s j r → ∀ v, _ := fun h v => act_ok (M := M) (x := x) (v := v) h hc.cond
  have hsame : ∀ {j r} {n : Nat}, Stands k t s j r → ∀ c ∈ cs, ∀ a ∈ c.values, Asn.Same a.reads (acted k t s old on r (some (.int n))) j.row :=
    fun h c h1 a h2 => (acted_ev hd3 ht h).2.2.sub (hc.vals c h1 a h2)
  -- the row the query gives
  have hrow : ∀ {j r} {n : Nat} {vs : List Value}, Stands k t s j r → vs.length = k.vals.length →
      ((acted k t s old on r (some (.int n))).with (.of (k.vals.map (·.id)) vs)).only (hd (k.row :: k.act :: k.vals)).ids =
        .of (b :: (b + 3) :: k.vals.map (·.id)) ((j.target.map fun (i : Nat) => .int (i + 1)) :: some (.int n) :: vs) := by
    intro j r n vs h hl
    rw [hids]
    refine only_vals ?_
    obtain ⟨h1, h2, _⟩ := acted_ev (old := old) (on := on) (v := some (.int n)) hd3 ht h
    simp only [Asn.vals, List.mapM_cons]
    rw [with_other hnb, with_other hna, h1, h2]
    have := vals_with (r := acted k t s old on r (some (.int n))) hn (by rw [hl, List.length_map])
    unfold Asn.vals at this
    rw [this]; rfl
  have hline : ∀ {j : Joined Nat} {n : Nat} {w}, Wrote M x cs j.row n w → (t.line w).length = k.vals.length := by
    intro j n w h
    rw [hvl]
    unfold Wrote at h
    split at h
    · obtain ⟨vs, rfl, h2⟩ := h
      rename_i es hw
      obtain ⟨c, h3, h4⟩ := mem_of_written hw
      exact (Exprs.ev_length h2).trans (hc.length c h3 es h4)
    · subst h; simp [Target.line]
  -- one row of the join gives one row
  have hstep : ∀ j r r2, Stands k t s j r → ((∃ r1, (∃ v, Expr.Ev M x .empty r (actExpr k cs) (.ok v) ∧ r1 = acted k t s old on r v) ∧
      ∃ vs, Exprs.Ev M x .empty r1 (ps.map (·.2)) (.ok vs) ∧ r2 = (r1.with (.of (ps.map (·.1.id)) vs)).only (hd (k.row :: k.act :: k.vals)).ids) ↔
      ∃ nw : Nat × Option (List Value), Act.Is M x cs (j, nw) ∧ r2 = .of (b :: (b + 3) :: k.vals.map (·.id)) (Act.line t (j, nw))) := by
    intro j r r2 h
    rw [hp1, hp2]
    constructor
    · rintro ⟨_, ⟨v, h1, rfl⟩, vs, h2, rfl⟩
      obtain ⟨n, h3, rfl⟩ := (hact h v).1 h1
      obtain ⟨w, h4, rfl⟩ := (values_ok (acted_ev hd3 ht h).1 hc.length (hsame h)).1 h2
      exact ⟨(n, w), ⟨h3, h4⟩, hrow h (hline h4)⟩
    · rintro ⟨⟨n, w⟩, ⟨h3, h4⟩, rfl⟩
      exact ⟨_, ⟨_, (hact h _).2 ⟨n, h3, rfl⟩, rfl⟩, _, (values_ok (acted_ev hd3 ht h).1 hc.length (hsame h)).2 ⟨w, h4, rfl⟩, (hrow h (hline h4)).symm⟩
  -- the rows of the join, with the rows of the scan
  let JL (js : List (Joined Nat)) (l : List Asn) : Prop := ∃ qs ss hits, qs.Perm ts ∧ Source M x s ss ∧ Hits M x on qs ss hits ∧
    js = joined t.scan.head s.head qs ss hits ∧ l = joinRows k t s qs ss hits
  have hJ : ∀ l, Scan.Ev M x .empty J (.ok l) ↔ ∃ js, JL js l := fun l => (hj.1 l).trans
    ⟨fun ⟨qs, ss, hits, h1, h2, h3, h4⟩ => ⟨_, qs, ss, hits, h1, h2, h3, rfl, h4⟩, fun ⟨_, qs, ss, hits, h1, h2, h3, _, h4⟩ => ⟨qs, ss, hits, h1, h2, h3, h4⟩⟩
  have hjs : ∀ js, JoinOf M x t s on ts js ↔ ∃ l, JL js l := fun js =>
    ⟨fun ⟨qs, ss, hits, h1, h2, h3, h4⟩ => ⟨_, qs, ss, hits, h1, h2, h3, h4, rfl⟩, fun ⟨_, qs, ss, hits, h1, h2, h3, h4, _⟩ => ⟨qs, ss, hits, h1, h2, h3, h4⟩⟩
  have hst : ∀ {js l}, JL js l → Each (Stands k t s) js l := by
    rintro _ _ ⟨qs, ss, hits, h1, h2, _, rfl, rfl⟩
    exact joinRows_stand hd3 (fun q hq => hts q (h1.mem_iff.1 hq)) h2.support (Target.head_ids ht)
  let F (nw : Joined Nat × Nat × Option (List Value)) : Asn := .of (b :: (b + 3) :: k.vals.map (·.id)) (Act.line t nw)
  have hP2 : ∀ l2, Scan.Ev M x .empty P (.ok l2) ↔ ∃ zs : List Act, JoinOf M x t s on ts (zs.map (·.1)) ∧ (∀ z ∈ zs, z.Is M x cs) ∧ l2 = zs.map F := by
    intro l2
    show Scan.Ev M x .empty (Scan.project (hd (k.row :: k.act :: k.vals)) ps _) _ ↔ _
    rw [project_ok]
    simp only [plus_each]
    have hH : ∀ {js l}, JL js l → (Each (fun r r2 => ∃ r1, (∃ v, Expr.Ev M x .empty r (actExpr k cs) (.ok v) ∧ r1 = acted k t s old on r v) ∧
        ∃ vs, Exprs.Ev M x .empty r1 (ps.map (·.2)) (.ok vs) ∧ r2 = (r1.with (.of (ps.map (·.1.id)) vs)).only (hd (k.row :: k.act :: k.vals)).ids) l l2 ↔
        ∃ zs : List Act, zs.map (·.1) = js ∧ (∀ z ∈ zs, z.Is M x cs) ∧ l2 = zs.map F) := fun {js l} h => by
      rw [each_through hstep (hst h)]
      have := each_annot (E := fun j nw => Act.Is M x cs (j, nw)) (G := fun j nw => F (j, nw)) (f := id) (ps := js) (l := l2)
      rw [List.map_id] at this
      exact this
    constructor
    · rintro ⟨l1, ⟨l, h1, h2⟩, h3⟩
      obtain ⟨js, h4⟩ := (hJ l).1 h1
      obtain ⟨zs, rfl, h5, h6⟩ := (hH h4).1 (each_comp.1 ⟨l1, h2, h3⟩)
      exact ⟨zs, (hjs _).2 ⟨l, h4⟩, h5, h6⟩
    · rintro ⟨zs, h1, h2, h3⟩
      obtain ⟨l, h4⟩ := (hjs _).1 h1
      obtain ⟨l1, h5, h6⟩ := each_comp.2 ((hH h4).2 ⟨zs, rfl, h2, h3⟩)
      exact ⟨l1, ⟨l, (hJ l).2 ⟨_, h4⟩, h5⟩, h6⟩
  have hF : ∀ {z : Act}, z.Is M x cs → (F z).vals (b :: (b + 3) :: k.vals.map (·.id)) = some (z.line t) := fun {z} h => by
    refine vals_of (List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨hna, hn⟩⟩) ?_
    · intro h1
      rcases List.mem_cons.1 h1 with h1 | h1
      · exact absurd h1 (Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide)))
      · exact hnb h1
    · simp [Act.line, hline h.2]
  have hFv : ∀ {z : Act}, z.Is M x cs → (F z).vals (k.vals.map (·.id)) = some (t.line z.2.2) := fun {z} h => by
    have h1 := hF h
    simp only [Asn.vals, List.mapM_cons] at h1 ⊢
    obtain ⟨u, _, h1⟩ := Option.bind_eq_some_iff.1 h1
    obtain ⟨us, h2, h1⟩ := Option.bind_eq_some_iff.1 h1
    obtain ⟨u', _, h2⟩ := Option.bind_eq_some_iff.1 h2
    obtain ⟨us', h3, h2⟩ := Option.bind_eq_some_iff.1 h2
    cases h2
    simp only [Act.line, Option.pure_def, Option.some.injEq, List.cons.injEq] at h1
    rw [h3, h1.2.2]
  have hFa : ∀ {z : Act}, F z k.act.id = some (some (.int z.2.1)) := fun {z} => by
    show Asn.of _ _ (b + 3) = _
    simp [Act.line, Asn.of]
  have hlim := limited_all (M := M) (x := x) (o := .empty) hP (s := P) (b := k.next) (when_ := writesExpr k cs) (vs := k.vals) (ls := t.limits)
    (fun d hd' => by
      have hlt : ∀ i : Nat, i < 7 → b + i < b + 7 + t.cols.length := by intro i h; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h b) (Nat.le_add_right _ _)
      rcases List.mem_cons.1 hd' with rfl | h
      · exact hlt 0 (by decide)
      rcases List.mem_cons.1 h with rfl | h
      · exact hlt 3 (by decide)
      · exact (mem_fresh h).1.2)
    (writes_quiet hP) ht.limits
    (fun l hl' r hr' => by
      obtain ⟨zs, _, h2, rfl⟩ := (hP2 l).1 hl'
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hr'
      exact ⟨⟨_, writes_is hFa⟩, _, hFv (h2 z hz)⟩)
  have hfine : ∀ {z : Act}, z.Is M x cs → (Fitting M x .empty (writesExpr k cs) k.vals t.limits (F z) ↔ z.Fits t) := fun {z} h => by
    rw [fine_iff (writes_is hFa) (hFv h), ← h.2.isSome]
    unfold Act.Fits
    cases z.2.2 <;> simp [Target.line]
  have hout : ∀ l : List Asn, l.mapM (Asn.vals · ((k.row :: k.act :: k.vals).map (·.id))) = l.mapM (Asn.vals · (b :: (b + 3) :: k.vals.map (·.id))) := fun _ => rfl
  have hmap : ∀ zs : List Act, (∀ z ∈ zs, z.Is M x cs) → ∀ us, ((zs.map F).mapM (Asn.vals · ((k.row :: k.act :: k.vals).map (·.id))) = some us ↔ us = zs.map (Act.line t)) :=
    fun zs h us => by rw [hout]; exact mapM_fun (k := Act.line t) fun z hz => hF (h z hz)
  constructor
  · intro rows
    rw [stmt_ok]
    show (∃ us, (∃ l, Scan.Ev M x .empty (P.limited .asIs k.next (writesExpr k cs) k.vals t.limits) (.ok l) ∧ _) ∧ _) ↔ _
    simp only [hlim.1 _ (fun i hi => by show i ∈ (hd (k.row :: k.act :: k.vals)).ids; rw [hka.ids]; exact hi), hP2]
    constructor
    · rintro ⟨us, ⟨_, ⟨zs, h1, h2, rfl⟩, h3, h4⟩, h5⟩
      rw [hmap zs h2] at h4
      exact ⟨zs, h1, h2, fun z hz => (hfine (h2 z hz)).1 (h3 _ (List.mem_map_of_mem hz)), h4 ▸ h5⟩
    · rintro ⟨zs, h1, h2, h3, h4⟩
      refine ⟨_, ⟨_, ⟨zs, h1, h2, rfl⟩, fun r hr => ?_, (hmap zs h2 _).2 rfl⟩, h4⟩
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hr
      exact (hfine (h2 z hz)).2 (h3 z hz)
  · simp only [stmt_err]
    show (∃ e, Scan.Ev M x .empty (P.limited .asIs k.next (writesExpr k cs) k.vals t.limits) (.error e)) ↔ _
    have hperr : ∀ e, Scan.Ev M x .empty P (.error e) ↔ (Scan.Ev M x .empty J (.error e) ∨ ∃ l, Scan.Ev M x .empty J (.ok l) ∧ ∃ r ∈ l,
        Expr.Ev M x .empty r (actExpr k cs) (.error e)) ∨ ∃ l1, Scan.Ev M x .empty (J.plus [(k.act, actExpr k cs)]) (.ok l1) ∧
          ∃ r1 ∈ l1, Exprs.Ev M x .empty r1 (ps.map (·.2)) (.error e) := fun e => by
      show Scan.Ev M x .empty (Scan.project (hd (k.row :: k.act :: k.vals)) ps _) _ ↔ _
      rw [project_err, plus_err]
    constructor
    · rintro ⟨e, h⟩
      rcases hlim.2.1 ⟨e, h⟩ with ⟨e, h⟩ | ⟨l, h1, r, h2, h3⟩
      · rcases (hperr e).1 h with (h | ⟨l, h1, r, h2, h3⟩) | ⟨l1, h1, r1, h2, h3⟩
        · rcases (hj.2 e).1 h with h | ⟨ss, h1, q, h2, h3⟩
          · exact .inl ⟨e, h⟩
          · exact .inr (.inl ⟨ss, h1, q, h2, e, h3⟩)
        · obtain ⟨js, h4⟩ := (hJ l).1 h1
          obtain ⟨j, h5, h6⟩ := each_left (hst h4) r h2
          exact .inr (.inr (.inl ⟨js, (hjs js).2 ⟨l, h4⟩, j, h5, (act_err hP h6 hc.cond).1 ⟨e, h3⟩⟩))
        · obtain ⟨l, h4, h5⟩ := plus_each.1 h1
          obtain ⟨js, h6⟩ := (hJ l).1 h4
          have h7 : Each (fun j r1 => ∃ n : Nat, Chosen.Ev M x j.row (clausesFor j.side cs) (.ok n) ∧ ∃ r, Stands k t s j r ∧
              r1 = acted k t s old on r (some (.int n))) js l1 := each_imp (by
            rintro j _ r1 _ ⟨r, h8, v, h9, rfl⟩
            obtain ⟨n, h10, rfl⟩ := (hact h8 v).1 h9
            exact ⟨n, h10, r, h8, rfl⟩) (each_comp.1 ⟨l, hst h6, h5⟩)
          obtain ⟨ps', rfl, h8⟩ := each_pick h7
          obtain ⟨p, h9, h10, r, h11, rfl⟩ := each_left h8 r1 h2
          rw [hp1] at h3
          exact .inr (.inr (.inr (.inl ⟨ps', (hjs _).2 ⟨l, h6⟩, fun p hp => by obtain ⟨_, _, _, h, _⟩ := each_mem h8 p hp; exact h, p, h9,
            (values_err (acted_ev hd3 ht h11).1 hc.length (hsame h11)).1 ⟨e, h3⟩⟩)))
      · obtain ⟨zs, h4, h5, rfl⟩ := (hP2 l).1 h1
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h2
        rcases h3 with h3 | ⟨v, h3, h6⟩
        · rw [hfine (h5 z hz)] at h3
          exact .inr (.inr (.inr (.inr ⟨zs, h4, h5, z, hz, h3⟩)))
        · cases (writes_is hFa _).1 h3; cases h6
    · rintro (⟨e, h⟩ | ⟨ss, h1, q, h2, e, h3⟩ | ⟨js, h1, j, h2, h3⟩ | ⟨ps', h1, h2, p, h3, h4⟩ | ⟨zs, h1, h2, z, h3, h4⟩)
      · exact hlim.2.2 (.inl ⟨e, (hperr e).2 (.inl (.inl ((hj.2 e).2 (.inl h))))⟩)
      · exact hlim.2.2 (.inl ⟨e, (hperr e).2 (.inl (.inl ((hj.2 e).2 (.inr ⟨ss, h1, q, h2, h3⟩))))⟩)
      · obtain ⟨l, h4⟩ := (hjs js).1 h1
        obtain ⟨r, h5, _, h6⟩ := each_mem (hst h4) j h2
        obtain ⟨e, h7⟩ := (act_err hP h6 hc.cond).2 h3
        exact hlim.2.2 (.inl ⟨e, (hperr e).2 (.inl (.inr ⟨l, (hJ l).2 ⟨js, h4⟩, r, h5, h7⟩))⟩)
      · obtain ⟨l, h5⟩ := (hjs _).1 h1
        have h6 := (each_map_left _).1 (hst h5)
        obtain ⟨l1, h7, h8⟩ := each_build (γ := Asn) (A := fun r r1 => ∃ v, Expr.Ev M x .empty r (actExpr k cs) (.ok v) ∧ r1 = acted k t s old on r v)
          (B := fun (p : Joined Nat × Nat) r1 => ∃ r, Stands k t s p.1 r ∧ r1 = acted k t s old on r (some (.int p.2)))
          (fun p hp r h => ⟨_, ⟨_, (hact h _).2 ⟨p.2, h2 p hp, rfl⟩, rfl⟩, r, h, rfl⟩) h6
        obtain ⟨r1, h9, _, r, h10, rfl⟩ := each_mem h8 p h3
        obtain ⟨e, h11⟩ := (values_err (k := k) (acted_ev (old := old) (on := on) (v := some (.int p.2)) hd3 ht h10).1 hc.length (hsame h10)).2 h4
        exact hlim.2.2 (.inl ⟨e, (hperr e).2 (.inr ⟨l1, plus_each.2 ⟨l, (hJ l).2 ⟨_, h5⟩, h7⟩, _, h9, by rw [hp1]; exact h11⟩)⟩)
      · refine hlim.2.2 (.inr ⟨_, (hP2 _).2 ⟨zs, h1, h2, rfl⟩, _, List.mem_map_of_mem h3, ?_⟩)
        rwa [hfine (h2 z h3)]

end

end Flowtract.GoogleSql.Tree
