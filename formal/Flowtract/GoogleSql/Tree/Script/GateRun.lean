import Flowtract.GoogleSql.Tree.Script.Gate
import Flowtract.GoogleSql.Tree.Script.Moved
import Flowtract.GoogleSql.Tree.Script.Acts
import Flowtract.GoogleSql.Tree.Script.Merged
import Flowtract.GoogleSql.Tree.Script.ActsNode
import Flowtract.GoogleSql.Tree.Script.Updates

/-!
# Flowtract.GoogleSql.Tree.Script.GateRun — what a statement under a flag does

`Dml.under_closed`: where the flag is not TRUE, the table keeps its rows, and the only failures are those of what the statement reads.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each)
open Build

variable {M : Meaning} {x : Ctx} {o r : Asn} {f : Flag} {v : Value} {t : Target}

/-- 意味: 変数 `f` のテーブルが、値 `v` の 1 行だけを持つこと。変数の型は BOOL。 -/
structure Flag.Holds (x : Ctx) (f : Flag) (v : Value) : Prop where
  type : f.col.type = boolT
  rows : ∀ r, x.tables f.table r ↔ r = .ok [store [v]]

theorem Flag.scan_ev (h : f.Holds x v) {b : ColId} {res} :
    Scan.Ev M x o (.table ⟨[f.at b], false, []⟩ f.table "" [0]) res ↔ res = .ok [Asn.of [b] [v]] := by
  have ha : Head.at ⟨[f.at b], false, []⟩ [0] = [0] := by simp [Head.at, Flag.at, h.type, boolT, Ty.sql?]
  have hi : Head.ids ⟨[f.at b], false, []⟩ = [b] := by simp [Head.ids, Head.cols, kept, Flag.at, h.type, boolT, Ty.sql?]
  constructor
  · intro hr
    cases hr with
    | table h1 h2 h3 =>
      cases (h.rows _).1 h1
      rw [ha] at h2; rw [hi] at h3
      simp [store] at h2
      subst h2
      rw [List.perm_singleton.1 h3]
    | tableErr h1 => cases (h.rows _).1 h1
    | input h1 _ => simp [Scan.inputs] at h1
  · rintro rfl
    exact .table ((h.rows _).2 rfl) (rows := [[v]]) (by rw [ha]; simp [store]) (by rw [hi]; exact .refl _)

theorem Flag.read_is (h : f.Holds x v) {b : ColId} : Is M x o r (f.read b) v := by
  intro res
  have hp : ∀ p, Params o r [] p ↔ p = Asn.of [] [] := fun p => by simp [Params]
  have hi : (Asn.of [b] [v]).vals (Scan.table ⟨[f.at b], false, []⟩ f.table "" [0]).head.ids = some [v] := by
    have : (Scan.table ⟨[f.at b], false, []⟩ f.table "" [0]).head.ids = [b] := by simp [Scan.head, Head.ids, Head.cols, kept, Flag.at, h.type, boolT, Ty.sql?]
    rw [this]; simp [Asn.vals, Asn.of]
  constructor
  · intro hr
    generalize he : f.read b = e at hr
    unfold Flag.read at he
    cases hr with
    | scalarNone h1 h2 => cases he; rw [Flag.scan_ev h] at h2; cases h2
    | scalarOne h1 h2 h3 =>
      cases he
      rw [Flag.scan_ev h] at h2; cases h2
      rw [hi] at h3; cases h3; rfl
    | scalarMany h1 h2 => cases he; rw [Flag.scan_ev h] at h2; cases h2
    | subErr h1 h2 => cases he; rw [Flag.scan_ev h] at h2; cases h2
    | «exists» | array | arrayMany | «in» | inNone | inErr => simp at he
    | _ => cases he
  · rintro rfl
    exact .scalarOne ((hp _).2 rfl) ((Flag.scan_ev h).2 rfl) hi

/-! ## The flag is not TRUE -/

theorem under_ok (h : f.Holds x v) {s : Scan} {b : ColId} {l : List Asn} : Scan.Ev M x o (s.under b f) (.ok l) ↔
    ∃ l', Scan.Ev M x o s (.ok l') ∧ l = if v = some (.bool true) then l'.map fun r => (r.with (.of [b] [some (.bool true)])).only (s.head.ids ++ [b]) else [] := by
  have hi : (hd (s.head.all ++ [f.at b])).ids = s.head.ids ++ [b] := ids_snoc (c := f.at b) (by simp [Flag.at, h.type, boolT, Ty.sql?])
  have hb : (f.at b).id = b := rfl
  let g (r : Asn) : Asn := (r.with (.of [b] [v])).only (s.head.ids ++ [b])
  have hg : ∀ r, g r b = some v := fun r => by simp [g, Asn.only, Asn.with, Asn.of]
  have hgg : ∀ r, (g r).only (s.head.ids ++ [b]) = g r := fun r => by funext i; simp only [g, Asn.only]; split <;> rfl
  have hp : ∀ l', Scan.Ev M x o (s.plus [(f.at b, f.read (b + 1))]) (.ok l') ↔ ∃ l, Scan.Ev M x o s (.ok l) ∧ l' = l.map g := fun l' => by
    rw [plus_ok, hi, hb]
    refine exists_congr fun l => and_congr_right fun _ => ?_
    constructor
    · rintro ⟨qs, rfl, h2, rfl⟩
      rw [List.map_map]
      refine List.map_congr_left fun q hq => ?_
      have := (Flag.read_is h _).1 (h2 q hq)
      simp only [Except.ok.injEq] at this
      simp [g, this]
    · rintro rfl
      exact ⟨l.map fun r => (r, v), by simp [Function.comp_def], by simp [(Flag.read_is h _)], by rw [List.map_map]; rfl⟩
  unfold Scan.under
  rw [filter_ok, hi]
  constructor
  · rintro ⟨l1, vs, h1, h2, rfl⟩
    obtain ⟨l2, h3, rfl⟩ := (hp _).1 h1
    refine ⟨l2, h3, ?_⟩
    have h4 : vs = l2.map fun _ => v := (each_fun (f := g) (g := fun _ => v) fun r _ u => by
      rw [is_at (c := f.at b) (hg r)]; simp [eq_comm]).1 h2
    subst h4
    rw [held_map (f := g) (w := fun _ => v)]
    split
    · rename_i hv; subst hv; rw [List.filter_eq_self.2 fun _ _ => decide_eq_true rfl, List.map_map]; exact List.map_congr_left fun r _ => hgg r
    · rename_i hv; simp [hv]
  · rintro ⟨l', h1, rfl⟩
    refine ⟨_, l'.map fun _ => v, (hp _).2 ⟨l', h1, rfl⟩, (each_fun (f := g) (g := fun _ => v) fun r _ u => by
      rw [is_at (c := f.at b) (hg r)]; simp [eq_comm]).2 rfl, ?_⟩
    rw [held_map (f := g) (w := fun _ => v)]
    split
    · rename_i hv; subst hv; rw [List.filter_eq_self.2 fun _ _ => decide_eq_true rfl, List.map_map]; exact List.map_congr_left fun r _ => (hgg r).symm
    · rename_i hv; simp [hv]

theorem under_err (h : f.Holds x v) {s : Scan} {b : ColId} {e : Err} : Scan.Ev M x o (s.under b f) (.error e) → Scan.Ev M x o s (.error e) := by
  have hi : (hd (s.head.all ++ [f.at b])).ids = s.head.ids ++ [b] := ids_snoc (c := f.at b) (by simp [Flag.at, h.type, boolT, Ty.sql?])
  unfold Scan.under
  rw [filter_err, plus_err]
  rintro ((h1 | ⟨_, _, r, _, h1⟩) | ⟨l, h1, r, h2, h3⟩)
  · exact h1
  · cases (Flag.read_is h _).1 h1
  · rw [plus_ok, hi] at h1
    obtain ⟨_, _, qs, _, _, rfl⟩ := h1
    obtain ⟨q, _, rfl⟩ := List.mem_map.1 h2
    have := (is_at (M := M) (x := x) (o := o) (c := f.at b) (v := q.2) (by simp [Flag.at, Asn.only, Asn.with, Asn.of]) _).1 h3
    cases this

/-- 意味: 式 `a` の中の、式とは別に計算される部分（副問い合わせと、外部の処理の呼び出し）が、どれかの行の上でエラーになりうること。 -/
def Expr.Spills (M : Meaning) (x : Ctx) (a : Expr) (e : Err) : Prop := ∃ p r, Apart M a p ∧ Expr.Ev M x .empty r p (.error e)

/-- 意味: 文が行の上で計算する式。MERGE と UPDATE では、結合の条件（UPDATE の条件）を除く。 -/
def Dml.computed : Dml → List Expr
  | .insert _ | .truncate => []
  | .update _ sets => sets.filterMap id
  | .delete c => [c]
  | .merge _ _ cs => cs.flatMap fun c => c.cond :: c.values

/-- 意味: 文が読む走査。 -/
def Dml.sources : Dml → List Scan
  | .insert src => src.map (·.1)
  | .merge s _ _ => [s]
  | .update .. | .delete _ | .truncate => []

/-- **What can fail although the statement is not run**: what it reads.

意味: 変数が TRUE でないときにも、文のエラーとして許されるもの。テーブルかソースを読めないこと、テーブルの行数が INT64 に収まらないこと、条件か値の中の副問い合わせか
外部の処理の呼び出しのエラー。 -/
def Dml.Spared (M : Meaning) (x : Ctx) (t : Target) (d : Dml) (e : Err) : Prop :=
  Scan.Ev M x .empty t.scan (.error e) ∨ (∃ s ∈ d.sources, Scan.Ev M x .empty s (.error e)) ∨
    (∃ ts, Scan.Ev M x .empty t.scan (.ok ts) ∧ ¬ Core.InInt64 ts.length) ∨ ∃ a ∈ d.computed, a.Spills M x e

/-- 意味: テーブルの行が変わらないか、`Dml.Spared` のエラーであること。 -/
def Dml.Rests (M : Meaning) (x : Ctx) (t : Target) (d : Dml) (res : Except Err (List (List Value))) : Prop :=
  (∃ rows, res = .ok rows ∧ ∃ ts old, Scan.Ev M x .empty t.scan (.ok ts) ∧ Each (fun r v => r.vals t.ids = some v) ts old ∧ rows.Perm old) ∨
    ∃ e, res = .error e ∧ d.Spared M x t e

theorem Flag.calm {b : ColId} {p : Expr} (h : Apart M (f.read b) p) : p = f.read b := by cases h; rfl

theorem apart_under (hP : Helpers M) {g a p : Expr} (h : Apart M (Expr.under g a) p) : Apart M g p ∨ Apart M a p := by
  unfold Expr.under at h
  split at h
  · exact .inr ‹_›
  · exact .inr ‹_›
  · rcases (apart_if hP).1 h with h | h | h
    · exact .inl h
    · exact .inr h
    · exact absurd h (quiet_lit _)

/-- The condition of a clause without a source row. -/
theorem gated_cond (h : f.Holds x v) (hv : v = none ∨ v = some (.bool false)) {b : ColId} {c : Expr} {res}
    (hr : Expr.Ev M x .empty r (ifE boolT (f.read b) c no) res) : res = .ok (some (.bool false)) ∨ ∃ e, res = .error e ∧ c.Spills M x e := by
  rw [if_known (Flag.read_is h)] at hr
  have h1 : v ≠ some (.bool true) := by rcases hv with rfl | rfl <;> simp
  have h2 : v.isBoolish = true := by rcases hv with rfl | rfl <;> rfl
  rw [ite_eq_right h1] at hr
  rcases hr with hr | ⟨hr, _⟩ | ⟨a, ha, p, e, h3, h4, rfl⟩
  · exact .inl ((is_no _).1 hr)
  · rw [h2] at hr; cases hr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · cases Flag.calm h3; cases (Flag.read_is h _).1 h4
    · exact .inr ⟨e, rfl, p, _, h3, h4⟩
    · exact absurd h3 (quiet_lit _)

theorem clausesFor_under {g q : Expr} {side : Side} {cs : List Clause} {c : Nat × Clause} (h : c ∈ clausesFor side (cs.map (Clause.under g q))) :
    ∃ d ∈ cs, d.side = side ∧ c.2 = d.under g q := by
  obtain ⟨h1, h2⟩ := List.mem_filter.1 h
  obtain ⟨d, h3, h4⟩ := List.mem_map.1 (mem_numbered h1)
  refine ⟨d, h3, ?_, h4.symm⟩
  rw [← h4] at h2
  unfold Clause.under at h2
  cases hs : d.side <;> simp_all

/-- 意味: どの句の条件も FALSE かエラーなら、当てはまる句は無い。 -/
theorem chosen_zero {r : Asn} {E : Err → Prop} : ∀ {cs : List (Nat × Clause)} {res}, Chosen.Ev M x r cs res →
    (∀ c ∈ cs, ∀ res, Expr.Ev M x .empty r c.2.cond res → res = .ok (some (.bool false)) ∨ ∃ e, res = .error e ∧ E e) →
    res = .ok 0 ∨ ∃ e, res = .error e ∧ E e := by
  intro cs res h
  induction h with
  | nil => exact fun _ => .inl rfl
  | hit h1 => intro hc; rcases hc _ List.mem_cons_self _ h1 with h | ⟨_, h, _⟩ <;> cases h
  | miss _ _ _ ih => exact fun hc => ih fun c h => hc c (List.mem_cons_of_mem _ h)
  | err h1 =>
    intro hc
    rcases hc _ List.mem_cons_self _ h1 with h | ⟨e, h, h2⟩
    · cases h
    · cases h; exact .inr ⟨_, rfl, h2⟩
  | bad h1 h2 =>
    intro hc
    rcases hc _ List.mem_cons_self _ h1 with h | ⟨e, h, _⟩
    · cases h; cases h2
    · cases h

theorem written_no {g q : Expr} {cs : List Clause} : written (cs.map (Clause.under g q)) 0 = none := written_zero

theorem merge_closed (hP : Helpers M) (h : f.Holds x v) (hv : v = none ∨ v = some (.bool false)) {s : Scan} {on : Expr} {cs : List Clause} {res}
    (hr : Dml.Ev M x t (mergeUnder t f s on cs) res) : (Dml.merge s on cs).Rests M x t res := by
  have h1 : v ≠ some (.bool true) := by rcases hv with rfl | rfl <;> simp
  have hsrc : ∀ {b ss}, Source M x (s.under b f) ss → ss = [] := by
    rintro b ss ⟨l, h2, rfl⟩
    obtain ⟨_, _, rfl⟩ := (under_ok h).1 h2
    rw [ite_eq_right h1]; rfl
  unfold mergeUnder at hr
  generalize above ((Dml.merge s on cs).ids t) = b at hr
  -- without a source row, every row of the join is a row of the table alone
  have hside : ∀ {ts : List Asn} {hits : List (List Bool)} {j}, j ∈ joined t.scan.head (s.under b f).head ts.zipIdx [] hits → j.side = .target := by
    intro ts hits j hj
    simp only [joined, List.zipIdx_nil, List.filter_nil, List.map_nil, List.append_nil, List.mem_flatMap, List.zip_nil_left] at hj
    obtain ⟨a, _, hj⟩ := hj
    split at hj
    · cases hj
    · rw [List.mem_singleton.1 hj]
  have hch : ∀ {j : Joined Nat} {res}, j.side = .target → Chosen.Ev M x j.row (clausesFor j.side (cs.map (Clause.under (at_ (f.at b)) (f.read (b + 1))))) res →
      res = .ok 0 ∨ ∃ e, res = .error e ∧ (Dml.merge s on cs).Spared M x t e := by
    intro j res hj hc
    refine chosen_zero hc fun c hc res hr => ?_
    obtain ⟨d, h2, h3, h4⟩ := clausesFor_under hc
    rw [hj] at h3
    rw [h4] at hr
    simp only [Clause.under, h3] at hr
    rcases gated_cond h hv hr with h5 | ⟨e, h5, h6⟩
    · exact .inl h5
    · exact .inr ⟨e, h5, .inr (.inr (.inr ⟨_, List.mem_flatMap.2 ⟨d, h2, List.mem_cons_self⟩, h6⟩))⟩
  have hns : ∀ {js : List (Joined Nat)} {ns : List Nat}, (∀ j ∈ js, j.side = .target) →
      Each (fun j n => Chosen.Ev M x j.row (clausesFor j.side (cs.map (Clause.under (at_ (f.at b)) (f.read (b + 1))))) (.ok n)) js ns → ∀ p ∈ js.zip ns, p.2 = 0 := by
    intro js ns hj hn p hp
    rcases hch (hj _ (List.of_mem_zip hp).1) (each_zip hn p hp) with h2 | ⟨_, h2, _⟩
    · exact Except.ok.inj h2
    · cases h2
  have hon : ∀ {on : Expr} {r e}, ¬ OnEach.Ev M x .empty (some on) r [] (.error e) := by
    intro on r e h2
    generalize hl : ([] : List Asn) = l at h2
    cases h2 with | err h3 _ => subst hl; cases h3
  have spill : ∀ {r : Asn} {c a p e}, c ∈ cs.map (Clause.under (at_ (f.at b)) (f.read (b + 1))) → a ∈ c.cond :: c.values → Apart M a p →
      Expr.Ev M x .empty r p (.error e) → (Dml.merge s on cs).Spared M x t e := by
    intro r c a p e hc ha hp hr
    obtain ⟨d, h2, rfl⟩ := List.mem_map.1 hc
    suffices ∃ a ∈ d.cond :: d.values, Apart M a p by
      obtain ⟨a, h3, h4⟩ := this
      exact .inr (.inr (.inr ⟨a, List.mem_flatMap.2 ⟨d, h2, h3⟩, p, _, h4, hr⟩))
    have hu : ∀ {g a : Expr}, (g = at_ (f.at b) ∨ g = f.read (b + 1)) → Apart M (Expr.under g a) p → Apart M a p := by
      rintro g a hg ha
      rcases apart_under hP ha with h3 | h3
      · rcases hg with rfl | rfl
        · exact absurd h3 (quiet_col _)
        · cases Flag.calm h3; cases (Flag.read_is h _).1 hr
      · exact h3
    have hl : ∀ {g a : Expr}, (g = at_ (f.at b) ∨ g = f.read (b + 1)) → a ∈ (d.act.map (·.map (Expr.under g))).getD [] → Apart M a p → ∃ a ∈ d.values, Apart M a p := by
      intro g a hg ha hp
      cases ha' : d.act with
      | none => simp [ha'] at ha
      | some es =>
        simp only [ha', Option.map_some, Option.getD_some, List.mem_map] at ha
        obtain ⟨a, ha, rfl⟩ := ha
        exact ⟨a, by simp [Clause.values, ha', ha], hu hg hp⟩
    unfold Clause.under at ha
    split at ha
    · rcases List.mem_cons.1 ha with rfl | ha
      · rcases (apart_if hP).1 hp with hp | hp | hp
        · cases Flag.calm hp; cases (Flag.read_is h _).1 hr
        · exact ⟨_, List.mem_cons_self, hp⟩
        · exact absurd hp (quiet_lit _)
      · obtain ⟨a, h3, h4⟩ := hl (.inr rfl) ha hp
        exact ⟨a, List.mem_cons_of_mem _ h3, h4⟩
    · rcases List.mem_cons.1 ha with rfl | ha
      · exact ⟨_, List.mem_cons_self, hu (.inl rfl) hp⟩
      · obtain ⟨a, h3, h4⟩ := hl (.inl rfl) ha hp
        exact ⟨a, List.mem_cons_of_mem _ h3, h4⟩
  -- no clause applies, so nothing is written and no row is left out
  have hws : ∀ {js : List (Joined Nat)} {ns ws}, (∀ p ∈ js.zip ns, p.2 = 0) →
      Each (fun p v => Wrote M x (cs.map (Clause.under (at_ (f.at b)) (f.read (b + 1)))) p.1.row p.2 v) (js.zip ns) ws → ws.filterMap id = [] := by
    intro js ns ws hz hw
    refine List.filterMap_eq_nil_iff.2 fun w hm => ?_
    obtain ⟨p, hp, h2⟩ := each_left hw _ hm
    rw [Wrote, hz p hp, written_zero] at h2
    exact h2
  have hun : ∀ {ts : List Asn} {js : List (Joined Nat)} {ns}, (∀ p ∈ js.zip ns, p.2 = 0) → untouched ts.zipIdx js ns = ts := by
    intro ts js ns hz
    unfold untouched
    rw [List.filter_eq_self.2 fun t _ => List.all_eq_true.2 fun p hp => decide_eq_true fun _ => hz p hp]
    simp
  cases hr with
  | merge h2 _ h3 _ hj h4 h5 _ _ h6 h7 =>
    cases hsrc h3
    subst hj
    have hz := hns (fun _ => hside) h4
    rw [hun hz] at h6
    rw [hws hz h5, List.append_nil] at h7
    exact .inl ⟨_, rfl, _, _, h2, h6, h7⟩
  | mergeMany h2 h3 => exact .inr ⟨_, rfl, .inr (.inr (.inl ⟨_, h2, h3⟩))⟩
  | mergeSource _ h3 => exact .inr ⟨_, rfl, .inr (.inl ⟨s, List.mem_cons_self, under_err h h3⟩)⟩
  | mergeOn _ h3 _ h4 => cases hsrc h3; exact absurd h4 hon
  | mergeCond _ h3 _ hj h4 =>
    cases hsrc h3
    rcases hch (hside hj) h4 with h5 | ⟨e, h5, h6⟩
    · cases h5
    · cases h5; exact .inr ⟨_, rfl, h6⟩
  | mergeCondEarly _ _ _ _ hc hp h4 => exact .inr ⟨_, rfl, spill hc List.mem_cons_self hp h4⟩
  | mergeErr _ h3 _ hj h4 h5 h6 _ =>
    cases hsrc h3; subst hj
    have := hns (fun _ => hside) h4 _ h5
    simp only at this; subst this
    rw [written_zero] at h6; cases h6
  | mergeEarly _ _ _ _ _ _ hc ha hp h4 => exact .inr ⟨_, rfl, spill hc (List.mem_cons_of_mem _ ha) hp h4⟩
  | mergeUnfit _ h3 _ hj h4 h5 h6 =>
    cases hsrc h3; subst hj
    have hz := hns (fun _ => hside) h4
    rcases h6 with ⟨⟨_, ⟨p, h7, _, h8⟩, _⟩, _⟩ | ⟨⟨w, h7, _⟩, _⟩
    · exact absurd (hz p h7) h8
    · rw [hws hz h5] at h7; cases h7
  | scanErr _ h2 => exact .inr ⟨_, rfl, .inl h2⟩

/-- 題名: 実行しない分岐の、行を変える文は、テーブルの行を変えない。そこで許されるエラーは、文が読むもののエラーだけである

変数:
* `M` — 関数の意味
* `x` — テーブルの内容と、実行の環境
* `f` — 文を実行するかどうかを決める変数
* `v` — その値
* `t` — 文が行を変えるテーブル
* `d` — 書かれた文
* `res` — 条件を付けた文の結果 -/
theorem Dml.under_closed (hP : Helpers M) (h : f.Holds x v) (hv : v = none ∨ v = some (.bool false)) {d : Dml} {res}
    (hr : Dml.Ev M x t (d.under t f) res) : d.Rests M x t res := by
  have h1 : v ≠ some (.bool true) := by rcases hv with rfl | rfl <;> simp
  have h2 : v.isBoolish = true := by rcases hv with rfl | rfl <;> rfl
  -- a DELETE whose condition is never TRUE
  have hd : ∀ {c : Expr} {d' : Dml}, (∀ {r res}, Expr.Ev M x .empty r c res → (∃ w, res = .ok w ∧ w ≠ some (.bool true) ∧ w.isBoolish = true) ∨
      ∃ e, res = .error e ∧ ∃ a ∈ d'.computed, a.Spills M x e) → Dml.Ev M x t (.delete c) res → d'.Rests M x t res := by
    intro c d' hc hr
    cases hr with
    | @delete _ ts vs kept rows h3 h4 h5 h6 =>
      have h7 : ∀ p ∈ ts.zip vs, decide (p.2 ≠ some (.bool true)) = true := fun p hp => by
        rcases hc (each_zip h4 p hp) with ⟨w, h8, h9, _⟩ | ⟨_, h8, _⟩ <;> cases h8
        exact decide_eq_true h9
      rw [List.filter_eq_self.2 h7, List.map_fst_zip (Nat.le_of_eq (each_length h4))] at h5
      exact .inl ⟨_, rfl, _, _, h3, h5, h6⟩
    | deleteCond _ _ h4 =>
      rcases hc h4 with ⟨_, h5, _⟩ | ⟨e, h5, h6⟩
      · cases h5
      · cases h5; exact .inr ⟨_, rfl, .inr (.inr (.inr h6))⟩
    | deleteBad _ h4 h5 h6 =>
      obtain ⟨r, _, h7⟩ := each_left h4 _ h5
      rcases hc h7 with ⟨_, h8, _, h9⟩ | ⟨_, h8, _⟩ <;> cases h8
      rw [h9] at h6; cases h6
    | scanErr _ h3 => exact .inr ⟨_, rfl, .inl h3⟩
  cases d with
  | insert src =>
    -- every source delivers no row
    have hs : ∀ {b : ColId} {src : List (Scan × List Expr)} {res}, Added.Ev M x (src.map fun s => (s.1.under b f, s.2.map (Expr.under (at_ (f.at b))))) res →
        res = .ok [] ∨ ∃ e, res = .error e ∧ ∃ s ∈ src, Scan.Ev M x .empty s.1 (.error e) := by
      intro b src
      have hrow : ∀ {s : Scan} {l r}, Scan.Ev M x .empty (s.under b f) (.ok l) → r ∉ l := by
        intro s l r h3
        obtain ⟨_, _, rfl⟩ := (under_ok h).1 h3
        rw [ite_eq_right h1]; exact List.not_mem_nil
      induction src with
      | nil => intro res hr; cases hr with
        | nil => exact .inl rfl
        | scanErr h3 | err h3 => cases h3
      | cons s src ih =>
        intro res hr
        cases hr with
        | cons h3 h4 h5 =>
          obtain ⟨_, _, rfl⟩ := (under_ok h).1 h3
          rw [ite_eq_right h1] at h4
          rcases ih h5 with h6 | ⟨_, h6, _⟩ <;> cases h6
          rw [List.length_eq_zero_iff.1 (each_length h4).symm]
          exact .inl rfl
        | scanErr h3 h4 =>
          obtain ⟨s', h5, h6⟩ := List.mem_map.1 h3
          cases h6
          exact .inr ⟨_, rfl, s', h5, under_err h h4⟩
        | err h3 h4 h5 _ =>
          obtain ⟨s', _, h6⟩ := List.mem_map.1 h3
          cases h6
          exact absurd h5 (hrow h4)
    unfold Dml.under at hr
    cases hr with
    | insert h3 h4 h5 _ h6 =>
      rcases hs h5 with h7 | ⟨_, h7, _⟩ <;> cases h7
      rw [List.append_nil] at h6
      exact .inl ⟨_, rfl, _, _, h3, h4, h6⟩
    | insertErr h3 =>
      rcases hs h3 with h7 | ⟨e, h7, s, h8, h9⟩ <;> cases h7
      exact .inr ⟨_, rfl, .inr (.inl ⟨_, List.mem_map_of_mem h8, h9⟩)⟩
    | insertUnfit h3 h4 _ =>
      rcases hs h3 with h7 | ⟨_, h7, _⟩ <;> cases h7
      cases h4
    | scanErr _ h3 => exact .inr ⟨_, rfl, .inl h3⟩
  | update c sets =>
    rcases merge_closed hP h hv hr with h3 | ⟨e, h3, h4 | ⟨s, h4, h5⟩ | h4 | ⟨a, h4, p, r, h5, h6⟩⟩
    · exact .inl h3
    · exact .inr ⟨e, h3, .inl h4⟩
    · rw [List.mem_singleton.1 h4] at h5
      cases h5 with | input h5 => simp [Scan.inputs] at h5
    · exact .inr ⟨e, h3, .inr (.inr (.inl h4))⟩
    · simp only [Dml.computed, updateClause, Clause.values, List.flatMap_cons, List.flatMap_nil, List.append_nil, Option.getD_some, List.mem_cons, List.mem_map] at h4
      rcases h4 with rfl | ⟨q, h7, rfl⟩
      · exact absurd h5 (quiet_lit _)
      · cases h8 : q.2 with
        | none => rw [h8] at h5; exact absurd h5 (quiet_col _)
        | some a =>
          rw [h8] at h5
          exact .inr ⟨e, h3, .inr (.inr (.inr ⟨a, List.mem_filterMap.2 ⟨q.2, (List.of_mem_zip h7).2, h8⟩, p, r, h5, h6⟩))⟩
  | delete c =>
    refine hd (fun hr => ?_) hr
    rcases gated_cond h hv hr with h3 | ⟨e, h3, h4⟩
    · exact .inl ⟨_, h3, by simp, rfl⟩
    · exact .inr ⟨e, h3, c, List.mem_cons_self, h4⟩
  | truncate => exact hd (fun hr => .inl ⟨v, (Flag.read_is h _).1 hr, h1, h2⟩) hr
  | merge s on cs => exact merge_closed hP h hv hr

end Flowtract.GoogleSql.Tree
