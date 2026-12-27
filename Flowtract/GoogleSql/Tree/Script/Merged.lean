import Flowtract.GoogleSql.Tree.Script.Stored
import Flowtract.GoogleSql.Tree.Script.Moved

/-!
# Flowtract.GoogleSql.Tree.Script.Merged — MERGE and its three queries

The three queries, run one after the other with their results stored in between, have the outcomes of the statement
(`merge_steps`). The queries number the rows of the table, and the order in which they are numbered is open; the meaning of the
statement numbers them in the order in which they are read. `relabel` says that this makes no difference.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each Row SqlType)
open Build

variable {M : Meaning} {T : Tables} {t : Target} {x y : Ctx} {s : Scan} {on : Expr} {cs : List Clause}

/-! ## The same tables, the same parts -/

/-- 意味: 文の式と走査に、`x` で許される結果が、`y` でも許されること。 -/
structure SameParts (M : Meaning) (x y : Ctx) (s : Scan) (on : Expr) (cs : List Clause) : Prop where
  scan : ∀ {res}, Scan.Ev M x .empty s res → Scan.Ev M y .empty s res
  on : ∀ {r ss res}, OnEach.Ev M x .empty (some on) r ss res → OnEach.Ev M y .empty (some on) r ss res
  cond : ∀ c ∈ cs, ∀ {r res}, Expr.Ev M x .empty r c.cond res → Expr.Ev M y .empty r c.cond res
  vals : ∀ c ∈ cs, ∀ {r res}, Exprs.Ev M x .empty r c.values res → Exprs.Ev M y .empty r c.values res
  condEarly : ∀ c ∈ cs, ∀ {a r res}, Apart M c.cond a → Expr.Ev M x .empty r a res → Expr.Ev M y .empty r a res
  valEarly : ∀ c ∈ cs, ∀ b ∈ c.values, ∀ {a r res}, Apart M b a → Expr.Ev M x .empty r a res → Expr.Ev M y .empty r a res

theorem OnEach.Ev.same {x y : Ctx} {o a} (h : ∀ {r res}, Expr.Ev M x o r on res → Expr.Ev M y o r on res) : ∀ {rs res},
    OnEach.Ev M x o (some on) a rs res → OnEach.Ev M y o (some on) a rs res
  | _, _, .nil => .nil
  | _, _, .cons h1 h2 => .cons (h h1) (OnEach.Ev.same h h2)
  | _, _, .err h1 h2 => .err h1 (h h2)

theorem SameParts.of {T T' : Tables} {p : String → Bool} (hT : SameTables p id T T') (hn : (Dml.merge s on cs).only p = true) :
    SameParts M (.mk T []) (.mk T' []) s on cs := by
  simp only [Dml.only, Bool.and_eq_true, List.all_eq_true] at hn
  exact {
    scan := (Scan.ev_same hT hn.1.1).1
    on := OnEach.Ev.same (Expr.ev_same hT hn.1.2).1
    cond := fun c hc => (Expr.ev_same hT (hn.2 c hc).1).1
    vals := fun c hc => (Exprs.ev_same hT (hn.2 c hc).2).1
    condEarly := fun c hc _ _ _ ha => (Expr.ev_same hT (ha.only (hn.2 c hc).1)).1
    valEarly := fun c hc b hb _ _ _ ha => (Expr.ev_same hT (ha.only (Expr.onlys_iff.1 (hn.2 c hc).2 b hb))).1 }

namespace SameParts

theorem source (h : SameParts M x y s on cs) {ss} : Source M x s ss → Source M y s ss := fun ⟨l, h1, h2⟩ => ⟨l, h.scan h1, h2⟩

theorem hits (h : SameParts M x y s on cs) {qs ss hs} : Hits M x on qs ss hs → Hits M y on qs ss hs := each_imp fun _ _ _ _ => h.on

theorem join (h : SameParts M x y s on cs) {ts js} : JoinOf M x t s on ts js → JoinOf M y t s on ts js :=
  fun ⟨qs, ss, hs, h1, h2, h3, h4⟩ => ⟨qs, ss, hs, h1, h.source h2, h.hits h3, h4⟩

theorem chosen (h : SameParts M x y s on cs) {r side res} : Chosen.Ev M x r (clausesFor side cs) res → Chosen.Ev M y r (clausesFor side cs) res := by
  have hc : ∀ c ∈ clausesFor side cs, c.2 ∈ cs := fun c hc => mem_numbered (List.mem_filter.1 hc).1
  generalize clausesFor side cs = l at hc
  intro h1
  induction h1 with
  | nil => exact .nil
  | hit h1 => exact .hit (h.cond _ (hc _ List.mem_cons_self) h1)
  | miss h1 hv _ ih => exact .miss (h.cond _ (hc _ List.mem_cons_self) h1) hv (ih fun c hm => hc c (List.mem_cons_of_mem _ hm))
  | err h1 => exact .err (h.cond _ (hc _ List.mem_cons_self) h1)
  | bad h1 hv => exact .bad (h.cond _ (hc _ List.mem_cons_self) h1) hv

theorem exprs (h : SameParts M x y s on cs) {n es r res} (hw : written cs n = some es) (h1 : Exprs.Ev M x .empty r es res) : Exprs.Ev M y .empty r es res := by
  obtain ⟨c, hc, rfl⟩ := written_mem hw
  exact h.vals c hc h1

theorem wrote (h : SameParts M x y s on cs) {r n v} (h1 : Wrote M x cs r n v) : Wrote M y cs r n v := by
  unfold Wrote at h1 ⊢
  cases hw : written cs n with
  | none => rwa [hw] at h1
  | some es => rw [hw] at h1; obtain ⟨vs, h2, h3⟩ := h1; exact ⟨vs, h2, h.exprs hw h3⟩

theorem act (h : SameParts M x y s on cs) {z : Act} (h1 : z.Is M x cs) : z.Is M y cs := ⟨h.chosen h1.1, h.wrote h1.2⟩

theorem condErr (h : SameParts M x y s on cs) {j} : CondErr M x cs j → CondErr M y cs j
  | .inl ⟨e, h1⟩ => .inl ⟨e, h.chosen h1⟩
  | .inr ⟨c, hc, p, e, h1, h2⟩ => .inr ⟨c, hc, p, e, h1, h.condEarly c hc h1 h2⟩

theorem valErr (h : SameParts M x y s on cs) {j n} : ValErr M x cs j n → ValErr M y cs j n
  | .inl ⟨es, hw, e, h1⟩ => .inl ⟨es, hw, e, h.exprs hw h1⟩
  | .inr ⟨c, hc, a, ha, p, e, h1, h2⟩ => .inr ⟨c, hc, a, ha, p, e, h1, h.valEarly c hc a ha h1 h2⟩

end SameParts

/-- 意味: 2 番目の問い合わせがエラーになりうるとき。 -/
def ActsFail (M : Meaning) (x : Ctx) (t : Target) (s : Scan) (on : Expr) (cs : List Clause) (ts : List (Asn × Nat)) : Prop :=
  (∃ e, Scan.Ev M x .empty s (.error e)) ∨
  (∃ ss, Source M x s ss ∧ ∃ q ∈ ts, ∃ e, OnEach.Ev M x .empty (some on) q.1 ss (.error e)) ∨
  (∃ js, JoinOf M x t s on ts js ∧ ∃ j ∈ js, CondErr M x cs j) ∨
  (∃ ps : List (Joined Nat × Nat), JoinOf M x t s on ts (ps.map (·.1)) ∧
    (∀ p ∈ ps, Chosen.Ev M x p.1.row (clausesFor p.1.side cs) (.ok p.2)) ∧ ∃ p ∈ ps, ValErr M x cs p.1 p.2) ∨
  ∃ zs : List Act, JoinOf M x t s on ts (zs.map (·.1)) ∧ (∀ z ∈ zs, z.Is M x cs) ∧ ∃ z ∈ zs, ¬ z.Fits t

theorem SameParts.fail (h : SameParts M x y s on cs) {ts} : ActsFail M x t s on cs ts → ActsFail M y t s on cs ts
  | .inl ⟨e, h1⟩ => .inl ⟨e, h.scan h1⟩
  | .inr (.inl ⟨ss, h1, q, hq, e, h2⟩) => .inr (.inl ⟨ss, h.source h1, q, hq, e, h.on h2⟩)
  | .inr (.inr (.inl ⟨js, h1, j, hj, h2⟩)) => .inr (.inr (.inl ⟨js, h.join h1, j, hj, h.condErr h2⟩))
  | .inr (.inr (.inr (.inl ⟨ps, h1, h2, p, hp, h3⟩))) => .inr (.inr (.inr (.inl ⟨ps, h.join h1, fun p hp => h.chosen (h2 p hp), p, hp, h.valErr h3⟩)))
  | .inr (.inr (.inr (.inr ⟨zs, h1, h2, h3⟩))) => .inr (.inr (.inr (.inr ⟨zs, h.join h1, fun z hz => h.act (h2 z hz), h3⟩)))

/-! ## The statement in the terms of its queries -/

/-- 意味: 句が当てはまるテーブルの行に、結合の結果の行が複数あること。 -/
def Many (zs : List Act) : Prop := ∃ z ∈ zs, z.2.1 ≠ 0 ∧ z.1.target.isSome = true ∧ 2 ≤ (zs.filter fun z' => z'.1.target = z.1.target).length

/-- 意味: 句が書くテーブルの行に、句が当てはまる結合の結果の行が複数あること。 -/
def Clashing (cs : List Clause) (zs : List Act) : Prop := ∃ z ∈ zs, (written cs z.2.1).isSome = true ∧ z.1.target.isSome = true ∧
  2 ≤ (zs.filter fun z' => decide (z'.1.target = z.1.target) && decide (z'.2.1 ≠ 0)).length

/-- 意味: 番号 `i` の行に、どの句も当てはまらないこと。 -/
def spared (zs : List Act) (i : Nat) : Bool := !zs.any fun z => decide (z.1.target = some i) && decide (z.2.1 ≠ 0)

/-- 意味: 句が書く行。 -/
def news (zs : List Act) : List (List Value) := zs.filterMap (·.2.2)

theorem zip_maps {α β γ : Type} {f : α → β} {g : α → γ} : ∀ {l : List α}, (l.map f).zip (l.map g) = l.map fun a => (f a, g a)
  | [] => rfl
  | _ :: l => by simp [zip_maps (l := l)]

theorem twice_iff {zs : List Act} : Twice (zs.map (·.1)) (zs.map (·.2.1)) ↔ Many zs := by
  unfold Twice Many
  rw [zip_maps]
  have hl : ∀ o : Option Nat, ((zs.map (·.1)).filter fun j => decide (j.target = o)).length = (zs.filter fun z' => decide (z'.1.target = o)).length := fun o => by
    rw [List.filter_map, List.length_map]; rfl
  constructor
  · rintro ⟨i, ⟨p, hp, h1, h2⟩, h3⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hp
    exact ⟨z, hz, h2, by simp only at h1; rw [h1]; rfl, by simp only at h1; rw [h1, ← hl]; exact h3⟩
  · rintro ⟨z, hz, h1, h2, h3⟩
    obtain ⟨i, h4⟩ := Option.isSome_iff_exists.1 h2
    exact ⟨i, ⟨_, List.mem_map_of_mem hz, h4, h1⟩, by rw [hl, ← h4]; exact h3⟩

theorem clash_iff {zs : List Act} : Clash cs (zs.map (·.1)) (zs.map (·.2.1)) ↔ Clashing cs zs := by
  unfold Clash Clashing
  rw [zip_maps]
  have hl : ∀ o : Option Nat, ((zs.map fun z => (z.1, z.2.1)).filter fun p => decide (p.1.target = o) && decide (p.2 ≠ 0)).length =
      (zs.filter fun z' => decide (z'.1.target = o) && decide (z'.2.1 ≠ 0)).length := fun o => by
    rw [List.filter_map, List.length_map]; rfl
  constructor
  · rintro ⟨i, ⟨p, hp, h1, h2⟩, h3⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hp
    have h1 : z.1.target = some i := h1
    exact ⟨z, hz, h2, by rw [h1]; rfl, by rw [h1, ← hl]; exact h3⟩
  · rintro ⟨z, hz, h1, h2, h3⟩
    obtain ⟨i, h4⟩ := Option.isSome_iff_exists.1 h2
    exact ⟨i, ⟨_, List.mem_map_of_mem hz, h4, h1⟩, by rw [hl, ← h4]; exact h3⟩

theorem lookup_zero : ∀ {l : List (Nat × Clause)}, (∀ c ∈ l, c.1 ≠ 0) → l.lookup 0 = none
  | [], _ => rfl
  | (n, c) :: l, h => by
    have h0 : (0 == n) = false := beq_eq_false_iff_ne.2 fun e => h (n, c) List.mem_cons_self e.symm
    simp only [List.lookup, h0]
    exact lookup_zero fun d hd => h d (List.mem_cons_of_mem _ hd)

/-- The clauses are numbered from 1. -/
theorem written_zero : written cs 0 = none :=
  congrArg (fun c : Option Clause => c.bind (·.act)) (lookup_zero (l := numbered cs) fun _ hc => by
    obtain ⟨d, _, rfl⟩ := List.mem_map.1 hc; exact Nat.succ_ne_zero _)

theorem written_act {n : Nat} (h : (written cs n).isSome = true) : n ≠ 0 := by
  rintro rfl
  rw [written_zero] at h
  cases h

/-- The certain error is one of the possible ones. -/
theorem clash_many {zs : List Act} : Clashing cs zs → Many zs := fun ⟨z, hz, h1, h2, h3⟩ =>
  ⟨z, hz, written_act h1, h2, Nat.le_trans h3 (filter_mono (fun c hc => by simp only [Bool.and_eq_true] at hc; exact hc.1) _)⟩

theorem untouched_eq {zs : List Act} {ts : List (Asn × Nat)} : untouched ts (zs.map (·.1)) (zs.map (·.2.1)) = (ts.filter fun q => spared zs q.2).map (·.1) := by
  unfold untouched spared
  rw [zip_maps]
  congr 1
  refine List.filter_congr fun q _ => ?_
  rw [Bool.eq_iff_iff]
  simp only [List.all_map, List.all_eq_true, Function.comp, decide_eq_true_eq, Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true, not_and,
    Decidable.not_not]

/-- 意味: 結合の結果の行ごとの、句の番号と書く行を、1 つの並びにまとめたもの。 -/
theorem acts_of {js : List (Joined Nat)} {ns : List Nat} {ws : List (Option (List Value))}
    (h6 : Each (fun j n => Chosen.Ev M x j.row (clausesFor j.side cs) (.ok n)) js ns) (h7 : Each (fun p v => Wrote M x cs p.1.row p.2 v) (js.zip ns) ws) :
    ∃ zs : List Act, js = zs.map (·.1) ∧ ns = zs.map (·.2.1) ∧ ws = zs.map (·.2.2) ∧ ∀ z ∈ zs, z.Is M x cs := by
  rw [← List.map_id js] at h6
  obtain ⟨ps, h12, h13, rfl⟩ := each_pairs.1 h6
  subst h12
  rw [zip_pairs, ← List.map_id ps] at h7
  obtain ⟨qs, h14, h15, rfl⟩ := each_pairs.1 h7
  subst h14
  refine ⟨qs.map fun q => (q.1.1, q.1.2, q.2), by simp, by simp, by simp, fun z hm => ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm
  exact ⟨h13 _ (List.mem_map_of_mem hq), h15 q hq⟩

/-! ### The numbers of the rows -/

theorem unmap {α β γ : Type} {f : α → β} : ∀ {l : List α} {ps : List (β × γ)}, ps.map (·.1) = l.map f →
    ∃ qs : List (α × γ), qs.map (·.1) = l ∧ ps = qs.map fun q => (f q.1, q.2)
  | [], [], _ => ⟨[], rfl, rfl⟩
  | [], _ :: _, h | _ :: _, [], h => by simp at h
  | a :: l, p :: ps, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨qs, h1, h2⟩ := unmap (l := l) (ps := ps) h.2
    exact ⟨(a, p.2) :: qs, by simp [h1], by simp [← h2, ← h.1]⟩

/-- **The order of the numbers does not matter.**

意味: 番号付きの行を並べ替えたもの `qs` は、並べ替えた行に改めて番号を付け、その番号を元の番号に読み替えたものである。違う番号は、
違う番号に読み替えられる。 -/
theorem renumber {ts : List Asn} {qs : List (Asn × Nat)} (h : qs.Perm ts.zipIdx) : ∃ f : Nat → Nat, qs = ((qs.map (·.1)).zipIdx).map (fun a => (a.1, f a.2)) ∧
    (qs.map (·.1)).Perm ts ∧ ∀ i j, i < qs.length → j < qs.length → f i = f j → i = j := by
  have hn : (qs.map (·.2)).Nodup := by
    rw [(h.map (·.2)).nodup_iff, List.zipIdx_map_snd]; exact List.nodup_range'
  refine ⟨fun i => ((qs.map (·.2))[i]?).getD 0, ?_, ?_, fun i j hi hj he => ?_⟩
  · refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp [h1]
  · have := h.map (·.1); rwa [List.zipIdx_map_fst] at this
  · have hi' : i < (qs.map (·.2)).length := by simpa using hi
    have hj' : j < (qs.map (·.2)).length := by simpa using hj
    simp only [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj', Option.getD_some] at he
    exact hn.getElem_inj.1 he

theorem scan_perm {ts ts' : List Asn} {o : Asn} (h : Scan.Ev M x o t.scan (.ok ts)) (hp : ts'.Perm ts) : Scan.Ev M x o t.scan (.ok ts') := by
  unfold Target.scan at h ⊢
  cases h with | table h1 h2 h3 => exact .table h1 h2 (hp.trans h3)

theorem hits_iff {qs : List (Asn × Nat)} {ss hits} : Hits M x on (qs.map (·.1)).zipIdx ss hits ↔ Hits M x on qs ss hits := by
  unfold Hits; rw [List.zipIdx_map_fst]

/-- 意味: `JoinOf` の結合の結果を、読んだ順の番号で表したもの。 -/
theorem JoinOf.ordered {ts : List Asn} {js : List (Joined Nat)} (h : JoinOf M x t s on ts.zipIdx js) : ∃ (ts' : List Asn) (ss : List Asn) (hits : List (List Bool)) (f : Nat → Nat),
    (ts'.zipIdx.map fun a => (a.1, f a.2)).Perm ts.zipIdx ∧ ts'.Perm ts ∧ Source M x s ss ∧ Hits M x on ts'.zipIdx ss hits ∧ js = (joined t.scan.head s.head ts'.zipIdx ss hits).map (·.relabel f) ∧
      ∀ i j, i < ts'.length → j < ts'.length → f i = f j → i = j := by
  obtain ⟨qs, ss, hits, h1, h2, h3, rfl⟩ := h
  obtain ⟨f, h4, h5, h6⟩ := renumber h1
  refine ⟨qs.map (·.1), ss, hits, f, h4 ▸ h1, h5, h2, hits_iff.2 h3, ?_, by simpa using h6⟩
  rw [← joined_map, ← h4]

/-- 意味: MERGE に許される、エラーでない結果。結合の結果の行ごとに、当てはまる句と書く行を並べたもの `zs` による。 -/
theorem merge_ok (ht : t.Sound) {rows : List (List Value)} : Dml.Ev M x t (.merge s on cs) (.ok rows) ↔
    ∃ ts ss hits, ∃ zs : List Act, Scan.Ev M x .empty t.scan (.ok ts) ∧ Core.InInt64 ts.length ∧ Source M x s ss ∧ Hits M x on ts.zipIdx ss hits ∧
      zs.map (·.1) = joined t.scan.head s.head ts.zipIdx ss hits ∧ (∀ z ∈ zs, z.Is M x cs) ∧ ¬ Clashing cs zs ∧ (∀ z ∈ zs, z.Fits t) ∧
      rows.Perm (((ts.zipIdx.filter fun q => spared zs q.2).map fun q => t.val q.1) ++ news zs) := by
  have hz : ∀ ts : List Asn, ts.zipIdx.map (·.1) = ts := fun ts => List.zipIdx_map_fst 0 ts
  have hold : ∀ {ts : List Asn} {zs : List Act} {old}, Scan.Ev M x .empty t.scan (.ok ts) →
      (Each (fun r v => r.vals t.ids = some v) ((ts.zipIdx.filter fun q => spared zs q.2).map (·.1)) old ↔
        old = (ts.zipIdx.filter fun q => spared zs q.2).map fun q => t.val q.1) := fun h1 =>
    each_fun fun q hq v => by
      have hm := List.fst_mem_of_mem_zipIdx (List.mem_filter.1 hq).1
      rw [ht.vals h1 hm]; simp [eq_comm]
  constructor
  · intro h
    generalize hd : Dml.merge s on cs = d at h
    generalize hr : Except.ok rows = r at h
    cases h with
    | merge h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      cases hd; cases hr
      obtain ⟨zs, rfl, rfl, rfl, h12⟩ := acts_of h6 h7
      rw [untouched_eq, hold h1] at h10
      rw [List.filterMap_map] at h9 h11
      subst h10
      exact ⟨_, _, _, zs, h1, h2, h3, by unfold Hits; rw [hz]; exact h4, h5, h12, fun h => h8 (clash_iff.2 h),
        fun z hm v hv => h9 v (List.mem_filterMap.2 ⟨z, hm, hv⟩), h11⟩
    | _ => first | (cases hr; done) | (cases hd; done)
  · rintro ⟨ts, ss, hits, zs, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    unfold Hits at h4
    rw [hz] at h4
    refine .merge (js := zs.map (·.1)) (ns := zs.map (·.2.1)) (ws := zs.map (·.2.2)) (old := _) h1 h2 h3 h4 h5 (each_maps fun z hz => (h6 z hz).1)
      (by rw [zip_maps]; exact each_maps fun z hz => (h6 z hz).2) (fun h => h7 (clash_iff.1 h)) ?_ (by rw [untouched_eq]; exact (hold h1).2 rfl) ?_
    · intro r hr
      rw [List.filterMap_map] at hr
      obtain ⟨z, hz, hv⟩ := List.mem_filterMap.1 hr
      exact h8 z hz r hv
    · rw [List.filterMap_map]; exact h9

/-- 意味: MERGE がエラーになりうるとき。 -/
theorem merge_err : (∃ e, Dml.Ev M x t (.merge s on cs) (.error e)) ↔ (∃ e, Scan.Ev M x .empty t.scan (.error e)) ∨
    ∃ ts, Scan.Ev M x .empty t.scan (.ok ts) ∧ (¬ Core.InInt64 ts.length ∨ ActsFail M x t s on cs ts.zipIdx ∨
      ∃ ss hits, ∃ zs : List Act, Source M x s ss ∧ Hits M x on ts.zipIdx ss hits ∧ zs.map (·.1) = joined t.scan.head s.head ts.zipIdx ss hits ∧
        (∀ z ∈ zs, z.Is M x cs) ∧ Many zs) := by
  have hz : ∀ ts : List Asn, ts.zipIdx.map (·.1) = ts := fun ts => List.zipIdx_map_fst 0 ts
  have hh : ∀ {ts ss hits}, Hits M x on ts.zipIdx ss hits ↔ Each (fun r bs => OnEach.Ev M x .empty (some on) r ss (.ok bs)) ts hits := by
    intro ts ss hits; unfold Hits; rw [hz]
  have hjo : ∀ {ts : List Asn} {ss hits js}, Source M x s ss → Each (fun r bs => OnEach.Ev M x .empty (some on) r ss (.ok bs)) ts hits →
      js = joined t.scan.head s.head ts.zipIdx ss hits → JoinOf M x t s on ts.zipIdx js := fun h1 h2 h3 => ⟨_, _, _, .refl _, h1, hh.2 h2, h3⟩
  have hch : ∀ {js : List (Joined Nat)} {ns : List Nat}, Each (fun j n => Chosen.Ev M x j.row (clausesFor j.side cs) (.ok n)) js ns →
      ∃ ps : List (Joined Nat × Nat), ps.map (·.1) = js ∧ ps.map (·.2) = ns ∧ ∀ p ∈ ps, Chosen.Ev M x p.1.row (clausesFor p.1.side cs) (.ok p.2) := by
    intro js ns h
    rw [← List.map_id js] at h
    obtain ⟨ps, h1, h2, h3⟩ := each_pairs.1 h
    exact ⟨ps, h1, h3.symm, h2⟩
  have hmem : ∀ {ts : List Asn} {r}, r ∈ ts → ∃ q ∈ ts.zipIdx, q.1 = r := fun {ts r} h => by
    rw [← hz ts] at h; obtain ⟨q, h1, h2⟩ := List.mem_map.1 h; exact ⟨q, h1, h2⟩
  constructor
  · rintro ⟨e, h⟩
    generalize hd : Dml.merge s on cs = d at h
    generalize hr : Except.error e = r at h
    cases h with
    | insert | insertErr | insertUnfit | update | updateCond | updateErr | updateEarly | updateBad | updateUnfit | delete | deleteCond | deleteBad | truncate => cases hd
    | merge => cases hr
    | scanErr _ h2 => exact .inl ⟨_, h2⟩
    | mergeMany h1 h2 => cases hd; exact .inr ⟨_, h1, .inl h2⟩
    | mergeSource h1 h2 => cases hd; exact .inr ⟨_, h1, .inr (.inl (.inl ⟨_, h2⟩))⟩
    | mergeOn h1 h2 h3 h4 =>
      cases hd
      obtain ⟨q, h5, rfl⟩ := hmem h3
      exact .inr ⟨_, h1, .inr (.inl (.inr (.inl ⟨_, h2, q, h5, _, h4⟩)))⟩
    | mergeCond h1 h2 h3 h4 h5 => cases hd; exact .inr ⟨_, h1, .inr (.inl (.inr (.inr (.inl ⟨_, hjo h2 h3 rfl, _, h4, .inl ⟨_, h5⟩⟩))))⟩
    | mergeCondEarly h1 h2 h3 h4 h5 h6 h7 =>
      cases hd; exact .inr ⟨_, h1, .inr (.inl (.inr (.inr (.inl ⟨_, hjo h2 h3 rfl, _, h4, .inr ⟨_, h5, _, _, h6, h7⟩⟩))))⟩
    | mergeErr h1 h2 h3 h4 h5 h6 h7 h8 =>
      cases hd
      obtain ⟨ps, rfl, rfl, h9⟩ := hch h5
      rw [zip_pairs] at h6
      exact .inr ⟨_, h1, .inr (.inl (.inr (.inr (.inr (.inl ⟨ps, hjo h2 h3 h4, h9, _, h6, .inl ⟨_, h7, _, h8⟩⟩)))))⟩
    | mergeEarly h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      cases hd
      obtain ⟨ps, rfl, rfl, h11⟩ := hch h5
      obtain ⟨p, h12, rfl⟩ := List.mem_map.1 h6
      exact .inr ⟨_, h1, .inr (.inl (.inr (.inr (.inr (.inl ⟨ps, hjo h2 h3 h4, h11, _, h12, .inr ⟨_, h7, _, h8, _, _, h9, h10⟩⟩)))))⟩
    | mergeUnfit h1 h2 h3 h4 h5 h6 h7 =>
      cases hd
      obtain ⟨zs, rfl, rfl, rfl, h8⟩ := acts_of h5 h6
      rcases h7 with ⟨h7, _⟩ | ⟨⟨r, h7, h9⟩, _⟩
      · exact .inr ⟨_, h1, .inr (.inr ⟨_, _, zs, h2, hh.2 h3, h4, h8, twice_iff.1 h7⟩)⟩
      · rw [List.filterMap_map] at h7
        obtain ⟨z, h10, h11⟩ := List.mem_filterMap.1 h7
        exact .inr ⟨_, h1, .inr (.inl (.inr (.inr (.inr (.inr ⟨zs, hjo h2 h3 h4, h8, z, h10, fun h => by rw [h r h11] at h9; cases h9⟩)))))⟩
  · rintro (⟨e, h⟩ | ⟨ts, h1, h | h | ⟨ss, hits, zs, h2, h3, h4, h5, h6⟩⟩)
    · exact ⟨e, .scanErr nofun h⟩
    · exact ⟨_, .mergeMany h1 h⟩
    · rcases h with ⟨e, h⟩ | ⟨ss, h2, q, hq, e, h⟩ | ⟨js, h2, j, hj, h⟩ | ⟨ps, h2, h3, p, hp, h⟩ | ⟨zs, h2, h3, z, hm, h⟩
      · exact ⟨e, .mergeSource h1 h⟩
      · exact ⟨e, .mergeOn h1 h2 (by rw [← hz ts]; exact List.mem_map_of_mem hq) h⟩
      · obtain ⟨ts', ss, hits, f, _, h4, h5, h6, rfl, _⟩ := h2.ordered
        obtain ⟨j, h7, rfl⟩ := List.mem_map.1 hj
        rcases h with ⟨e, h⟩ | ⟨c, hc, p, e, h8, h9⟩
        · exact ⟨e, .mergeCond (scan_perm h1 h4) h5 (hh.1 h6) h7 h⟩
        · exact ⟨e, .mergeCondEarly (scan_perm h1 h4) h5 (hh.1 h6) h7 hc h8 h9⟩
      · obtain ⟨ts', ss, hits, f, _, h4, h5, h6, h7, _⟩ := h2.ordered
        obtain ⟨ps, h8, rfl⟩ := unmap h7
        obtain ⟨p, h9, rfl⟩ := List.mem_map.1 hp
        have h10 : Each (fun (j : Joined Nat) n => Chosen.Ev M x j.row (clausesFor j.side cs) (.ok n)) (ps.map (·.1)) (ps.map (·.2)) :=
          each_maps fun q hq => h3 (q.1.relabel f, q.2) (List.mem_map.2 ⟨q, hq, rfl⟩)
        rcases h with ⟨es, hw, e, h⟩ | ⟨c, hc, a, ha, p', e, h11, h12⟩
        · exact ⟨e, .mergeErr (j := p.1) (n := p.2) (scan_perm h1 h4) h5 (hh.1 h6) h8 h10 (by rw [zip_pairs]; exact h9) hw h⟩
        · exact ⟨e, .mergeEarly (j := p.1) (scan_perm h1 h4) h5 (hh.1 h6) h8 h10 (List.mem_map_of_mem h9) hc ha h11 h12⟩
      · obtain ⟨ts', ss, hits, f, _, h4, h5, h6, h7, _⟩ := h2.ordered
        obtain ⟨zs, h8, rfl⟩ := unmap h7
        obtain ⟨z, h9, rfl⟩ := List.mem_map.1 hm
        refine ⟨.argument, .mergeUnfit (js := zs.map (·.1)) (ns := zs.map (·.2.1)) (ws := zs.map (·.2.2)) (scan_perm h1 h4) h5 (hh.1 h6) h8
          (each_maps fun q hq => (h3 _ (List.mem_map_of_mem hq)).1) (by rw [zip_maps]; exact each_maps fun q hq => (h3 _ (List.mem_map_of_mem hq)).2)
          (.inr ⟨?_, rfl⟩)⟩
        have h10 : ∃ v, z.2.2 = some v ∧ fitsAll t.limits v = false := by
          refine Classical.byContradiction fun hn => h fun v hv => ?_
          cases h11 : fitsAll t.limits v
          · exact absurd ⟨v, hv, h11⟩ hn
          · rfl
        obtain ⟨v, h11, h12⟩ := h10
        exact ⟨v, by rw [List.filterMap_map]; exact List.mem_filterMap.2 ⟨z, h9, h11⟩, h12⟩
    · exact ⟨.manyRows, .mergeUnfit (js := zs.map (·.1)) (ns := zs.map (·.2.1)) (ws := zs.map (·.2.2)) h1 h2 (hh.1 h3) h4 (each_maps fun z hz => (h5 z hz).1)
        (by rw [zip_maps]; exact each_maps fun z hz => (h5 z hz).2) (.inl ⟨twice_iff.2 h6, rfl⟩)⟩

/-! ## Other numbers, the same outcome -/

section
variable {f : Nat → Nat} {n : Nat}

/-- 意味: 番号だけを変えたもの。 -/
def Act.relabel (f : Nat → Nat) (z : Act) : Act := (z.1.relabel f, z.2)

theorem target_iff (hf : ∀ i j, i < n → j < n → f i = f j → i = j) {o : Option Nat} (ho : ∀ i, o = some i → i < n) {o' : Option Nat} (ho' : ∀ i, o' = some i → i < n) :
    o.map f = o'.map f ↔ o = o' := by
  constructor
  · intro h
    cases o with
    | none => cases o' with | none => rfl | some j => cases h
    | some i => cases o' with
      | none => cases h
      | some j => rw [hf i j (ho i rfl) (ho' j rfl) (Option.some.inj h)]
  · rintro rfl; rfl

variable (hf : ∀ i j, i < n → j < n → f i = f j → i = j) {zs : List Act} (hz : ∀ z ∈ zs, ∀ i, z.1.target = some i → i < n)
include hf hz

theorem many_relabel : Many (zs.map (Act.relabel f)) ↔ Many zs := by
  have hl : ∀ z ∈ zs, ((zs.map (Act.relabel f)).filter fun z' => decide (z'.1.target = z.1.target.map f)).length = (zs.filter fun z' => decide (z'.1.target = z.1.target)).length := by
    intro z hm
    rw [List.filter_map, List.length_map]
    congr 1
    exact List.filter_congr fun z' hm' => decide_eq_decide.2 (target_iff hf (hz z' hm') (hz z hm))
  constructor
  · rintro ⟨z', hm', h1, h2, h3⟩
    obtain ⟨z, hm, rfl⟩ := List.mem_map.1 hm'
    exact ⟨z, hm, h1, by simpa [Act.relabel, Joined.relabel] using h2, by rw [← hl z hm]; exact h3⟩
  · rintro ⟨z, hm, h1, h2, h3⟩
    exact ⟨_, List.mem_map_of_mem hm, h1, by simpa [Act.relabel, Joined.relabel] using h2, by rw [← hl z hm] at h3; exact h3⟩

theorem clash_relabel : Clashing cs (zs.map (Act.relabel f)) ↔ Clashing cs zs := by
  have hl : ∀ z ∈ zs, ((zs.map (Act.relabel f)).filter fun z' => decide (z'.1.target = z.1.target.map f) && decide (z'.2.1 ≠ 0)).length =
      (zs.filter fun z' => decide (z'.1.target = z.1.target) && decide (z'.2.1 ≠ 0)).length := by
    intro z hm
    rw [List.filter_map, List.length_map]
    congr 1
    exact List.filter_congr fun z' hm' => congrArg (· && decide (z'.2.1 ≠ 0)) (decide_eq_decide.2 (target_iff hf (hz z' hm') (hz z hm)))
  constructor
  · rintro ⟨z', hm', h1, h2, h3⟩
    obtain ⟨z, hm, rfl⟩ := List.mem_map.1 hm'
    exact ⟨z, hm, h1, by simpa [Act.relabel, Joined.relabel] using h2, by rw [← hl z hm]; exact h3⟩
  · rintro ⟨z, hm, h1, h2, h3⟩
    exact ⟨_, List.mem_map_of_mem hm, h1, by simpa [Act.relabel, Joined.relabel] using h2, by rw [← hl z hm] at h3; exact h3⟩

theorem spared_relabel {i : Nat} (hi : i < n) : spared (zs.map (Act.relabel f)) (f i) = spared zs i := by
  unfold spared
  rw [List.any_map]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, Function.comp, Bool.and_eq_true, decide_eq_true_eq]
  refine exists_congr fun z => and_congr_right fun hm => and_congr_left fun _ => ?_
  exact target_iff hf (hz z hm) (o' := some i) fun j hj => Option.some.inj hj ▸ hi

end

theorem news_relabel {f : Nat → Nat} {zs : List Act} : news (zs.map (Act.relabel f)) = news zs := by unfold news; rw [List.filterMap_map]; rfl

/-! ## Results that are written -/

variable {ts : List SqlType} {E : Except Err (List (List Value)) → Prop}

theorem put_ok {rows : List (List Value)} : Put ts E (.ok rows) ↔ ∃ res, E (.ok res) ∧ writeAll ts res = some rows := by
  constructor
  · rintro ⟨res, h, h1⟩
    cases res with
    | error => cases h1
    | ok res =>
      refine ⟨res, h, ?_⟩
      change _ = stored ts res at h1
      unfold stored at h1
      split at h1
      · rename_i h2; cases h1; exact h2
      · cases h1
  · rintro ⟨res, h, h1⟩
    refine ⟨_, h, ?_⟩
    show _ = stored ts res
    unfold stored; rw [h1]

theorem put_err : (∃ e, Put ts E (.error e)) ↔ (∃ e, E (.error e)) ∨ ∃ res, E (.ok res) ∧ writeAll ts res = none := by
  constructor
  · rintro ⟨e, res, h, h1⟩
    cases res with
    | error e => exact .inl ⟨e, h⟩
    | ok res =>
      refine .inr ⟨res, h, ?_⟩
      change _ = stored ts res at h1
      unfold stored at h1
      split at h1
      · cases h1
      · rename_i h2; exact h2
  · rintro (⟨e, h⟩ | ⟨res, h, h1⟩)
    · exact ⟨e, _, h, rfl⟩
    · refine ⟨.nullElement, _, h, ?_⟩
      show _ = stored ts res
      unfold stored; rw [h1]

theorem Alike.put {E F : Except Err (List (List Value)) → Prop} (h : Alike E F) : Alike (Put ts E) (Put ts F) :=
  ⟨fun a => by simp only [put_ok, h.1], by simp only [put_err, h.1, h.2]⟩

theorem stmtOf_types {cs : List Col} {s : Scan} : (stmtOf cs s).types = cs.filterMap (·.type.sql?) := by
  simp only [Stmt.types, stmtOf, List.filterMap_map]; rfl

theorem allKept_types : ∀ {cs : List Col}, AllKept cs → (cs.filterMap (·.type.sql?)).length = cs.length
  | [], _ => rfl
  | c :: cs, h => by
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (h c List.mem_cons_self)
    rw [List.filterMap_cons, hu]
    simpa using allKept_types fun c hc => h c (List.mem_cons_of_mem _ hc)

theorem fresh_types {b : ColId} {cs : List Col} : (fresh b cs).filterMap (·.type.sql?) = cs.filterMap (·.type.sql?) := by
  unfold fresh
  rw [List.filterMap_map]
  have : ((fun c : Col => c.type.sql?) ∘ fun c : Col × Nat => new (b + c.2) c.1.name c.1.type) = (fun c : Col => c.type.sql?) ∘ (·.1) := rfl
  rw [this, ← List.filterMap_map, List.zipIdx_map_fst]

end Flowtract.GoogleSql.Tree
