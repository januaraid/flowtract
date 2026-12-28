import Flowtract.GoogleSql.Tree.Script.Keyed

/-!
# Flowtract.GoogleSql.Tree.Script.SwapParts — a MERGE that replaces the rows of some partitions

`insert_overwrite` of dbt and `INSERT_OVERWRITE` of Dataform send a MERGE with ON FALSE: WHEN NOT MATCHED BY SOURCE AND a condition THEN DELETE, WHEN NOT
MATCHED THEN INSERT. What it leaves: the rows for which the condition is not TRUE, and every row of the source.
-/

namespace Flowtract.GoogleSql.Tree

open Core Build

variable {M : Meaning} {x : Ctx} {t : Target} {s : Scan} {on c : Expr} {i : List Expr}

private theorem swap_target {r : Asn} {n : Nat} {v : Option (List Value)}
    (h : Chosen.Ev M x r (clausesFor .target [⟨.target, c, none⟩, ⟨.source, yes, some i⟩]) (.ok n) ∧ Wrote M x [⟨.target, c, none⟩, ⟨.source, yes, some i⟩] r n v) :
    v = none ∧ ∃ w, Expr.Ev M x .empty r c (.ok w) ∧ (n ≠ 0 ↔ w = some (.bool true)) := by
  obtain ⟨h1, h2⟩ := h
  have h1 : Chosen.Ev M x r [(1, ⟨.target, c, none⟩)] (.ok n) := h1
  cases h1 with
  | hit h3 => exact ⟨h2, _, h3, by simp⟩
  | miss h3 h4 h5 => cases h5; exact ⟨h2, _, h3, by simp [h4]⟩

private theorem swap_source {r : Asn} {n : Nat} {v : Option (List Value)}
    (h : Chosen.Ev M x r (clausesFor .source [⟨.target, c, none⟩, ⟨.source, yes, some i⟩]) (.ok n) ∧ Wrote M x [⟨.target, c, none⟩, ⟨.source, yes, some i⟩] r n v) :
    ∃ w, v = some w ∧ Exprs.Ev M x .empty r i (.ok w) := by
  obtain ⟨h1, h2⟩ := h
  have h1 : Chosen.Ev M x r [(2, ⟨.source, yes, some i⟩)] (.ok n) := h1
  cases h1 with
  | hit _ => exact h2
  | miss h3 h4 _ => cases yes_only h3; exact absurd rfl h4

private theorem swap_news {e : Head} : ∀ {ss : List Asn} {zs : List Act}, zs.map (·.1) = ss.map (fun b => (⟨none, .source, (nullRow e).with b⟩ : Joined Nat)) →
    (∀ z ∈ zs, z.Is M x [⟨.target, c, none⟩, ⟨.source, yes, some i⟩]) → Each (fun b v => Exprs.Ev M x .empty ((nullRow e).with b) i (.ok v)) ss (news zs)
  | [], [], _, _ => trivial
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | b :: ss, (j, n, v) :: zs, h, hi => by
    obtain ⟨h1, h2⟩ := List.cons.inj h
    have h1 : j = ⟨none, .source, (nullRow e).with b⟩ := h1
    subst h1
    obtain ⟨w, hw, h3⟩ := swap_source (hi _ List.mem_cons_self)
    have hw : v = some w := hw
    subst hw
    exact ⟨h3, swap_news h2 fun z hz => hi z (List.mem_cons_of_mem _ hz)⟩

/-- The rows of the table, by the numbers of the clauses: a row is spared if none applies. -/
private theorem swap_kept {e : Head} {α : Type} {f : Asn → α} : ∀ {ts : List Asn} {k : Nat} {zs : List Act},
    zs.map (·.1) = (ts.zipIdx k).map (fun q => (⟨some q.2, .target, q.1.with (nullRow e)⟩ : Joined Nat)) →
    (∀ z ∈ zs, z.Is M x [⟨.target, c, none⟩, ⟨.source, yes, some i⟩]) →
    ∃ vs, Each (fun r v => Expr.Ev M x .empty (r.with (nullRow e)) c (.ok v)) ts vs ∧
      ((ts.zipIdx k).filter fun q => spared zs q.2).map (fun q => f q.1) = ((ts.zip vs).filter (·.2 ≠ some (.bool true))).map fun q => f q.1
  | [], _, _, _, _ => ⟨[], trivial, rfl⟩
  | _ :: _, _, [], h, _ => by cases h
  | r :: ts, k, (j, n, w) :: zs, h, hi => by
    rw [List.zipIdx_cons, List.map_cons, List.map_cons] at h
    obtain ⟨h1, h2⟩ := List.cons.inj h
    have h1 : j = ⟨some k, .target, r.with (nullRow e)⟩ := h1
    subst h1
    obtain ⟨-, v, h3, h4⟩ := swap_target (hi _ List.mem_cons_self)
    obtain ⟨vs, h5, h6⟩ := swap_kept (f := f) h2 fun z hz => hi z (List.mem_cons_of_mem _ hz)
    have later : ∀ z ∈ zs, ∃ m, k + 1 ≤ m ∧ z.1.target = some m := fun z hz => by
      have h7 : z.1 ∈ zs.map (·.1) := List.mem_map_of_mem hz
      rw [h2] at h7
      obtain ⟨q, h8, h9⟩ := List.mem_map.1 h7
      exact ⟨q.2, List.le_snd_of_mem_zipIdx h8, by rw [← h9]⟩
    have own : spared ((⟨some k, .target, r.with (nullRow e)⟩, n, w) :: zs) k = !decide (n ≠ 0) := by
      have h0 : (zs.any fun z => decide (z.1.target = some k) && decide (z.2.1 ≠ 0)) = false := List.any_eq_false.2 fun z hz h1 => by
        obtain ⟨m, h8, h9⟩ := later z hz
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        have := Option.some.inj (h9.symm.trans h1.1)
        omega
      unfold spared
      rw [List.any_cons, h0]; simp
    have rest : ((ts.zipIdx (k + 1)).filter fun q => spared ((⟨some k, .target, r.with (nullRow e)⟩, n, w) :: zs) q.2) =
        (ts.zipIdx (k + 1)).filter fun q => spared zs q.2 := List.filter_congr fun q hq => by
      have h8 := List.le_snd_of_mem_zipIdx hq
      have h9 : k ≠ q.2 := by omega
      unfold spared
      rw [List.any_cons]; simp [h9]
    refine ⟨v :: vs, ⟨h3, h5⟩, ?_⟩
    rw [List.zipIdx_cons, List.filter_cons, List.zip_cons_cons, List.filter_cons, rest]
    show (if spared _ k = true then _ else _ : List (Asn × Nat)).map _ = _
    rw [own]
    by_cases hv : v = some (.bool true)
    · have hn := h4.2 hv
      simpa [hn, hv] using h6
    · have hn : n = 0 := Decidable.byContradiction fun hn => hv (h4.1 hn)
      simpa [hn, hv] using h6

/-- 題名: 条件が FALSE で、ソースに無い行の削除と、ソースの行の挿入だけを持つ MERGE の後の行は、削除の条件が TRUE にならない前の行に、ソースの行を 1 つずつ加えたものである

dbt の `insert_overwrite` と `microbatch`、Dataform の `INSERT_OVERWRITE` が送る文の形である。削除の条件が NULL になる行は残る。

述べていないこと: ツールの送る文への解析器の答えが、この形であること。この MERGE がエラーになりうる場合。

変数:
* `t` — 書くテーブル
* `s` — ソースの走査
* `on` — 行を対応させる条件。どの行でも FALSE
* `c` — 削除の条件。例: 行の日が、置き換える日の一覧にあること
* `i` — 加える行の値の式
* `rows` — 後の行
* `ts` — テーブルの前の行
* `vs` — 前の行ごとの、削除の条件の値
* `ss` — ソースの行
* `new` — 加える行 -/
theorem merge_replaces (ht : t.Sound) (hf : ∀ r, Is M x .empty r on (some (.bool false))) {rows : List (List Value)}
    (h : Dml.Ev M x t (.merge s on [⟨.target, c, none⟩, ⟨.source, yes, some i⟩]) (.ok rows)) : ∃ ts vs ss new,
      Scan.Ev M x .empty t.scan (.ok ts) ∧ Each (fun r v => Expr.Ev M x .empty (r.with (nullRow s.head)) c (.ok v)) ts vs ∧ Source M x s ss ∧
      Each (fun b v => Exprs.Ev M x .empty ((nullRow t.scan.head).with b) i (.ok v)) ss new ∧
      rows.Perm ((((ts.zip vs).filter (·.2 ≠ some (.bool true))).map fun q => t.val q.1) ++ new) := by
  have hz : ∀ ts : List Asn, ts.zipIdx.map (·.1) = ts := fun ts => List.zipIdx_map_fst 0 ts
  obtain ⟨ts, ss, hits, zs, h1, -, h3, h4, h5, h6, -, -, h9⟩ := (merge_ok ht).1 h
  have h4 : Each (fun r bs => OnEach.Ev M x .empty (some on) r ss (.ok bs)) ts hits := by
    unfold Hits at h4; rw [hz] at h4; exact h4
  obtain rfl : hits = ts.map fun _ => ss.map fun _ => false := each_eq.1 (each_imp (fun _ _ _ _ h => (hits_none hf).1 h) h4)
  rw [joined_none] at h5
  obtain ⟨z1, z2, rfl, h10, h11⟩ := List.map_eq_append_iff.1 h5
  have left : ∀ z ∈ z1, z.2.2 = none := fun z hm => by
    have h7 : z.1 ∈ z1.map (·.1) := List.mem_map_of_mem hm
    rw [h10] at h7
    obtain ⟨q, -, hq⟩ := List.mem_map.1 h7
    have h12 := h6 z (List.mem_append_left _ hm)
    unfold Act.Is at h12
    rw [← hq] at h12
    exact (swap_target h12).1
  have right : ∀ z ∈ z2, z.1.target = none := fun z hm => by
    have h7 : z.1 ∈ z2.map (·.1) := List.mem_map_of_mem hm
    rw [h11] at h7
    obtain ⟨b, -, hb⟩ := List.mem_map.1 h7
    rw [← hb]
  have e1 : z1.filterMap (·.2.2) = [] := List.filterMap_eq_nil_iff.2 left
  have e2 : news (z1 ++ z2) = news z2 := by unfold news; rw [List.filterMap_append, e1, List.nil_append]
  have e3 : ∀ k, spared (z1 ++ z2) k = spared z1 k := fun k => by
    have h0 : (z2.any fun z => decide (z.1.target = some k) && decide (z.2.1 ≠ 0)) = false := List.any_eq_false.2 fun z hz => by simp [right z hz]
    unfold spared
    rw [List.any_append, h0, Bool.or_false]
  obtain ⟨vs, h12, h13⟩ := swap_kept (f := t.val) h10 fun z hm => h6 z (List.mem_append_left _ hm)
  refine ⟨ts, vs, ss, news z2, h1, h12, h3, swap_news h11 fun z hm => h6 z (List.mem_append_right _ hm), ?_⟩
  rw [e2] at h9
  simp only [e3] at h9
  rw [h13] at h9
  exact h9

end Flowtract.GoogleSql.Tree
