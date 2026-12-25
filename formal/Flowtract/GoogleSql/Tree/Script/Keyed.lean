import Flowtract.GoogleSql.Core.Equal
import Flowtract.GoogleSql.Tree.Script.Fit
import Flowtract.GoogleSql.Tree.Script.Updates

/-!
# Flowtract.GoogleSql.Tree.Script.Keyed — a MERGE by key, and a MERGE that only inserts

What `merge_upserts` says for any condition, for a condition that says no more than that the key columns are equal (`merge_by_key`). Dataform
writes it for `uniqueKey`, dbt for a `unique_key` written as a list. For a `unique_key` written as a string dbt may also match NULL with NULL,
which no artifact records; that condition is no such condition (`IsKeyOn` is false), and only `merge_upserts` applies. From `merge_by_key`:
a NULL key matches nothing (`null_key_no_match`), the key stays unique if neither the table nor the source repeats one
(`merge_keeps_key`), and the number of rows (`merge_row_count`). `on_keys` says which written conditions are such a condition.
`merge_appends` is the MERGE dbt sends without a key: ON FALSE, with an INSERT only.

A further condition in ON (a filter of partitions) is no comparison of the key only. A row with the same key can then be inserted beside
the old one, and nothing here applies.
-/

namespace Flowtract.GoogleSql.Tree

open Core Build

variable {M : Meaning} {x : Ctx} {t : Target} {s : Scan} {on : Expr} {u i : List Expr} {ks : List (ColId × ColId)}

/-! ## Keys -/

/-- 意味: 2 つの列の値が、どちらもあり、SQL の `=` で TRUE になること。NULL は、何とも等しくない。 -/
def KeyEqual (a b : Option Value) : Prop := ∃ v w, a = some v ∧ b = some w ∧ Core.equal? v w = some true

/-- 意味: 行 `r` と行 `b` のキーが一致するかどうか。`ks` は、比べる列の組（`r` の列と `b` の列）。どの組の値も、SQL の `=` で TRUE になるときに
限って一致する。どれかの値が NULL なら、一致しない。 -/
def keysAgree (ks : List (ColId × ColId)) (r b : Asn) : Bool := ks.all fun k => match r k.1, b k.2 with
  | some v, some w => Core.equal? v w == some true
  | _, _ => false

/-- 意味: 行の並びの中に、列 `is` のキーが一致する 2 行が無いこと。キーに NULL を含む行は、どの行とも一致しないので、何行あってもよい。 -/
def KeyUnique (is : List ColId) (rows : List Asn) : Prop := rows.Pairwise fun r r' => keysAgree (is.map fun i => (i, i)) r r' = false

/-- 意味: 条件 `on` が、エラーにならないときは、キーの列の組 `ks` がどれも等しい行で、かつその行に限って TRUE になること。 -/
def MatchesKey (M : Meaning) (x : Ctx) (on : Expr) (ks : List (ColId × ColId)) : Prop :=
  ∀ (r : Asn) (v : Value), Expr.Ev M x .empty r on (.ok v) → (v = some (.bool true) ↔ keysAgree ks r r = true)

/-- 意味: キーの列の組の、1 つ目の列がソースの列でなく、2 つ目の列がテーブルの列でないこと。 -/
def KeySides (t : Target) (s : Scan) (ks : List (ColId × ColId)) : Prop := ∀ k ∈ ks, k.1 ∉ s.head.ids ∧ k.2 ∉ t.ids

/-- 意味: MERGE の句が、キーの列を書き換えないこと。更新の句は、キーの列に、その列かソースの対応する列をそのまま書く。追加の句は、
ソースの対応する列をそのまま書く。 -/
structure KeyClauses (t : Target) (ks : List (ColId × ColId)) (u i : List Expr) : Prop where
  updated : ∀ k ∈ ks, ∃ c : Col, (c.id = k.1 ∨ c.id = k.2) ∧ (k.1, Expr.col c false) ∈ t.ids.zip u
  inserted : ∀ k ∈ ks, ∃ c : Col, c.id = k.2 ∧ (k.1, Expr.col c false) ∈ t.ids.zip i

theorem KeyEqual.symm {a b : Option Value} (h : KeyEqual a b) : KeyEqual b a := by
  obtain ⟨v, w, h1, h2, h3⟩ := h
  exact ⟨w, v, h2, h1, Core.equal?_symm h3⟩

theorem KeyEqual.trans {a b c : Option Value} (h : KeyEqual a b) (h' : KeyEqual b c) : KeyEqual a c := by
  obtain ⟨v, w, h1, h2, h3⟩ := h
  obtain ⟨w', z, h4, h5, h6⟩ := h'
  obtain rfl : w = w' := Option.some.inj (h2.symm.trans h4)
  exact ⟨v, z, h1, h5, Core.equal?_trans h3 h6⟩

theorem keyEqual_some {a b : Value} : KeyEqual (some a) (some b) ↔ Core.equal? a b = some true := by
  constructor
  · rintro ⟨v, w, h1, h2, h3⟩; cases h1; cases h2; exact h3
  · exact fun h => ⟨a, b, rfl, rfl, h⟩

/-- A value that is the old one or equal to it can take its place. -/
theorem KeyEqual.of_kept {a b c : Option Value} (h : b = a ∨ KeyEqual a b) (h' : KeyEqual b c) : KeyEqual a c := by
  rcases h with rfl | h
  · exact h'
  · exact h.trans h'

theorem agree_iff {r b : Asn} : keysAgree ks r b = true ↔ ∀ k ∈ ks, KeyEqual (r k.1) (b k.2) := by
  unfold keysAgree KeyEqual
  rw [List.all_eq_true]
  refine forall_congr' fun k => forall_congr' fun _ => ?_
  cases r k.1 <;> cases b k.2 <;> simp

theorem unique_iff {f : ColId × ColId → ColId} {rows : List Asn} :
    KeyUnique (ks.map f) rows ↔ rows.Pairwise fun r r' => ¬ ∀ k ∈ ks, KeyEqual (r (f k)) (r' (f k)) := by
  have own : ∀ r r' : Asn, keysAgree ((ks.map f).map fun i => (i, i)) r r' = true ↔ ∀ k ∈ ks, KeyEqual (r (f k)) (r' (f k)) := fun r r' =>
    agree_iff.trans (List.forall_mem_map.trans List.forall_mem_map)
  have p : ∀ r r' : Asn, keysAgree ((ks.map f).map fun i => (i, i)) r r' = false ↔ ¬ ∀ k ∈ ks, KeyEqual (r (f k)) (r' (f k)) := fun r r' => by
    rw [← own, Bool.not_eq_true]
  exact ⟨fun h => List.Pairwise.imp (fun {a b} h => (p a b).1 h) h, fun h => List.Pairwise.imp (fun {a b} h => (p a b).2 h) h⟩

/-- On a row of the join, the columns of the table come from the row of the table and the others from the source row. -/
theorem agree_with {r b : Asn} (h : ∀ k ∈ ks, b k.1 = none ∧ r k.2 = none) : keysAgree ks (r.with b) (r.with b) = keysAgree ks r b := by
  rw [Bool.eq_iff_iff, agree_iff, agree_iff]
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  obtain ⟨h1, h2⟩ := h k hk
  rw [show (r.with b) k.1 = r k.1 by simp [Asn.with, h1], show (r.with b) k.2 = b k.2 by simp [Asn.with, h2]]

theorem sides_none (ht : t.Sound) (hs : KeySides t s ks) {ts ss : List Asn} (h1 : Scan.Ev M x .empty t.scan (.ok ts)) (h2 : Source M x s ss) :
    ∀ r ∈ ts, ∀ b ∈ ss, ∀ k ∈ ks, b k.1 = none ∧ r k.2 = none := by
  intro r hr b hb k hk
  obtain ⟨v, -, hv⟩ := ht.rows h1 r hr
  obtain ⟨l, -, rfl⟩ := h2
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hb
  rw [hv]
  exact ⟨ite_eq_right (hs k hk).1, of_absent (hs k hk).2⟩

/-! ## The matches -/

theorem hits_key (hon : MatchesKey M x on ks) {r : Asn} : ∀ {ss : List Asn} {bs : List Bool}, (∀ b ∈ ss, ∀ k ∈ ks, b k.1 = none ∧ r k.2 = none) →
    OnEach.Ev M x .empty (some on) r ss (.ok bs) → bs = ss.map (keysAgree ks r)
  | [], _, _, h => by cases h; rfl
  | b :: ss, _, hs, h => by
    cases h with
    | cons h1 h2 =>
      rw [List.map_cons, ← hits_key hon (fun c hc => hs c (List.mem_cons_of_mem _ hc)) h2]
      congr 1
      rw [Bool.eq_iff_iff, decide_eq_true_iff, hon _ _ h1, agree_with (hs b List.mem_cons_self)]

theorem hits_all (ht : t.Sound) (hs : KeySides t s ks) (hon : MatchesKey M x on ks) {ts ss : List Asn} {hits : List (List Bool)}
    (h1 : Scan.Ev M x .empty t.scan (.ok ts)) (h2 : Source M x s ss)
    (h : Each (fun r bs => OnEach.Ev M x .empty (some on) r ss (.ok bs)) ts hits) : hits = ts.map fun r => ss.map (keysAgree ks r) :=
  each_eq.1 (each_imp (fun r hr _ _ h' => hits_key hon (fun b hb => sides_none ht hs h1 h2 r hr b hb) h') h)

theorem unmatched_key {ts ss : List Asn} {f : Asn → Asn → Bool} :
    unmatched ss (ts.map fun r => ss.map (f r)) = ss.filter fun b => !ts.any fun r => f r b := by
  have h : ∀ b ∈ ss.zipIdx, ((ts.map fun r => ss.map (f r)).all fun bs => bs[b.2]? != some true) = ((fun b => !ts.any fun r => f r b) ∘ Prod.fst) b := by
    intro b hb
    have hb : ss[b.2]? = some b.1 := List.mem_zipIdx_iff_getElem?.1 hb
    have h1 : ∀ r, ((ss.map (f r))[b.2]? != some true) = !f r b.1 := fun r => by
      rw [List.getElem?_map, hb]
      show (some (f r b.1) != some true) = !f r b.1
      cases f r b.1 <;> rfl
    show _ = !ts.any fun r => f r b.1
    rw [List.not_any_eq_all_not, List.all_map]
    exact congrArg ts.all (funext h1)
  exact (congrArg (List.map (·.1)) (List.filter_congr h)).trans
    ((List.filter_map (f := Prod.fst) (p := fun b => !ts.any fun r => f r b) (l := ss.zipIdx)).symm.trans
      (congrArg (List.filter fun b => !ts.any fun r => f r b) (List.zipIdx_map_fst 0 ss)))

theorem each_over {β : Type} {R : Asn → List Bool → β → Prop} {f : Asn → List Bool} : ∀ {ts : List Asn} {n : Nat} {m : List β},
    Each (fun (a : (Asn × Nat) × List Bool) v => R a.1.1 a.2 v) ((ts.zipIdx n).zip (ts.map f)) m → Each (fun r v => R r (f r) v) ts m
  | [], _, [], _ => trivial
  | [], _, _ :: _, h => False.elim h
  | _ :: _, _, [], h => False.elim h
  | r :: ts, n, v :: m, h => by
    have h : R r (f r) v ∧ Each (fun (a : (Asn × Nat) × List Bool) v => R a.1.1 a.2 v) ((ts.zipIdx (n + 1)).zip (ts.map f)) m := h
    exact ⟨h.1, each_over h.2⟩

theorem zip_filter {g : Asn → Bool} : ∀ {ss : List Asn}, ((ss.zip (ss.map g)).filter (·.2)).map (·.1) = ss.filter g
  | [] => rfl
  | b :: ss => by
    have ih := zip_filter (g := g) (ss := ss)
    show (((b, g b) :: ss.zip (ss.map g)).filter (·.2)).map (·.1) = (b :: ss).filter g
    rw [List.filter_cons (p := g)]
    cases h : g b with
    | false => exact ih
    | true => exact congrArg (b :: ·) ih

/-! ## The values the clauses write -/

/-- A clause that writes a column as it is puts the value of that column. -/
theorem written_value {o r : Asn} : ∀ {is : List ColId} {es : List Expr} {vs : List Value}, is.Nodup → ∀ {j : ColId} {c : Col},
    (j, Expr.col c false) ∈ is.zip es → Exprs.Ev M x o r es (.ok vs) → Asn.of is vs j = r c.id
  | [], _, _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, h, _ => by simp at h
  | l :: is, e :: es, _, hn, j, c, h, hv => by
    cases hv with
    | cons h1 h2 =>
      rcases List.mem_cons.1 h with h | h
      · cases h
        cases h1 with
        | col h1 => simp [Asn.of, h1]
      · have hi : j ≠ l := fun e => (List.nodup_cons.1 hn).1 (e ▸ (List.of_mem_zip h).1)
        simp only [Asn.of, ite_eq_right hi]
        exact written_value (List.nodup_cons.1 hn).2 h h2

theorem upserted_key (ht : t.Sound) (hu : ∀ k ∈ ks, ∃ c : Col, (c.id = k.1 ∨ c.id = k.2) ∧ (k.1, Expr.col c false) ∈ t.ids.zip u)
    {ss : List Asn} {r : Asn} {v : List Value} (hr : ∃ w, r.vals t.ids = some w ∧ r = .of t.ids w)
    (hs : ∀ b ∈ ss, ∀ k ∈ ks, b k.1 = none ∧ r k.2 = none) (h : Upserted M x t ss u r (ss.map (keysAgree ks r)) v) :
    ∀ k ∈ ks, Asn.of t.ids v k.1 = r k.1 ∨ KeyEqual (r k.1) (Asn.of t.ids v k.1) := by
  intro k hk
  unfold Upserted at h
  rw [zip_filter] at h
  match hf : ss.filter (keysAgree ks r) with
  | [] =>
    rw [hf] at h
    obtain ⟨w, h1, h2⟩ := hr
    obtain rfl : w = v := Option.some.inj (h1.symm.trans h)
    exact .inl (congrFun h2 k.1).symm
  | _ :: _ :: _ => rw [hf] at h; exact h.elim
  | [b] =>
    rw [hf] at h
    have hb : b ∈ ss.filter (keysAgree ks r) := by rw [hf]; exact List.mem_cons_self
    obtain ⟨hb, hm⟩ := List.mem_filter.1 hb
    obtain ⟨h1, h2⟩ := hs b hb k hk
    obtain ⟨c, hc, hz⟩ := hu k hk
    have hv : Asn.of t.ids v k.1 = (r.with b) c.id := written_value ht.nodup hz h
    rcases hc with hc | hc
    · left
      rw [hv, hc]
      simp [Asn.with, h1]
    · right
      rw [hv, hc, show (r.with b) k.2 = b k.2 by simp [Asn.with, h2]]
      exact agree_iff.1 hm k hk

theorem each_pairwise {α β : Type} {R : α → β → Prop} {P : α → α → Prop} {Q : β → β → Prop}
    (h : ∀ a a' b b', R a b → R a' b' → P a a' → Q b b') : ∀ {l : List α} {m : List β}, Each R l m → l.Pairwise P → m.Pairwise Q
  | [], [], _, _ => .nil
  | [], _ :: _, h', _ => False.elim h'
  | _ :: _, [], h', _ => False.elim h'
  | a :: l, b :: m, h', hp => by
    have h' : R a b ∧ Each R l m := h'
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hp
    refine List.pairwise_cons.2 ⟨fun b' hb => ?_, each_pairwise h h'.2 h2⟩
    obtain ⟨a', ha, hr⟩ := each_left h'.2 b' hb
    exact h a a' b b' h'.1 hr (h1 a' ha)

/-! ## The MERGE by key -/

/-- 題名: キーで対応させる MERGE の後の行は、キーの一致する行を更新し、キーの一致する行が無いソースの行を加えたものである

変数:
* `s` — ソースの走査
* `on` — 行を対応させる条件
* `ks` — キーの列の組（テーブルの列とソースの列）
* `u` — 更新した行の値の式
* `i` — 加える行の値の式
* `rows` — 後の行
* `ts` — テーブルの前の行
* `ss` — ソースの行
* `kept` — 前からある行の、後の値
* `added` — 加える行 -/
theorem merge_by_key (ht : t.Sound) (hs : KeySides t s ks) (hon : MatchesKey M x on ks) {rows : List (List Value)}
    (h : Dml.Ev M x t (.merge s on (upsert u i)) (.ok rows)) : ∃ ts ss kept added,
      Scan.Ev M x .empty t.scan (.ok ts) ∧ Source M x s ss ∧ Each (fun r v => Upserted M x t ss u r (ss.map (keysAgree ks r)) v) ts kept ∧
      Each (fun b v => Exprs.Ev M x .empty ((nullRow t.scan.head).with b) i (.ok v)) (ss.filter fun b => !ts.any fun r => keysAgree ks r b) added ∧
      rows.Perm (kept ++ added) := by
  obtain ⟨ts, ss, hits, kept, added, h1, -, h2, h3, h4, h5, -, -, h6⟩ := (merge_upserts ht).1 h
  obtain rfl := hits_all ht hs hon h1 h2 h3
  rw [unmatched_key (f := keysAgree ks)] at h5
  exact ⟨ts, ss, kept, added, h1, h2, each_over (R := fun r bs v => Upserted M x t ss u r bs v) (f := fun r => ss.map (keysAgree ks r)) h4, h5, h6⟩

/-- 題名: キーで対応させる MERGE は、前のテーブルにもソースにもキーの重複が無ければ、キーの一意性を保つ

どちらの仮定も必要で、Flowtract が補うことはない。前のテーブルについての仮定は、仕様に明示した前提として書く。キーに NULL を含む行は、どの行とも
一致しないので、一意性は、どの値も NULL でないキーについてのものである。

変数:
* `s` — ソースの走査
* `on` — 行を対応させる条件
* `ks` — キーの列の組（テーブルの列とソースの列）
* `u` — 更新した行の値の式
* `i` — 加える行の値の式
* `rows` — 後の行
* `ts` — テーブルの前の行
* `ss` — ソースの行 -/
theorem merge_keeps_key (ht : t.Sound) (hs : KeySides t s ks) (hon : MatchesKey M x on ks) (hc : KeyClauses t ks u i)
    (old : ∀ ts, Scan.Ev M x .empty t.scan (.ok ts) → KeyUnique (ks.map (·.1)) ts) (new : ∀ ss, Source M x s ss → KeyUnique (ks.map (·.2)) ss)
    {rows : List (List Value)} (h : Dml.Ev M x t (.merge s on (upsert u i)) (.ok rows)) :
    KeyUnique (ks.map (·.1)) (rows.map (Asn.of t.ids)) := by
  obtain ⟨ts, ss, kept, added, h1, h2, h3, h4, h5⟩ := merge_by_key ht hs hon h
  have side := sides_none ht hs h1 h2
  have K : Each (fun (r : Asn) (v : List Value) => ∀ k ∈ ks, Asn.of t.ids v k.1 = r k.1 ∨ KeyEqual (r k.1) (Asn.of t.ids v k.1)) ts kept :=
    each_imp (fun r hr v _ hv => upserted_key ht hc.updated (ht.rows h1 r hr) (side r hr) hv) h3
  have A : Each (fun (b : Asn) (v : List Value) => ∀ k ∈ ks, Asn.of t.ids v k.1 = b k.2) (ss.filter fun b => !ts.any fun r => keysAgree ks r b) added :=
    each_imp (fun b _ v _ hv k hk => by
      obtain ⟨c, hcid, hz⟩ := hc.inserted k hk
      have h0 : nullRow t.scan.head k.2 = none := of_absent (by rw [Target.head_ids ht]; exact (hs k hk).2)
      have h6 : Asn.of t.ids v k.1 = ((nullRow t.scan.head).with b) c.id := written_value ht.nodup hz hv
      rw [h6, hcid]
      simp [Asn.with, h0]) h4
  have o := unique_iff.1 (old ts h1)
  have n := unique_iff.1 (new ss h2)
  have P : (kept ++ added).Pairwise fun v w => ¬ ∀ k ∈ ks, KeyEqual (Asn.of t.ids v k.1) (Asn.of t.ids w k.1) := by
    refine List.pairwise_append.2 ⟨?_, ?_, ?_⟩
    · -- two rows of the table: their keys are as before
      exact each_pairwise (fun r r' v v' a b hp he => hp fun k hk => (KeyEqual.of_kept (b k hk) (KeyEqual.of_kept (a k hk) (he k hk)).symm).symm) K o
    · -- two added rows: their keys are those of the source
      refine each_pairwise (fun b b' v v' a a' hp he => hp fun k hk => ?_) A (n.sublist List.filter_sublist)
      have e : KeyEqual (Asn.of t.ids v k.1) (Asn.of t.ids v' k.1) := he k hk
      rw [a k hk, a' k hk] at e
      exact e
    · -- a row of the table and an added one: the added one would have matched
      intro v hv w hw he
      obtain ⟨r, hr, a⟩ := each_left K v hv
      obtain ⟨b, hb, a'⟩ := each_left A w hw
      have hb := (List.mem_filter.1 hb).2
      have hm : keysAgree ks r b = true := agree_iff.2 fun k hk => by
        have e : KeyEqual (Asn.of t.ids v k.1) (Asn.of t.ids w k.1) := he k hk
        rw [a' k hk] at e
        exact KeyEqual.of_kept (a k hk) e
      have hany : (ts.any fun r => keysAgree ks r b) = true := List.any_eq_true.2 ⟨r, hr, hm⟩
      rw [hany] at hb
      cases hb
  have P' : rows.Pairwise fun v w => ¬ ∀ k ∈ ks, KeyEqual (Asn.of t.ids v k.1) (Asn.of t.ids w k.1) :=
    (List.Perm.pairwise_iff (fun {_ _} h h' => h fun k hk => (h' k hk).symm) h5).2 P
  exact unique_iff.2 (List.pairwise_map.2 P')

/-- 題名: キーで対応させる MERGE の後の行数は、前の行数に、キーの一致する行が無いソースの行の数を足したものである

変数:
* `s` — ソースの走査
* `on` — 行を対応させる条件
* `ks` — キーの列の組（テーブルの列とソースの列）
* `u` — 更新した行の値の式
* `i` — 加える行の値の式
* `rows` — 後の行
* `ts` — テーブルの前の行
* `ss` — ソースの行 -/
theorem merge_row_count (ht : t.Sound) (hs : KeySides t s ks) (hon : MatchesKey M x on ks) {rows : List (List Value)}
    (h : Dml.Ev M x t (.merge s on (upsert u i)) (.ok rows)) : ∃ ts ss, Scan.Ev M x .empty t.scan (.ok ts) ∧ Source M x s ss ∧
      rows.length = ts.length + (ss.filter fun b => !ts.any fun r => keysAgree ks r b).length := by
  obtain ⟨ts, ss, kept, added, h1, h2, h3, h4, h5⟩ := merge_by_key ht hs hon h
  exact ⟨ts, ss, h1, h2, by rw [h5.length_eq, List.length_append, each_length h3, each_length h4]⟩

/-! ## NULL in a key -/

/-- 題名: キーの列のどちらかが NULL なら、キーを比べる条件は TRUE にならない

変数:
* `on` — 行を対応させる条件
* `ks` — キーの列の組（テーブルの列とソースの列）
* `k` — そのうちの 1 組
* `r` — 組み合わせた行
* `v` — 条件の値 -/
theorem null_key_no_match (hon : MatchesKey M x on ks) {k : ColId × ColId} (hk : k ∈ ks) {r : Asn} (h : r k.1 = some none ∨ r k.2 = some none)
    {v : Value} (hv : Expr.Ev M x .empty r on (.ok v)) : v ≠ some (.bool true) := by
  intro e
  obtain ⟨a, b, h1, h2, h3⟩ := agree_iff.1 ((hon r v hv).1 e) k hk
  obtain ⟨d, f, h4, h5, -⟩ := Core.equal?_yes.1 h3
  rcases h with h | h
  · rw [h1, h4] at h; cases h
  · rw [h2, h5] at h; cases h

/-- 題名: キーに NULL を含むソースの行は、キーの一致する行が無いソースの行に入る（だから、いつも加えられる）

変数:
* `ks` — キーの列の組（テーブルの列とソースの列）
* `k` — そのうちの 1 組
* `ts` — テーブルの前の行
* `ss` — ソースの行
* `b` — ソースの 1 行 -/
theorem null_key_unmatched {k : ColId × ColId} (hk : k ∈ ks) {ts ss : List Asn} {b : Asn} (hb : b ∈ ss) (h : b k.2 = some none) :
    b ∈ ss.filter fun b => !ts.any fun r => keysAgree ks r b := by
  have hany : (ts.any fun r => keysAgree ks r b) = false := List.any_eq_false.2 fun r _ e => by
    obtain ⟨a, c, _, h2, h3⟩ := agree_iff.1 e k hk
    obtain ⟨d, f, _, h5, -⟩ := Core.equal?_yes.1 h3
    rw [h2, h5] at h
    cases h
  exact List.mem_filter.2 ⟨hb, by rw [hany]; rfl⟩

/-! ## Which conditions compare the key -/

/-- 意味: 式 `e` が、キーの列の組 `k` を、そのまま `=` で比べるものであること。左右の順は問わない。 -/
def IsKeyEq (k : ColId × ColId) (e : Expr) : Prop := ∃ (f : Fn) (ty : Ty) (c d : Col), e = .call f ty [.col c false, .col d false] ∧
  f.name = "GoogleSQL:$equal" ∧ f.safe = false ∧ ((c.id = k.1 ∧ d.id = k.2) ∨ (c.id = k.2 ∧ d.id = k.1))

/-- 意味: 条件 `on` が、キーの列の組 `ks` を `=` で比べたものだけを AND でつないだもの（1 組なら、その比較そのもの）であること。 -/
def IsKeyOn (ks : List (ColId × ColId)) (on : Expr) : Prop :=
  (∃ k, ks = [k] ∧ IsKeyEq k on) ∨ ∃ (f : Fn) (ty : Ty) (es : List Expr), on = .call f ty es ∧ isAnd f ∧ Each IsKeyEq ks es

/-- 意味: 関数の意味 `M` で、`=` が GoogleSQL の `=` であること。 -/
structure EqualMeant (M : Meaning) : Prop where
  value : ∀ (f : Fn) (ty : Ty) (a b : Value) (res : Except Err Value), f.name = "GoogleSQL:$equal" → f.safe = false →
    M.scalar f [] ty [a, b] res → res = Core.equal [a, b]
  form : ∀ (f : Fn) (ps : List Int) (rs : List (Except Err Value)) (res : Except Err Value), f.name = "GoogleSQL:$equal" → ¬ M.form f ps rs res

/-- 題名: 契約の相手に `=` と同じ名前が無ければ、変換が使う関数の意味で、`=` は GoogleSQL の `=` である

変数:
* `D` — 宣言
* `w` — 世界
* `n` — ノードの名前 -/
theorem equal_meant {D : Decls} {w : Core.World} {n : String} (hD : ∀ e ∈ D.externs, e.name ≠ "GoogleSQL:$equal") : EqualMeant (meaning D w n) := by
  have ext : ∀ c k, D.extern? "GoogleSQL:$equal" c k = none := fun c k => by
    rw [Decls.extern?, Decls.registered?, Option.map_eq_none_iff, List.find?_eq_none]
    intro e he h
    exact hD e he (of_decide_eq_true h).1
  have callee : ∀ f : Fn, f.name = "GoogleSQL:$equal" → scalarCallee D f = none := fun f hf => by
    rw [scalarCallee, hf]
    show (D.extern? "GoogleSQL:$equal" f.sig.context).bind _ = none
    rw [ext]; rfl
  have typed : ∀ f : Fn, f.name = "GoogleSQL:$equal" → typedOf f = none := fun f hf => by
    unfold typedOf
    rw [hf]
    cases f.sig.ret.type.bind (·.sql?) with
    | none => rfl
    | some t => cases (expand f.sig.args []).mapM (·.bind (·.sql?)) <;> rfl
  constructor
  · intro f ty a b res hf hs h
    simp only [meaning, callee f hf] at h
    rw [hf, show freshOf "GoogleSQL:$equal" = none from rfl] at h
    obtain ⟨op, h1, h2⟩ := h
    have h3 : calledFor f [] ty.sql? [a, b].length = some (.fn .eq) := by
      unfold calledFor; rw [typed f hf, hf, hs]; rfl
    obtain rfl : op = .fn .eq := Option.some.inj (h1.symm.trans h3)
    exact h2.trans (congrFun (Core.Fn.eq_app w.env) [a, b])
  · rintro f ps rs res hf ⟨-, -, -, op, ho, he⟩
    rw [hf] at ho
    obtain ⟨o, h1, h2⟩ := Option.bind_eq_some_iff.1 ho
    have hp : ps ∈ partsOf "GoogleSQL:$equal" := mem_partsOf.2 (by rw [show opOf "GoogleSQL:$equal" ps = some o from h1]; rfl)
    rw [show partsOf "GoogleSQL:$equal" = [[]] by decide +kernel, List.mem_singleton] at hp
    subst hp
    cases h1
    cases hsafe : f.safe <;> rw [hsafe] at h2 <;> cases h2 <;> exact he

theorem key_eq (hM : EqualMeant M) {o r : Asn} {k : ColId × ColId} {e : Expr} (h : IsKeyEq k e) {res : Except Err Value} (hv : Expr.Ev M x o r e res) :
    res = .ok (some (.bool true)) ↔ KeyEqual (r k.1) (r k.2) := by
  obtain ⟨f, ty, c, d, rfl, hf, hs, hcd⟩ := h
  have hn : f.name ∉ lazyNames := by rw [hf]; decide
  have inv : ∃ a b, r c.id = some a ∧ r d.id = some b ∧ res = Core.equal [a, b] := by
    generalize he : Expr.call f ty [.col c false, .col d false] = e at hv
    cases hv with
    | call _ h3 h4 =>
      cases he
      have h5 : Exprs.Ev M x o r [.col c false, .col d false] (.ok _) := h3
      cases h5 with
      | cons ha h6 =>
        cases h6 with
        | cons hb h7 =>
          cases h7
          cases ha with
          | col ha' =>
            cases hb with
            | col hb' => exact ⟨_, _, ha', hb', hM.value _ _ _ _ _ hf hs h4⟩
    | callErr _ h3 =>
      cases he
      have h3 : Exprs.Ev M x o r [.col c false, .col d false] (.error _) := h3
      cases h3 with
      | err hm h3 =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl <;> cases h3
    | callForm _ _ h3 => cases he; exact absurd h3 (hM.form _ _ _ _ hf)
    | conn h3 => cases he; simp [isAnd, isOr, hf] at h3
    | connBad h3 => cases he; simp [isAnd, isOr, hf] at h3
    | first h3 => cases he; simp [hf] at h3
    | caseNo h3 | caseWith h3 | caseErr h3 => cases he; simp [hf] at h3
    | early h3 => cases he; exact absurd h3 hn
    | _ => cases he
  obtain ⟨a, b, ha, hb, rfl⟩ := inv
  rw [Core.equal_yes]
  rcases hcd with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2, ha, hb]
    exact keyEqual_some.symm
  · rw [← h1, ← h2, ha, hb]
    exact ⟨fun h => keyEqual_some.2 (Core.equal?_symm h), fun h => Core.equal?_symm (keyEqual_some.1 h)⟩

theorem and_inv {o r : Asn} {f : Fn} {ty : Ty} {es : List Expr} {res : Except Err Value} (hf : isAnd f) (h : Expr.Ev M x o r (.call f ty es) res) :
    (∃ rs, Operands.Ev M x o r es rs ∧ Core.OutN false rs res) ∨ ∃ e, res = .error e := by
  have hf : f.name = "GoogleSQL:$and" := hf
  have hn : f.name ∈ lazyNames := by rw [hf]; decide
  generalize he : Expr.call f ty es = e at h
  cases h with
  | call h1 | callErr h1 | callForm h1 => cases he; exact absurd hn h1
  | conn h1 h2 h3 =>
    cases he
    rcases h1 with ⟨_, rfl⟩ | ⟨h1, _⟩
    · exact .inl ⟨_, h2, h3⟩
    · simp [isOr, hf] at h1
  | connBad => exact .inr ⟨_, rfl⟩
  | early => exact .inr ⟨_, rfl⟩
  | first h1 => cases he; simp [hf] at h1
  | caseNo h1 | caseWith h1 | caseErr h1 | ifTrue h1 | ifElse h1 | ifErr h1 | ifBad h1 => cases he; simp [hf] at h1
  | _ => cases he

theorem operands_each {o r : Asn} : ∀ {es : List Expr} {rs : List (Except Err Value)}, Operands.Ev M x o r es rs → Each (fun a v => Expr.Ev M x o r a v) es rs
  | [], _, h => by cases h; trivial
  | _ :: _, _, h => by cases h with | cons h1 h2 => exact ⟨h1, operands_each h2⟩

theorem keys_each (hM : EqualMeant M) {o r : Asn} : ∀ {ks : List (ColId × ColId)} {es : List Expr} {rs : List (Except Err Value)}, Each IsKeyEq ks es →
    Each (fun a v => Expr.Ev M x o r a v) es rs → ((∀ res ∈ rs, res = .ok (some (.bool true))) ↔ ∀ k ∈ ks, KeyEqual (r k.1) (r k.2))
  | [], [], [], _, _ => by simp
  | [], [], _ :: _, _, h' => False.elim h'
  | [], _ :: _, _, h, _ => False.elim h
  | _ :: _, [], _, h, _ => False.elim h
  | _ :: _, _ :: _, [], _, h' => False.elim h'
  | k :: ks, e :: es, res :: rs, h, h' => by
    have h : IsKeyEq k e ∧ Each IsKeyEq ks es := h
    have h' : Expr.Ev M x o r e res ∧ Each (fun a v => Expr.Ev M x o r a v) es rs := h'
    rw [List.forall_mem_cons, List.forall_mem_cons, key_eq hM h.1 h'.1, keys_each hM h.2 h'.2]

/-- AND is TRUE exactly when every operand is. -/
theorem and_allTrue {rs : List (Except Err Value)} {v : Value} (h : Core.OutN false rs (.ok v)) :
    v = some (.bool true) ↔ ∀ res ∈ rs, res = .ok (some (.bool true)) := by
  rcases h with ⟨e, _, h⟩ | ⟨hm, h⟩ | ⟨hm, _, h⟩ | ⟨hall, h⟩
  · cases h
  · cases h; exact ⟨fun h => (by cases h), fun h => (by cases h _ hm)⟩
  · cases h; exact ⟨fun h => (by cases h), fun h => (by cases h _ hm)⟩
  · cases h; exact ⟨fun _ => hall, fun _ => rfl⟩

/-- 題名: キーの列を `=` で比べ、AND でつないだだけの条件は、キーが一致する行に限って TRUE になる

ほかに条件を足さないとき、Dataform が `uniqueKey` について、dbt が一覧で書いた `unique_key` について書く ON の形である。dbt が文字列で書いた `unique_key` について
書く条件は、NULL どうしも一致させる場合を許すので、この形ではない。

変数:
* `ks` — キーの列の組（テーブルの列とソースの列）
* `on` — 行を対応させる条件 -/
theorem on_keys (hM : EqualMeant M) (h : IsKeyOn ks on) : MatchesKey M x on ks := by
  intro r v hv
  rw [agree_iff]
  rcases h with ⟨k, rfl, hk⟩ | ⟨f, ty, es, rfl, hf, he⟩
  · have h1 := key_eq hM hk hv
    constructor
    · intro h2 k' hk'
      rw [List.mem_singleton.1 hk']
      exact h1.1 (congrArg Except.ok h2)
    · exact fun h2 => Except.ok.inj (h1.2 (h2 k List.mem_cons_self))
  · rcases and_inv hf hv with ⟨rs, h1, h2⟩ | ⟨e, h1⟩
    · exact (and_allTrue h2).trans (keys_each hM he (operands_each h1))
    · cases h1

/-! ## A MERGE that only inserts -/

theorem ins_target {r : Asn} {n : Nat} {v : Option (List Value)} :
    (Chosen.Ev M x r (clausesFor .target [⟨.source, yes, some i⟩]) (.ok n) ∧ Wrote M x [⟨.source, yes, some i⟩] r n v) ↔ n = 0 ∧ v = none := by
  constructor
  · rintro ⟨h1, h2⟩
    have h1 : Chosen.Ev M x r [] (.ok n) := h1
    cases h1
    exact ⟨rfl, h2⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨(.nil : Chosen.Ev M x r [] (.ok 0)), (rfl : (none : Option (List Value)) = none)⟩

theorem ins_source {r : Asn} {n : Nat} {v : Option (List Value)} :
    (Chosen.Ev M x r (clausesFor .source [⟨.source, yes, some i⟩]) (.ok n) ∧ Wrote M x [⟨.source, yes, some i⟩] r n v) ↔
      n = 1 ∧ ∃ w, v = some w ∧ Exprs.Ev M x .empty r i (.ok w) := by
  constructor
  · rintro ⟨h1, h2⟩
    have h1 : Chosen.Ev M x r [(1, ⟨.source, yes, some i⟩)] (.ok n) := h1
    cases h1 with
    | hit _ => exact ⟨rfl, h2⟩
    | miss h3 h4 _ => cases yes_only h3; exact absurd rfl h4
  · rintro ⟨rfl, h⟩
    exact ⟨(.hit ((is_yes _).2 rfl) : Chosen.Ev M x r [(1, ⟨.source, yes, some i⟩)] (.ok 1)), h⟩

theorem hits_none (hf : ∀ r, Is M x .empty r on (some (.bool false))) {r : Asn} : ∀ {ss : List Asn} {bs : List Bool},
    OnEach.Ev M x .empty (some on) r ss (.ok bs) ↔ bs = ss.map fun _ => false
  | [], bs => ⟨fun h => (by cases h; rfl), fun h => (by subst h; exact .nil)⟩
  | b :: ss, bs => by
    constructor
    · intro h
      cases h with
      | cons h1 h2 =>
        obtain rfl := Except.ok.inj ((hf _ _).1 h1)
        rw [(hits_none hf).1 h2]
        simp
    · rintro rfl
      have h : OnEach.Ev M x .empty (some on) r (b :: ss) (.ok (decide ((some (.bool false) : Value) = some (.bool true)) :: ss.map fun _ => false)) :=
        .cons ((hf _ _).2 rfl) ((hits_none hf).2 rfl)
      have h0 : decide ((some (.bool false) : Value) = some (.bool true)) = false := by simp
      rw [h0] at h
      exact h

theorem left_none {e : Head} {ss : List Asn} : ∀ (ts : List Asn) (n : Nat),
    ((ts.zipIdx n).zip (ts.map fun _ => ss.map fun _ => false)).flatMap (matchesOf e ss) =
      (ts.zipIdx n).map fun q => (⟨some q.2, .target, q.1.with (nullRow e)⟩ : Joined Nat)
  | [], _ => rfl
  | r :: ts, n => by
    have h0 : (ss.map fun _ => false).any id = false := List.any_eq_false.2 fun b hb => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb
      simp
    have h1 : matchesOf e ss ((r, n), ss.map fun _ => false) = [⟨some n, .target, r.with (nullRow e)⟩] := matches_none (a := ((r, n), ss.map fun _ => false)) h0
    exact congr (congrArg (· ++ ·) h1) (left_none ts (n + 1))

theorem unmatched_none {ts ss : List Asn} : unmatched ss (ts.map fun _ => ss.map fun _ => false) = ss :=
  (unmatched_key (f := fun _ _ => false)).trans (List.filter_eq_self.2 fun b _ => by simp)

theorem joined_none {h e : Head} {ts ss : List Asn} : joined h e ts.zipIdx ss (ts.map fun _ => ss.map fun _ => false) =
    (ts.zipIdx.map fun q => (⟨some q.2, .target, q.1.with (nullRow e)⟩ : Joined Nat)) ++
      ss.map fun b => (⟨none, .source, (nullRow h).with b⟩ : Joined Nat) := by
  rw [joined_upsert, left_none, unmatched_none]

theorem news_source {e : Head} : ∀ {ss : List Asn} {zs : List Act}, zs.map (·.1) = ss.map (fun b => (⟨none, .source, (nullRow e).with b⟩ : Joined Nat)) →
    (∀ z ∈ zs, z.Is M x [⟨.source, yes, some i⟩]) → Each (fun b v => Exprs.Ev M x .empty ((nullRow e).with b) i (.ok v)) ss (news zs)
  | [], [], _, _ => trivial
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | b :: ss, (j, n, v) :: zs, h, hi => by
    obtain ⟨h1, h2⟩ := List.cons.inj h
    have h1 : j = ⟨none, .source, (nullRow e).with b⟩ := h1
    subst h1
    obtain ⟨-, w, hw, h3⟩ := ins_source.1 (hi _ List.mem_cons_self)
    have hw : v = some w := hw
    subst hw
    exact ⟨h3, news_source h2 fun z hz => hi z (List.mem_cons_of_mem _ hz)⟩

theorem news_some {g : Asn × List Value → Act} (hg : ∀ p, (g p).2.2 = some p.2) : ∀ {l : List (Asn × List Value)},
    (l.map g).filterMap (fun z => z.2.2) = l.map (·.2)
  | [] => rfl
  | p :: l => by rw [List.map_cons, List.filterMap_cons_some (f := fun z : Act => z.2.2) (a := g p) (hg p), news_some hg, List.map_cons]

/-- No clause applies to a row of the table. -/
theorem spared_none {zs : List Act} (h : ∀ z ∈ zs, z.2.1 = 0 ∨ z.1.target = none) (q : Nat) : spared zs q = true := by
  have h0 : (zs.any fun z => decide (z.1.target = some q) && decide (z.2.1 ≠ 0)) = false := List.any_eq_false.2 fun z hz h1 => by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    rcases h z hz with h2 | h2
    · exact h1.2 h2
    · rw [h2] at h1; cases h1.1
  unfold spared
  rw [h0]; rfl

theorem many_none {zs : List Act} (h : ∀ z ∈ zs, z.2.1 = 0 ∨ z.1.target = none) : ¬ Many zs := by
  rintro ⟨z, hz, h1, h2, -⟩
  rcases h z hz with h3 | h3
  · exact h1 h3
  · rw [h3] at h2; cases h2

/-- 題名: 条件が FALSE で、挿入の句だけを持つ MERGE の後の行は、前の行に、ソースの行を 1 つずつ加えたものである

キーを書かない dbt の増分更新が送る文の形である。ソースの行は、キーが同じでも、同じ内容でも、すべて加わる。前の行は変わらない。

変数:
* `s` — ソースの走査
* `on` — 行を対応させる条件。どの行でも FALSE
* `i` — 加える行の値の式
* `rows` — 後の行
* `ts` — テーブルの前の行
* `ss` — ソースの行
* `new` — 加える行 -/
theorem merge_appends (ht : t.Sound) (hf : ∀ r, Is M x .empty r on (some (.bool false))) {rows : List (List Value)} :
    Dml.Ev M x t (.merge s on [⟨.source, yes, some i⟩]) (.ok rows) ↔ ∃ ts ss new,
      Scan.Ev M x .empty t.scan (.ok ts) ∧ InInt64 ts.length ∧ Source M x s ss ∧
      Each (fun b v => Exprs.Ev M x .empty ((nullRow t.scan.head).with b) i (.ok v)) ss new ∧ (∀ v ∈ new, fitsAll t.limits v = true) ∧
      rows.Perm (ts.map t.val ++ new) := by
  have hz : ∀ ts : List Asn, ts.zipIdx.map (·.1) = ts := fun ts => List.zipIdx_map_fst 0 ts
  have hv : ∀ ts : List Asn, (ts.zipIdx.map fun q => t.val q.1) = ts.map t.val := fun ts =>
    (List.map_map (g := t.val) (f := Prod.fst) (l := ts.zipIdx)).symm.trans (congrArg (List.map t.val) (hz ts))
  rw [merge_ok ht]
  constructor
  · rintro ⟨ts, ss, hits, zs, h1, h2, h3, h4, h5, h6, -, h8, h9⟩
    have h4 : Each (fun r bs => OnEach.Ev M x .empty (some on) r ss (.ok bs)) ts hits := by
      unfold Hits at h4; rw [hz] at h4; exact h4
    obtain rfl : hits = ts.map fun _ => ss.map fun _ => false := each_eq.1 (each_imp (fun _ _ _ _ h => (hits_none hf).1 h) h4)
    rw [joined_none] at h5
    obtain ⟨z1, z2, rfl, h10, h11⟩ := List.map_eq_append_iff.1 h5
    have left : ∀ z ∈ z1, z.2.1 = 0 ∧ z.2.2 = none := fun z hm => by
      have h7 : z.1 ∈ z1.map (·.1) := List.mem_map_of_mem hm
      rw [h10] at h7
      obtain ⟨q, -, hq⟩ := List.mem_map.1 h7
      have h12 := h6 z (List.mem_append_left _ hm)
      unfold Act.Is at h12
      rw [← hq] at h12
      exact ins_target.1 h12
    have right : ∀ z ∈ z2, z.1.target = none := fun z hm => by
      have h7 : z.1 ∈ z2.map (·.1) := List.mem_map_of_mem hm
      rw [h11] at h7
      obtain ⟨b, -, hb⟩ := List.mem_map.1 h7
      rw [← hb]
    have H : ∀ z ∈ z1 ++ z2, z.2.1 = 0 ∨ z.1.target = none := fun z hm =>
      (List.mem_append.1 hm).elim (fun h => .inl (left z h).1) fun h => .inr (right z h)
    have e1 : z1.filterMap (·.2.2) = [] := List.filterMap_eq_nil_iff.2 fun z hm => (left z hm).2
    have e2 : news (z1 ++ z2) = news z2 := by unfold news; rw [List.filterMap_append, e1, List.nil_append]
    have e3 : (ts.zipIdx.filter fun q => spared (z1 ++ z2) q.2) = ts.zipIdx := List.filter_eq_self.2 fun q _ => spared_none H q.2
    rw [e2, e3, hv] at h9
    refine ⟨ts, ss, news z2, h1, h2, h3, news_source h11 fun z hm => h6 z (List.mem_append_right _ hm), fun v hm => ?_, h9⟩
    obtain ⟨z, hm, h12⟩ := List.mem_filterMap.1 hm
    exact h8 z (List.mem_append_right _ hm) v h12
  · rintro ⟨ts, ss, new, h1, h2, h3, h4, h5, h6⟩
    have hlen := each_length h4
    let f : Asn × Nat → Act := fun q => (⟨some q.2, .target, q.1.with (nullRow s.head)⟩, 0, none)
    let g : Asn × List Value → Act := fun p => (⟨none, .source, (nullRow t.scan.head).with p.1⟩, 1, some p.2)
    have H : ∀ z ∈ ts.zipIdx.map f ++ (ss.zip new).map g, z.2.1 = 0 ∨ z.1.target = none := fun z hm => by
      rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hm; exact .inl rfl
      · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hm; exact .inr rfl
    have e1 : (ts.zipIdx.map f).map (·.1) = ts.zipIdx.map fun q => (⟨some q.2, .target, q.1.with (nullRow s.head)⟩ : Joined Nat) := List.map_map
    have e2 : ((ss.zip new).map g).map (·.1) = ss.map fun b => (⟨none, .source, (nullRow t.scan.head).with b⟩ : Joined Nat) :=
      List.map_map.trans ((List.map_map (g := fun b => (⟨none, .source, (nullRow t.scan.head).with b⟩ : Joined Nat)) (f := Prod.fst)
        (l := ss.zip new)).symm.trans (congrArg (List.map _) (List.map_fst_zip (Nat.le_of_eq hlen))))
    have e3 : (ts.zipIdx.map f).filterMap (·.2.2) = [] := List.filterMap_eq_nil_iff.2 fun z hm => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hm; rfl
    have e4 : news (ts.zipIdx.map f ++ (ss.zip new).map g) = new := by
      unfold news
      rw [List.filterMap_append, e3, List.nil_append]
      exact (news_some (g := g) fun _ => rfl).trans (List.map_snd_zip (Nat.le_of_eq hlen.symm))
    have e5 : (ts.zipIdx.filter fun q => spared (ts.zipIdx.map f ++ (ss.zip new).map g) q.2) = ts.zipIdx :=
      List.filter_eq_self.2 fun q _ => spared_none H q.2
    refine ⟨ts, ss, ts.map fun _ => ss.map fun _ => false, ts.zipIdx.map f ++ (ss.zip new).map g, h1, h2, h3, ?_, ?_, ?_, fun h => many_none H (clash_many h), ?_, ?_⟩
    · unfold Hits
      rw [hz]
      exact each_imp (R := fun _ bs => bs = ss.map fun _ => false) (fun _ _ _ _ h => (hits_none hf).2 h) (each_eq.2 rfl)
    · rw [joined_none]
      exact List.map_append.trans (congr (congrArg (· ++ ·) e1) e2)
    · intro z hm
      rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hm
        exact ins_target.2 ⟨rfl, rfl⟩
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
        exact ins_source.2 ⟨rfl, p.2, rfl, each_zip h4 p hp⟩
    · intro z hm v h
      rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hm
        have h : (none : Option (List Value)) = some v := h
        cases h
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
        have h : some p.2 = some v := h
        cases h
        exact h5 _ (List.of_mem_zip hp).2
    · rw [e5, e4, hv]
      exact h6

end Flowtract.GoogleSql.Tree
