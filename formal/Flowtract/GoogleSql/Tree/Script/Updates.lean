import Flowtract.GoogleSql.Tree.Script.Equiv

/-!
# Flowtract.GoogleSql.Tree.Script.Updates — what INSERT, MERGE and CREATE OR REPLACE do to a table

The three usual updates of a table, each as one statement: rows are added, rows are updated by a condition and the others added,
the table is replaced. The theorems say what the rows of the table are after the statement (`insert_appends`, `merge_upserts`,
`replace_writes`), and that the nodes of a script of one statement give exactly these rows (`one_statement`). A MERGE and an INSERT make
rows (`Dml.Ev`) that are then written into the columns of the table (`change_writes`). What `merge_upserts` means for a condition on key
columns, and the MERGE that only inserts, are in `Tree.Script.Keyed`.
-/

namespace Flowtract.GoogleSql.Tree

open Core Build

variable {M : Meaning} {x : Ctx} {t : Target} {α β γ : Type}

/-! ## Lists -/

theorem each_split {R : α → β → Prop} : ∀ {l l' : List α} {m : List β}, Each R (l ++ l') m → ∃ m1 m2, m = m1 ++ m2 ∧ Each R l m1 ∧ Each R l' m2
  | [], _, m, h => ⟨[], m, rfl, trivial, h⟩
  | _ :: _, _, [], h => h.elim
  | _ :: _, _, b :: _, ⟨h1, h2⟩ => by
    obtain ⟨m1, m2, rfl, h3, h4⟩ := each_split h2
    exact ⟨b :: m1, m2, rfl, ⟨h1, h3⟩, h4⟩

/-! ## INSERT -/

/-- 題名: INSERT の後のテーブルの行は、前の行に、問い合わせの行を加えたものである

変数:
* `src` — 加える行のもと。問い合わせと、行の値の式
* `old` — 前の行
* `new` — 加える行
* `rows` — 後の行 -/
theorem insert_appends {src : List (Scan × List Expr)} {rows : List (List Value)} :
    Dml.Ev M x t (.insert src) (.ok rows) ↔ ∃ ts old new, Scan.Ev M x .empty t.scan (.ok ts) ∧ Each (fun r v => r.vals t.ids = some v) ts old ∧
      Added.Ev M x src (.ok new) ∧ (∀ r ∈ new, fitsAll t.limits r = true) ∧ rows.Perm (old ++ new) :=
  ⟨fun h => by cases h with | insert h1 h2 h3 h4 h5 => exact ⟨_, _, _, h1, h2, h3, h4, h5⟩,
    fun ⟨_, _, _, h1, h2, h3, h4, h5⟩ => .insert h1 h2 h3 h4 h5⟩

/-! ## MERGE -/

/-- 意味: 対応する行を更新し、対応の無いソースの行を加える MERGE の句。`u` は、更新した行の値の式。`i` は、加える行の値の式。 -/
def upsert (u i : List Expr) : List Clause := [⟨.both, yes, some u⟩, ⟨.source, yes, some i⟩]

/-- 意味: テーブルの行 `r` が、更新と追加の MERGE の後に持つ値。`bs` は、ソースの行ごとの、条件が TRUE かどうか。対応する行が無ければ、元の
値。1 つあれば、更新の式の値。2 つ以上は許されない。 -/
def Upserted (M : Meaning) (x : Ctx) (t : Target) (ss : List Asn) (u : List Expr) (r : Asn) (bs : List Bool) (v : List Value) : Prop :=
  match ((ss.zip bs).filter (·.2)).map (·.1) with
  | [] => r.vals t.ids = some v
  | [b] => Exprs.Ev M x .empty (r.with b) u (.ok v)
  | _ => False

/-- 意味: テーブルのどの行にも対応しない、ソースの行。 -/
def unmatched (ss : List Asn) (hits : List (List Bool)) : List Asn := (ss.zipIdx.filter fun b => hits.all fun bs => bs[b.2]? != some true).map (·.1)

/-- The clause of `upsert` for a row of the join. -/
def upsertClause : Side → Nat
  | .both => 1
  | .target => 0
  | .source => 2

theorem yes_only {r : Asn} {res} (h : Expr.Ev M x .empty r yes res) : res = .ok (some (.bool true)) := (is_yes res).1 h

theorem upsert_chosen {u i : List Expr} {r : Asn} {side : Side} {n : Nat} (h : Chosen.Ev M x r (clausesFor side (upsert u i)) (.ok n)) :
    n = upsertClause side := by
  cases side with
  | target => cases h; rfl
  | both | source =>
    cases h with
    | hit _ => rfl
    | miss h1 h2 _ => cases yes_only h1; exact absurd rfl h2

/-- The rows of the join for one row of the table. -/
def matchesOf (s : Head) (ss : List Asn) (a : (Asn × Nat) × List Bool) : List (Joined Nat) :=
  if a.2.any id then ((ss.zip a.2).filter (·.2)).map fun b => ⟨some a.1.2, .both, a.1.1.with b.1⟩
  else [⟨some a.1.2, .target, a.1.1.with (nullRow s)⟩]

/-- What a clause of `upsert` writes for a row of the join. -/
theorem upsert_wrote {u i : List Expr} {r : Asn} {side : Side} {v : Option (List Value)} (h : Wrote M x (upsert u i) r (upsertClause side) v) :
    match side with
    | .both => ∃ vs, v = some vs ∧ Exprs.Ev M x .empty r u (.ok vs)
    | .source => ∃ vs, v = some vs ∧ Exprs.Ev M x .empty r i (.ok vs)
    | .target => v = none := by
  cases side <;> exact h

theorem upsert_choice {u i : List Expr} {r : Asn} {side : Side} : Chosen.Ev M x r (clausesFor side (upsert u i)) (.ok (upsertClause side)) := by
  cases side with
  | target => exact .nil
  | both | source => exact .hit ((is_yes _).2 rfl)

/-- What the clauses of `upsert` write for a row of the join. -/
def Writes (M : Meaning) (x : Ctx) (u i : List Expr) (j : Joined Nat) (v : Option (List Value)) : Prop := Wrote M x (upsert u i) j.row (upsertClause j.side) v

/-! ### The rows of the join for one row of the table -/

theorem matches_none {s : Head} {ss : List Asn} {a : (Asn × Nat) × List Bool} (h : a.2.any id = false) :
    matchesOf s ss a = [⟨some a.1.2, .target, a.1.1.with (nullRow s)⟩] := by
  unfold matchesOf; rw [h]; rfl

theorem matches_some {s : Head} {ss : List Asn} {a : (Asn × Nat) × List Bool} (h : a.2.any id = true) :
    matchesOf s ss a = (((ss.zip a.2).filter (·.2)).map (·.1)).map fun b => ⟨some a.1.2, .both, a.1.1.with b⟩ := by
  unfold matchesOf; rw [h, List.map_map]; rfl

theorem pairs_none {ss : List Asn} {bs : List Bool} (h : bs.any id = false) : ((ss.zip bs).filter (·.2)).map (·.1) = [] := by
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro p hp hb
  exact List.any_eq_false.1 h p.2 (List.of_mem_zip hp).2 hb

theorem pairs_some {ss : List Asn} {bs : List Bool} (hl : bs.length = ss.length) (h : bs.any id = true) : ((ss.zip bs).filter (·.2)).map (·.1) ≠ [] := by
  rw [ne_eq, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro h0
  obtain ⟨b, hm, hb⟩ := List.any_eq_true.1 h
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hm
  have hk' : k < ss.length := hl ▸ hk
  exact h0 (ss[k], bs[k]) (List.mem_iff_getElem.2 ⟨k, by rw [List.length_zip]; exact Nat.lt_min.2 ⟨hk', hk⟩, by simp⟩) hb

theorem matches_label {s : Head} {ss : List Asn} {a : (Asn × Nat) × List Bool} {j : Joined Nat} (h : j ∈ matchesOf s ss a) :
    j.target = some a.1.2 ∧ (upsertClause j.side = 0 ↔ a.2.any id = false) := by
  cases hb : a.2.any id with
  | false => rw [matches_none hb] at h; rw [List.mem_singleton.1 h]; exact ⟨rfl, by simp [upsertClause]⟩
  | true =>
    rw [matches_some hb] at h
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 h
    exact ⟨rfl, by simp [upsertClause]⟩

/-- The rows of the join with the label of one row of the table. -/
theorem matches_filter {s : Head} {ss : List Asn} : ∀ {A : List ((Asn × Nat) × List Bool)}, (A.map (·.1.2)).Nodup → ∀ a ∈ A,
    (A.flatMap (matchesOf s ss)).filter (fun j => decide (j.target = some a.1.2)) = matchesOf s ss a
  | b :: A, hn, a, ha => by
    rw [List.map_cons, List.nodup_cons] at hn
    have self : ∀ c : (Asn × Nat) × List Bool, (matchesOf s ss c).filter (fun j => decide (j.target = some c.1.2)) = matchesOf s ss c := fun c =>
      List.filter_eq_self.2 fun j hj => decide_eq_true (matches_label hj).1
    have other : ∀ c d : (Asn × Nat) × List Bool, c.1.2 ≠ d.1.2 → (matchesOf s ss c).filter (fun j => decide (j.target = some d.1.2)) = [] := fun c d h =>
      List.filter_eq_nil_iff.2 fun j hj h1 => h (Option.some.inj ((matches_label hj).1.symm.trans (of_decide_eq_true h1)))
    rw [List.flatMap_cons, List.filter_append]
    rcases List.mem_cons.1 ha with rfl | ha
    · rw [self, List.filter_eq_nil_iff.2, List.append_nil]
      intro j hj h1
      obtain ⟨c, hc, hj⟩ := List.mem_flatMap.1 hj
      exact hn.1 (List.mem_map.2 ⟨c, hc, Option.some.inj ((matches_label hj).1.symm.trans (of_decide_eq_true h1))⟩)
    · rw [other b a fun h => hn.1 (h ▸ List.mem_map_of_mem (f := (·.1.2)) ha), matches_filter hn.2 a ha, List.nil_append]

/-! ### From the join to the rows of the table, and back -/

theorem upserted_none {u : List Expr} {ss : List Asn} {r : Asn} {bs : List Bool} {v : List Value} (h : bs.any id = false) (hv : r.vals t.ids = some v) :
    Upserted M x t ss u r bs v := by
  unfold Upserted; rw [pairs_none h]; exact hv

theorem upserted_one {u : List Expr} {ss : List Asn} {r b : Asn} {bs : List Bool} {v : List Value} (h : ((ss.zip bs).filter (·.2)).map (·.1) = [b])
    (hv : Exprs.Ev M x .empty (r.with b) u (.ok v)) : Upserted M x t ss u r bs v := by
  unfold Upserted; rw [h]; exact hv

/-- The rows of the table without a match. -/
def leftOver (t : Target) (A : List ((Asn × Nat) × List Bool)) : List (List Value) := (A.filter fun a => !a.2.any id).map fun a => t.val a.1.1

theorem upserted_of {u i : List Expr} {s : Head} {ss : List Asn} : ∀ {A : List ((Asn × Nat) × List Bool)} {ws : List (Option (List Value))},
    Each (Writes M x u i) (A.flatMap (matchesOf s ss)) ws → (∀ a ∈ A, a.2.length = ss.length) → (∀ a ∈ A, (matchesOf s ss a).length ≤ 1) →
    (∀ a ∈ A, a.1.1.vals t.ids = some (t.val a.1.1)) →
    ∃ kept, Each (fun a v => Upserted M x t ss u a.1.1 a.2 v) A kept ∧ (leftOver t A ++ ws.filterMap id).Perm kept ∧
      ∀ p ∈ A.zip kept, p.1.2.any id = true → p.2 ∈ ws.filterMap id
  | [], [], _, _, _, _ => ⟨[], trivial, .refl _, fun _ h => by cases h⟩
  | [], _ :: _, h, _, _, _ => h.elim
  | a :: A, ws, h, hl, h1, hv => by
    rw [List.flatMap_cons] at h
    obtain ⟨w1, w2, rfl, h2, h3⟩ := each_split h
    obtain ⟨kept, h4, h5, h6⟩ := upserted_of h3 (fun b hb => hl b (List.mem_cons_of_mem _ hb)) (fun b hb => h1 b (List.mem_cons_of_mem _ hb))
      fun b hb => hv b (List.mem_cons_of_mem _ hb)
    have h1 := h1 a List.mem_cons_self
    have hl := hl a List.mem_cons_self
    have hv := hv a List.mem_cons_self
    cases hb : a.2.any id with
    | false =>
      rw [matches_none hb] at h2
      match w1, h2 with
      | [v], ⟨h2, _⟩ =>
        obtain rfl : v = none := upsert_wrote (side := .target) h2
        refine ⟨t.val a.1.1 :: kept, ⟨upserted_none hb hv, h4⟩, ?_, ?_⟩
        · unfold leftOver; rw [List.filter_cons, hb]; exact h5.cons _
        · intro p hp hq
          rcases List.mem_cons.1 hp with rfl | hp
          · rw [hb] at hq; cases hq
          · exact h6 p hp hq
    | true =>
      rw [matches_some hb] at h1 h2
      have h0 := pairs_some hl hb
      match hf : ((ss.zip a.2).filter (·.2)).map (·.1) with
      | [] => exact absurd hf h0
      | _ :: _ :: _ => rw [hf] at h1; simp at h1
      | [b] =>
        rw [hf] at h2
        match w1, h2 with
        | [v], ⟨h2, _⟩ =>
          obtain ⟨vs, rfl, h7⟩ := upsert_wrote (side := .both) h2
          refine ⟨vs :: kept, ⟨upserted_one hf h7, h4⟩, ?_, ?_⟩
          · unfold leftOver; rw [List.filter_cons, hb]; exact List.perm_middle.trans (h5.cons vs)
          · intro p hp hq
            rcases List.mem_cons.1 hp with rfl | hp
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (h6 p hp hq)

theorem upserted_from {u i : List Expr} {s : Head} {ss : List Asn} : ∀ {A : List ((Asn × Nat) × List Bool)} {kept : List (List Value)},
    Each (fun a v => Upserted M x t ss u a.1.1 a.2 v) A kept → (∀ a ∈ A, a.2.length = ss.length) →
    (∀ a ∈ A, a.1.1.vals t.ids = some (t.val a.1.1)) →
    (∀ a ∈ A, (matchesOf s ss a).length ≤ 1) ∧ ∃ ws, Each (Writes M x u i) (A.flatMap (matchesOf s ss)) ws ∧ (leftOver t A ++ ws.filterMap id).Perm kept ∧
      ∀ v ∈ ws.filterMap id, ∃ p ∈ A.zip kept, p.1.2.any id = true ∧ p.2 = v
  | [], [], _, _, _ => ⟨fun _ h => (by cases h), [], trivial, .refl _, fun _ h => by cases h⟩
  | a :: A, v :: kept, ⟨h, h'⟩, hl, hv => by
    obtain ⟨h1, ws, h4, h5, h6⟩ := upserted_from (i := i) (s := s) h' (fun b hb => hl b (List.mem_cons_of_mem _ hb)) fun b hb => hv b (List.mem_cons_of_mem _ hb)
    have hl := hl a List.mem_cons_self
    have hv := hv a List.mem_cons_self
    replace h : Upserted M x t ss u a.1.1 a.2 v := h
    unfold Upserted at h
    cases hb : a.2.any id with
    | false =>
      rw [pairs_none hb] at h
      obtain rfl : t.val a.1.1 = v := Option.some.inj (hv.symm.trans h)
      refine ⟨fun b hm => ?_, none :: ws, ?_, ?_, fun w hw => ?_⟩
      · rcases List.mem_cons.1 hm with rfl | hm
        · rw [matches_none hb]; exact Nat.le_refl 1
        · exact h1 b hm
      · rw [List.flatMap_cons, matches_none hb]; exact ⟨rfl, h4⟩
      · unfold leftOver; rw [List.filter_cons, hb]; exact h5.cons _
      · obtain ⟨p, hp, hq⟩ := h6 w hw
        exact ⟨p, List.mem_cons_of_mem _ hp, hq⟩
    | true =>
      match hf : ((ss.zip a.2).filter (·.2)).map (·.1) with
      | [] => exact absurd hf (pairs_some hl hb)
      | _ :: _ :: _ => rw [hf] at h; exact h.elim
      | [b] =>
        rw [hf] at h
        refine ⟨fun b hm => ?_, some v :: ws, ?_, ?_, fun w hw => ?_⟩
        · rcases List.mem_cons.1 hm with rfl | hm
          · rw [matches_some hb, hf]; exact Nat.le_refl 1
          · exact h1 b hm
        · rw [List.flatMap_cons, matches_some hb, hf]; exact ⟨⟨v, rfl, h⟩, h4⟩
        · unfold leftOver; rw [List.filter_cons, hb]; exact List.perm_middle.trans (h5.cons v)
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact ⟨_, List.mem_cons_self, hb, rfl⟩
          · obtain ⟨p, hp, hq⟩ := h6 w hw
            exact ⟨p, List.mem_cons_of_mem _ hp, hq⟩

theorem inserted_iff {u i : List Expr} {h : Head} : ∀ {l : List Asn} {ws : List (Option (List Value))},
    Each (Writes M x u i) (l.map fun b => ⟨none, .source, (nullRow h).with b⟩) ws ↔
      ∃ added, ws = added.map some ∧ Each (fun b v => Exprs.Ev M x .empty ((nullRow h).with b) i (.ok v)) l added
  | [], [] => ⟨fun _ => ⟨[], rfl, trivial⟩, fun _ => trivial⟩
  | [], _ :: _ => ⟨False.elim, fun ⟨added, h1, h2⟩ => by cases added with | nil => cases h1 | cons => exact h2⟩
  | _ :: _, [] => ⟨False.elim, fun ⟨added, h1, h2⟩ => by cases added with | nil => exact h2 | cons => cases h1⟩
  | b :: l, w :: ws => by
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨v, rfl, h3⟩ := upsert_wrote (side := .source) h1
      obtain ⟨added, rfl, h4⟩ := inserted_iff.1 h2
      exact ⟨v :: added, rfl, h3, h4⟩
    · rintro ⟨added, h1, h2⟩
      match added, h1, h2 with
      | v :: added, h1, ⟨h3, h4⟩ => cases h1; exact ⟨⟨v, rfl, h3⟩, inserted_iff.2 ⟨added, rfl, h4⟩⟩

theorem joined_upsert {h s : Head} {ts ss : List Asn} {hits : List (List Bool)} : joined h s ts.zipIdx ss hits =
    (ts.zipIdx.zip hits).flatMap (matchesOf s ss) ++ (unmatched ss hits).map fun b => ⟨none, .source, (nullRow h).with b⟩ := by
  unfold joined unmatched; rw [List.map_map]; rfl

theorem each_length {R : α → β → Prop} : ∀ {l : List α} {m : List β}, Each R l m → l.length = m.length
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => h.elim
  | _ :: _, _ :: _, h => by simp [each_length h.2]

theorem hits_length {on : Expr} {r : Asn} : ∀ {ss : List Asn} {bs : List Bool}, OnEach.Ev M x .empty (some on) r ss (.ok bs) → bs.length = ss.length
  | [], _, h => by cases h; rfl
  | _ :: _, _, h => by cases h with | cons _ h => simp [hits_length h]

theorem kept_left {ts : List Asn} {hits : List (List Bool)} {f : (Asn × Nat) → Bool} (h : ts.length = hits.length)
    (hf : ∀ a ∈ ts.zipIdx.zip hits, f a.1 = !a.2.any id) :
    (ts.zipIdx.filter f).map (fun q => t.val q.1) = leftOver t (ts.zipIdx.zip hits) := by
  have h1 : (ts.zipIdx.zip hits).map (·.1) = ts.zipIdx := List.map_fst_zip (by simp [h])
  unfold leftOver
  rw [← List.filter_congr hf]
  conv => lhs; rw [← h1, List.filter_map, List.map_map]
  rfl

/-- 題名: 更新と追加の MERGE の後の行は、対応する行を更新し、対応の無いソースの行を加えたものである

変数:
* `s` — ソースの走査
* `on` — 行を対応させる条件
* `u` — 更新した行の値の式
* `i` — 加える行の値の式
* `ts` — テーブルの前の行
* `ss` — ソースの行
* `hits` — テーブルの行ごとに、どのソースの行が対応するか
* `kept` — 前からある行の、後の値
* `added` — 加える行
* `rows` — 後の行 -/
theorem merge_upserts (ht : t.Sound) {s : Scan} {on : Expr} {u i : List Expr} {rows : List (List Value)} :
    Dml.Ev M x t (.merge s on (upsert u i)) (.ok rows) ↔ ∃ ts ss hits kept added,
      Scan.Ev M x .empty t.scan (.ok ts) ∧ InInt64 ts.length ∧ Source M x s ss ∧ Each (fun r bs => OnEach.Ev M x .empty (some on) r ss (.ok bs)) ts hits ∧
      Each (fun a v => Upserted M x t ss u a.1.1 a.2 v) (ts.zipIdx.zip hits) kept ∧
      Each (fun b v => Exprs.Ev M x .empty ((nullRow t.scan.head).with b) i (.ok v)) (unmatched ss hits) added ∧
      (∀ p ∈ (ts.zipIdx.zip hits).zip kept, p.1.2.any id = true → fitsAll t.limits p.2 = true) ∧ (∀ v ∈ added, fitsAll t.limits v = true) ∧
      rows.Perm (kept ++ added) := by
  have hz : ∀ ts : List Asn, ts.zipIdx.map (·.1) = ts := fun ts => List.zipIdx_map_fst 0 ts
  -- what the rows of the join say about the rows of the table
  have facts : ∀ {ts ss : List Asn} {hits : List (List Bool)} {zs : List Act}, Each (fun r bs => OnEach.Ev M x .empty (some on) r ss (.ok bs)) ts hits →
      zs.map (·.1) = joined t.scan.head s.head ts.zipIdx ss hits → (∀ z ∈ zs, z.2.1 = upsertClause z.1.side) →
      (∀ a ∈ ts.zipIdx.zip hits, a.2.length = ss.length) ∧ (∀ a ∈ ts.zipIdx.zip hits, spared zs a.1.2 = !a.2.any id) ∧
      (¬ Clashing (upsert u i) zs ↔ ∀ a ∈ ts.zipIdx.zip hits, (matchesOf s.head ss a).length ≤ 1) := by
    intro ts ss hits zs h4 h5 hn
    have hlen := each_length h4
    have h1 : (ts.zipIdx.zip hits).map (·.1) = ts.zipIdx := List.map_fst_zip (by simp [hlen])
    have nodup : ((ts.zipIdx.zip hits).map (·.1.2)).Nodup := by
      have : (ts.zipIdx.zip hits).map (·.1.2) = ts.zipIdx.map (·.2) := by rw [← h1, List.map_map]; simp [h1]
      rw [this, List.zipIdx_map_snd]; exact List.nodup_range'
    have hl : ∀ a ∈ ts.zipIdx.zip hits, a.2.length = ss.length := fun a ha => by
      obtain ⟨r, _, hr⟩ := each_left h4 a.2 (List.of_mem_zip ha).2
      exact hits_length hr
    have label : ∀ a ∈ ts.zipIdx.zip hits, (zs.map (·.1)).filter (fun j => decide (j.target = some a.1.2)) = matchesOf s.head ss a := fun a ha => by
      rw [h5, joined_upsert, List.filter_append, matches_filter nodup a ha, List.filter_eq_nil_iff.2, List.append_nil]
      intro j hj h1
      obtain ⟨b, _, rfl⟩ := List.mem_map.1 hj
      simp at h1
    have mem : ∀ a ∈ ts.zipIdx.zip hits, ∀ z ∈ zs, z.1.target = some a.1.2 → z.1 ∈ matchesOf s.head ss a := fun a ha z hz h => by
      rw [← label a ha]; exact List.mem_filter.2 ⟨List.mem_map_of_mem hz, decide_eq_true h⟩
    have count : ∀ a ∈ ts.zipIdx.zip hits, (zs.filter fun z => decide (z.1.target = some a.1.2)).length = (matchesOf s.head ss a).length := fun a ha => by
      rw [← label a ha, List.filter_map, List.length_map]; rfl
    have applies : ∀ a ∈ ts.zipIdx.zip hits, a.2.any id = true → ∀ z ∈ zs, z.1.target = some a.1.2 → z.2.1 ≠ 0 := fun a ha hb z hz h h0 => by
      rw [hn z hz] at h0
      rw [(matches_label (mem a ha z hz h)).2.1 h0] at hb
      cases hb
    have writes : ∀ side : Side, upsertClause side ≠ 0 → (written (upsert u i) (upsertClause side)).isSome = true := fun side h => by
      cases side with
      | both => rfl
      | target => exact absurd rfl h
      | source => rfl
    refine ⟨hl, fun a ha => ?_, fun h a ha => ?_, fun h hc => ?_⟩
    · unfold spared
      congr 1
      rw [Bool.eq_iff_iff]
      constructor
      · intro h
        obtain ⟨z, hz, h⟩ := List.any_eq_true.1 h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        cases hb : a.2.any id with
        | true => rfl
        | false => exact absurd ((hn z hz).trans ((matches_label (mem a ha z hz h.1)).2.2 hb)) h.2
      · intro hb
        obtain ⟨b, hb'⟩ := List.exists_mem_of_ne_nil _ (pairs_some (hl a ha) hb)
        have hj : (⟨some a.1.2, .both, a.1.1.with b⟩ : Joined Nat) ∈ matchesOf s.head ss a := by
          rw [matches_some hb]; exact List.mem_map_of_mem hb'
        rw [← label a ha] at hj
        obtain ⟨z, hz, hj⟩ := List.mem_map.1 (List.mem_filter.1 hj).1
        refine List.any_eq_true.2 ⟨z, hz, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨by rw [hj], ?_⟩
        rw [hn z hz, hj]
        exact Nat.one_ne_zero
    · refine Nat.le_of_not_lt fun h2 => h ?_
      cases hb : a.2.any id with
      | false => rw [matches_none hb] at h2; simp at h2
      | true =>
        have h3 := h2
        rw [← count a ha] at h3
        obtain ⟨z, hz⟩ := List.exists_mem_of_length_pos (Nat.lt_trans Nat.zero_lt_one h3)
        have ⟨hz, h4⟩ := List.mem_filter.1 hz
        have h4 := of_decide_eq_true h4
        have h5 : (zs.filter fun z' => decide (z'.1.target = some a.1.2) && decide (z'.2.1 ≠ 0)) = zs.filter fun z' => decide (z'.1.target = some a.1.2) :=
          List.filter_congr fun z' hz' => by
            by_cases h6 : z'.1.target = some a.1.2
            · rw [decide_eq_true h6, Bool.true_and]; exact decide_eq_true (applies a ha hb z' hz' h6)
            · rw [decide_eq_false h6, Bool.false_and]
        exact ⟨z, hz, by rw [hn z hz]; exact writes _ fun h0 => applies a ha hb z hz h4 ((hn z hz).trans h0), by rw [h4]; rfl, by rw [h4, h5]; exact h3⟩
    · obtain ⟨z, hz, h2, h3, h6⟩ := clash_many hc
      obtain ⟨k, h3⟩ := Option.isSome_iff_exists.1 h3
      have hj : z.1 ∈ joined t.scan.head s.head ts.zipIdx ss hits := h5 ▸ List.mem_map_of_mem hz
      rw [joined_upsert] at hj
      rcases List.mem_append.1 hj with hj | hj
      · obtain ⟨a, ha, hj⟩ := List.mem_flatMap.1 hj
        rw [(matches_label hj).1, count a ha] at h6
        exact absurd (h a ha) (Nat.not_le_of_lt h6)
      · obtain ⟨b, _, hj⟩ := List.mem_map.1 hj
        rw [← hj] at h3; cases h3
  rw [merge_ok ht]
  constructor
  · rintro ⟨ts, ss, hits, zs, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    unfold Hits at h4
    rw [hz] at h4
    have hn : ∀ z ∈ zs, z.2.1 = upsertClause z.1.side := fun z hz => upsert_chosen (h6 z hz).1
    obtain ⟨hl, hs, hm⟩ := facts h4 h5 hn
    have hv : ∀ a ∈ ts.zipIdx.zip hits, a.1.1.vals t.ids = some (t.val a.1.1) := fun a ha =>
      ht.vals h1 (List.fst_mem_of_mem_zipIdx (List.of_mem_zip ha).1)
    have hw : Each (Writes M x u i) (zs.map (·.1)) (zs.map (·.2.2)) := each_maps fun z hz => by
      have := (h6 z hz).2; rw [hn z hz] at this; exact this
    rw [h5, joined_upsert] at hw
    obtain ⟨w1, w2, hw0, hw1, hw2⟩ := each_split hw
    obtain ⟨added, rfl, ha⟩ := inserted_iff.1 hw2
    obtain ⟨kept, hk1, hk2, hk3⟩ := upserted_of hw1 hl (hm.1 h7) hv
    have hnews : news zs = w1.filterMap id ++ added := by
      have : news zs = (zs.map (·.2.2)).filterMap id := by rw [List.filterMap_map]; rfl
      rw [this, hw0, List.filterMap_append, List.filterMap_map]; simp
    have fit : ∀ v ∈ news zs, fitsAll t.limits v = true := fun v hv => by
      obtain ⟨z, hz, hv⟩ := List.mem_filterMap.1 hv; exact h8 z hz v hv
    rw [hnews] at fit h9
    refine ⟨ts, ss, hits, kept, added, h1, h2, h3, h4, hk1, ha, fun p hp hq => fit _ (List.mem_append_left _ (hk3 p hp hq)),
      fun v hv => fit v (List.mem_append_right _ hv), h9.trans ?_⟩
    rw [kept_left (each_length h4) hs, ← List.append_assoc]
    exact hk2.append_right _
  · rintro ⟨ts, ss, hits, kept, added, h1, h2, h3, h4, hk, ha, h7, h8, h9⟩
    have hl : ∀ a ∈ ts.zipIdx.zip hits, a.2.length = ss.length := fun a ha => by
      obtain ⟨r, _, hr⟩ := each_left h4 a.2 (List.of_mem_zip ha).2
      exact hits_length hr
    have hv : ∀ a ∈ ts.zipIdx.zip hits, a.1.1.vals t.ids = some (t.val a.1.1) := fun a ha =>
      ht.vals h1 (List.fst_mem_of_mem_zipIdx (List.of_mem_zip ha).1)
    obtain ⟨hone, w1, hw1, hk2, hk3⟩ := upserted_from (i := i) (s := s.head) hk hl hv
    have hw := each_append hw1 ((inserted_iff (u := u) (h := t.scan.head)).2 ⟨added, rfl, ha⟩)
    rw [← joined_upsert, ← List.map_id (joined _ _ _ _ _)] at hw
    obtain ⟨ps, hp1, hp2, hp3⟩ := each_pairs.1 hw
    let zs : List Act := ps.map fun p => (p.1, upsertClause p.1.side, p.2)
    have h5 : zs.map (·.1) = joined t.scan.head s.head ts.zipIdx ss hits := by rw [← hp1]; simp [zs]
    have hn : ∀ z ∈ zs, z.2.1 = upsertClause z.1.side := fun z hz => by obtain ⟨p, _, rfl⟩ := List.mem_map.1 hz; rfl
    obtain ⟨_, hs, hm⟩ := facts h4 h5 hn
    have hnews : news zs = w1.filterMap id ++ added := by
      have : news zs = (ps.map (·.2)).filterMap id := by simp only [news, zs, List.filterMap_map]; rfl
      rw [this, ← hp3, List.filterMap_append, List.filterMap_map]; simp
    refine ⟨ts, ss, hits, zs, h1, h2, h3, by unfold Hits; rw [hz]; exact h4, h5, fun z hz => ?_, hm.2 hone, fun z hz v hv => ?_, ?_⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
      exact ⟨upsert_choice, hp2 p hp⟩
    · have : v ∈ news zs := List.mem_filterMap.2 ⟨z, hz, hv⟩
      rw [hnews] at this
      rcases List.mem_append.1 this with h | h
      · obtain ⟨p, hp, hq, rfl⟩ := hk3 v h; exact h7 p hp hq
      · exact h8 v h
    · rw [hnews, kept_left (each_length h4) hs, ← List.append_assoc]
      exact h9.trans (hk2.symm.append_right _)

/-! ## One statement and its nodes -/

theorem put_rows {ts : List SqlType} {E : Except Err (List (List Value)) → Prop} {rows : List (List Value)} :
    Put ts E (.ok rows) ↔ ∃ new, E (.ok new) ∧ writeAll ts new = some rows := by
  constructor
  · rintro ⟨res, h1, h2⟩
    match res, h1, h2 with
    | .error _, _, h2 => cases h2
    | .ok new, h1, h2 =>
      refine ⟨new, h1, ?_⟩
      replace h2 : Except.ok rows = stored ts new := h2
      unfold stored at h2
      split at h2
      · rename_i h3; cases h2; exact h3
      · cases h2
  · rintro ⟨new, h1, h2⟩
    refine ⟨.ok new, h1, ?_⟩
    change Except.ok rows = stored ts new
    unfold stored; rw [h2]

/-- 意味: 対象のテーブル `target` を、いつも書き換える文。INSERT、UPDATE、DELETE、MERGE、TRUNCATE と、CREATE OR REPLACE。 -/
def Command.rewrites (target : String) : Command → Prop
  | .dml t _ => t.name = target
  | .create n m _ _ => n = target ∧ m = .replace
  | .empty .. | .drop .. | .set .. | .assert _ | .query .. | .gated .. => False

theorem rewrites_step {target : String} {c : Command} (hc : c.rewrites target) {E : String → Option Bool} {T : Tables} {st' : State} :
    Step.Ev M E T [] c (.ok st') ↔ ∃ rows, Command.Ev M T c (.ok [rows]) ∧ st' = [(target, some rows)] := by
  match c, hc with
  | .dml t d, hc =>
    obtain rfl : t.name = target := hc
    constructor
    · intro h
      cases h with
      | run _ h => cases h with | dml h => exact ⟨_, .dml h, rfl⟩
      | keep h _ => cases h
    · rintro ⟨rows, h, rfl⟩
      exact .run (rs := [rows]) trivial h
  | .create n m p q, hc =>
    obtain ⟨rfl, rfl⟩ := hc
    constructor
    · intro h
      cases h with
      | run _ h => cases h with | create h => exact ⟨_, .create h, rfl⟩
      | keep h _ => cases h
    · rintro ⟨rows, h, rfl⟩
      exact .run (rs := [rows]) (.inl rfl) h

theorem steps_names {may : List String} {others : List (String × String)} {target final : String} : ∀ {cs : List Command} {i : Nat} {s s' : Names} {ns : List Node} {ms : List String},
    Script.steps may others target final i s cs = .ok (ns, ms, s') → ms.length = cs.length
  | [], _, _, _, _, _, h => by cases h; rfl
  | c :: cs, i, s, s', ns, ms, h => by
    simp only [Script.steps, bind, Except.bind] at h
    repeat' split at h
    all_goals first | (cases h; done) | skip
    all_goals
      rename_i h2
      cases h
      simp [steps_names h2]

/-- 題名: スクリプトを直したノードのうち、文の式を計算するものの名前が、1 つの SQL の文に共通の部分で一致すれば、それらは書かれた同じ文のものである

変数:
* `helpers` — 対象のほかに、スクリプトが書いてよいテーブル
* `start` — スクリプトの前に分かっていること
* `target`、`final` — 対象のテーブルと、その最後の版の名前
* `cs` — スクリプトの文
* `ns`、`ms` — 直したノードと、文ごとの、式を計算するノードの名前 -/
theorem nodes_together {helpers : List String} {start : Names} {target final : String} {cs : List Command} {ns : List Node} {ms : List String}
    (h : Script.nodes helpers start target final cs = .ok (ns, ms)) : Script.together cs ms = true := by
  unfold Script.nodes at h
  simp only [bind, Except.bind, noScript, refuse] at h
  repeat' split at h
  all_goals first | (cases h; done) | skip
  rename_i h1
  cases h
  simpa using h1

/-- 題名: 操作を直したノードのうち、文の式を計算するものの名前が、1 つの SQL の文に共通の部分で一致すれば、それらは書かれた同じ文のものである

変数:
* `others` — ほかに書いてよいテーブルと、その最後の版の名前
* `start` — スクリプトの前に分かっていること
* `target` — 途中の版の名前の頭に付ける名前
* `cs` — スクリプトの文
* `ns`、`ms`、`s` — 直したノード、文ごとの、式を計算するノードの名前、スクリプトの後に分かっていること -/
theorem tables_together {others : List (String × String)} {start : Names} {target : String} {cs : List Command} {ns : List Node} {ms : List String} {s : Names}
    (h : Script.tables others start target cs = .ok (ns, ms, s)) : Script.together cs ms = true := by
  unfold Script.tables at h
  simp only [bind, Except.bind, noScript, refuse] at h
  repeat' split at h
  all_goals first | (cases h; done) | skip
  rename_i h1
  cases h
  simpa using h1

/-- 題名: 行を変える文の後のテーブルは、文が作る行を、列の型で書き込んだものである

変数:
* `T` — 文が読むテーブルの内容
* `t` — 対象のテーブル
* `d` — INSERT、UPDATE、DELETE、MERGE、TRUNCATE のどれか
* `new` — 文が作る行
* `rows` — 書き込んだ行 -/
theorem change_writes {T : Tables} {d : Dml} {rows : List (List Value)} :
    Command.Ev M T (.dml t d) (.ok [rows]) ↔ ∃ new, Dml.Ev M (.mk T []) t d (.ok new) ∧ writeAll t.types new = some rows :=
  Iff.trans ⟨fun h => by cases h with | dml h => exact h, .dml⟩ put_rows

/-- 題名: CREATE OR REPLACE TABLE の後のテーブルは、問い合わせの結果を書き込んだものである

変数:
* `T` — 文が読むテーブルの内容
* `n` — テーブルの名前
* `temp` — スクリプトの間だけのテーブルかどうか
* `q` — 問い合わせ
* `new` — 問い合わせの結果
* `rows` — 書き込んだ行 -/
theorem replace_writes {T : Tables} {n : String} {temp : Bool} {q : Stmt} {rows : List (List Value)} :
    Command.Ev M T (.create n .replace temp q) (.ok [rows]) ↔ ∃ new, Stmt.Ev M T q (.ok new) ∧ writeAll q.types new = some rows :=
  Iff.trans ⟨fun h => by cases h with | create h => exact h, .create⟩ put_rows

/-- 題名: テーブルを書き換える 1 つの文を直したノードは、その文が書く内容を、ちょうど同じだけ許す

変数:
* `M` — ノードごとの、関数の意味
* `T` — 外部のテーブルの内容
* `its` — 文より前のノードの内容
* `start` — 文の前に分かっていること
* `target` — 対象のテーブル
* `final` — 文の後の対象の名前
* `c` — 文
* `ns` — 直したノード
* `ms` — 文の式を計算するノードの名前
* `m` — その名前
* `rows` — 文の後の対象の行 -/
theorem one_statement {M : String → Meaning} {T : Tables} {its : List (String × Item)} {start : Names} (hP : ∀ n, Helpers (M n)) {helpers : List String}
    {target final : String} {c : Command} {ns : List Node} {ms : List String} (h : Script.nodes helpers start target final [c] = .ok (ns, ms))
    (hr : start.Right T its) (hc : c.rewrites target) : ∃ m, ms = [m] ∧ ∀ rows,
      (∃ its', Nodes.Ev T M its ns (.ok its') ∧ its'.lookup final = some (.table rows)) ↔ Command.Ev (M m) (before T its start (M m)) c (.ok [rows]) := by
  have hl : ms.length = 1 := by
    have h := h
    unfold Script.nodes at h
    simp only [bind, Except.bind, noScript, refuse] at h
    repeat' split at h
    all_goals first | (cases h; done) | skip
    all_goals
      rename_i v h2 _ _ _
      cases h
      exact steps_names h2
  match ms, hl with
  | [m], _ =>
    refine ⟨m, rfl, fun rows => ((script_nodes hP h hr).1 rows).trans ?_⟩
    constructor
    · rintro ⟨st, h1, h2⟩
      cases h1 with
      | next h3 h4 =>
        cases h4
        obtain ⟨rows', h5, rfl⟩ := (rewrites_step hc).1 h3
        rw [List.lookup_cons_self] at h2
        cases h2
        exact h5
    · intro h1
      exact ⟨_, .next ((rewrites_step hc).2 ⟨rows, h1, rfl⟩) .done, List.lookup_cons_self⟩

end Flowtract.GoogleSql.Tree
