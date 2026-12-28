import Flowtract.GoogleSql.Core.Merge.Rows

/-!
# Flowtract.GoogleSql.Core.Keeps — where the rows of a query come from

For a unique key it is often enough to know that every row of a query stems from a row of a table and that no row of the table is used
twice. `Den.Keeps` says that, and it is put together operator by operator, without a word about errors: it holds for every choice
of the engine. `Rel.quiet` is the part of the plans for which nothing has to be shown about failures.
-/

namespace Flowtract.GoogleSql.Core

/-- Two elements with the same key are one, where no key occurs twice. -/
theorem eq_of_key {α β : Type} {k : α → β} : ∀ {l : List α}, (l.map k).Nodup → ∀ {a b}, a ∈ l → b ∈ l → k a = k b → a = b
  | x :: l, h, a, b, ha, hb, e => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    rcases List.mem_cons.1 ha with e1 | h3 <;> rcases List.mem_cons.1 hb with e2 | h4
    · rw [e1, e2]
    · exact absurd (e1 ▸ e ▸ List.mem_map_of_mem h4) h1
    · exact absurd (e2 ▸ e ▸ List.mem_map_of_mem h3) h1
    · exact eq_of_key h2 h3 h4 e

/-! ## The rows of a join -/

/-- 題名: 左外部結合の行は、条件に合う組と、相手の無い左の行に NULL を足したものである（内部結合では、組だけ） -/
theorem Den.mem_join {outer : Bool} {wr : Nat} {on : CellFn} {ls rs : List Row} {r : Row} :
    r ∈ (ls.flatMap fun a => Den.leftRows outer wr a (Den.matched on a rs)) ↔ ∃ a ∈ ls,
      (∃ b ∈ rs, (on (Row.full (a ++ b))).val.isTrue = true ∧ r = a ++ b) ∨
        (outer = true ∧ (∀ b ∈ rs, (on (Row.full (a ++ b))).val.isTrue = false) ∧ r = a ++ nulls wr) := by
  rw [List.mem_flatMap]
  refine exists_congr fun a => and_congr_right fun _ => ?_
  unfold Den.leftRows
  cases he : (Den.matched on a rs).isEmpty with
  | true =>
    have none : ∀ b ∈ rs, (on (Row.full (a ++ b))).val.isTrue = false := fun b hb => by
      have := List.filter_eq_nil_iff.1 (List.isEmpty_iff.1 he) b hb
      simpa using this
    cases outer
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.isEmpty_iff.1 he, List.map_nil, List.not_mem_nil, false_iff, false_and, or_false]
      rintro ⟨b, hb, h, -⟩; rw [none b hb] at h; cases h
    · simp only [Bool.and_self, ↓reduceIte, List.mem_singleton, true_and]
      refine ⟨fun h => .inr ⟨none, h⟩, ?_⟩
      rintro (⟨b, hb, h, -⟩ | ⟨-, h⟩)
      · rw [none b hb] at h; cases h
      · exact h
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.mem_map, Den.matched, List.mem_filter]
    constructor
    · rintro ⟨b, ⟨hb, h⟩, rfl⟩; exact .inl ⟨b, hb, h, rfl⟩
    · rintro (⟨b, hb, h, rfl⟩ | ⟨-, none, -⟩)
      · exact ⟨b, ⟨hb, h⟩, rfl⟩
      · have : Den.matched on a rs = [] := List.filter_eq_nil_iff.2 fun b hb => by rw [none b hb]; decide
        rw [this] at he; cases he

/-- A row has at most one partner, if all its partners have one key and no key occurs twice. -/
theorem Den.matched_one {β : Type} {k : Row → β} {on : CellFn} {a : Row} {rs : List Row} {c : β} (hs : (rs.map k).Nodup)
    (hon : ∀ b ∈ rs, (on (Row.full (a ++ b))).val.isTrue = true → k b = c) : (Den.matched on a rs).length ≤ 1 := by
  have h : ((Den.matched on a rs).map k).Nodup := (List.filter_sublist.map k).nodup hs
  have hm : ∀ x ∈ Den.matched on a rs, k x = c := fun x hx => hon x (List.mem_filter.1 hx).1 (List.mem_filter.1 hx).2
  match e : Den.matched on a rs with
  | [] | [_] => simp
  | b :: b' :: _ =>
    rw [e] at h hm
    simp [hm b List.mem_cons_self, hm b' (List.mem_cons_of_mem _ List.mem_cons_self)] at h

/-- 意味: 結果の行を `f` で見たものが、`xs` からいくつかの要素を除いて並べ替えたものであること。`xs` の 1 つの要素が 2 回使われることは無い。 -/
def Den.Keeps {β : Type} (d : Den) (f : Row → β) (xs : List β) : Prop := Below (d.rows.map f) xs

namespace Den.Keeps

variable {w : World} {db : Database} {ch : Choice} {s : Site} {out : Cells} {β : Type} {f : Row → β} {xs : List β}

theorem scan {n : String} {t : Table} (h : db n = some t) : ((Rel.scan n).den w db ch s out).Keeps f (t.map f) :=
  .of_perm ((Rel.scan_rows h).map f)

theorem filter {p : Expr} {q : Rel} (h : (q.den w db (ch.kid 0) (s.under p.drops) out).Keeps f xs) : ((Rel.filter p q).den w db ch s out).Keeps f xs :=
  (Below.of_sublist ((Rel.filter_sub.trans List.filter_sublist).map f)).trans h

theorem project {es : List Expr} {q : Rel} (h : (q.den w db (ch.kid 0) (s.at 0) out).Keeps (fun r => f (rowOf (exprsOf w.env out es) r)) xs) :
    ((Rel.project es q).den w db ch s out).Keeps f xs := by
  refine (Below.of_sublist (Rel.project_sub.map f)).trans ?_
  rw [List.map_map]; exact h

/-- A subquery in an expression adds a column, which `f` does not look at. -/
theorem apply {k : SubKind} {n : Nat} {sub q : Rel} (h : (q.den w db (ch.kid 0) (s.at 0) out).Keeps f xs)
    (hf : ∀ r ∈ (q.den w db (ch.kid 0) (s.at 0) out).rows, ∀ v : Value, f (r ++ [v]) = f r) :
    ((Rel.apply k n sub q).den w db ch s out).Keeps f xs := by
  unfold Den.Keeps
  simp only [Rel.den, Den.apply, Den.append, Den.settle_rows]
  generalize q.den w db (ch.kid 0) (s.at 0) out = d at h hf ⊢
  split
  · rw [List.map_map]
    refine .trans (.of_perm (.of_eq ?_)) h
    rw [← zipIdx_map_fst' f d.rows]
    exact List.map_congr_left fun x hx => hf x.1 (List.fst_mem_of_mem_zipIdx hx) _
  · exact .of_sublist (List.nil_sublist _)

/-- A window function adds a column. -/
theorem window {part : List Expr} {order : List (Expr × Dir)} {g : WinFn} {args : List Expr} {q : Rel}
    (h : (q.den w db (ch.kid 0) (s.at 0) out).Keeps f xs)
    (hf : ∀ r ∈ (q.den w db (ch.kid 0) (s.at 0) out).rows, ∀ v : Value, f (r ++ [v]) = f r) :
    ((Rel.window part order g args q).den w db ch s out).Keeps f xs := by
  unfold Den.Keeps
  simp only [Rel.den, Den.window]
  generalize q.den w db (ch.kid 0) (s.at 0) out = d at h hf ⊢
  generalize Den.settle _ _ d = d' , hd : Den.settle _ _ d = d'
  have hs : d'.rows.Sublist d.rows := by
    rw [← hd, Den.settle_rows]; split
    · exact .refl _
    · exact List.nil_sublist _
  rw [List.map_map]
  refine .trans (.of_perm ?_) ((Below.of_sublist (hs.map f)).trans h)
  refine .trans (.of_eq (List.map_congr_left (g := f ∘ (·.1)) fun x hx => ?_)) ?_
  · exact hf x.1 (hs.subset ((Den.windowOf_perm).mem_iff.1 (List.mem_map_of_mem hx))) _
  · rw [← List.map_map]; exact (Den.windowOf_perm).map f

/-- An inner or a left join in which every left row has at most one partner. `f` looks at the left columns only. -/
theorem join {k : JoinKind} (hk : k.outerRight = false) {wl wr : Nat} {on : Expr} {l r : Rel}
    (h : (l.den w db (ch.kid 0) (s.left k) out).Keeps f xs)
    (hf : ∀ a ∈ (l.den w db (ch.kid 0) (s.left k) out).rows, ∀ b : Row, f (a ++ b) = f a)
    (one : ∀ a ∈ (l.den w db (ch.kid 0) (s.left k) out).rows,
      (Den.matched (on.eval w.env out) a (r.den w db (ch.kid 1) (s.right k) out).rows).length ≤ 1) :
    ((Rel.join k wl wr on l r).den w db ch s out).Keeps f xs := by
  unfold Den.Keeps
  simp only [Rel.den, Den.join, hk, Bool.false_eq_true, ↓reduceIte, List.append_nil, Den.settle_rows]
  generalize l.den w db (ch.kid 0) (s.left k) out = d at h hf one ⊢
  generalize r.den w db (ch.kid 1) (s.right k) out = d' at one ⊢
  split
  · refine .trans (.of_sublist (flatMap_keys_sublist fun a ha => ?_)) h
    unfold Den.leftRows
    split
    · simp [hf a ha]
    · match hm : Den.matched (on.eval w.env out) a d'.rows, one a ha with
      | [], _ => simp
      | [b], _ => simp [hf a ha]
      | _ :: _ :: _, h => simp at h
  · exact .of_sublist (List.nil_sublist _)

theorem nodup {d : Den} (h : d.Keeps f xs) (hx : xs.Nodup) : (d.rows.map f).Nodup := Below.nodup h hx
theorem mem {d : Den} (h : d.Keeps f xs) {r : Row} (hr : r ∈ d.rows) : f r ∈ xs := Below.mem h (List.mem_map_of_mem hr)

end Den.Keeps

/-- 題名: 窓関数の結果の行は、もとの問い合わせの行に、値を 1 つ足したものである（エラーがありうる場合も）

**Asks nothing about errors**, as `Rel.project_sub` and `Rel.filter_sub`: for the facts about the source rows that a MERGE or a check of written rows asks for
before it is known that no error is possible. -/
theorem Rel.window_mem {w : World} {db : Database} {ch : Choice} {s : Site} {out : Cells} {part : List Expr} {order : List (Expr × Dir)} {g : WinFn}
    {args : List Expr} {q : Rel} {r : Row} (h : r ∈ ((Rel.window part order g args q).den w db ch s out).rows) :
    ∃ x ∈ (q.den w db (ch.kid 0) (s.at 0) out).rows, ∃ v : Value, r = x ++ [v] := by
  simp only [Rel.den, Den.window] at h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
  have := (Den.windowOf_perm).mem_iff.1 (List.mem_map_of_mem (f := (·.1)) hx)
  rw [Den.settle_rows] at this
  split at this
  · exact ⟨_, this, _, rfl⟩
  · cases this

/-- 題名: 式の中のサブクエリを計算した行は、もとの問い合わせの行に、値を 1 つ足したものである（エラーがありうる場合も）

**Asks nothing about errors**: `Rel.window_mem` for a scalar subquery, EXISTS or IN (`Rel.apply`). -/
theorem Rel.apply_mem {w : World} {db : Database} {ch : Choice} {s : Site} {out : Cells} {k : SubKind} {n : Nat} {sub q : Rel} {r : Row}
    (h : r ∈ ((Rel.apply k n sub q).den w db ch s out).rows) : ∃ x ∈ (q.den w db (ch.kid 0) (s.at 0) out).rows, ∃ v : Value, r = x ++ [v] := by
  simp only [Rel.den, Den.apply, Den.append, Den.settle_rows] at h
  split at h
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    exact ⟨x.1, List.fst_mem_of_mem_zipIdx hx, _, rfl⟩
  · cases h

/-! ## Plans about whose failures nothing has to be shown -/

/-- 意味: 集計関数が、どの値の上でも失敗しないこと。 -/
def AggFn.quiet : AggFn → Bool
  | .countStar | .count | .countDistinct | .min | .max | .arrayAgg => true
  | .of _ a => a.quiet
  | _ => false

/-- 意味: 窓関数が、どの値の上でも失敗しないこと。行の番号と、行ごとに新しい値を返す `RAND()` と `GENERATE_UUID()` など。 -/
def WinFn.quiet : WinFn → Bool
  | .rowNumber | .pos (.fresh _) .. => true
  | _ => false

theorem WinFn.quiet_safe {D : Decls} {rows : List Row} : ∀ {f : WinFn}, f.quiet = true → f.Safe D rows
  | .rowNumber, _ => trivial
  | .pos (.fresh _) .., _ => fun _ _ => rfl

/-- 意味: 失敗について示すことが残らない計画であること。式はどれも失敗せず、1 行を返すサブクエリは、形だけから高々 1 行と分かる。 -/
def Rel.quiet : Rel → Bool
  | .scan _ | .values .. => true
  | .filter p q => p.static && q.quiet
  | .project es q => es.all (·.static) && q.quiet
  | .distinct q => q.quiet
  | .limit order _ q => (order.map (·.1)).all (·.static) && q.quiet
  | .unnest e _ q => e.static && q.quiet
  | .join _ _ _ on l r => on.static && l.quiet && r.quiet
  | .union l r => l.quiet && r.quiet
  | .agg keys aggs q => (keys ++ aggs.flatMap (·.args)).all (·.static) && aggs.all (·.fn.quiet) && q.quiet
  | .window part order f args q => f.quiet && (part ++ order.map (·.1) ++ args).all (·.static) && q.quiet
  | .apply k _ sub q => q.quiet && sub.quiet && (decide (k = .exists) || sub.single)
  | _ => false

theorem AggFn.quiet_safe {D : Decls} {rows : List Row} : ∀ {a : AggFn}, a.quiet = true → a.Safe D rows
  | .countStar, _ | .count, _ | .countDistinct, _ | .min, _ | .max, _ | .arrayAgg, _ => trivial
  | .of _ a, h => fun _ _ => ⟨AggFn.quiet_safe (a := a) h, fun _ _ => AggFn.quiet_safe (a := a) h⟩

/-- 題名: 失敗について示すことが残らないと形から分かる計画は、どの入力の上でも、残された失敗の可能性を持たない -/
theorem Rel.quiet_risks {D : Decls} {w : World} {db : Database} : ∀ (q : Rel), q.quiet = true → ∀ (ch : Choice) (s : Site) (o : Cells),
    q.Risks D w db ch s o
  | .scan _, _, _, _, _ | .values .., _, _, _, _ => trivial
  | .filter p q, h, ch, s, o => by
    simp only [Rel.quiet, Bool.and_eq_true] at h
    exact ⟨q.quiet_risks h.2 _ _ _, exprsSafe_static (by simpa using h.1)⟩
  | .project es q, h, ch, s, o => by
    simp only [Rel.quiet, Bool.and_eq_true] at h
    exact ⟨q.quiet_risks h.2 _ _ _, exprsSafe_static h.1⟩
  | .distinct q, h, ch, s, o => q.quiet_risks h _ _ _
  | .limit order _ q, h, ch, s, o => by
    simp only [Rel.quiet, Bool.and_eq_true] at h
    exact ⟨q.quiet_risks h.2 _ _ _, exprsSafe_static h.1⟩
  | .unnest e _ q, h, ch, s, o => by
    simp only [Rel.quiet, Bool.and_eq_true] at h
    exact ⟨q.quiet_risks h.2 _ _ _, exprsSafe_static (by simpa using h.1)⟩
  | .join _ _ _ on l r, h, ch, s, o => by
    simp only [Rel.quiet, Bool.and_eq_true] at h
    exact ⟨l.quiet_risks h.1.2 _ _ _, r.quiet_risks h.2 _ _ _, exprsSafe_static (by simpa using h.1.1)⟩
  | .union l r, h, ch, s, o => by
    simp only [Rel.quiet, Bool.and_eq_true] at h
    exact ⟨l.quiet_risks h.1 _ _ _, r.quiet_risks h.2 _ _ _⟩
  | .agg keys aggs q, h, ch, s, o => by
    simp only [Rel.quiet, Bool.and_eq_true] at h
    exact ⟨q.quiet_risks h.2 _ _ _, exprsSafe_static h.1.1, fun a ha =>
      have := List.all_eq_true.1 h.1.2 a ha
      ⟨fun _ _ _ => AggFn.quiet_safe this, fun _ _ _ _ => AggFn.quiet_safe this⟩⟩
  | .window part order f args q, h, ch, s, o => by
    simp only [Rel.quiet, Bool.and_eq_true] at h
    exact ⟨q.quiet_risks h.2 _ _ _, exprsSafe_static h.1.2, fun _ _ _ _ _ => WinFn.quiet_safe h.1.1, fun _ _ _ _ _ _ => WinFn.quiet_safe h.1.1⟩
  | .apply k _ sub q, h, ch, s, o => by
    simp only [Rel.quiet, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    refine ⟨q.quiet_risks h.1.1 _ _ _, sub.quiet_risks h.1.2 _ _ _, fun hk hs => ?_, fun i c _ => ⟨sub.quiet_risks h.1.2 _ _ _, fun hk hs => ?_⟩⟩ <;>
      (rcases h.2 with e | e
       · rw [e] at hk; cases hk
       · rw [hs] at e; cases e)

end Flowtract.GoogleSql.Core
