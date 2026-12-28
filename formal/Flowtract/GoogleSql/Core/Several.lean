import Flowtract.GoogleSql.Core.Lemmas
import Flowtract.GoogleSql.Core.Established

/-!
# Flowtract.GoogleSql.Core.Several — goals of a pipeline of several tables

`Closure.Goal.single` reduces the goal of one table to the risks of its query and a statement
about its rows. `Closure.Goal.tables` does the same for a pipeline: one table after the other, each
over the rows the tables before it have stored.
-/

namespace Flowtract.GoogleSql.Core

theorem Decls.Fits.set {D : Decls} {db : Database} (h : D.Fits db) {n : String} {cols : List SqlType} {t : Table}
    (ht : ∀ r ∈ t, r.Stored cols) : (D.set n cols).Fits (db.set n t) := by
  intro m ts hm
  unfold Decls.set at hm
  unfold Database.set
  dsimp only at hm ⊢
  split at hm
  · cases hm; rename_i e; exact ⟨t, by simp [e], fun r hr => (ht r hr).held⟩
  · rename_i e; simpa [e] using h m ts hm

/-- What is computed above a condition was computed below it, on the rows it drops too. -/
theorem Rel.filter_reach {w : World} {db : Database} {ch : Choice} {s : Site} {out : Cells} {p : Expr} {q : Rel} {c : Cells}
    (h : c ∈ ((Rel.filter p q).den w db ch s out).reach) : c ∈ (q.den w db (ch.kid 0) (s.under p.drops) out).reach := by
  simp only [Rel.den, Den.filter] at h
  generalize q.den w db (ch.kid 0) (s.under p.drops) out = d at h ⊢
  have early : ∀ {c : Cells} {b : Bool} {p : Part} {f : Row → Bool}, c ∈ ((d.settle b p).rows.filter f).map Row.full ++ (d.settle b p).late →
      c ∈ d.reach := fun h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h
      exact Den.settle_reach_mem (Den.mem_reach.2 (.inl ⟨r, (List.mem_filter.1 hr).1, rfl⟩))
    · exact Den.settle_late_mem h
  rcases Den.mem_reach.1 h with ⟨r, hr, rfl⟩ | h | h
  · exact Den.settle_reach_mem (Den.mem_reach.2 (.inl ⟨r, (List.mem_filter.1 hr).1, rfl⟩))
  · exact early (((ch.here.part 0).sub _).subset h)
  · rcases List.mem_append.1 h with h | h
    · exact early h
    · exact Den.settle_reach_mem (Den.mem_reach.2 (.inr (.inr h)))

/-- A row of a join made before another one is a pair of rows of the two sides, or a row of the left side without a partner, filled with NULL. -/
theorem Den.reordered_mem {k : JoinKind} {wr : Nat} {on : CellFn} {l r : Den} {c : Cells} (h : c ∈ Den.reordered k wr on l r) :
    ∃ a ∈ l.reach, (∃ b ∈ r.reach, c = a ++ b) ∨ (k.outerLeft = true ∧ c = a ++ (nulls wr).full ∧
      Den.unmatched on (a ++ (nulls wr).full) (r.rows.map (a ++ ·.full)) = true) := by
  have pair : ∀ {a : Cells} {bs : List Cells}, c ∈ Den.partners on a bs → ∃ b ∈ bs, c = a ++ b := fun h => by
    obtain ⟨b, hb, e⟩ := List.mem_map.1 (List.mem_filter.1 h).1; exact ⟨b, hb, e.symm⟩
  have full : ∀ {d : Den} {b : Cells}, b ∈ d.rows.map Row.full → b ∈ d.reach := fun h => List.mem_append_left _ (List.mem_append_left _ h)
  have late : ∀ {d : Den} {b : Cells}, b ∈ d.late → b ∈ d.reach := fun h => List.mem_append_left _ (List.mem_append_right _ h)
  unfold Den.reordered at h
  split at h
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨a, ha, h⟩ := List.mem_flatMap.1 h
      obtain ⟨b, hb, e⟩ := pair h; exact ⟨a, full ha, .inl ⟨b, late hb, e⟩⟩
    · obtain ⟨a, ha, h⟩ := List.mem_flatMap.1 h
      obtain ⟨b, hb, e⟩ := pair h; exact ⟨a, late ha, .inl ⟨b, List.mem_append_left _ hb, e⟩⟩
  · obtain ⟨a, ha, h⟩ := List.mem_flatMap.1 h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨b, hb, e⟩ := pair h; exact ⟨a, late ha, .inl ⟨b, full hb, e⟩⟩
    · split at h
      · rename_i hu; exact ⟨a, late ha, .inr ⟨rfl, List.mem_singleton.1 h, hu⟩⟩
      · cases h
  · cases h

/-- **The row `a` of one side of a join, one of whose results are `rows`, has no partner**: the condition is TRUE for none of its pairs `cs`. The row
is one of those results, or at least the columns the condition reads of it are there; `c` is the row filled with NULL.

意味: 結合の片側の行 `a` に、相手が無いこと。行の組 `cs` のどれでも、条件に値があり、それが TRUE でない。`a` は、その側の結果の行 `rows` のどれかか、
少なくとも条件が読む列がそろった行である。`c` は、`a` に NULL を補った行。 -/
def Unpaired (on : CellFn) (rows : List Row) (a c : Cells) (cs : List Cells) : Prop :=
  (a ∈ rows.map Row.full ∨ (on c).ok = true ∨ (on c).errs ≠ []) ∧ ∀ c ∈ cs, (on c).ok = true ∧ (on c).val ≠ some (.bool true)

theorem Unpaired.of_none {on : CellFn} {rows : List Row} {a c : Cells} {cs : List Cells} (h : NonePasses on c cs) : Unpaired on rows a c cs :=
  ⟨.inr h.1, h.2⟩

/-- **What an expression above a join has to be shown safe on**: a pair of rows of the two sides, whatever the condition of the join says of it; a
row of one side while the columns of the other are not there yet; and, of a side the join keeps, a row filled with NULL. Such a row has no partner,
unless something can drop the partner first: a condition or an inner join above the join (`s.above`), or one inside the other side (`Rel.drops`).
So over a join with nothing of that kind, a column of the other side is NULL only for a row without a partner, and a premise that every row has one
excludes it. Every row of the sides may be one that a condition or another join drops.

**結合の上の式が評価されうる行は、次のどれか。両側の行の組（結合の条件が成り立つとは限らない）、もう一方の側の列がまだ無い片側の行、外部結合が残す側の行に
NULL を補ったもの。NULL を補った行に、結合の相手がいることがあるのは、結合の上か、もう一方の側の中に、行を落としうる条件や内部結合があるときだけである。** -/
theorem Rel.join_reach {w : World} {db : Database} {ch : Choice} {s : Site} {out : Cells} {k : JoinKind} {wl wr : Nat} {on : Expr} {l r : Rel} {c : Cells}
    (h : c ∈ ((Rel.join k wl wr on l r).den w db ch s out).reach) :
    (∃ a ∈ (l.den w db (ch.kid 0) (s.left k) out).reach, (∃ b ∈ (r.den w db (ch.kid 1) (s.right k) out).reach, c = a ++ b) ∨ c = a ++ absent wr ∨
        (k.outerLeft = true ∧ c = a ++ (nulls wr).full ∧ (s.above = true ∨ r.drops = true ∨
          Unpaired (on.eval w.env out) (l.den w db (ch.kid 0) (s.left k) out).rows a (a ++ (nulls wr).full)
            ((r.den w db (ch.kid 1) (s.right k) out).rows.map (a ++ ·.full))))) ∨
      ∃ b ∈ (r.den w db (ch.kid 1) (s.right k) out).reach, c = absent wl ++ b ∨ (k.outerRight = true ∧ c = (nulls wl).full ++ b ∧
        (s.above = true ∨ l.drops = true ∨
          Unpaired (on.eval w.env out) (r.den w db (ch.kid 1) (s.right k) out).rows b ((nulls wl).full ++ b)
            ((l.den w db (ch.kid 0) (s.left k) out).rows.map (·.full ++ b)))) := by
  simp only [Rel.den, Den.join] at h
  generalize ch.here.joined = joined at h
  generalize l.den w db (ch.kid 0) (s.left k) out = L at h ⊢
  generalize r.den w db (ch.kid 1) (s.right k) out = R at h ⊢
  have made : (L.ok && R.ok && (Den.pairs L.rows R.rows).all fun x => (on.eval w.env out (Row.full x)).ok) = true → ∀ a ∈ L.rows, ∀ b ∈ R.rows,
      (on.eval w.env out (Row.full (a ++ b))).ok = true := fun h a ha b hb =>
    List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).2 _ (List.mem_flatMap.2 ⟨a, ha, List.mem_map_of_mem hb⟩)
  generalize (L.ok && R.ok && _) = ready at h made
  have rows : ∀ (D : Den) (p : Part) {r : Row}, r ∈ (D.settle ready p).rows → ready = true ∧ r ∈ D.rows := fun D p r h => by
    rw [Den.settle_rows] at h
    cases ready with
    | true => exact ⟨rfl, h⟩
    | false => cases h
  have hl : ∀ {c}, c ∈ (L.settle ready (ch.here.part 1)).reach → c ∈ L.reach := Den.settle_reach_mem
  have hr : ∀ {c}, c ∈ (R.settle ready (ch.here.part 2)).reach → c ∈ R.reach := Den.settle_reach_mem
  have rowsL := @rows L (ch.here.part 1)
  have rowsR := @rows R (ch.here.part 2)
  have sameL : ready = true → (L.settle ready (ch.here.part 1)).rows = L.rows := fun h => by rw [Den.settle_rows, h]; rfl
  have sameR : ready = true → (R.settle ready (ch.here.part 2)).rows = R.rows := fun h => by rw [Den.settle_rows, h]; rfl
  generalize L.settle ready (ch.here.part 1) = L' at h hl rowsL sameL
  generalize R.settle ready (ch.here.part 2) = R' at h hr rowsR sameR
  have full : ∀ (a b : Row), (a ++ b : Row).full = a.full ++ b.full := fun a b => List.map_append
  rcases Den.mem_reach.1 h with ⟨x, hx, rfl⟩ | h | h
  · rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨a, ha, hx⟩ := List.mem_flatMap.1 hx
      refine .inl ⟨a.full, hl (Den.rows_reach ha), ?_⟩
      unfold Den.leftRows at hx
      split at hx
      · rename_i hk; cases List.mem_singleton.1 hx
        obtain ⟨hk1, hk2⟩ := Bool.and_eq_true_iff.1 hk
        obtain ⟨hr', ha'⟩ := rowsL ha
        refine .inr (.inr ⟨hk2, full _ _, .inr (.inr ⟨.inl (List.mem_map_of_mem (rowsL ha).2), ?_⟩)⟩)
        rw [List.isEmpty_iff, Den.matched, List.filter_eq_nil_iff, sameR hr'] at hk1
        intro c hc
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
        rw [← full]
        exact ⟨made hr' a ha' b hb, fun e => hk1 b hb (by rw [e]; rfl)⟩
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
        exact .inl ⟨b.full, hr (Den.rows_reach (List.mem_filter.1 hb).1), full _ _⟩
    · split at hx
      · rename_i hk
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
        obtain ⟨hb, hn⟩ := List.mem_filter.1 hb
        obtain ⟨hr', hb'⟩ := rowsR hb
        refine .inr ⟨b.full, hr (Den.rows_reach hb), .inr ⟨hk, full _ _, .inr (.inr ⟨.inl (List.mem_map_of_mem hb'), ?_⟩)⟩⟩
        rw [sameL hr', List.all_eq_true] at hn
        intro c hc
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
        rw [← full]
        exact ⟨made hr' a ha b hb', fun e => by have := hn a ha; rw [e] at this; cases this⟩
      · cases hx
  · have h := ((ch.here.part 0).sub _).subset h
    split at h
    · obtain ⟨a, ha, h⟩ := Den.reordered_mem h
      refine .inl ⟨a, ha, h.imp id fun ⟨hk, e, hu⟩ => .inr ⟨hk, e, .inr (.inr (.of_none (Den.unmatched_iff.1 hu)))⟩⟩
    rcases List.mem_append.1 h with h | h
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
      refine .inl ⟨a, hl ?_, ?_⟩
      · rcases List.mem_append.1 ha with ha | ha
        · split at ha
          · cases ha
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha; exact Den.rows_reach (List.mem_filter.1 hx).1
        · exact Den.mem_reach.2 (.inr (.inl ha))
      · unfold Den.fillL; split
        · rename_i hk; rw [Bool.and_eq_true] at hk; exact .inr (.inr ⟨hk.1, rfl, .inr (.inr (.of_none (Den.unmatched_iff.1 hk.2)))⟩)
        · exact .inr (.inl rfl)
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
      refine .inr ⟨b, hr ?_, ?_⟩
      · rcases List.mem_append.1 hb with hb | hb
        · split at hb
          · cases hb
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb; exact Den.rows_reach (List.mem_filter.1 hx).1
        · exact Den.mem_reach.2 (.inr (.inl hb))
      · unfold Den.fillR; split
        · rename_i hk; rw [Bool.and_eq_true] at hk; exact .inr ⟨hk.1, rfl, .inr (.inr (.of_none (Den.unmatched_iff.1 hk.2)))⟩
        · exact .inl rfl
  · rcases List.mem_append.1 h with h | h
    · rcases List.mem_append.1 h with h | h
      · rcases List.mem_append.1 h with h | h
        · obtain ⟨a, ha, h⟩ := List.mem_flatMap.1 h
          obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
          exact .inl ⟨a, hl ha, .inl ⟨b, hr hb, rfl⟩⟩
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h; exact .inl ⟨a, hl ha, .inr (.inl rfl)⟩
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h; exact .inr ⟨b, hr hb, .inl rfl⟩
    · rcases List.mem_append.1 h with h | h
      · split at h
        · rename_i hk; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
          obtain ⟨ha, hn⟩ := List.mem_filter.1 ha
          simp only [Bool.or_eq_true, Den.unmatched_iff, or_assoc] at hn
          exact .inl ⟨a, hl ha, .inr (.inr ⟨hk, rfl, hn.imp_right (Or.imp_right .of_none)⟩)⟩
        · cases h
      · split at h
        · rename_i hk; obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
          obtain ⟨hb, hn⟩ := List.mem_filter.1 hb
          simp only [Bool.or_eq_true, Den.unmatched_iff, or_assoc] at hn
          exact .inr ⟨b, hr hb, .inr ⟨hk, rfl, hn.imp_right (Or.imp_right .of_none)⟩⟩
        · cases h

/-- 題名: LEFT JOIN の相手が必ずあり、相手を落としうる条件が無ければ、式が相手の無い行の上で評価されることは無い

**A check for a missing partner is safe if every row has one**: over a LEFT JOIN with nothing above it that drops rows (`ha`) and nothing of that
kind in the right side (`hd`), an expression meets a pair, or one side alone while the other is not there yet, but no row filled with NULL. `hp`: a
row of the left side finds a partner, if it is a row of the left result or has the columns the condition reads.

**LEFT JOIN の右側の列が NULL かどうかを調べる式は、どの行にも相手があるという前提があれば、相手の無い行に出会わない。ただし、結合の上にも、右側の中にも、行を落としうる条件や
内部結合が無いときに限る。** -/
theorem Rel.left_join_paired {w : World} {db : Database} {ch : Choice} {s : Site} {out : Cells} {wl wr : Nat} {on : Expr} {l r : Rel} {c : Cells}
    (ha : s.above = false) (hd : r.drops = false)
    (hp : ∀ a ∈ (l.den w db (ch.kid 0) (s.left .left) out).reach,
      (a ∈ (l.den w db (ch.kid 0) (s.left .left) out).rows.map Row.full ∨ (on.eval w.env out (a ++ (nulls wr).full)).ok = true ∨
        (on.eval w.env out (a ++ (nulls wr).full)).errs ≠ []) →
      ∃ b ∈ (r.den w db (ch.kid 1) (s.right .left) out).rows, (on.eval w.env out (a ++ b.full)).val = some (.bool true))
    (h : c ∈ ((Rel.join .left wl wr on l r).den w db ch s out).reach) :
    (∃ a ∈ (l.den w db (ch.kid 0) (s.left .left) out).reach,
        (∃ b ∈ (r.den w db (ch.kid 1) (s.right .left) out).reach, c = a ++ b) ∨ c = a ++ absent wr) ∨
      ∃ b ∈ (r.den w db (ch.kid 1) (s.right .left) out).reach, c = absent wl ++ b := by
  rcases Rel.join_reach h with ⟨a, hm, h | h | ⟨-, -, h | h | h⟩⟩ | ⟨b, hm, h | ⟨h, -⟩⟩
  · exact .inl ⟨a, hm, .inl h⟩
  · exact .inl ⟨a, hm, .inr h⟩
  · rw [ha] at h; cases h
  · rw [hd] at h; cases h
  · obtain ⟨b, hb, e⟩ := hp a hm h.1
    exact absurd e (h.2 _ (List.mem_map_of_mem hb)).2
  · exact .inr ⟨b, hm, h⟩
  · cases h

namespace Closure

/-- **What is left to show, table by table.** The query of a table meets its risks; and for the rows it
gives, stored in any order, the rest holds.

意味: ノードを順に進めて示すこと。条件の付いたノードでは、条件が成り立つかどうかで、計算する問い合わせが決まる（`Delivery.pick`）。テーブルごとに、残された失敗の可能性（`Rel.Risks`）が起こらず、結果の行をどの順に保存しても、
残りのノードについて同じことが言え、最後の状態が `inv` を満たすこと。ビューのノードでは、定義を覚えて先へ進む。 -/
def Steps (E : RunWorld) (inv : Database → Prop) : Decls → Views → Closure → Database → Prop
  | _, _, [], db => inv db
  | D, vs, (n, .view q _) :: rest, db => Steps E inv D ((n, vs.plan q) :: vs) rest db
  | D, vs, (n, .result q cols) :: rest, db => ∀ ch,
    ((cols.pick db (vs.plan q)).push []).Risks D (E.at n) db ch (.top n) (Row.full []) ∧
    ((((cols.pick db (vs.plan q)).push []).den (E.at n) db ch (.top n) (Row.full [])).errs = [] →
      ∀ t, (((cols.pick db (vs.plan q)).push []).den (E.at n) db ch (.top n) (Row.full [])).rows.Perm t →
        Steps E inv (D.left n cols) vs rest (db.set n t))

/-- **One table.** `plan` is the query with its conditions in place; `hp` is `rfl`. -/
theorem Steps.table {E : RunWorld} {inv : Database → Prop} {D : Decls} {vs : Views} {n : String} {q : Rel} {ts : List SqlType} {b : Bool}
    {rest : Closure} {db : Database} (plan : Rel)
    (h : ∀ ch, plan.Risks D (E.at n) db ch (.top n) (Row.full []) ∧
      ((plan.den (E.at n) db ch (.top n) (Row.full [])).errs = [] →
        ∀ t, (plan.den (E.at n) db ch (.top n) (Row.full [])).rows.Perm t → Steps E inv (D.left n ⟨ts, b, none⟩) vs rest (db.set n t)))
    (hp : (vs.plan q).push [] = plan := by rfl) : Steps E inv D vs ((n, .result q ⟨ts, b, none⟩) :: rest) db := by
  subst hp; exact h

/-- 題名: 保存されたテーブルの行は、作った問い合わせの列の型を持つ

**The table just made has the types of its query**, whatever its rows are: what is known of the answer of a program, of a model or of a function whose contract
says nothing about its values. For the next table the same holds with the database and the declarations this gives; `Decls.Fits.typed` reads one table of it.

変数:
* `D`、`db` — テーブルを作る前の、テーブルの列の型と内容
* `n` — 作ったテーブル。例: `mart.scores`
* `plan` — それを作った問い合わせ。条件を置いたもの
* `ts` — その列の型。例: `[INT64, INT64]`
* `t` — 保存された行 -/
theorem Steps.fits {E : RunWorld} {D : Decls} {db : Database} {n : String} {plan : Rel} {ts : List SqlType} {ch : Choice} {t : Table}
    (hE : E.Conforms D.contracts) (hf : D.Fits db) (ht : (plan.den (E.at n) db ch (.top n) (Row.full [])).rows.Perm t)
    (hq : plan.type? D [] = some ts := by rfl) (hs : ts.all SqlType.storedAsIs = true := by decide) : (D.set n ts).Fits (db.set n t) :=
  hf.set fun r hr => (Row.stored_asIs hs).2 ((Rel.den_typed (hE n) hf plan hq ch (.top n) (show CellsTyped [] [] from trivial)).rows r (ht.mem_iff.2 hr))

/-- **`Steps`, also for tables with array columns.** Such a column is not stored as the query gives it: a NULL
array becomes an empty one, and an array with a NULL element makes the statement fail (`Row.write`). A FLOAT64 column is one of these too: -0.0 becomes 0.0. The rows of a view that is read after the run are not changed (`Row.give_asRead`).

意味: `Steps` を、配列の列を持つテーブルにも使える形にしたもの。テーブルごとに、結果のどの行も書き込めること（NULL の要素を持つ配列が
無いこと）も示し、残りは、書き込んだあとの行について示す。 -/
def StoredSteps (E : RunWorld) (inv : Database → Prop) : Decls → Views → Closure → Database → Prop
  | _, _, [], db => inv db
  | D, vs, (n, .view q _) :: rest, db => StoredSteps E inv D ((n, vs.plan q) :: vs) rest db
  | D, vs, (n, .result q cols) :: rest, db => ∀ ch,
    ((cols.pick db (vs.plan q)).push []).Risks D (E.at n) db ch (.top n) (Row.full []) ∧
    ((((cols.pick db (vs.plan q)).push []).den (E.at n) db ch (.top n) (Row.full [])).errs = [] →
      (∀ r ∈ (((cols.pick db (vs.plan q)).push []).den (E.at n) db ch (.top n) (Row.full [])).rows, r.give cols ≠ none) ∧
      ∀ t, ((((cols.pick db (vs.plan q)).push []).den (E.at n) db ch (.top n) (Row.full [])).rows.filterMap (·.give cols)).Perm t →
        StoredSteps E inv (D.left n cols) vs rest (db.set n t))

/-- **One table with array columns.** `plan` is the query with its conditions in place; `hp` is `rfl`. -/
theorem StoredSteps.table {E : RunWorld} {inv : Database → Prop} {D : Decls} {vs : Views} {n : String} {q : Rel} {cols : List SqlType}
    {rest : Closure} {db : Database} (plan : Rel)
    (h : ∀ ch, plan.Risks D (E.at n) db ch (.top n) (Row.full []) ∧
      ((plan.den (E.at n) db ch (.top n) (Row.full [])).errs = [] →
        (∀ r ∈ (plan.den (E.at n) db ch (.top n) (Row.full [])).rows, r.write cols ≠ none) ∧
        ∀ t, ((plan.den (E.at n) db ch (.top n) (Row.full [])).rows.filterMap (·.write cols)).Perm t →
          StoredSteps E inv (D.set n cols) vs rest (db.set n t)))
    (hp : (vs.plan q).push [] = plan := by rfl) : StoredSteps E inv D vs ((n, .table q cols) :: rest) db := by
  subst hp; exact h

/-- What a node under a condition computes where the condition does not hold: the rows of the version before, or none. -/
theorem Gate.idle_den {w : World} {db : Database} {g : Gate} {cols : List SqlType} {rows : Table} (hr : g.before.elim (some []) db = some rows) {ch : Choice} {s : Site} :
    rows.Perm (((g.idle cols).push []).den w db ch s (Row.full [])).rows ∧ ∀ D, ((g.idle cols).push []).Risks D w db ch s (Row.full []) := by
  obtain ⟨f, _ | b⟩ := g
  · cases hr; exact ⟨.refl _, fun _ => trivial⟩
  · simp only [Option.elim_some] at hr
    refine ⟨?_, fun _ => trivial⟩
    simp only [Gate.idle, Rel.push, Rel.where, Rel.den, hr]
    exact ((Shuffle.perm _ _).symm)

/-- **One table of a statement that runs only where its condition holds.** `plan` is the query with its conditions in place; `hp` is `rfl`. That no error is
possible has to be shown only where the table of the condition, `g.flag`, is one row with TRUE. The table then has the rows of the plan; otherwise it keeps
`rows`, those of the version before (`hr`; none where there is no such version).

意味: 条件の付いた文のテーブル 1 つ分。エラーが無いことは、条件が成り立つときだけ示せばよい。結果の行は、条件が成り立てば問い合わせのもので、
成り立たなければ `rows`、つまり文の直前の版の行である。直前の版が無ければ、空。 -/
theorem Steps.gated {E : RunWorld} {inv : Database → Prop} {D : Decls} {vs : Views} {n : String} {q : Rel} {ts : List SqlType} {b : Bool} {g : Gate}
    {rest : Closure} {db : Database} (plan : Rel) {rows : Table} (hr : g.before.elim (some []) db = some rows)
    (risks : db g.flag = some [[some (.bool true)]] → ∀ ch, plan.Risks D (E.at n) db ch (.top n) (Row.full []))
    (next : ∀ t, (db g.flag = some [[some (.bool true)]] ∧ ∃ ch, (plan.den (E.at n) db ch (.top n) (Row.full [])).errs = [] ∧
        (plan.den (E.at n) db ch (.top n) (Row.full [])).rows.Perm t) ∨ (db g.flag ≠ some [[some (.bool true)]] ∧ rows.Perm t) →
      Steps E inv (D.left n ⟨ts, b, some g⟩) vs rest (db.set n t))
    (hp : (vs.plan q).push [] = plan := by rfl) : Steps E inv D vs ((n, .result q ⟨ts, b, some g⟩) :: rest) db := by
  subst hp
  unfold Steps
  intro ch
  by_cases ho : db g.flag = some [[some (.bool true)]]
  · have ho' : g.open db = true := decide_eq_true ho
    simp only [Delivery.pick, ho', ↓reduceIte]
    exact ⟨risks ho ch, fun he t ht => next t (.inl ⟨ho, ch, he, ht⟩)⟩
  · have ho' : g.open db = false := decide_eq_false ho
    simp only [Delivery.pick, ho', Bool.false_eq_true, ↓reduceIte]
    have hd := Gate.idle_den (w := E.at n) (cols := ts) hr (ch := ch) (s := .top n)
    exact ⟨hd.2 _, fun _ t ht => next t (.inr ⟨ho, hd.1.trans ht⟩)⟩

/-- **The same for tables with array or FLOAT64 columns** (`Closure.StoredSteps`): where the condition holds, every row can be stored, too; the rows of the
version before are stored already (`hw`).

意味: `Steps.gated` を、配列か FLOAT64 の列を持つテーブルにも使える形にしたもの。条件が成り立つときは、結果のどの行も書き込めることも示す。直前の版の行は、
もう保存した形をしていること（`hw`）を示す。 -/
theorem StoredSteps.gated {E : RunWorld} {inv : Database → Prop} {D : Decls} {vs : Views} {n : String} {q : Rel} {cols : List SqlType} {g : Gate}
    {rest : Closure} {db : Database} (plan : Rel) {rows : Table} (hr : g.before.elim (some []) db = some rows) (hw : ∀ r ∈ rows, r.write cols = some r)
    (risks : db g.flag = some [[some (.bool true)]] → ∀ ch, plan.Risks D (E.at n) db ch (.top n) (Row.full []) ∧
      ((plan.den (E.at n) db ch (.top n) (Row.full [])).errs = [] → ∀ r ∈ (plan.den (E.at n) db ch (.top n) (Row.full [])).rows, r.write cols ≠ none))
    (next : ∀ t, (db g.flag = some [[some (.bool true)]] ∧ ∃ ch, (plan.den (E.at n) db ch (.top n) (Row.full [])).errs = [] ∧
        ((plan.den (E.at n) db ch (.top n) (Row.full [])).rows.filterMap (·.write cols)).Perm t) ∨ (db g.flag ≠ some [[some (.bool true)]] ∧ rows.Perm t) →
      StoredSteps E inv (D.set n cols) vs rest (db.set n t))
    (hp : (vs.plan q).push [] = plan := by rfl) : StoredSteps E inv D vs ((n, .result q ⟨cols, false, some g⟩) :: rest) db := by
  subst hp
  unfold StoredSteps
  intro ch
  by_cases ho : db g.flag = some [[some (.bool true)]]
  · have ho' : g.open db = true := decide_eq_true ho
    simp only [Delivery.pick, ho', ↓reduceIte, Row.give_stored, Decls.left_stored]
    exact ⟨(risks ho ch).1, fun he => ⟨(risks ho ch).2 he, fun t ht => next t (.inl ⟨ho, ch, he, ht⟩)⟩⟩
  · have ho' : g.open db = false := decide_eq_false ho
    have hf : ∀ l : Table, (∀ r ∈ l, r.write cols = some r) → l.filterMap (·.write cols) = l := by
      intro l hw
      induction l with
      | nil => rfl
      | cons r l ih => rw [List.filterMap_cons, hw r List.mem_cons_self]; simp only [ih fun x hx => hw x (List.mem_cons_of_mem _ hx)]
    simp only [Delivery.pick, ho', Bool.false_eq_true, ↓reduceIte, Row.give_stored, Decls.left_stored]
    have hd := Gate.idle_den (w := E.at n) (cols := cols) hr (ch := ch) (s := .top n)
    refine ⟨hd.2 _, fun _ => ⟨fun r h => ?_, fun t ht => next t (.inr ⟨ho, ?_⟩)⟩⟩
    · simp [hw r (hd.1.mem_iff.2 h)]
    · rw [hf _ fun r h => hw r (hd.1.mem_iff.2 h)] at ht
      exact hd.1.trans ht

/-- **The reading of a target that is a logical view.** Nothing is stored: the rows are those of the query as they are. Only an array with a
NULL element has to be excluded, because a query that returns the rows of the view fails for it.

意味: 論理ビューの読み取り 1 つ分。行は、問い合わせの結果のままである。NULL の要素を持つ配列が無いことだけを、別に示す。 -/
theorem StoredSteps.reading {E : RunWorld} {inv : Database → Prop} {D : Decls} {vs : Views} {n : String} {q : Rel} {cols : List SqlType}
    {rest : Closure} {db : Database} (plan : Rel)
    (h : ∀ ch, plan.Risks D (E.at n) db ch (.top n) (Row.full []) ∧
      ((plan.den (E.at n) db ch (.top n) (Row.full [])).errs = [] →
        (∀ r ∈ (plan.den (E.at n) db ch (.top n) (Row.full [])).rows, r.write cols ≠ none) ∧
        ∀ t, (plan.den (E.at n) db ch (.top n) (Row.full [])).rows.Perm t → StoredSteps E inv (D.left n ⟨cols, true, none⟩) vs rest (db.set n t)))
    (hp : (vs.plan q).push [] = plan := by rfl) : StoredSteps E inv D vs ((n, .reading q cols) :: rest) db := by
  subst hp
  refine fun ch => ⟨(h ch).1, fun he => ⟨fun r hr => fun e => ((h ch).2 he).1 r hr (Row.give_none.1 e), fun t ht => ?_⟩⟩
  refine ((h ch).2 he).2 t (.trans (.of_eq ?_) ht)
  have hw := ((h ch).2 he).1
  simp only [Delivery.pick_none]
  generalize (((vs.plan q).push []).den (E.at n) db ch (.top n) (Row.full [])).rows = rows at hw
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    obtain ⟨r', e⟩ := Option.ne_none_iff_exists'.1 (hw r List.mem_cons_self)
    rw [List.filterMap_cons, show r.give ⟨cols, true, none⟩ = some r by simp [Row.give, e], ← ih fun x hx => hw x (List.mem_cons_of_mem _ hx)]

theorem Steps.stored {E : RunWorld} {inv : Database → Prop} : ∀ {nodes : Closure} {D : Decls} {vs : Views} {db : Database},
    (nodes.all fun x => x.2.cols.all SqlType.storedAsIs) = true → Steps E inv D vs nodes db → StoredSteps E inv D vs nodes db
  | [], _, _, _, _, h => h
  | (_, .view ..) :: _, _, _, _, hc, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hc
    unfold Steps at h; unfold StoredSteps
    exact Steps.stored hc.2 h
  | (_, .result _ cols) :: _, _, _, _, hc, h => fun ch => by
    simp only [List.all_cons, Bool.and_eq_true] at hc
    have ha : cols.types.all SqlType.storedAsIs = true := hc.1
    refine ⟨(h ch).1, fun he => ⟨fun r _ => by simp [Row.give_asIs ha], fun t ht => Steps.stored hc.2 ((h ch).2 he t ?_)⟩⟩
    rwa [show (fun r : Row => r.give cols) = some from funext (Row.give_asIs ha), List.filterMap_some] at ht

theorem runNodes_steps {E : RunWorld} {inv : Database → Prop} : ∀ (nodes : Closure) {D : Decls} {vs : Views} {db : Database}
    (st : Nat → Step), E.Conforms D.contracts → D.Fits db → typed D vs nodes = true → StoredSteps E inv D vs nodes db →
    NoSize (runNodes E vs nodes st db).errs → (runNodes E vs nodes st db).errs = [] ∧ inv (runNodes E vs nodes st db).db
  | [], _, _, _, _, _, _, _, h, _ => ⟨rfl, h⟩
  | (n, .view q cols) :: rest, D, vs, db, st, hE, hf, ht, h, hs => by
    simp only [typed, Bool.and_eq_true] at ht
    unfold runNodes at hs ⊢
    exact runNodes_steps rest _ hE hf ht.2 h hs
  | (n, .result q cols) :: rest, D, vs, db, st, hE, hf, ht, h, hs => by
    simp only [typed, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨h1, h2⟩ := h (st 0).choice
    have sub : ∀ k, .size k ∈ ((cols.pick db (vs.plan q)).run (E.at n) db (st 0).choice n).errs →
        .size k ∈ ((cols.pick db (vs.plan q)).answer cols (E.at n) db (st 0).choice n).errs := fun k hk => List.mem_append_left _ hk
    unfold runNodes at hs ⊢
    have he : ((cols.pick db (vs.plan q)).run (E.at n) db (st 0).choice n).errs = [] := by
      refine Rel.run_errs (hE n) hf (Delivery.pick_type ht.1.1 ht.1.2 db) h1 fun k hk => ?_
      dsimp only at hs
      split at hs
      · exact hs k (List.mem_append_left _ (sub k hk))
      · exact hs k (sub k hk)
    obtain ⟨hw, h2⟩ := h2 he
    have ha : ((cols.pick db (vs.plan q)).answer cols (E.at n) db (st 0).choice n).errs = [] := Rel.answer_errs.2 ⟨he, hw⟩
    have hok := Rel.answer_good ha
    simp only [hok, ↓reduceIte, ha, List.nil_append] at hs ⊢
    refine runNodes_steps rest (D := D.left n cols) _ (by rwa [Decls.left_contracts]) (fits_left hf fun hd r hr => (Rel.answer_delivered (hE n) hf (Delivery.pick_type ht.1.1 ht.1.2 db) r (((st 0).stored.perm _).mem_iff.1 hr)).stored hd) ht.2 (h2 _ ((st 0).stored.perm _).symm) hs

/-- **The goal of a pipeline of several tables**, array columns included. `hw`, `ht` are computed. What is left is
`StoredSteps`.

**配列の列があるパイプラインの証明も、テーブル 1 つずつの証明に分かれる。** `Goal.tables` と違い、配列の列がある結果の行について、
NULL の要素が無いことを示す。 -/
theorem Goal.storedTables {D : Decls} {required : String → List Nat} {nodes : Closure} {target : String}
    {assume : RunWorld → Database → Prop} {post : RunWorld → Database → Table → Prop}
    (h : ∀ E db, E.Conforms D.contracts → D.Fits db → Required required db → assume E db →
      StoredSteps E (fun db' => ∃ t, db' target = some t ∧ post E db t) D [] nodes db)
    (hw : typed D [] nodes = true := by decide +kernel)
    (ht : hasTable nodes target = true := by decide) : Goal D required nodes target assume post := by
  intro E db hE hf hr ha st hs
  have hsize := sizes_enough.1 hs
  have hv : nodes.all (·.2.isView) = false := by
    obtain ⟨x, hx, h⟩ := List.any_eq_true.1 ht
    refine Bool.eq_false_iff.2 fun hall => ?_
    have := List.all_eq_true.1 hall x hx
    simp [this] at h
  unfold run at hsize ⊢
  simp only [hv, Bool.false_eq_true, ↓reduceIte, ht] at hsize ⊢
  have key : NoSize (runNodes E [] nodes st db).errs := by
    split at hsize
    · exact hsize
    · exact fun k hk => hsize k (size_mem_noTable.2 hk)
  obtain ⟨h1, t, h2, h3⟩ := runNodes_steps nodes st hE hf hw (h E db hE hf hr ha) key
  simp only [h2]
  exact ⟨h1, h3⟩

/-- 題名: 複数のテーブルからなるパイプラインの証明は、テーブル 1 つずつの証明から得られる

**The goal of a pipeline of several tables.** `hw`, `hc`, `ht` are computed. What is left is
`Steps`; `simp only [Closure.Steps]` or `intro` shows the first table.

**テーブルが複数あるパイプラインの証明は、テーブル 1 つずつの証明に分かれる。** 各テーブルで示すことは、残された失敗の可能性が
起こらないことだけで、その行について分かったことを、後のテーブルで使う。最後に、対象のテーブルの行が要件を満たすことを示す。
配列の列も FLOAT64 の列も無いパイプラインについて述べる。
どちらかがあれば `Goal.storedTables` を使う。 -/
theorem Goal.tables {D : Decls} {required : String → List Nat} {nodes : Closure} {target : String}
    {assume : RunWorld → Database → Prop} {post : RunWorld → Database → Table → Prop}
    (h : ∀ E db, E.Conforms D.contracts → D.Fits db → Required required db → assume E db →
      Steps E (fun db' => ∃ t, db' target = some t ∧ post E db t) D [] nodes db)
    (hw : typed D [] nodes = true := by decide +kernel)
    (hc : (nodes.all fun x => x.2.cols.all SqlType.storedAsIs) = true := by decide)
    (ht : hasTable nodes target = true := by decide) : Goal D required nodes target assume post :=
  Goal.storedTables (fun E db hE hf hr ha => (h E db hE hf hr ha).stored hc) hw ht

end Closure

end Flowtract.GoogleSql.Core
