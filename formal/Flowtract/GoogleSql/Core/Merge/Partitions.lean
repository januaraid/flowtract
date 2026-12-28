import Flowtract.GoogleSql.Core.Merge.Batch

/-!
# Flowtract.GoogleSql.Core.Merge.Partitions — replacing the partitions of the new rows

dbt's `insert_overwrite` without a list of partitions — and with it every microbatch model — first collects the partitions that occur in the new
rows, as an array in a variable, and then runs a MERGE ON FALSE: rows of the table in one of these partitions are deleted, and all new rows are added.

`Partitions.replace_steps` settles the four steps together: the variable, the statement that reads it once without rows, and the MERGE. What is left of
the old table are the rows whose partition is none of the new rows' (`Hit`). A row without a partition (NULL) stays.
`Partitions.declared_step` is the declaration of the variable, before it has a value.
-/

namespace Flowtract.GoogleSql.Core

namespace Partitions

open Merge

/-- Values that `=` compares as they are stand for themselves among equal ones. -/
theorem standard_plain {v : Value} (h : v = none ∨ v.plain = true) : v.standard = v := by
  rcases h with rfl | h
  · rfl
  · rcases v with _ | v
    · rfl
    · cases v <;> first | rfl | cases h

/-- DISTINCT loses no value of such a type. -/
theorem distinct_mem {rows : List Row} (hp : ∀ r ∈ rows, ∀ v ∈ r, v = none ∨ v.plain = true) {r : Row} (h : r ∈ rows) : r ∈ distinctRows rows := by
  have st : ∀ r ∈ rows, Row.standard r = r := fun r hr => by
    unfold Row.standard
    conv => rhs; rw [← List.map_id r]
    exact List.map_congr_left fun v hv => standard_plain (hp r hr v hv)
  have e := distinctRows_standard _ rows (Nat.le_refl _)
  have m : r ∈ (distinctRows rows).map Row.standard := by
    rw [e, List.mem_eraseDups]; exact List.mem_map.2 ⟨r, h, st r h⟩
  obtain ⟨r', h1, h2⟩ := List.mem_map.1 m
  rwa [← h2, st r' (distinctRows_mem _ rows (Nat.le_refl _) _ h1)]

/-- 意味: `DISTINCT` と `IGNORE NULLS` の付いた、引数 1 つの集計の指定。 -/
def everyOne : AggMods := { args := 1, distinct := true, ignoreNulls := true }

/-- Every value that is not NULL is collected. -/
theorem everyOne_mem {rows : List Row} (hp : ∀ r ∈ rows, ∃ v, r = [v] ∧ (v = none ∨ v.plain = true)) {d : Datum} (h : [some d] ∈ rows) :
    some d ∈ firstCol (everyOne.apply rows) := by
  refine List.mem_map.2 ⟨[some d], ?_, rfl⟩
  have e : everyOne.apply rows = distinctRows (((everyOne.arranged rows).map (·.take 1)).filter fun r => (r.headD none).isSome) := rfl
  rw [e]
  have a : ∀ r, r ∈ everyOne.arranged rows ↔ r ∈ rows := fun r => (sortBy_perm _ _).mem_iff
  refine distinct_mem (fun r hr v hv => ?_) (List.mem_filter.2 ⟨List.mem_map.2 ⟨_, (a _).2 h, rfl⟩, rfl⟩)
  obtain ⟨r', hr', rfl⟩ := List.mem_map.1 (List.mem_filter.1 hr).1
  obtain ⟨v', rfl, hv'⟩ := hp r' ((a _).1 hr')
  simp at hv; exact hv ▸ hv'

/-- What is collected stands in one of the rows. -/
theorem everyOne_from {rows : List Row} (hp : ∀ r ∈ rows, ∃ v, r = [v]) {v : Value} (h : v ∈ firstCol (everyOne.apply rows)) : [v] ∈ rows := by
  obtain ⟨r, hr, e⟩ := List.mem_map.1 h
  have e' : everyOne.apply rows = distinctRows (((everyOne.arranged rows).map (·.take 1)).filter fun r => (r.headD none).isSome) := rfl
  rw [e'] at hr
  obtain ⟨r', h1, rfl⟩ := List.mem_map.1 (List.mem_filter.1 (distinctRows_mem _ _ (Nat.le_refl _) _ hr)).1
  have h1 : r' ∈ rows := (sortBy_perm _ _).mem_iff.1 h1
  obtain ⟨u, rfl⟩ := hp r' h1
  exact e ▸ h1

/-- NULL is never collected. -/
theorem everyOne_some {rows : List Row} : none ∉ firstCol (everyOne.apply rows) := by
  intro h
  obtain ⟨r, hr, e⟩ := List.mem_map.1 h
  have e' : everyOne.apply rows = distinctRows (((everyOne.arranged rows).map (·.take 1)).filter fun r => (r.headD none).isSome) := rfl
  rw [e'] at hr
  have := (List.mem_filter.1 (distinctRows_mem _ _ (Nat.le_refl _) _ hr)).2
  simp only [e] at this; cases this

/-- 題名: `ARRAY_AGG(DISTINCT … IGNORE NULLS)` の配列は、NULL でない値を、ちょうどすべて含む

Without a row the result is NULL. -/
theorem arrayAgg_every {w : World} {s : Site} {ord : Shuffle Row} {rows : List Row} (hp : ∀ r ∈ rows, ∃ v, r = [v] ∧ (v = none ∨ v.plain = true))
    (h : ((AggFn.of everyOne .arrayAgg).run w s ord rows).errs = []) :
    (((AggFn.of everyOne .arrayAgg).run w s ord rows).val = none ∧ ∀ d, [some d] ∉ rows) ∨
      ∃ xs, ((AggFn.of everyOne .arrayAgg).run w s ord rows).val = some (.arr xs) ∧ none ∉ xs ∧ ∀ d, some d ∈ xs ↔ [some d] ∈ rows := by
  have m : ∀ r, r ∈ ord.run rows ↔ r ∈ rows := fun r => (ord.perm rows).mem_iff
  have h0 : ∀ d, some d ∈ firstCol (everyOne.apply (ord.run rows)) ↔ [some d] ∈ rows := fun d =>
    ⟨fun hd => (m _).1 (everyOne_from (fun r hr => let ⟨v, e, _⟩ := hp r ((m r).1 hr); ⟨v, e⟩) hd),
      fun hd => everyOne_mem (fun r hr => hp r ((m r).1 hr)) ((m _).2 hd)⟩
  have h1 := everyOne_some (rows := ord.run rows)
  have e : (AggFn.of everyOne .arrayAgg).run w s ord rows = AggFn.arrayAgg.run w s ord.still (everyOne.apply (ord.run rows)) :=
    AggFn.run_free rfl rfl
  rw [e] at h ⊢
  generalize everyOne.apply (ord.run rows) = ys at *
  simp only [AggFn.run, Shuffle.still_run] at h ⊢
  split
  · rename_i hy
    refine .inl ⟨rfl, fun d hd => ?_⟩
    have := (h0 d).2 hd
    rw [List.isEmpty_iff.1 hy] at this; cases this
  · rename_i hy
    simp only [hy, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hz : InInt64 (firstCol ys).length
    · exact .inr ⟨_, by simp only [hz, ↓reduceIte]; rfl, h1, h0⟩
    · simp only [hz, ↓reduceIte] at h; cases h

section
variable {w : World} {db : Database} {ch : Choice} {s : Site}

/-- 意味: 乱数の列 1 を見て、NULL の STRUCT か、空の配列を `value` に持つ STRUCT を選ぶ式。 -/
def blankE (t : SqlType) : Expr :=
  .ite (.call .lt [.col 1, .lit .float64 (some (.float (.ofBits 4602678819172646912)))]) (.lit (.struct [("value", .array t)]) none)
    (.call (.struct ["value"]) [.lit (.array t) (some (.arr []))])

/-- 意味: 配列の値を、`value` という項目 1 つの STRUCT に入れる問い合わせ。配列が NULL なら、STRUCT が NULL になるか、`value` が空の配列になる。
変数に入った NULL の配列が、NULL のままか、空の配列になるかを、公式文書が述べていないので、乱数で選び、どちらも許す。 -/
def structOf (t : SqlType) (q : Rel) : Rel :=
  .project [.ite (.call .isNull [.col 0]) (blankE t) (.call (.struct ["value"]) [.col 0])] (Batch.draw q)

/-- The number that is drawn stands in a column of its own, behind the row. -/
theorem draw_reach {q : Rel} {out c : Cells} (hc : c ∈ ((Batch.draw q).den w db ch s out).reach) :
    ∃ c' ∈ (q.den w db (ch.kid 0) (s.at 0) out).reach, ∃ b, c = c' ++ [b] ∧ ∀ y, b = some y → y.HasType .float64 := by
  simp only [Batch.draw, Rel.den, Den.window] at hc
  generalize q.den w db (ch.kid 0) (s.at 0) out = d at hc ⊢
  have run : ∀ (j : Nat) (rows : List Row) (i : Nat), (winRun w (.pos (.fresh .rand) 0 none []) ch s j rows i).val.HasType .float64 := fun j rows i =>
    FreshFn.allowed_typed (f := .rand) (FreshFn.value_allowed _ _)
  have early : ∀ (x : Cells × EDen) (l : List Cells) (order : Cells → Row) (sh : Nat → Shuffle Cells) (n : Nat → Nat), x ∈ Den.windowOf (cellsOf (exprsOf w.env out [])) order [] sh
      (fun j g i => Den.onCellRows (exprsOf w.env out []) (winRun w (.pos (.fresh .rand) 0 none []) ch s j · i) g) n l → ∀ y, x.2.cell = some y → y.HasType .float64 := by
    intro x l order sh n hx y hy
    obtain ⟨j, _, g, i, _, _, e⟩ := Den.mem_windowOf hx
    rw [e, Den.onCellRows] at hy
    split at hy
    · unfold EDen.cell at hy
      split at hy <;> cases hy
      exact run _ _ _
    · cases hy
  rcases Den.mem_reach.1 hc with ⟨r, hr, rfl⟩ | h | h
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
    have := Den.windowOf_perm.mem_iff.1 (List.mem_map_of_mem (f := (·.1)) hx)
    obtain ⟨_, _, _, _, _, _, e⟩ := Den.mem_windowOf hx
    exact ⟨_, Den.settle_reach_mem (Den.mem_reach.2 (.inl ⟨_, this, rfl⟩)), _, by simp [Row.full]; rfl, fun y hy => by cases hy; rw [e]; exact run _ _ _⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    have := Den.windowOf_perm.mem_iff.1 (List.mem_map_of_mem (f := (·.1)) hx)
    exact ⟨_, Den.settle_reach_mem (Den.mem_reach.2 (.inr (.inl this))), _, rfl, early x _ _ _ _ hx⟩
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
      have := Den.windowOf_perm.mem_iff.1 (List.mem_map_of_mem (f := (·.1)) hx)
      exact ⟨_, Den.settle_reach_mem (Den.mem_reach.2 (.inr (.inl this))), _, rfl, early x _ _ _ _ hx⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
      exact ⟨x, Den.settle_reach_mem hx, _, rfl, nofun⟩

/-- What is chosen for a NULL array: NULL, or a STRUCT with an empty array. -/
theorem blank_eval {env : Env} {out : Cells} {t : SqlType} {a b : Cell} (hb : ∀ y, b = some y → y.HasType .float64) :
    ((blankE t).eval env out [a, b]).errs = [] ∧ (((blankE t).eval env out [a, b]).val = none ∨ ((blankE t).eval env out [a, b]).val = some (.struct [some (.arr [])])) := by
  obtain ⟨d, e1, e2, e3, -⟩ := Batch.lt_eval (env := env) (out := out) (v := a) hb
  have h1 : (Expr.call (.struct ["value"]) [.lit (.array t) (some (.arr []))]).eval env out [a, b] = .pure (some (.struct [some (.arr [])])) := by
    simp only [Expr.eval, Expr.evalList]; rfl
  have h2 : (Expr.lit (.struct [("value", .array t)]) none).eval env out [a, b] = .pure none := by simp only [Expr.eval]
  rw [blankE, Expr.eval, e1, h1, h2]
  unfold EDen.ite
  simp only [e3, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  · exact ⟨e2, .inl rfl⟩
  · split
    · exact ⟨by simp [e2, EDen.pure], .inl rfl⟩
    · exact ⟨by simp [e2, EDen.pure], .inr rfl⟩

/-- The expression of `structOf` on a row with one more column, the number that is drawn. -/
theorem structE_eval {env : Env} {out : Cells} {t : SqlType} {a b : Cell} (hb : ∀ y, b = some y → y.HasType .float64) :
    ((Expr.ite (.call .isNull [.col 0]) (blankE t) (.call (.struct ["value"]) [.col 0])).eval env out [a, b]).errs = [] ∧
      ∀ x, a = some x → (x ≠ none ∧ ((Expr.ite (.call .isNull [.col 0]) (blankE t) (.call (.struct ["value"]) [.col 0])).eval env out [a, b]).val = some (.struct [x])) ∨
        (x = none ∧ (((Expr.ite (.call .isNull [.col 0]) (blankE t) (.call (.struct ["value"]) [.col 0])).eval env out [a, b]).val = none ∨
          ((Expr.ite (.call .isNull [.col 0]) (blankE t) (.call (.struct ["value"]) [.col 0])).eval env out [a, b]).val = some (.struct [some (.arr [])]))) := by
  obtain ⟨h1, h2⟩ := blank_eval (env := env) (out := out) (t := t) (a := a) hb
  rw [Expr.eval]
  generalize (blankE t).eval env out [a, b] = d at h1 h2
  rcases a with _ | _ | a
  · exact ⟨rfl, nofun⟩
  · refine ⟨?_, fun x hx => .inr ?_⟩
    · show [] ++ d.errs = []
      simpa using h1
    · cases hx; exact ⟨rfl, h2⟩
  · exact ⟨rfl, fun x hx => .inl (by cases hx; exact ⟨nofun, rfl⟩)⟩

theorem structOf_risks {D : Decls} {t : SqlType} {q : Rel} {out : Cells} (h : q.Risks D w db ((ch.kid 0).kid 0) ((s.at 0).at 0) out)
    (one : ∀ c ∈ (q.den w db ((ch.kid 0).kid 0) ((s.at 0).at 0) out).reach, ∃ a, c = [a]) : (structOf t q).Risks D w db ch s out := by
  refine ⟨⟨h, exprsSafe_static rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩, fun e he _ c hc => ?_⟩
  obtain rfl := List.mem_singleton.1 he
  obtain ⟨c', h1, b, rfl, hb⟩ := draw_reach hc
  obtain ⟨a, rfl⟩ := one c' h1
  have := (structE_eval (env := w.env) (out := out) (t := t) (a := a) hb).1
  rw [show ([a] ++ [b] : Cells) = [a, b] from rfl, this]; nofun

/-- 題名: 配列の値を STRUCT に入れる問い合わせは、値のある配列を、そのまま入れ、NULL の配列では、NULL か、空の配列を入れたものを返す -/
theorem structOf_rows {t : SqlType} {q : Rel} {o : Row} (h : ((structOf t q).den w db ch s o.full).errs = []) :
    (q.den w db ((ch.kid 0).kid 0) ((s.at 0).at 0) o.full).errs = [] ∧ ∀ x, (q.den w db ((ch.kid 0).kid 0) ((s.at 0).at 0) o.full).rows = [[x]] →
      ∃ v, ((structOf t q).den w db ch s o.full).rows = [[v]] ∧ ((x ≠ none ∧ v = some (.struct [x])) ∨ (x = none ∧ (v = none ∨ v = some (.struct [some (.arr [])])))) := by
  obtain ⟨h1, h2⟩ := Rel.project_rows h
  obtain ⟨h3, -, h4⟩ := Rel.window_rows h1
  refine ⟨h3, fun x hx => ?_⟩
  have first : ∀ r ∈ ((Batch.draw q).den w db (ch.kid 0) (s.at 0) o.full).rows, ∃ y, r = [x, y] := fun r hr => by
    rw [show ((Batch.draw q).den w db (ch.kid 0) (s.at 0) o.full).rows = _ from h4] at hr
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hr
    have := Den.windowOf_perm.mem_iff.1 (List.mem_map_of_mem (f := (·.1)) hz)
    rw [hx] at this
    exact ⟨_, by rw [List.mem_singleton.1 this]; rfl⟩
  have hl : ((Batch.draw q).den w db (ch.kid 0) (s.at 0) o.full).rows.length = 1 := by
    refine (congrArg List.length h4).trans ?_
    rw [List.length_map, ← List.length_map (f := Prod.fst), Den.windowOf_perm.length_eq, hx]; rfl
  have reach : ∀ c ∈ ((Batch.draw q).den w db (ch.kid 0) (s.at 0) o.full).reach, _ := fun c hc => draw_reach hc
  rw [show ((structOf t q).den w db ch s o.full).rows = _ from h2]
  generalize hr : ((Batch.draw q).den w db (ch.kid 0) (s.at 0) o.full).rows = l at hl first
  match l, hl with
  | [r], _ =>
    obtain ⟨y, rfl⟩ := first r (.head _)
    obtain ⟨c', -, b, e, hb⟩ := reach (Row.full [x, y]) (Den.mem_reach.2 (.inl ⟨_, by rw [hr]; exact .head _, rfl⟩))
    obtain ⟨-, e⟩ := List.append_inj' (show [some x] ++ [some y] = c' ++ [b] from e) rfl
    obtain rfl := List.singleton_inj.1 e
    exact ⟨_, rfl, (structE_eval (a := some x) hb).2 x rfl⟩

/-- 意味: 新しい行のテーブル `T` に現れる分割 `e` を集めて、変数に入れる問い合わせ。`t` は分割の型。 -/
def partsPlan (t : SqlType) (e : Expr) (T : String) : Rel :=
  structOf t (Rel.fieldOf (.agg [] [⟨.of everyOne .arrayAgg, [e]⟩] (.scan T)))

/-- 意味: STRUCT に入れた ARRAY か、NULL であること。 -/
def IsParts (v : Value) : Prop := v = none ∨ ∃ xs, v = some (.struct [some (.arr xs)])

/-- 意味: 分割の値の並び `v`（STRUCT に入れた ARRAY）が、値 `x` を含むこと。 -/
def InParts (v x : Value) : Bool :=
  match v, x with
  | some (.struct [some (.arr xs)]), some _ => decide (inArray x xs = some (.bool true))
  | _, _ => false

/-- 題名: 分割を集める文は失敗せず、その並びは、新しい行の分割を、ちょうどすべて含む

The value is stored as it is: the array has no NULL element. -/
theorem parts_step {D : Decls} {t : SqlType} {e : Expr} {T : String} {new : Table} {part : Row → Value} (hT : db T = some new)
    (hs : e.static = true) (ht : t.storedAsIs = true)
    (hp : ∀ r ∈ new, e.eval w.env [] r.full = .pure (part r) ∧ (part r = none ∨ (part r).plain = true)) :
    (partsPlan t e T).Risks D w db ch s (Row.full []) ∧ (((partsPlan t e T).den w db ch s (Row.full [])).errs = [] →
      ∃ v, ((partsPlan t e T).den w db ch s (Row.full [])).rows = [[v]] ∧ Row.write [v] [.struct [("value", .array t)]] = some [v] ∧ IsParts v ∧
        ∀ x : Value, x = none ∨ x.plain = true → (InParts v x = true ↔ x ≠ none ∧ ∃ r ∈ new, part r = x)) := by
  let sub : Rel := .project [.call (.struct [""]) [.col 0]] (.agg [] [⟨.of everyOne .arrayAgg, [e]⟩] (.scan T))
  refine ⟨structOf_risks ⟨Rel.alone_risks (sub := sub) fun ch s => ⟨⟨⟨trivial, exprsSafe_static (by simp [hs]), fun a ha => ?_⟩, exprsSafe_static rfl⟩,
    fun _ => sub.single_rows rfl⟩, exprsSafe_static rfl⟩ (fun c hc => by obtain ⟨_, -, rfl⟩ := Rel.project_reach hc; exact ⟨_, rfl⟩), fun h => ?_⟩
  · obtain rfl := List.mem_singleton.1 ha
    exact ⟨fun _ _ _ => AggFn.safe_free rfl fun _ _ => trivial, fun _ _ _ _ => AggFn.safe_free rfl fun _ _ => trivial⟩
  · obtain ⟨h1, h2⟩ := structOf_rows h
    obtain ⟨ch', s', h5, -, h4⟩ := Rel.fieldOf_rows (o := []) h1
    obtain ⟨-, h8, h9⟩ := Rel.agg_rows (o := []) h5
    have sc := Rel.scan_rows (w := w) (ch := ch'.kid 0) (s := s'.at 0) (out := Row.full []) hT
    generalize ((Rel.scan T).den w db (ch'.kid 0) (s'.at 0) (Row.full [])).rows = rows at h8 h9 sc
    simp only [Den.keptGroups, exprsOf, List.map_nil, List.isEmpty_nil, ↓reduceIte, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, aggSpec,
      Den.AggSpec.kept, List.nil_append, List.mem_singleton, forall_eq] at h8 h9
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.mul_one, Nat.add_zero] at h8 h9
    have cell : ∀ r ∈ rows, rowOf [e.eval w.env []] r = [part r] := fun r hr => by
      show [(e.eval w.env [] r.full).val] = _
      rw [(hp r (sc.mem_iff.1 hr)).1]; rfl
    have mem : ∀ d, [some d] ∈ rows.map (rowOf [e.eval w.env []]) ↔ ∃ r ∈ new, part r = some d := fun d => by
      rw [List.map_congr_left cell, List.mem_map]
      exact exists_congr fun r => by rw [sc.mem_iff]; simp
    have k := arrayAgg_every (rows := rows.map (rowOf [e.eval w.env []])) (fun r hr => by
      obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
      exact ⟨_, cell r' hr', (hp r' (sc.mem_iff.1 hr')).2⟩) h8
    generalize (AggFn.run w _ _ _ (AggFn.of everyOne AggFn.arrayAgg)).val = x at h9 k
    obtain ⟨v, r1, r2⟩ := h2 x (by rw [h4, h9]; rfl)
    refine ⟨v, r1, ?_⟩
    rcases k with ⟨rfl, k⟩ | ⟨xs, rfl, k1, k2⟩
    · have r2 : v = none ∨ v = some (.struct [some (.arr [])]) := r2.elim (fun h => absurd rfl h.1) (·.2)
      refine ⟨?_, r2.imp id fun h => ⟨_, h⟩, fun x _ => ⟨fun h => ?_, fun ⟨h, r, hr, e⟩ => ?_⟩⟩
      · rcases r2 with rfl | rfl
        · rfl
        · simp [Row.write, Datum.writeFields, Datum.write, Datum.writeElems]
      · rcases r2 with rfl | rfl <;> cases x <;> simp [InParts, inArray] at h
      · obtain ⟨d, rfl⟩ := Option.ne_none_iff_exists'.1 h
        exact absurd ((mem d).2 ⟨r, hr, e⟩) (k d)
    · obtain rfl : v = some (.struct [some (.arr xs)]) := r2.elim (·.2) fun h => nomatch h.1
      have wr := Datum.write_array ht k1
      have e2 : (Datum.struct [some (.arr xs)]).write (.struct [("value", .array t)]) = some (.struct [some (.arr xs)]) := by
        rw [Datum.write]; simp [Datum.writeFields, wr]
      refine ⟨?_, .inr ⟨xs, rfl⟩, fun x hx => ?_⟩
      · show Row.write [some (.struct [some (.arr xs)])] _ = some [some (.struct [some (.arr xs)])]
        simp [Row.write, Datum.writeFields, e2]
      show InParts (some (.struct [some (.arr xs)])) x = true ↔ _
      rcases x with _ | d
      · simp [InParts]
      have p : Value.plain (some d) = true := hx.resolve_left nofun
      simp only [InParts, decide_eq_true_eq, inArray_true, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
      rw [← mem, ← k2]
      refine ⟨fun ⟨v, hv, hq⟩ => ?_, fun hd => ⟨_, hd, (equal?_plain p p).2 rfl⟩⟩
      rcases v with _ | v
      · exact absurd hv k1
      obtain ⟨r, hr, er⟩ := (mem v).1 ((k2 v).1 hv)
      have pv : Value.plain (some v) = true := er ▸ (hp r hr).2.resolve_left (by simp [er])
      exact (equal?_plain p pv).1 hq ▸ hv

/-- A value counts as TRUE only if it is TRUE. -/
theorem isTrue_eq (v : Value) : v.isTrue = decide (v = some (.bool true)) := by
  rcases v with _ | v
  · rfl
  · cases v <;> first | rfl | (rename_i b; cases b <;> rfl)

/-- The test the statements write, `e IN UNNEST(variable.value)`, is `InParts`; where the variable is NULL it is not TRUE. -/
theorem inParts_eval {env : Env} {o c : Cells} {e : Expr} {x v : Value} {k : Nat} (he : e.eval env o c = .pure x) (hk : c[k]? = some (some v))
    (hv : IsParts v) : ∃ u, (Expr.call (.lib (.arr .inArray)) [e, .call (.field 0) [.col k]]).eval env o c = .pure u ∧ u.isBoolish = true ∧
      u.isTrue = InParts v x := by
  have hc : cellAt c k = .pure v := by simp [cellAt, hk]
  rcases hv with rfl | ⟨xs, rfl⟩
  · refine ⟨_, by simp only [Expr.eval, Expr.evalList, he, hc]; rfl, rfl, ?_⟩
    cases x <;> rfl
  · refine ⟨inArray x xs, by simp only [Expr.eval, Expr.evalList, he, hc]; rfl, ?_, ?_⟩
    · unfold inArray; (repeat' split) <;> rfl
    rcases x with _ | x
    · rw [isTrue_eq]
      exact decide_eq_false fun h => by obtain ⟨v, -, h⟩ := inArray_true.1 h; cases h
    · exact isTrue_eq _

/-- 意味: 時刻 `v` を、`p` の始まりに切り捨てた時刻（UTC）。NULL なら NULL。 -/
def startOf (p : TimePart) : Value → Value
  | some (.timestamp t) => some (.timestamp (truncMicros p t))
  | _ => none

/-- The start of a partition is a value that `=` compares as it is. -/
theorem startOf_plain (p : TimePart) (v : Value) : startOf p v = none ∨ (startOf p v).plain = true := by
  unfold startOf; split
  · exact .inr rfl
  · exact .inl rfl

/-- 題名: 時刻の列を切り捨てる式は失敗せず、値は `startOf` である -/
theorem trunc_eval {p : TimePart} (hp : (p.truncTotal && (p.isTime || p.isDate)) = true) {env : Env} {o c : Cells} {k : Nat} {v : Value}
    (hk : c[k]? = some (some v)) (hv : v.HasType .timestamp) :
    (Expr.call (.lib (.time (.trunc p))) [.col k]).eval env o c = .pure (startOf p v) := by
  have hc : cellAt c k = .pure v := by simp [cellAt, hk]
  rcases v with _ | v
  · simp only [Expr.eval, Expr.evalList, hc]; rfl
  · have hv := hasType_some.1 hv
    cases v <;> simp only [Datum.HasType] at hv
    simp only [Expr.eval, Expr.evalList, hc]
    rename_i x _
    have h := TimeFn.trunc_range (Bool.and_eq_true_iff.1 hp).1 hv
    simp only [TimeFn.InMicros] at h
    have : Fn.app env (.lib (.time (.trunc p))) [some (.timestamp x)] = .ok (some (.timestamp (truncMicros p x))) := by
      show Checked.on (TimeFn.trunc p) [.timestamp x] = _
      cases p <;> first
        | (cases hp; done)
        | simp [Checked.on, Checked.table, TimeFn.table, TimePart.isTime, TimePart.isDate, Datum.kind, Checked.raw, TimeFn.raw, Datum.HasType, h]
    simp [EDen.call, EDen.pure, EDen.ofRes, this, startOf]

end

/-- 意味: `x` が、`xs` の中の、NULL でない値であること。 -/
def Hit (xs : List Value) (x : Value) : Bool := x.isSome && decide (x ∈ xs)

/-- A row of the partition of some new row is replaced. -/
theorem hit_of_mem {part : Row → Value} {new : Table} {a b : Row} (hb : b ∈ new) (h : part a = part b) (hs : part b ≠ none) :
    Hit (new.map part) (part a) = true := by
  simp only [Hit, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by rw [h]; exact Option.isSome_iff_ne_none.2 hs, h ▸ List.mem_map_of_mem hb⟩

/-- 題名: 分割の置き換えの後も、鍵は一意である

It is enough that an old and a new row with the same key lie in the same partition, and that this is not NULL. -/
theorem replaced_keyed {β : Type} {k : Row → β} {part : Row → Value} {old new : List Row} (ho : (old.map k).Nodup)
    (hn : (new.map k).Nodup) (same : ∀ a ∈ old, ∀ b ∈ new, k a = k b → part a = part b ∧ part b ≠ none) :
    (((old.filter fun a => !Hit (new.map part) (part a)) ++ new).map k).Nodup :=
  Merge.overwrite_keyed ho hn fun a ha b hb e => hit_of_mem hb (same a ha b hb e).1 (same a ha b hb e).2

/-- 意味: 新しい行の分割を調べる文を書き換えた問い合わせ。1 行も返さず、式と変数が評価できることだけを確かめる。 -/
def checkPlan (n : Nat) (e : Expr) (P L : String) : Rel :=
  .project [.col n] (.project (cols n ++ [.call (.lib (.arr .inArray)) [e, .call (.field 0) [.col n]]])
    (.apply .scalar n (.scan P) (.filter (.conn false [.lit .bool (some (.bool false))]) (.scan L))))

/-- 意味: MERGE の、句を選ぶ式。テーブルの行は、その分割 `e` が変数の値の並びに含まれるなら除き（1 番の句）、ソースの行は足す（2 番の句）。 -/
def actExpr (n : Nat) (e : Expr) : Expr :=
  .ite (.col (n + 1)) (.ite (.col (2 * n + 2)) (.lit .int64 (some (.int 0)))
      (.ite (.call (.lib (.arr .inArray)) [e, .call (.field 0) [.col (2 * n + 3)]]) (.lit .int64 (some (.int 1))) (.lit .int64 (some (.int 0)))))
    (.ite (.lit .bool (some (.bool true))) (.lit .int64 (some (.int 2))) (.lit .int64 (some (.int 0))))

/-- The value of a CASE whose condition has a value. -/
theorem ite_val {u : Value} (hu : u.isBoolish = true) (a b : EDen) : (EDen.ite (.pure u) a b).val = if u.isTrue then a.val else b.val := by
  unfold EDen.ite
  by_cases h : u.isTrue = true <;> simp [EDen.pure, hu, h]

/-- The clause for a row of the table: 1, the DELETE, if its partition is in the variable, and none otherwise. -/
theorem act_eval {n : Nat} {e : Expr} {env : Env} {a : Row} {x v : Value} (hl : a.length = n) (he : e.eval env [] a.full = .pure x)
    (hc : e.colsAll (· < n) = true) (hv : IsParts v) :
    ((actExpr n e).eval env [] (half n a ++ [v]).full).val = some (.int (if InParts v x then 1 else 0)) := by
  have hr : (half n a ++ [v]).full = a.full ++ Row.full ([none, tt] ++ (nulls (n + 1) ++ [v])) := by simp [half, Row.full]
  have he : e.eval env [] (half n a ++ [v]).full = .pure x := by
    rw [hr, Expr.eval_left _ _ _ _ _ (by rw [show a.full.length = n by simp [Row.full, hl]]; exact hc)]; exact he
  have at' : ∀ i u, ([none, tt] ++ (nulls (n + 1) ++ [v]))[i]? = some u → cellAt (half n a ++ [v]).full (n + i) = .pure u := fun i u h => by
    rw [hr, cellAt, List.getElem?_append_right (by simp [Row.full, hl]), show n + i - a.full.length = i by simp [Row.full, hl], Row.full,
      List.getElem?_map, h]; rfl
  have h1 := at' 1 tt rfl
  have h2 := at' (n + 2) none (by simp [nulls])
  have h3 := at' (n + 3) v (by simp [nulls])
  have h3 : (half n a ++ [v]).full[2 * n + 3]? = some (some v) := by
    rw [hr, List.getElem?_append_right (by simp [Row.full, hl]; omega), show 2 * n + 3 - a.full.length = n + 3 by simp [Row.full, hl]; omega, Row.full,
      List.getElem?_map]; simp [nulls]
  rw [show n + (n + 2) = 2 * n + 2 by omega] at h2
  obtain ⟨u, e1, e0, e2⟩ := inParts_eval he h3 hv
  have s1 : ∀ c p q : Expr, (Expr.ite c p q).eval env [] (half n a ++ [v]).full =
      EDen.ite (c.eval env [] (half n a ++ [v]).full) (p.eval env [] (half n a ++ [v]).full) (q.eval env [] (half n a ++ [v]).full) := fun _ _ _ => by
    rw [Expr.eval]
  have s2 : ∀ i, (Expr.col i).eval env [] (half n a ++ [v]).full = cellAt (half n a ++ [v]).full i := fun _ => by rw [Expr.eval]
  rw [actExpr, s1, s2, h1, ite_val rfl, s1, s2, h2, ite_val rfl, s1, e1, ite_val e0, e2]
  cases InParts v x <;> rfl

/-- The statement that reads the variable without rows cannot fail. -/
theorem check_risks {D : Decls} {w : World} {db : Database} {ch : Choice} {s : Site} {n : Nat} {e : Expr} {P L : String}
    {v : Value} (hP : db P = some [[v]]) (he : e.static = true) :
    (checkPlan n e P L).Risks D w db ch s (Row.full []) := by
  refine ⟨⟨⟨⟨trivial, exprsSafe_static rfl⟩, trivial, fun _ _ _ => ?_, fun _ _ _ => ⟨trivial, fun _ _ => ?_⟩⟩, exprsSafe_static ?_⟩, exprsSafe_static rfl⟩
  · rw [Rel.scan_one hP]; exact fun _ => Nat.le_refl 1
  · rw [Rel.scan_one hP]; exact fun _ => Nat.le_refl 1
  · rw [List.all_append, Bool.and_eq_true]
    exact ⟨by simp [cols, Expr.static], by simp [Expr.static, Expr.staticAll, he]; exact ⟨rfl, rfl⟩⟩

/-- 題名: 分割の置き換えの後のテーブルは、新しい行と同じ分割にない前からの行と、すべての新しい行からなる

変数:
* `L` — 更新するテーブル。`old` は、その前からの行
* `T` — 新しい行 `new` を入れた、一時テーブル
* `e`、`part` — 分割を計算する式と、その値。例えば `TIMESTAMP_TRUNC(列, DAY)` と、列の値の `startOf .day`
* `cells` — 足す行の書く値が、新しい行そのものであること。`Merge.each` で、列ごとに示す
* `next` — 残りのノードについて示すこと。`y` は MERGE の後のテーブルの行 -/
theorem replace_steps {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {q₁ q₂ q₃ q₄ q₅ : Rel} {c₁ c₂ c₃ c₄ : List SqlType}
    {rest : Closure} {db : Database} {L T P C O A N : String} {old new : Table} {x : Merge.Shape} {t : SqlType} (e : Expr) (part : Row → Value)
    (_hx : Merge.Shape.read ((views.plan q₄).push []) ((views.plan q₅).push []) = (x, .scan T))
    (hL : db L = some old) (hT : db T = some new) (wo : ∀ a ∈ old, a.length = x.n) (wn : ∀ b ∈ new, b.length = x.n)
    (hp : ∀ r, r ∈ old ∨ r ∈ new → ∀ env : Env, e.eval env [] r.full = .pure (part r) ∧ (part r = none ∨ (part r).plain = true))
    (cells : ∀ v env, ∀ b : Row, b.length = x.m → x.ws.contains ((x.rules env [v]).source b).1 = true ∧ ((x.rules env [v]).source b).2 = b)
    (next : ∀ (y : Table) (db' : Database), y.Perm ((old.filter fun a => !Hit (new.map part) (part a)) ++ new) →
      db' N = some y → Closure.Steps E inv (((((D.set P [.struct [("value", .array t)]]).set C c₁).set O c₂).set A c₃).set N c₄) views rest db')
    (h₁ : (views.plan q₁).push [] = partsPlan t e T := by rfl)
    (h₂ : (views.plan q₂).push [] = checkPlan x.n e P L := by rfl)
    (h₃ : (views.plan q₃).push [] = Merge.oldPlan L := by rfl)
    (h₄ : (views.plan q₄).push [] = x.actsPlan O (.scan T) := by rfl)
    (h₅ : (views.plan q₅).push [] = x.afterPlan O A := by rfl)
    (act : x.act = actExpr x.n e ∧ x.m = x.n ∧ x.ws = [2] ∧ x.vars = [P] := by exact ⟨rfl, rfl, rfl, rfl⟩)
    (ok : (x.formed && x.calm && x.onFalse) = true := by decide)
    (es : (e.static && e.colsAll (· < x.n) && t.storedAsIs && (c₁ ++ c₂ ++ c₃ ++ c₄).all SqlType.storedAsIs &&
      rest.all fun z => z.2.cols.all SqlType.storedAsIs) = true := by decide)
    (apart : (P ≠ L ∧ P ≠ T ∧ P ≠ C ∧ P ≠ O ∧ C ≠ L ∧ C ≠ T ∧ O ≠ T ∧ O ≠ A) := by decide) :
    Closure.StoredSteps E inv D views ((P, .table q₁ [.struct [("value", .array t)]]) :: (C, .table q₂ c₁) :: (O, .table q₃ c₂) ::
      (A, .table q₄ c₃) :: (N, .table q₅ c₄) :: rest) db := by
  simp only [Bool.and_eq_true] at es
  obtain ⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩ := es
  simp only [List.all_append, Bool.and_eq_true] at e4
  obtain ⟨⟨⟨f1, f2⟩, f3⟩, f4⟩ := e4
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := apart
  obtain ⟨a1, a2, a3, a4⟩ := act
  refine Closure.StoredSteps.table (partsPlan t e T) (fun ch => ⟨(parts_step hT e1 e3 fun r hr => hp r (.inr hr) _).1, fun he => ?_⟩) h₁
  obtain ⟨v, r1, wr, iv, key⟩ := (parts_step (D := D) hT e1 e3 fun r hr => hp r (.inr hr) _).2 he
  rw [r1]
  refine ⟨fun r hr => by rw [List.mem_singleton.1 hr, wr]; nofun, fun tP hP => ?_⟩
  rw [show List.filterMap (fun r : Row => r.write [.struct [("value", .array t)]]) [[v]] = [[v]] by simp [wr]] at hP
  obtain rfl := List.perm_singleton.1 hP.symm
  refine Closure.Steps.stored (by simp only [List.all_cons, Node.cols, f1, f2, f3, f4, Bool.true_and]; exact e5) ?_
  have hP : (db.set P [[v]]) P = some [[v]] := by simp [Database.set]
  refine Closure.Steps.table (checkPlan x.n e P L) (fun ch => ⟨check_risks hP e1, fun _ tC _ => ?_⟩) h₂
  have same : ∀ db' : Database, (∀ m, m ≠ O → db' m = ((db.set P [[v]]).set C tC) m) → db' P = some [[v]] ∧ db' T = some new := fun db' h =>
    ⟨by rw [h _ n4]; simp [Database.set, n3], by rw [h _ (Ne.symm n7)]; simp [Database.set, Ne.symm n2, Ne.symm n6, hT]⟩
  have gone : ∀ a ∈ old, Hit (new.map part) (part a) = InParts v (part a) := fun a ha => by
    rw [Bool.eq_iff_iff, key _ (hp a (.inl ha) (E.at P).env).2]
    simp [Hit, Option.isSome_iff_ne_none]
  have acts : ∀ a ∈ old, ((x.rules (E.at A).env [v]).target a).1 = if InParts v (part a) then 1 else 0 := fun a ha => by
    show intOf (x.act.eval _ _ (half x.m a ++ [v]).full).val = _
    rw [a1, a2, act_eval (wo a ha) (hp a (.inl ha) _).1 e2 iv]; rfl
  refine Merge.replace (T := L) (SRC := .scan T) _hx [v] (fun a => Hit (new.map part) (part a)) id (fun src => src.Perm new)
    (by simp [Database.set, Ne.symm n1, Ne.symm n5, hL]) wo (fun db' h => by simp [a4, (same db' h).1])
    (fun db' h ch s => ⟨trivial, fun _ => ⟨fun b hb => ?_, Rel.scan_rows (same db' h).2⟩⟩) (cells v _)
    (fun a ha h => by rw [acts a ha, ← gone a ha, h]; rfl)
    (fun a ha h => by rw [acts a ha, ← gone a ha, h, a3]; exact ⟨by decide, by decide⟩)
    (fun src y t₁ t₂ hs hy => next y _ (hy.trans (by rw [List.map_id]; exact hs.append_left _)) (by simp [Database.set])) ok n8 h₃ h₄ h₅
  rw [a2]; exact wn b ((Rel.scan_rows (same db' h).2).mem_iff.1 hb)

/-- 意味: まだ値の無い、分割の並びの変数。 -/
def emptyParts (t : SqlType) : Rel := structOf t (.project [.lit (.array t) none] (.values [] [[]]))

/-- 題名: 分割の並びの変数を宣言する文は、何も失敗させず、ほかのテーブルを変えない -/
theorem declared_step {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {P : String} {q : Rel} {t : SqlType} {rest : Closure}
    {db : Database} (next : ∀ db' : Database, (∀ m, m ≠ P → db' m = db m) →
      Closure.StoredSteps E inv (D.set P [.struct [("value", .array t)]]) views rest db')
    (h : (views.plan q).push [] = emptyParts t := by rfl) :
    Closure.StoredSteps E inv D views ((P, .table q [.struct [("value", .array t)]]) :: rest) db :=
  Closure.StoredSteps.table (emptyParts t) (fun ch => ⟨structOf_risks ⟨trivial, exprsSafe_static rfl⟩ (fun c hc => by obtain ⟨_, -, rfl⟩ := Rel.project_reach hc; exact ⟨_, rfl⟩), fun he => by
    obtain ⟨v, h1, h2⟩ := (structOf_rows he).2 none rfl
    refine ⟨fun r hr => ?_, fun _ _ => next _ fun m h => by simp [Database.set, h]⟩
    obtain rfl := List.mem_singleton.1 ((show ((emptyParts t).den (E.at P) db ch _ (Row.full [])).rows = [[v]] from h1) ▸ hr)
    rcases h2 with h2 | ⟨-, rfl | rfl⟩
    · exact absurd rfl h2.1
    · nofun
    · simp [Row.write, Datum.writeFields, Datum.write, Datum.writeElems]⟩) h

end Partitions

end Flowtract.GoogleSql.Core
