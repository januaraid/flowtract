import Flowtract.GoogleSql.Core.Merge.SnapshotSteps
import Flowtract.GoogleSql.Core.Builtin.CastLaws

/-!
# Flowtract.GoogleSql.Core.Cases.SnapshotMerge — a dbt snapshot, from the staging query to the table

A snapshot of the customers (`strategy='timestamp'`, one `unique_key`, no `hard_deletes`), with the plans the conversion makes: the query that fills the temporary table,
and the MERGE. `history` says that afterwards the table is a list of records again, that a customer has at most one open record, that no record is lost, and
that every customer has an open record, no older than the row of the query. The last needs a premise (`again`): a row whose identifier an ended record has is not added. A record and a row of the query are
structures (`Rec`, `Cust`), so that what is asked about columns is a computation; no limit of Lean is raised.
-/

namespace Flowtract.GoogleSql.Core.Cases.SnapshotMerge

abbrev raw : String := "p.raw.customers"
abbrev snap : String := "p.mart.customers_snapshot"
abbrev tmp : String := "p.mart.customers_snapshot@after@0/tmp"

/-- The text an identifier of dbt is made of, and the identifier. -/
def scdOf (n u : Int) : String := Snapshot.recordId (String.ofList (intChars n)) u
def textAt (j : Nat) (r : Row) : Option (List UInt8) :=
  match r[(0 : Nat)]?, r[j]? with
  | some (some (.int n)), some (some (.timestamp u)) => some (Snapshot.idText (String.ofList (intChars n)) u)
  | _, _ => none

abbrev int (n : Int) : Value := some (.int n)
abbrev at' (u : Int) : Value := some (.timestamp u)
abbrev str (s : String) : Value := some (.str s)
abbrev lit (s : String) : Expr := .lit .string (some (.str s))
abbrev nul (i : Nat) : Expr := .call .isNull [.col i]
abbrev lt (i j : Nat) : Expr := .call .lt [.col i, .col j]
abbrev scd : Expr := Snapshot.idOf (.call (.lib (.cast .intToString)) [.col 0]) (.col 3)

/-! ### The staging query of dbt -/

abbrev openPart : Rel := .project [.col 0, .col 1, .col 2, .col 3, .col 4, .col 5, .col 6, .col 7, .col 0] (.filter (.conn false [nul 7]) (.scan snap))
abbrev leftIns : List Expr := [.col 0, .col 1, .col 2, .col 3, .col 0, .col 3, .col 3, Snapshot.noEnd 3, scd]
abbrev leftUpd : List Expr := [.col 0, .col 1, .col 2, .col 3, .col 0, .col 3, .col 3, .col 3]
abbrev insPart : Rel :=
  .project [.col 0, .col 1, .col 2, .col 3, .col 4, .col 1, .col 4, .col 4, .col 8, .col 9]
    (.project [.col 0, .col 5, .col 2, .col 3, .col 7, .col 5, .col 7, .col 7, .col 8, .col 9]
      (.project [lit "insert", .col 4, .col 1, .col 2, .col 6, .col 4, .col 6, .col 6, .col 7, .col 8]
        (.filter (Snapshot.insertIf 17 (lt 15 6)) (.join .left 9 9 (.call .eq [.col 17, .col 4]) (.project leftIns (.scan raw)) openPart))))
abbrev updPart : Rel :=
  .project [.col 0, .col 1, .col 2, .col 3, .col 4, .col 1, .col 4, .col 4, .col 4, .col 9]
    (.project [.col 0, .col 5, .col 2, .col 3, .col 8, .col 5, .col 8, .col 8, .col 8, .col 9]
      (.project [lit "update", .col 4, .col 1, .col 2, .col 7, .col 4, .col 7, .col 7, .col 7, .col 12]
        (.join .inner 8 9 (Snapshot.endIf 16 4 (lt 14 7)) (.project leftUpd (.scan raw)) openPart)))
abbrev staging : Rel := .union insPart updPart

/-! ### The rows -/

structure Cust where (n u : Int) (e c : Value)
structure Rec where (n v : Int) (a b c e : Value)

def Dated (u : Int) : Prop := timestampMin ≤ u ∧ u ≤ timestampMax
abbrev Cust.row (x : Cust) : Row := [int x.n, x.e, x.c, at' x.u]
abbrev Rec.row (d : Rec) : Row := [int d.n, d.a, d.b, d.c, str (scdOf d.n d.v), at' d.v, at' d.v, d.e]
abbrev Rec.isOpen (d : Rec) : Bool := d.e.isNone
abbrev fresh (x : Cust) : Row := [str "insert", int x.n, x.e, x.c, at' x.u, int x.n, at' x.u, at' x.u, none, str (scdOf x.n x.u)]
abbrev ended (d : Rec) (x : Cust) : Row := [str "update", int x.n, x.e, x.c, at' x.u, int x.n, at' x.u, at' x.u, at' x.u, str (scdOf d.n d.v)]

/-- The premises, about the rows. -/
structure Known (cs : List Cust) (old : List Rec) : Prop where
  times : (∀ x ∈ cs, Dated x.u) ∧ ∀ d ∈ old, Dated d.v
  ids : (cs.map fun x => int x.n).Nodup
  opens : ((old.filter Rec.isOpen).map fun d => int d.n).Nodup
  apart : Hash.NoCollision Hash.md5 ((cs.map Cust.row).filterMap (textAt 3) ++ (old.map Rec.row).filterMap (textAt 5))

variable {w : World} {db : Database} {ch : Choice} {s : Site} {cs : List Cust} {old : List Rec}

/-- The identifiers: `x` a customer or a record, by its number and time. -/
theorem Known.inj (K : Known cs old) {n u m v : Int} (hx : (∃ x ∈ cs, x.n = n ∧ x.u = u) ∨ ∃ d ∈ old, d.n = n ∧ d.v = u)
    (hy : (∃ x ∈ cs, x.n = m ∧ x.u = v) ∨ ∃ d ∈ old, d.n = m ∧ d.v = v) (he : scdOf n u = scdOf m v) : int n = int m ∧ u = v := by
  have text : ∀ {n u : Int}, ((∃ x ∈ cs, x.n = n ∧ x.u = u) ∨ ∃ d ∈ old, d.n = n ∧ d.v = u) → Dated u ∧
      Snapshot.idText (String.ofList (intChars n)) u ∈ (cs.map Cust.row).filterMap (textAt 3) ++ (old.map Rec.row).filterMap (textAt 5) := by
    rintro n u (⟨x, h, rfl, rfl⟩ | ⟨d, h, rfl, rfl⟩)
    · exact ⟨K.times.1 x h, List.mem_append_left _ (List.mem_filterMap.2 ⟨_, List.mem_map_of_mem h, rfl⟩)⟩
    · exact ⟨K.times.2 d h, List.mem_append_right _ (List.mem_filterMap.2 ⟨_, List.mem_map_of_mem h, rfl⟩)⟩
  obtain ⟨h1, h2⟩ := Snapshot.recordId_inj K.apart (text hx).1 (text hy).1 (text hx).2 (text hy).2 he
  exact ⟨congrArg int (intChars_inj (String.ofList_injective h1)), h2⟩

theorem isTrue_dec {b : Bool} : Value.isTrue (some (.bool b)) = b := by cases b <;> rfl
theorem lt_eval {env : Env} {o : Cells} {r : Row} {i j : Nat} {v u : Int} (hi : r[i]? = some (at' v)) (hj : r[j]? = some (at' u)) :
    (lt i j).eval env o r.full = .pure (some (.bool (decide (v < u)))) := by
  simp only [Expr.eval, Expr.evalList, cellAt_full hi, cellAt_full hj]; rfl

theorem lt_absent {env : Env} {o : Cells} {r : Row} {i j : Nat} {u : Int} (hi : r[i]? = some none) (hj : r[j]? = some (at' u)) :
    (lt i j).eval env o r.full = .pure none := by
  simp only [Expr.eval, Expr.evalList, cellAt_full hi, cellAt_full hj]; rfl

/-- The two computed columns of the snapshot's query. -/
theorem computed {env : Env} (x : Cust) : (Snapshot.noEnd 3).eval env [] [some (int x.n), some x.e, some x.c, some (at' x.u)] = .pure none ∧
    scd.eval env [] [some (int x.n), some x.e, some x.c, some (at' x.u)] = .pure (str (scdOf x.n x.u)) :=
  ⟨Snapshot.noEnd_eval (r := x.row) rfl rfl, Snapshot.idOf_eval (r := x.row) rfl rfl⟩

theorem ins_row {env : Env} (x : Cust) :
    rowOf (exprsOf env (Row.full []) leftIns) x.row = [int x.n, x.e, x.c, at' x.u, int x.n, at' x.u, at' x.u, none, str (scdOf x.n x.u)] := by
  simp only [rowOf, exprsOf, List.map_cons, List.map_nil]
  rw [(computed x).1, (computed x).2]; rfl

theorem staged (K : Known cs old) (hC : db raw = some (cs.map Cust.row)) (hT : db snap = some (old.map Rec.row)) (h : (staging.den w db ch s (Row.full [])).errs = []) :
    ∃ ns es, (staging.den w db ch s (Row.full [])).rows.Perm (ns.map fresh ++ es.map fun x => ended x.1 x.2) ∧
      Snapshot.Staged old Rec.isOpen (fun d => int d.n) (fun x : Cust => int x.n) (fun d => scdOf d.n d.v) (fun x => scdOf x.n x.u) ns es ∧
      (∀ x ∈ es, x.2 ∈ cs ∧ x.1.v < x.2.u) ∧ ∀ x ∈ cs, (∀ d ∈ old, d.isOpen = true → d.n = x.n → d.v < x.u) → x ∈ ns :=
  let ⟨ns, es, p, S, _, hes, all, _⟩ := Snapshot.staged (k := fun d : Rec => int d.n) (kc := fun x : Cust => int x.n) (isOpen := Rec.isOpen) (late := fun d x => decide (d.v < x.u))
    (idr := fun d => scdOf d.n d.v) (idc := fun x => scdOf x.n x.u) (row := Cust.row) (rec := Rec.row) (fresh := fresh) (ended := ended)
    (r := fun d => d.row ++ [int d.n]) (l₂ := fun x => [int x.n, x.e, x.c, at' x.u, int x.n, at' x.u, at' x.u, at' x.u]) h
    (fun _ _ _ => Rel.scan_rows hC) hT K.ids K.opens (fun ⟨n, v, a, b, c, e⟩ _ => by cases e <;> rfl) (fun x _ => ins_row x) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun x _ d _ _ => by rw [eq_cols (u := int d.n) (v := int x.n) rfl rfl rfl rfl])
    (fun x _ d _ _ _ => Bool.eq_iff_iff.2 ((Snapshot.insertIf_iff (c := int d.n) rfl nofun (lt_eval (v := d.v) (u := x.u) rfl rfl) rfl).trans (by rw [isTrue_dec])))
    (fun x _ d _ _ => (Snapshot.endIf_iff (c := int d.n) (d := int x.n) rfl rfl rfl (lt_eval (v := d.v) (u := x.u) rfl rfl) rfl).trans (by simp [isTrue_dec]))
    (fun _ _ => ⟨rfl, fun _ _ _ => rfl⟩) (fun _ _ _ _ _ => rfl)
    (fun x hx y hy e => (K.inj (.inl ⟨x, hx, rfl, rfl⟩) (.inl ⟨y, hy, rfl, rfl⟩) e).1) (fun x hx y hy _ _ e => (K.inj (.inr ⟨x, hx, rfl, rfl⟩) (.inr ⟨y, hy, rfl, rfl⟩) e).1)
    fun x hx d hd _ e => let ⟨h1, h2⟩ := K.inj (.inl ⟨x, hx, rfl, rfl⟩) (.inr ⟨d, hd, rfl, rfl⟩) e; ⟨h1.symm, by simp [h2]⟩
  ⟨ns, es, p, S, fun x hx => ⟨(hes x hx).1, of_decide_eq_true (hes x hx).2⟩, fun x hx h => all x hx (Snapshot.insertIf_absent rfl (lt_absent rfl rfl) rfl)
    fun d hd ho e => decide_eq_true (h d hd ho (by simpa using e))⟩

theorem written : Snapshot.Written 4 0 Rec.row fresh ended Rec.isOpen (fun d => int d.n) (fun x => int x.n) (fun d => scdOf d.n d.v) (fun x => scdOf x.n x.u)
    (fun d x => { d with e := at' x.u }) (fun x => ⟨x.n, x.u, x.e, x.c, at' x.u, none⟩) :=
  ⟨fun d => ⟨rfl, rfl, rfl, by simp⟩, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, ⟨_, rfl, .inl rfl⟩, rfl, rfl, rfl, rfl⟩⟩

/-! ### The MERGE -/

abbrev is' (s : String) : Expr := .call .eq [.col 10, lit s]
abbrev num (i : Int) : Expr := .lit .int64 (some (.int i))
abbrev pick (i j : Nat) (t : SqlType) : Expr := .ite (.call .eq [.col 21, num 1]) (.col i) (.ite (.call .eq [.col 21, num 2]) (.col j) (.lit t none))
/-- The MERGE dbt sends, as the conversion reads it. -/
abbrev merge : Merge.Shape :=
  { n := 8, m := 10, on := .call .eq [.col 19, .col 4]
    act := .ite (.col 9) (.ite (.col 20) (.ite (.conn false [nul 7, .conn true [is' "update", is' "delete"]]) (num 1) (num 0)) (num 0)) (.ite (is' "insert") (num 2) (num 0))
    vals := [pick 0 11 .int64, pick 1 12 .string, pick 2 13 .string, pick 3 14 .timestamp, pick 4 19 .string, pick 5 16 .timestamp, pick 6 17 .timestamp, pick 18 18 .timestamp]
    ws := [1, 2] }

/-- 題名: snapshot を更新した後のテーブルも記録のリストで、1 人の顧客の有効な記録は、多くても 1 つである。記録は失われず、どの顧客にも、今の値か、それより新しい有効な記録がある

意味: 前からの記録は、そのままか、終わりの時刻が付いて残る（`kept`）。`current` は、終わった記録の識別子を持つ行が、もう 1 度来ないことを前提とする
（`again`）。来れば、MERGE はその行を追加しない。 -/
theorem history {E : RunWorld} {D : Decls} {c₀ c₁ c₂ c₃ : List SqlType} (K : Known cs old) (hC : db raw = some (cs.map Cust.row)) (hT : db snap = some (old.map Rec.row))
    (again : ∀ x ∈ cs, ∀ d ∈ old, d.isOpen = false → scdOf d.n d.v ≠ scdOf x.n x.u) :
    Closure.Steps E (fun db => ∃ after : List Rec, db "after" = some (after.map Rec.row) ∧ ((after.filter Rec.isOpen).map fun d => int d.n).Nodup ∧
        (∀ d ∈ old, ∃ e, Rec.row { d with e := e } ∈ after.map Rec.row ∧ (e = d.e ∨ d.e = none)) ∧
        ∀ x ∈ cs, ∃ d ∈ after, d.isOpen = true ∧ d.n = x.n ∧ x.u ≤ d.v) D []
      [(tmp, .table staging c₀), ("old", .table (Merge.oldPlan snap) c₁), ("acts", .table (merge.actsPlan "old" (.scan tmp)) c₂), ("after", .table (merge.afterPlan "old" "acts") c₃)] db := by
  refine Closure.Steps.table staging fun ch => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun he src hp => ?_⟩
  obtain ⟨ns, es, p, S, hes, all⟩ := staged K hC hT he
  refine Snapshot.merge_steps (T := snap) (U := tmp) (old := old) 4 0 [.int64, .string, .string, .timestamp] written hT rfl (hp.symm.trans p) S K.opens
    fun after _ _ _ opens _ kept => ⟨after, rfl, opens, fun d hd => ?_, fun x hx => ?_⟩
  · by_cases h : ∃ x ∈ es, x.1 = d
    · obtain ⟨x, hx, rfl⟩ := h
      exact ⟨_, kept.ended x hx, .inr (by simpa using (S.ends x hx).2.1)⟩
    · exact ⟨d.e, kept.rest d hd fun x hx e => h ⟨x, hx, e⟩, .inl rfl⟩
  · by_cases h : ∃ d ∈ old, d.isOpen = true ∧ d.n = x.n ∧ x.u ≤ d.v
    · obtain ⟨d, hd, ho, hn, hv⟩ := h
      obtain ⟨d', hd', e⟩ := List.mem_map.1 (kept.rest d hd fun y hy e => by
        obtain ⟨h1, h2⟩ := hes y hy
        obtain ⟨-, -, h3⟩ := S.ends y hy
        obtain rfl : y.2 = x := eq_of_key K.ids h1 hx (by rw [← h3, e, hn])
        rw [e] at h2; omega)
      obtain ⟨n, v, a, b, c, e'⟩ := d; obtain ⟨n', v', a', b', c', e''⟩ := d'
      simp only [Rec.row, List.cons.injEq, Option.some.injEq, Datum.int.injEq, Datum.timestamp.injEq] at e
      obtain ⟨rfl, -, -, -, -, rfl, -, rfl, -⟩ := e
      exact ⟨_, hd', ho, hn, hv⟩
    · obtain ⟨d', hd', e⟩ := List.mem_map.1 (kept.born x (all x hx fun d hd ho hn => Int.not_le.1 fun hv => h ⟨d, hd, ho, hn, hv⟩) fun d hd e => by
        cases ho : d.isOpen
        · exact again x hx d hd ho e
        · obtain ⟨h1, h2⟩ := K.inj (.inr ⟨d, hd, rfl, rfl⟩) (.inl ⟨x, hx, rfl, rfl⟩) e
          exact h ⟨d, hd, ho, by simpa using h1, by omega⟩)
      obtain ⟨n', v', a', b', c', e''⟩ := d'
      simp only [Rec.row, List.cons.injEq, Option.some.injEq, Datum.int.injEq, Datum.timestamp.injEq] at e
      obtain ⟨rfl, -, -, -, -, rfl, -, rfl, -⟩ := e
      exact ⟨_, hd', rfl, rfl, Int.le_refl _⟩

end Flowtract.GoogleSql.Core.Cases.SnapshotMerge
