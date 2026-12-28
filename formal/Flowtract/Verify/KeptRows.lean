import Flowtract.Adapter.PartCopies
import Flowtract.Verify.Unheld
import Flowtract.Verify.Lifted
import Flowtract.GoogleSql.Core.PathsRun

/-!
# Flowtract.Verify.KeptRows — what a run leaves fits what the next run is told of the table

A goal supposes of the rows before a run that they fit the expected schema of the table (`InputRow`). That schema is derived from what the node makes
(`Translate.outputTable`), so a row that a successful run left fits it (`Program.left_fits`): the types by `Stages.keeps_schema`, and the modes because the
derived schema has no REQUIRED column, a stored array is never NULL, and a stored array has no NULL element.
-/

namespace Flowtract.Verify

open Flowtract.GoogleSql.Core
open Flowtract.Translate (outputTable colType colFields modeOf modelColumns columnType?)

mutual
private theorem fits_datum : ∀ (d : Datum) (t : SqlType), t.exists = true → d.HasType t → d.write t = some d →
    Schema.admits (modeOf t) (colType t) (shapeOf d) = true ∧ ((∀ u, t ≠ .array u) → Schema.admits .required (colType t) (shapeOf d) = true)
  | .arr xs, .array t, he, ht, hw => by
    refine ⟨?_, fun h => absurd rfl (h t)⟩
    have hn : ∀ u, t ≠ .array u := by rintro u rfl; exact Bool.noConfusion he
    have he : t.exists = true := by
      unfold SqlType.exists at he
      split at he <;> simp_all
    unfold Datum.HasType at ht
    unfold Datum.write at hw
    obtain ⟨ys, h1, h2⟩ := Option.map_eq_some_iff.1 hw
    cases h2
    exact fits_elems xs t he hn ht.2 h1
  | .struct xs, .struct fs, he, ht, hw => by
    unfold SqlType.exists at he
    unfold Datum.HasType at ht
    unfold Datum.write at hw
    obtain ⟨ys, h1, h2⟩ := Option.map_eq_some_iff.1 hw
    cases h2
    have := fits_fields xs fs he ht h1
    exact ⟨this, fun _ => this⟩
  | .bool _, t, _, ht, _ | .int _, t, _, ht, _ | .float _, t, _, ht, _ | .str _, t, _, ht, _ | .date _, t, _, ht, _ | .timestamp _, t, _, ht, _
  | .json _, t, _, ht, _ | .numeric _, t, _, ht, _ | .bignumeric _, t, _, ht, _ | .bytes _, t, _, ht, _ | .time _, t, _, ht, _
  | .datetime _, t, _, ht, _ | .interval .., t, _, ht, _ | .geography _, t, _, ht, _ => by
    cases t <;> first | exact ⟨rfl, fun _ => rfl⟩ | exact absurd ht (by simp [Datum.HasType])
  | .range .., .range r, _, _, _ => by cases r <;> exact ⟨rfl, fun _ => rfl⟩
private theorem fits_elems : ∀ (xs : List (Option Datum)) (t : SqlType), t.exists = true → (∀ u, t ≠ .array u) → Datum.AllHaveType xs t →
    Datum.writeElems xs t = some xs → Schema.admitsElems (colType t) (shapesOf xs) = true
  | [], _, _, _, _, _ => rfl
  | none :: _, _, _, _, _, hw => by unfold Datum.writeElems at hw; cases hw
  | some d :: xs, t, he, hn, ht, hw => by
    unfold Datum.writeElems at hw
    unfold Datum.AllHaveType Datum.OptHasType at ht
    split at hw
    · rename_i h1 h2
      cases hw
      unfold shapesOf Schema.admitsElems
      rw [(fits_datum d t he ht.1 h1).2 hn, fits_elems xs t he hn ht.2 h2]; rfl
    · cases hw
private theorem fits_fields : ∀ (xs : List (Option Datum)) (fs : List (String × SqlType)), SqlType.allExist fs = true → Datum.FieldsHaveType xs (fs.map (·.2)) →
    Datum.writeFields xs (fs.map (·.2)) = some xs → Schema.admitsFields (colFields fs) (shapesOf xs) = true
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, ht, _ => by unfold Datum.FieldsHaveType at ht; exact ht.elim
  | _ :: _, [], _, ht, _ => by unfold Datum.FieldsHaveType at ht; exact ht.elim
  | none :: xs, (n, t) :: fs, he, ht, hw => by
    unfold SqlType.allExist at he
    obtain ⟨-, h2⟩ := Bool.and_eq_true_iff.1 he
    unfold Datum.FieldsHaveType at ht
    simp only [List.map_cons] at hw
    unfold Datum.writeFields at hw
    obtain ⟨ys, h3, h4⟩ := Option.map_eq_some_iff.1 hw
    injection h4 with h5 h6
    rw [h6] at h3
    unfold shapesOf colFields Schema.admitsFields
    have ht : Datum.OptHasType none t ∧ Datum.FieldsHaveType xs (fs.map (·.2)) := ht
    rw [fits_fields xs fs h2 ht.2 h3, Bool.and_true]
    cases t <;> first | rfl | cases h5
  | some d :: xs, (n, t) :: fs, he, ht, hw => by
    unfold SqlType.allExist at he
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 he
    unfold Datum.FieldsHaveType Datum.OptHasType at ht
    simp only [List.map_cons] at hw
    unfold Datum.writeFields at hw
    split at hw
    · rename_i h3 h4
      cases hw
      unfold shapesOf colFields Schema.admitsFields
      rw [fits_fields xs fs h2 ht.2 h4, (fits_datum d t h1 ht.1 h3).1]; rfl
    · cases hw
end

mutual
private theorem type_back : ∀ t : SqlType, t.exists = true → (Translate.valueType? (colType t)).map (fun u => if modeOf t = .repeated then .array u else u) = some t
  | .array t, h => by
    have hn : ∀ u, t ≠ .array u := by rintro u rfl; exact Bool.noConfusion h
    have h : t.exists = true := by
      unfold SqlType.exists at h
      split at h <;> simp_all
    have hm : modeOf t = .nullable := by cases t <;> first | rfl | exact absurd rfl (hn _)
    have := type_back t h
    rw [hm] at this
    obtain ⟨u, h1, h2⟩ := Option.map_eq_some_iff.1 this
    have h2 : u = t := h2
    unfold colType
    rw [h1, h2]; rfl
  | .struct fs, h => by
    unfold SqlType.exists at h
    unfold colType Translate.valueType?
    rw [fields_back fs h]; rfl
  | .bool, _ | .int64, _ | .float64, _ | .string, _ | .date, _ | .timestamp, _ | .json, _ | .numeric, _ | .bignumeric, _ | .bytes, _ | .time, _
  | .datetime, _ | .interval, _ | .geography, _ => rfl
  | .range r, _ => by cases r <;> rfl
private theorem fields_back : ∀ fs : List (String × SqlType), SqlType.allExist fs = true → Translate.fieldTypes? (colFields fs) = some fs
  | [], _ => rfl
  | (n, t) :: fs, h => by
    unfold SqlType.allExist at h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    have := type_back t h1
    obtain ⟨u, h3, h4⟩ := Option.map_eq_some_iff.1 this
    unfold colFields Translate.fieldTypes?
    rw [h3, fields_back fs h2]
    show some ((n, _) :: fs) = _
    rw [h4]
end

private theorem columns_back : ∀ (cols : List (String × SqlType)), (∀ c ∈ cols, c.2.exists = true) →
    ∀ (r : Row), r.Typed (cols.map (·.2)) → Datum.writeFields r (cols.map (·.2)) = some r →
      let l := (cols.map fun c => ({ name := c.1, type := colType c.2, mode := modeOf c.2, pseudo := c.1 == Translate.fileNameColumn } : Schema.Column)).filterMap fun c => (columnType? c).map (c, ·)
      l.map (·.2) = cols.map (·.2) ∧ ((l.zip r).all fun x => columnHonoured x.1.1 x.2) = true
  | [], _, _, _, _ => ⟨rfl, rfl⟩
  | (n, t) :: cols, _, [], ht, _ => by cases ht
  | (n, t) :: cols, he, v :: r, ht, hw => by
    unfold Row.Typed at ht
    simp only [List.map_cons] at ht
    unfold Datum.FieldsHaveType at ht
    obtain ⟨h1, h2⟩ := ht
    have h0 : t.exists = true := he _ List.mem_cons_self
    have hc : columnType? { name := n, type := colType t, mode := modeOf t, pseudo := n == Translate.fileNameColumn } = some t := by
      have hf : ({ name := n, type := colType t, mode := modeOf t, pseudo := n == Translate.fileNameColumn } : Schema.Column).tooFine = false := by simp [Schema.Column.tooFine]
      unfold columnType?
      rw [hf]
      exact type_back t h0
    simp only [List.map_cons] at hw
    have hv : columnHonoured { name := n, type := colType t, mode := modeOf t, pseudo := n == Translate.fileNameColumn } v = true ∧ Datum.writeFields r (cols.map (·.2)) = some r := by
      cases v with
      | none =>
        unfold Datum.writeFields at hw
        obtain ⟨ys, h3, h4⟩ := Option.map_eq_some_iff.1 hw
        injection h4 with h5 h6
        rw [h6] at h3
        refine ⟨?_, h3⟩
        cases t <;> first | rfl | cases h5
      | some d =>
        unfold Datum.writeFields at hw
        split at hw
        · rename_i h3 h4
          cases hw
          exact ⟨(fits_datum d t h0 h1 h3).1, h4⟩
        · cases hw
    obtain ⟨h5, h6⟩ := columns_back cols (fun c hc => he c (List.mem_cons_of_mem _ hc)) r h2 hv.2
    simp only [List.map_cons, List.filterMap_cons, hc, Option.map_some, List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
    exact ⟨congrArg _ h5, hv.1, h6⟩

theorem types_back : ∀ {n : String} {cols : List (String × SqlType)}, (∀ c ∈ cols, c.2.exists = true) → (modelColumns (outputTable n cols)).map (·.2) = cols.map (·.2)
  | _, [], _ => rfl
  | n, (m, t) :: cols, he => by
    have h0 : t.exists = true := he _ List.mem_cons_self
    have hc : columnType? { name := m, type := colType t, mode := modeOf t, pseudo := m == Translate.fileNameColumn } = some t := by
      have hf : ({ name := m, type := colType t, mode := modeOf t, pseudo := m == Translate.fileNameColumn } : Schema.Column).tooFine = false := by simp [Schema.Column.tooFine]
      unfold columnType?
      rw [hf]
      exact type_back t h0
    have ih := types_back (n := n) (cols := cols) fun c hc => he c (List.mem_cons_of_mem _ hc)
    simp only [modelColumns, outputTable] at ih ⊢
    simp only [List.map_cons, List.filterMap_cons, hc, Option.map_some, ih]

/-- 題名: テーブルに入っていることのできる行は、ノードの出力の列から作ったスキーマに、モードも含めて合う

作ったスキーマに、REQUIRED の列は無い。配列の列は REPEATED だが、保存された配列は NULL でなく、NULL の要素も持たない。

変数:
* `n` — ノードの名前
* `cols` — ノードの出力の列
* `he` — どの列の型も、BigQuery にある型であること
* `r` — 行 -/
theorem stored_fits {n : String} {cols : List (String × SqlType)} (he : ∀ c ∈ cols, c.2.exists = true) {r : Row} (h : r.Stored (cols.map (·.2))) :
    InputRow (outputTable n cols) r := by
  obtain ⟨h1, h2⟩ := columns_back cols he r h.typed h.asIs
  exact ⟨by rw [show (modelColumns (outputTable n cols)).map (·.2) = _ from h1]; exact h.held, fun _ => h2⟩

/-- 題名: 成功した実行が対象に残す行は、次の実行の前の状態として期待するスキーマに、モードも含めて合う

内容を持ち越すテーブルの期待するスキーマは、そのテーブルを作る文の出力の列から作る。行の型は、どの場合の文も同じ列を書くこと（`Stages.keeps_schema`）から、モードは `stored_fits` から従う。
次の実行の前提のうち、行の形についてのものは、前の実行が成功していれば、外部での確認に頼らない。

述べていないこと: 実行の間と後に、ほかの誰もテーブルを書き換えないこと。

変数:
* `P` — パイプラインの形式モデル。例: `mart.daily_sales` のもの
* `u` — 対象の、実行の前の状態に期待するスキーマ
* `hd` — そのスキーマが、出力の列から作ったもので、どの列の型も BigQuery にあること
* `db`、`t` — 実行の前の入力と、実行が対象に残した行 -/
theorem Program.left_fits {P : Program} {all : List GoogleSql.Core.Contract} {as : List AssumptionDef} (hw : P.WellTyped all) {u : Schema.Table} (hu : u ∈ P.states)
    (hn : u.table = P.target) (hd : ∃ cols, u = outputTable u.table cols ∧ ∀ c ∈ cols, c.2.exists = true) {db : Database} {t : Table} (h : P.Leaves all as db t) :
    ∀ r ∈ t, InputRow u r := by
  obtain ⟨cols, e, he⟩ := hd
  obtain ⟨p, E, st, -, hr, hok, rfl⟩ := h
  have hm : (u.table, (modelColumns u).map (·.2)) ∈ P.nodes.states.map fun x => (x.1, x.2.cols) := hw.states ▸ List.mem_map_of_mem hu
  obtain ⟨⟨n, up⟩, hx, e1⟩ := List.mem_map.1 hm
  simp only [Prod.mk.injEq] at e1
  obtain ⟨e1, e2⟩ := e1
  have hf : (P.nodes.stateDecls p (P.decls all)).Fits db := Program.at_decls hw p ▸ inputsConform.fits hr.input.1
  have ht : (P.at p).target = after n := by
    obtain ⟨v, hv⟩ := Stages.lookup_isSome (Stages.mem_states.1 hx)
    show P.nodes.final P.target = _
    rw [← hn, ← e1, Stages.final, hv]; rfl
  have hv := Stages.closure_not_views hw.nodes (p := p) (List.ne_nil_of_mem hx)
  unfold Model.run Closure.run at hok ⊢
  rw [show (P.at p).nodes = P.nodes.closure p from rfl, hv, ht] at hok ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
  split at hok
  · rename_i hh
    rw [ite_eq_left hh]
    have hk : (Closure.runNodes E [] (P.nodes.closure p) st db).ok = true := by
      split at hok
      · exact hok
      · cases hok
    obtain ⟨t, h1, h2⟩ := Stages.keeps_schema hw.nodes hx p hr.world hf st hk
    simp only [h1]
    intro r hr'
    have h3 := h2 r hr'
    rw [e2] at h3
    rw [e] at h3 ⊢
    rw [types_back he] at h3
    exact stored_fits he h3
  · cases hok

end Flowtract.Verify
