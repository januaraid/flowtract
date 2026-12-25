import Flowtract.GoogleSql.Core.Builtin

/-!
# Flowtract.GoogleSql.Core.Builtin.Spec — entries for functions that give NULL for NULL

Most functions of which only facts are known are strict: a NULL argument gives NULL, other arguments give a value or an
error. For these the facts are said about the values themselves (`Spec`), and `Spec.entry` is their `Entry`. What has to be
shown (`Spec.Ok`) is only that known values have the type of the result, that a function said not to fail has no known
error, and that the facts can be met.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: NULL の引数には NULL を返し、NULL でない引数には NULL を返さない関数について、分かっていること。引数は、どれも NULL でない値。
* `val` — 分かっている結果。値、またはエラー（「なし」）。分かっていなければ、全体が「なし」。
* `total` — 失敗しない。`fails` — 結果が分かっていない引数のうち、失敗しうるもの。
* `holds` — 結果が分かっていない引数で、値について言えること。`sample` — それに合う値の 1 つ。 -/
structure Spec where
  text : String
  sig : List SqlType → Option SqlType
  forms : List (List SqlType)
  ret : List Datum → SqlType
  val : List Datum → Option (Option Datum)
  total : Bool := false
  fails : List Datum → Bool := fun _ => true
  holds : List Datum → Datum → Bool := fun _ _ => true
  sample : List Datum → Datum := fun ds => (ret ds).someValue

def Spec.entry (s : Spec) : Entry where
  text := s.text
  sig := s.sig
  forms := s.forms
  ret vs := s.ret (vs.filterMap id)
  known vs := if none ∈ vs then some (.ok none) else (s.val (vs.filterMap id)).map fun
    | some d => .ok (some d)
    | none => .error .argument
  strict := true
  nonNull := true
  total := s.total
  fails vs := match s.val (vs.filterMap id) with
    | some none => true
    | some (some _) => false
    | none => s.fails (vs.filterMap id)
  fact vs d := s.val (vs.filterMap id) == some (some d) || s.holds (vs.filterMap id) d
  sample vs := s.sample (vs.filterMap id)

structure Spec.Ok (s : Spec) : Prop where
  forms : ∀ {ts u} {_few : ts.length ≤ 4}, s.sig ts = some u → (∀ t ∈ ts, t ∈ listedTypes) → ts ∈ s.forms
  ret : ∀ {ts u ds}, s.sig ts = some u → Row.Typed (ds.map some) ts → s.ret ds = u
  typed : ∀ {ts u ds d}, s.sig ts = some u → Row.Typed (ds.map some) ts → s.val ds = some (some d) → d.HasType u
  totals : ∀ {ts u ds}, s.sig ts = some u → Row.Typed (ds.map some) ts → s.total = true → s.val ds ≠ some none
  sample : ∀ {ts u ds}, s.sig ts = some u → Row.Typed (ds.map some) ts → (s.sample ds).HasType u ∧ s.holds ds (s.sample ds) = true

theorem data_of_not_null : ∀ {vs : List Value}, none ∉ vs → vs = (vs.filterMap id).map some
  | [], _ => rfl
  | none :: _, h => absurd (.head _) h
  | some d :: vs, h => by
    simp only [List.filterMap_cons, id_eq, List.map_cons, ← data_of_not_null (vs := vs) fun h' => h (.tail _ h')]

theorem Spec.Ok.entry {s : Spec} (ok : s.Ok) : s.entry.Ok where
  forms {_ _ short} := ok.forms (_few := short)
  ret {ts u vs} hs ht hn := by
    have := data_of_not_null (hn rfl)
    rw [this] at ht
    exact ok.ret hs ht
  known {ts u vs r} hs ht h := by
    simp only [Spec.entry] at h
    split at h
    · cases h; exact .inr ‹_›
    · rename_i hn
      have hd := data_of_not_null hn
      have ht' := hd ▸ ht
      cases hv : s.val (vs.filterMap id) with
      | none => rw [hv] at h; cases h
      | some o =>
        rw [hv] at h
        cases o with
        | none =>
          cases h
          refine ⟨fun _ => hn, ?_, by simp [Spec.entry, hv], rfl⟩
          cases htot : s.total with
          | false => exact htot
          | true => exact absurd hv (ok.totals hs ht' htot)
        | some d =>
          cases h
          refine ⟨fun _ => hn, ?_, by simp [Spec.entry, hv]⟩
          have := ok.typed hs ht' hv
          rwa [← ok.ret hs ht'] at this
  knownError {vs x} h := by
    simp only [Spec.entry] at h
    split at h
    · cases h
    · cases hv : s.val (vs.filterMap id) with
      | none => rw [hv] at h; cases h
      | some o => rw [hv] at h; cases o <;> cases h; rfl
  settled {vs v} h := by
    simp only [Spec.entry] at h
    split at h
    · rename_i hn; exact fun h' => h'.1 rfl hn
    · cases hv : s.val (vs.filterMap id) with
      | none => rw [hv] at h; cases h
      | some o =>
        rw [hv] at h
        cases o with
        | none => cases h
        | some d => exact fun h' => by have := h'.2.2.1; simp [Spec.entry, hv] at this
  sample {ts u vs} hs ht hn _ := by
    have ht' := data_of_not_null hn ▸ ht
    have h := ok.sample hs ht'
    simp only [Spec.entry]
    rw [ok.ret hs ht']
    exact ⟨h.1, by simp [h.2]⟩

/-- The type of a value that has no parts.

意味: 部分を持たない値の型。 -/
def Datum.scalarType : Datum → SqlType
  | .bool _ => .bool | .int _ => .int64 | .float _ => .float64 | .str _ => .string | .date _ => .date | .timestamp _ => .timestamp
  | .numeric _ => .numeric | .bignumeric _ => .bignumeric | .bytes _ => .bytes | .time _ => .time | .datetime _ => .datetime
  | .interval .. => .interval | .geography _ => .geography | _ => .json

theorem Datum.HasType.scalarType {d : Datum} {t : SqlType} (h : d.HasType t) (hc : t.comparable = true) (hr : ∀ r, t ≠ .range r) :
    d.scalarType = t := by
  cases t <;> first | (exact absurd rfl (hr _)) | (cases hc; done) | skip
  all_goals cases d <;> first | rfl | (simp only [Datum.HasType] at h)

end Flowtract.GoogleSql.Core
