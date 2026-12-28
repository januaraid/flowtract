import Flowtract.GoogleSql.Core.Lemmas
import Flowtract.GoogleSql.Core.Permitted

/-!
# Flowtract.GoogleSql.Core.Cases.ChurnScore — a prediction under a contract

    SELECT * FROM ML.PREDICT(MODEL ml.churn,
      (SELECT customer_id, IFNULL(visits, 0) AS visits FROM raw.customers))

What the model computes has no meaning here. The project declares: one output row per input row,
a score that is not NULL and lies between 0 and 1, and no failure unless an input value is NULL.

Proved: no error is possible, every customer is in the result as often as in the input, and
every score is in the range. Refuted: the same without `IFNULL` — the contract permits a failure
for a NULL, and the failure reaches the pipeline.
-/

namespace Flowtract.GoogleSql.Core.Cases.ChurnScore

def predict : Callee := { fn := "ML.PREDICT", model := some "ml.churn" }
def zero : Float.Model := .ofInt 0
def one : Float.Model := .ofInt 1

/-- 意味: `ml.churn` による予測の契約。入力の 1 行に出力の 1 行。スコアは NULL でなく、0 以上 1 以下。入力の列
`visits` が NULL のときだけ失敗しうる。同じ入力に同じスコアを返すことは約束しない。 -/
def scoring : Contract where
  callee := predict
  form := .rowwise [.int64, .int64] [("score", .float64)]
  inputs := ["customer_id", "visits"]
  placement := some .after
  rows := { min := 1, max := some 1 }
  allows := Clause.eachRow fun r => Clause.notNull 0 r ∧ Clause.floatBetween 0 zero one r
  fails := Clause.anyNull [1]

def decls : Decls where
  tables := fun n => if n = "customers" then some [.int64, .int64] else none
  contracts := [scoring]

/-- **The contract asks for nothing impossible.** -/
theorem realizable : scoring.Realizable :=
  scoring.realizable_of_row [some (.float zero)] (by decide) (by simp [scoring]) fun _ _ r hr => by
    rw [(List.mem_replicate.1 hr).2]
    exact ⟨⟨_, rfl⟩, fun d hd => by cases hd; exact ⟨zero, rfl, by decide, by decide⟩⟩

abbrev query : Rel := .rowwise predict [] [0, 1] 1 (.project [.col 0, .ifNull (.col 1) (.lit .int64 (Value.int 0))] (.scan "customers"))
def nodes : Closure := [("scores", .table query [.int64, .int64, .float64])]

/-- 題名: どの顧客も入力と同じ回数だけ現れ、どのスコアも 0 以上 1 以下である -/
def EveryCustomerScored (_ : RunWorld) (db : Database) (out : Table) : Prop :=
  ∃ customers, db "customers" = some customers ∧ (out.map (·[0]?)).Perm (customers.map (·[0]?)) ∧
    ∀ r ∈ out, ∃ x, r[2]? = some (some (.float x)) ∧ zero.le x = true ∧ x.le one = true

/-- 題名: NULL を直してから予測するパイプラインでは、どの顧客も入力と同じ回数だけ現れ、どのスコアも 0 以上 1 以下である -/
theorem every_customer_scored : Closure.Goal decls (fun _ => []) nodes "scores" (fun _ _ => True) EveryCustomerScored := by
  refine Closure.Goal.single_write (ts := [.int64, .int64, .float64]) (plan := query) (by decide) rfl fun E db hE hf _ _ ch => ?_
  obtain ⟨customers, hc, ht⟩ := hf.typed "customers" _ rfl
  constructor
  · -- the only risk: a NULL among the values the function reads
    refine ⟨⟨trivial, exprsSafe_static (by decide)⟩, fun c hcon x hx r hr => ?_⟩
    cases hcon
    obtain ⟨c', hc', rfl⟩ := Rel.project_reach hx
    obtain ⟨r', hr', rfl⟩ := Rel.scan_reach hc hc'
    match r', ht r' hr' with
    | [a, b], _ =>
      have he : r = [a, some (b.getD (.int 0))] := by
        refine Option.some.inj (hr.symm.trans ?_)
        cases b <;> rfl
      simp [scoring, Clause.anyNull, he]
  · intro he
    obtain ⟨he, hok, h1⟩ := Rel.rowwise_rows (o := []) he
    obtain ⟨-, h2⟩ := Rel.project_rows (o := []) he
    have hs := Rel.scan_rows (w := E.at "scores") (ch := (ch.kid 0).kid 0) (s := ((Site.at (.top "scores") 0).at 0))
      (out := Row.full []) hc
    generalize hd : (Rel.den (E.at "scores") db (.project [.col 0, .ifNull (.col 1) (.lit .int64 (Value.int 0))]
      (.scan "customers")) (ch.kid 0) (Site.at (.top "scores") 0) (Row.full [])).rows = rows at hok h1 h2
    have width : ∀ r ∈ rows, ∃ a b, r = [a, b] ∧ Row.Typed r [.int64, .int64] := fun r hr => by
      rw [h2] at hr
      obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
      match r', ht r' (hs.mem_iff.1 hr') with
      | [a, b], h =>
        refine ⟨_, _, rfl, ?_⟩
        simp only [Row.Typed, Datum.FieldsHaveType, Datum.optHasType_iff] at h
        rcases Value.int_cases h.1 with rfl | ⟨i, rfl, hi⟩ <;> rcases Value.int_cases h.2.1 with rfl | ⟨j, rfl, hj⟩ <;>
          simp_all [Row.Typed, Datum.FieldsHaveType, Datum.optHasType_iff, rowOf, exprsOf, Expr.eval, cellAt, Row.full,
            EDen.pure, EDen.ifNull, Value.int, Value.HasType, Datum.HasType, InInt64, int64Min, int64Max]
    -- what the contract says about every call that was made
    have call : ∀ x ∈ rows.zipIdx, ∃ y, Den.outRows (extRun (E.at "scores") predict [] (.top "scores") x.2 [Den.argRow [0, 1] x.1]) =
        [[some (.float y)]] ∧ zero.le y = true ∧ y.le one = true := fun x hx => by
      obtain ⟨t, h⟩ := hok x hx
      obtain ⟨_, _, -, hty⟩ := width x.1 (List.fst_mem_of_mem_zipIdx hx)
      have := Decls.answer (hE "scores") (show decls.contract? predict = some scoring from rfl)
        ((Site.at (.top "scores") 1).at x.2) ⟨[], [Den.argRow [0, 1] x.1]⟩ ⟨trivial, fun r hr => List.mem_singleton.1 hr ▸ Den.argRow_typed hty rfl, fun _ => rfl⟩
      rw [show (E.at "scores").ext _ predict ⟨[], [Den.argRow [0, 1] x.1]⟩ = .ok t from h] at this
      obtain ⟨⟨htyped, hrows⟩, hall⟩ := this
      have hlen : t.length = 1 := Nat.le_antisymm (hrows.2 1 rfl) hrows.1
      match t, hlen with
      | [r], _ =>
        obtain ⟨⟨d, hd⟩, hb⟩ := hall r List.mem_cons_self
        obtain ⟨y, rfl, h1, h2⟩ := hb d hd
        have hr := htyped r List.mem_cons_self
        match r, hr with
        | [v], _ => cases hd; exact ⟨y, by rw [h]; rfl, h1, h2⟩
    -- the rows of the query, and the same rows as they are stored
    have shape : ∀ r ∈ rows.zipIdx.flatMap (fun x => (Den.outRows (extRun (E.at "scores") predict [] (.top "scores") x.2 [Den.argRow [0, 1] x.1])).map
        (x.1 ++ ·)), ∃ (a b : Value) (y : Float.Model), r = [a, b, some (.float y)] ∧ zero.le y = true ∧ y.le one = true := fun r hr => by
      obtain ⟨x, hx, hr⟩ := List.mem_flatMap.1 hr
      obtain ⟨y, h, h3, h4⟩ := call x hx
      obtain ⟨a, b, e, -⟩ := width x.1 (List.fst_mem_of_mem_zipIdx hx)
      rw [h, e] at hr
      cases List.mem_singleton.1 hr
      exact ⟨a, b, y, rfl, h3, h4⟩
    have stored : ∀ (a b : Value) (y : Float.Model), Row.write [a, b, some (.float y)] [.int64, .int64, .float64] = some [a, b, some (.float (plusZero y))] :=
      fun a b y => Row.write_cons_asIs rfl (Row.write_cons_asIs rfl rfl)
    have range : ∀ y : Float.Model, zero.le y = true → y.le one = true → zero.le (plusZero y) = true ∧ (plusZero y).le one = true := fun y h1 h2 => by
      unfold plusZero
      split
      · exact ⟨by decide, by decide⟩
      · exact ⟨h1, h2⟩
    rw [h1]
    refine ⟨fun r hr => ?_, fun t hp => ⟨customers, hc, ?_, fun r hr => ?_⟩⟩
    · obtain ⟨a, b, y, rfl, -⟩ := shape r hr
      rw [stored]; exact nofun
    · refine (hp.map _).symm.trans (List.Perm.trans (List.Perm.of_eq (Row.written_map (f := fun r : Row => r[0]?) fun r hr => ?_)) ?_)
      · obtain ⟨a, b, y, rfl, -⟩ := shape r hr
        exact ⟨_, stored a b y, rfl⟩
      rw [List.map_flatMap]
      have : rows.zipIdx.flatMap (fun x => ((Den.outRows (extRun (E.at "scores") predict [] (.top "scores") x.2 [Den.argRow [0, 1] x.1])).map
          (x.1 ++ ·)).map (·[0]?)) = rows.zipIdx.map fun x => x.1[0]? := by
        rw [List.map_eq_flatMap]
        simp only [List.flatMap_def]
        refine congrArg List.flatten (List.map_congr_left fun x hx => ?_)
        obtain ⟨y, h, -⟩ := call x hx
        obtain ⟨a, b, e, -⟩ := width x.1 (List.fst_mem_of_mem_zipIdx hx)
        rw [h, e]; rfl
      rw [this, zipIdx_map_with (fun r : Row => r[0]?), h2, List.map_map]
      refine .trans (.of_eq (List.map_congr_left fun r hr => ?_)) (hs.map _)
      match r, ht r (hs.mem_iff.1 hr) with
      | [_, _], _ => rfl
    · obtain ⟨r0, hr0, hw⟩ := List.mem_filterMap.1 (hp.mem_iff.2 hr)
      obtain ⟨a, b, y, rfl, h3, h4⟩ := shape r0 hr0
      cases (stored a b y).symm.trans hw
      exact ⟨_, rfl, range y h3 h4⟩

/-! ## Without IFNULL -/

def raw : Closure := [("scores", .table (.rowwise predict [] [0, 1] 1 (.scan "customers")) [.int64, .int64, .float64])]
def noVisits : Database := fun n => if n = "customers" then some [[Value.int 1, none]] else none

/-- A world that keeps the contract: it fails for a NULL and scores 0 otherwise. -/
def world : RunWorld := ⟨fun _ => .ofDay 0 (by decide), .plain, fun _ _ a =>
  if a.rows.any (fun r => decide (r[1]? = some none)) then .error .external else .ok [[some (.float zero)]], fun _ => .plain⟩

theorem conforms : world.Conforms decls.contracts := by
  intro n c hc
  cases List.mem_singleton.1 hc
  refine ⟨fun s a ha => ?_, nofun, nofun⟩
  simp only [RunWorld.at, world]
  split
  · rename_i h
    obtain ⟨r, hr, h⟩ := List.any_eq_true.1 h
    exact ⟨rfl, r, hr, 1, by simp, by simpa using h⟩
  · obtain ⟨o, h⟩ := realizable a ha
    refine ⟨⟨by simp [Row.Typed, scoring, Form.output, Datum.FieldsHaveType, Datum.optHasType_iff,
      Value.HasType, Datum.HasType], by simp [scoring, RowCount.has]⟩, fun r hr => ?_⟩
    rw [List.mem_singleton.1 hr]
    exact ⟨⟨_, rfl⟩, fun d hd => by cases hd; exact ⟨zero, rfl, by decide, by decide⟩⟩

/-- 題名: 訪問回数の NULL を直さずに予測するパイプラインは、どんな要件についても検証できない

**A permitted failure is not overlooked**: without a value for NULL the query cannot be
verified, whatever it is required to do. -/
theorem raw_refuted (post : RunWorld → Database → Table → Prop) :
    ¬ Closure.Goal decls (fun _ => []) raw "scores" (fun _ _ => True) post := by
  refine Closure.Goal.refuted world noVisits (fun _ => {}) conforms (fun n ts h => ?_)
    (fun _ _ _ i hi => nomatch hi) trivial (by decide) (.inl (by decide))
  simp only [decls] at h
  split at h <;> cases h
  rename_i e; subst e
  exact ⟨_, rfl, by decide⟩

end Flowtract.GoogleSql.Core.Cases.ChurnScore
