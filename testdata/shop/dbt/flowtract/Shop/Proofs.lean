import Shop.Goals

/-!
# Shop.Proofs — proofs of the requirement system of `mart.valid_orders`, and its evidence

The goals are the definitions of the generated module `Shop.Goals`
(`flowtract instruct --task prove`). A proof is a theorem whose type is a goal; the list
`Shop.evidence` names, per proposition, the theorem that proves it and the theorem that
shows that its stated assumptions can hold together.

Structure of the proofs: the query of the model keeps exactly the rows for which
`Shop.qualifies` is true and projects them to `Shop.outputOf` (`rowSem_eq`); so every
table the query may return is a permutation of `Shop.expectedRows orders` (`result_perm`).
The three goals follow from that. The schema premise is not needed: a row of another
shape makes the filter fail or drops the row, and does not qualify.
-/

namespace Shop

open Flowtract Flowtract.GoogleSql Flowtract.Verify

namespace ProofAux

/-- `NOT is_cancelled`. -/
abbrev notE : Expr := .call ⟨"$not", false⟩ ⟨[.bool], .bool⟩ [.col 3]

/-- `0 < amount_cents`. -/
abbrev lessE : Expr :=
  .call ⟨"$less", false⟩ ⟨[.int64, .int64], .bool⟩ [.lit .int64 (Value.int 0), .col 2]

/-- The WHERE condition of the model. -/
abbrev filterE : Expr := .call ⟨"$and", false⟩ ⟨[.bool, .bool], .bool⟩ [notE, lessE]

/-- The query of the model. -/
abbrev query : Query :=
  { source := "flowtract-fixture.raw.orders"
    select := [.col 0, .col 1, .col 2]
    filter := filterE }

theorem apply_not (c : Ctx) (rs : List Res) (res : Res) :
    Registry.core.Apply c ⟨"$not", false⟩ ⟨[.bool], .bool⟩ rs res ↔
      eagerLift (fun vs res => res = strict1 notD vs) rs res :=
  Registry.apply_eager (s := notBool) (sem := fun _ => .fn (strict1 notD)) rfl rfl rfl c rs res

theorem apply_less (c : Ctx) (rs : List Res) (res : Res) :
    Registry.core.Apply c ⟨"$less", false⟩ ⟨[.int64, .int64], .bool⟩ rs res ↔
      eagerLift (fun vs res => res = strict2 lessD vs) rs res :=
  Registry.apply_eager (s := cmpInt lessD) (sem := fun _ => .fn (strict2 lessD)) rfl rfl rfl
    c rs res

theorem apply_and (c : Ctx) (rs : List Res) (res : Res) :
    Registry.core.Apply c ⟨"$and", false⟩ ⟨[.bool, .bool], .bool⟩ rs res ↔
      connRule .and ⟨[.bool, .bool], .bool⟩ c rs res :=
  Registry.apply_form (s := connSig' .and) (rule := connRule .and) (fv := connValues .and)
    rfl rfl rfl c rs res

/-- The result of a column reference. -/
def colRes (r : Row) (i : Nat) : Res :=
  match r[i]? with
  | some v => .ok v
  | none => .error .unknownColumn

theorem sem_not (ctx : Ctx) (r : Row) (res : Res) :
    notE.Sem (coreEnv ctx) r res ↔
      eagerLift (fun vs res => res = strict1 notD vs) [colRes r 3] res := by
  simp only [Expr.Sem, Expr.SemAll, coreEnv, apply_not, colRes]
  constructor
  · rintro ⟨rs, ⟨x, rest, rfl, rfl, rfl⟩, h⟩; exact h
  · intro h; exact ⟨_, ⟨_, _, rfl, rfl, rfl⟩, h⟩

theorem sem_less (ctx : Ctx) (r : Row) (res : Res) :
    lessE.Sem (coreEnv ctx) r res ↔
      eagerLift (fun vs res => res = strict2 lessD vs) [.ok (Value.int 0), colRes r 2] res := by
  simp only [Expr.Sem, Expr.SemAll, coreEnv, apply_less, colRes]
  constructor
  · rintro ⟨rs, ⟨x, rest, rfl, ⟨y, rest', rfl, rfl, rfl⟩, rfl⟩, h⟩; exact h
  · intro h; exact ⟨_, ⟨_, _, rfl, ⟨_, _, rfl, rfl, rfl⟩, rfl⟩, h⟩

theorem sem_filter (ctx : Ctx) (r : Row) (res : Res) :
    filterE.Sem (coreEnv ctx) r res ↔
      ∃ ra rb, notE.Sem (coreEnv ctx) r ra ∧ lessE.Sem (coreEnv ctx) r rb ∧
        Conn.Out .and ra rb res := by
  constructor
  · intro h
    simp only [Expr.Sem, Expr.SemAll, coreEnv, apply_and] at h
    obtain ⟨rs, ⟨x, rest, hx, ⟨y, rest', hy, rfl, rfl⟩, rfl⟩, h⟩ := h
    refine ⟨x, y, ?_, ?_, h⟩
    · simpa only [Expr.Sem, Expr.SemAll, coreEnv] using hx
    · simpa only [Expr.Sem, Expr.SemAll, coreEnv] using hy
  · rintro ⟨ra, rb, ha, hb, h⟩
    simp only [Expr.Sem, Expr.SemAll, coreEnv, apply_and]
    refine ⟨_, ⟨ra, _, ?_, ⟨rb, _, ?_, rfl, rfl⟩, rfl⟩, h⟩
    · simpa only [Expr.Sem, Expr.SemAll, coreEnv] using ha
    · simpa only [Expr.Sem, Expr.SemAll, coreEnv] using hb

/-- AND is TRUE only if both operands are TRUE. -/
theorem and_true {ra rb : Res} {v : Value} (h : Conn.Out .and ra rb (.ok v))
    (hv : v.asBool = .ok (some true)) :
    ra = .ok (Value.bool true) ∧ rb = .ok (Value.bool true) := by
  rcases h with ⟨e, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨x, y, rfl, rfl, h⟩
  · cases h
  · cases h; simp [Value.asBool, Value.bool, Conn.absorbing] at hv
  · cases h; simp [Value.asBool] at hv
  · rcases x with _ | ⟨_ | _⟩ | _ <;> rcases y with _ | ⟨_ | _⟩ | _ <;>
      simp_all [Conn.strict, Value.asBool, Value.ofBool, Conn.op, and3, Value.bool, bind,
        Except.bind, pure, Except.pure]

/-- The shape of a qualifying order row. -/
theorem qualifies_shape {r : Row} (h : qualifies r = true) :
    ∃ a b amount rest, r = a :: b :: Value.int amount :: Value.bool false :: rest ∧
      0 < amount := by
  rcases r with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> try (simp [qualifies] at h)
  rcases c with _ | _ | amount <;> try (simp at h)
  rcases d with _ | ⟨_ | _⟩ | _ <;> try (simp at h)
  exact ⟨a, b, amount, rest, rfl, by simpa [qualifies] using h⟩

theorem colRes_ok {r : Row} {i : Nat} {v : Value} (h : colRes r i = .ok v) : r[i]? = some v := by
  unfold colRes at h
  split at h
  · rename_i w hw; cases h; exact hw
  · cases h

/-- A row the filter keeps qualifies. -/
theorem qualifies_of_true (ctx : Ctx) (r : Row) (v : Value)
    (h : filterE.Sem (coreEnv ctx) r (.ok v)) (hv : v.asBool = .ok (some true)) :
    qualifies r = true := by
  obtain ⟨ra, rb, ha, hb, hc⟩ := (sem_filter ctx r _).1 h
  obtain ⟨rfl, rfl⟩ := and_true hc hv
  rw [sem_not] at ha
  rw [sem_less] at hb
  rcases ha with ⟨vs, hvs, ha⟩ | ⟨e, _, ha⟩
  · rcases hb with ⟨ws, hws, hb⟩ | ⟨e, _, hb⟩
    · rcases vs with _ | ⟨v3, _ | _⟩ <;> simp [okAll] at hvs
      rcases ws with _ | ⟨w0, _ | ⟨v2, _ | _⟩⟩ <;> simp [okAll] at hws
      obtain ⟨rfl, hws⟩ := hws
      have h3 := colRes_ok hvs
      have h2 := colRes_ok hws
      rcases v3 with _ | ⟨_ | _⟩ | _ <;> simp [strict1, notD, Value.bool] at ha
      rcases v2 with _ | _ | amount <;> simp [strict2, lessD, Value.bool, Value.int] at hb
      simp [qualifies, h2, h3, hb]
    · cases hb
  · cases ha

/-- On a qualifying row the filter has exactly the result TRUE. -/
theorem filter_of_qualifies (ctx : Ctx) (r : Row) (res : Res) (hq : qualifies r = true)
    (h : filterE.Sem (coreEnv ctx) r res) : res = .ok (Value.bool true) := by
  obtain ⟨a, b, amount, rest, rfl, hpos⟩ := qualifies_shape hq
  obtain ⟨ra, rb, ha, hb, hc⟩ := (sem_filter ctx _ _).1 h
  rw [sem_not] at ha
  rw [sem_less] at hb
  have ha' : ra = .ok (Value.bool true) :=
    (eagerLift_okAll _ [Value.bool false] ra).1 ha
  have hb' : rb = .ok (Value.bool true) := by
    have := (eagerLift_okAll _ [Value.int 0, Value.int amount] rb).1 hb
    simpa [strict2, lessD, Value.int, hpos] using this
  subst ha' hb'
  rcases hc with ⟨e, h | h, _⟩ | ⟨h | h, _⟩ | ⟨⟨e, ⟨h, _⟩ | ⟨h, _⟩⟩, _⟩ | ⟨x, y, hx, hy, h⟩
  · cases h
  · cases h
  · simp [Value.bool, Conn.absorbing] at h
  · simp [Value.bool, Conn.absorbing] at h
  · cases h
  · cases h
  · cases hx; cases hy; exact h

/-- **What the query makes of one row**: a qualifying row is kept as its output row, every
other row is dropped (or makes the query fail, which `RowSem` does not describe). -/
theorem rowSem_eq (ctx : Ctx) (r : Row) (x : Option Row)
    (h : query.RowSem (coreEnv ctx) r x) :
    x = if qualifies r then some (outputOf r) else none := by
  obtain ⟨v, hf, ⟨hv, out, hsel, rfl⟩ | ⟨b, hb, hne, rfl⟩⟩ := h
  · have hq := qualifies_of_true ctx r v hf hv
    obtain ⟨a, b, amount, rest, rfl, hpos⟩ := qualifies_shape hq
    simp only [hq, ↓reduceIte]
    simp only [Expr.SemAll, Expr.Sem] at hsel
    obtain ⟨x, rest1, rfl, ⟨y, rest2, rfl, ⟨z, rest3, rfl, rfl, rfl⟩, rfl⟩, h⟩ := hsel
    rcases out with _ | ⟨o0, _ | ⟨o1, _ | ⟨o2, _ | _⟩⟩⟩ <;> simp [okAll] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp [outputOf]
  · cases hq : qualifies r
    · simp
    · have := filter_of_qualifies ctx r _ hq hf
      cases this
      simp [Value.asBool, Value.bool] at hb
      exact absurd hb.symm hne

theorem filterMap_eq (ctx : Ctx) {rows : Table} {xs : List (Option Row)}
    (h : Pointwise (query.RowSem (coreEnv ctx)) rows xs) :
    xs.filterMap id = expectedRows rows := by
  induction h with
  | nil => rfl
  | @cons a b as bs hab _ ih =>
    have := rowSem_eq ctx a b hab
    subst this
    cases hq : qualifies a <;> simp [expectedRows, List.filter, hq] at ih ⊢ <;> exact ih

/-- **Every table the query may return is, up to the order of rows, the expected table.** -/
theorem result_perm (ctx : Ctx) (db : Database) (t : Table)
    (h : srcSem (coreEnv ctx) query db (.success t)) :
    ∃ orders, db ordersTable = some orders ∧ List.Perm (expectedRows orders) t := by
  have hof : query.OrderFree := ⟨rfl, rfl⟩
  simp only [srcSem, hof, ↓reduceIte] at h
  rcases h with ⟨rows, xs, t', hdb, hpw, ht, hperm⟩ | ⟨h, _⟩
  · cases ht
    exact ⟨rows, hdb, filterMap_eq ctx hpw ▸ hperm⟩
  · cases h

end ProofAux

/-- Proof of R-01.amounts-positive: every amount of the final table is positive. -/
theorem amountsPositive_post : Shop.Goals.«R-01.amounts-positive».post := by
  refine (postGoal_single _ _ rfl _ _).2 ?_
  intro ctx db t _ hsem
  obtain ⟨orders, _, hperm⟩ := ProofAux.result_perm ctx db t hsem
  show ∀ row ∈ t, ∃ amount : Int, row[2]? = some (Value.int amount) ∧ 0 < amount
  intro row hrow
  have hmem : row ∈ expectedRows orders := hperm.mem_iff.2 hrow
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hmem
  obtain ⟨a, b, amount, rest, rfl, hpos⟩ := ProofAux.qualifies_shape (List.mem_filter.1 hr).2
  exact ⟨amount, by simp [outputOf], hpos⟩

theorem amountsPositive_sat : Shop.Goals.«R-01.amounts-positive».post.sat := satGoal_nil _

/-- Proof of R-02.only-qualifying: no row beyond the output rows of qualifying orders. -/
theorem onlyQualifying_post : Shop.Goals.«R-02.only-qualifying».post := by
  refine (postGoal_single _ _ rfl _ _).2 ?_
  intro ctx db t _ hsem
  obtain ⟨orders, hdb, hperm⟩ := ProofAux.result_perm ctx db t hsem
  exact ⟨orders, hdb, fun row => Nat.le_of_eq (hperm.count_eq row).symm⟩

theorem onlyQualifying_sat : Shop.Goals.«R-02.only-qualifying».post.sat := satGoal_nil _

/-- Proof of R-03.all-qualifying: every output row of a qualifying order is there. -/
theorem allQualifying_post : Shop.Goals.«R-03.all-qualifying».post := by
  refine (postGoal_single _ _ rfl _ _).2 ?_
  intro ctx db t _ hsem
  obtain ⟨orders, hdb, hperm⟩ := ProofAux.result_perm ctx db t hsem
  exact ⟨orders, hdb, fun row => Nat.le_of_eq (hperm.count_eq row)⟩

theorem allQualifying_sat : Shop.Goals.«R-03.all-qualifying».post.sat := satGoal_nil _

/-- Proof of normal execution: on every admissible input the query of the model has a
successful result and no failing or diverging one. The filter `NOT is_cancelled AND
0 < amount_cents` and the three column references cannot fail on a row that conforms to
the declared schema of `raw.orders` (no `+`, no `ABS`, nothing that can overflow). -/
theorem normalExecution_run : Shop.Goals.normalExecution := by
  refine (runGoal_single _ ProofAux.query rfl _).2 ?_
  intro ctx db hadm
  obtain ⟨rows, hdb, hrows⟩ :=
    (inputsConform_iff _ db).1 hadm.1 _ (List.mem_singleton.2 rfl)
  refine srcSem_total (q := ProofAux.query) ⟨rfl, rfl⟩ hdb fun r hr => ?_
  have hs := (hrows r hr).typed
  refine Query.row_total ?_ ?_
  · exact Expr.safe_and
      (Expr.safe_not (Expr.safe_col_of_schema hs rfl))
      (Expr.safe_less_int (Expr.safe_lit (v := Value.int 0) (by decide))
        (Expr.safe_col_of_schema hs rfl))
  · exact Expr.safeAll_cons (t := .int64) (Expr.safe_col_of_schema hs rfl)
      (Expr.safeAll_cons (t := .int64) (Expr.safe_col_of_schema hs rfl)
        (Expr.safeAll_cons (t := .int64) (Expr.safe_col_of_schema hs rfl)
          (Expr.safeAll_nil _ _)))

theorem normalExecution_sat : Shop.Goals.normalExecution.sat := satGoal_nil _

/-- 意味: 要件体系 `Shop.systems` の証拠の一覧。命題ごとに、目標の定理と充足可能性の定理。 -/
def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "R-01.amounts-positive", proof := `Shop.amountsPositive_post,
      witness := `Shop.amountsPositive_sat },
    { proposition := "R-02.only-qualifying", proof := `Shop.onlyQualifying_post,
      witness := `Shop.onlyQualifying_sat },
    { proposition := "R-03.all-qualifying", proof := `Shop.allQualifying_post,
      witness := `Shop.allQualifying_sat },
    -- normal execution (generated by Flowtract; always this id and kind)
    { proposition := "flowtract:normal-execution", kind := .success,
      proof := `Shop.normalExecution_run, witness := `Shop.normalExecution_sat } ]

end Shop
