import Shop.Goals
import Flowtract.Verify.Toolbox

namespace Shop
open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify

abbrev raw : String := "flowtract-fixture.raw.orders"
abbrev table : String := "flowtract-fixture.staging_mart.m1_orders"
abbrev flag : String := "flowtract-fixture.staging_mart.m1_orders@after@0/@0:flowtract_nulls_match"

/-- The staging view. -/
abbrev staging : Rel := .project [.col 0, .col 1, .call (.builtin (.text .lower)) [.col 2], .col 3, .col 5, .call (.lib (.time .dateOf)) [.col 4]] (.scan raw)
/-- The newest row of every order. -/
abbrev newest (q : Rel) : Rel :=
  .filter (.conn false [.call .eq [.col 6, .lit .int64 (some (.int 1))]]) (.window [.col 0] [(.col 4, ⟨true, false⟩)] .rowNumber [] q)
abbrev five : List Expr := [.col 0, .col 1, .col 2, .col 3, .col 4]
abbrev recent : Rel := .project (Merge.cols 6) (.filter (.conn false [.call .lt [.col 6, .col 4]]) (.apply .scalar 6 (.agg [] [⟨.max, [.col 4]⟩] (.scan table)) staging))
abbrev source : Rel := .project (Merge.cols 6) (.apply .scalar 5 (.scan flag) (.project five (newest recent)))

/-- A row of the staging view, or of what is read of it. -/
def Order (r : Row) : Prop := ∃ (n : Int) (b c d e f : Value), r = [Value.int n, b, c, d, e, f]
def Read (r : Row) : Prop := ∃ (n : Int) (b c d e : Value), r = [Value.int n, b, c, d, e]

variable {w : World} {db : Database} {ch : Choice} {s : Site} {rows : Table}

theorem staged (hr : db raw = some rows) (ho : ∀ r ∈ rows, Order r) :
    ∀ r ∈ (staging.den w db ch s (Row.full [])).rows, Order r := by
  intro r h
  obtain ⟨r', h', rfl⟩ := List.mem_map.1 (Rel.project_sub.subset h)
  obtain ⟨n, b, c, d, e, f, rfl⟩ := ho r' ((Rel.scan_rows hr).mem_iff.1 h')
  exact ⟨n, _, _, _, _, _, rfl⟩

theorem recent_rows (hr : db raw = some rows) (ho : ∀ r ∈ rows, Order r) :
    ∀ r ∈ (recent.den w db ch s (Row.full [])).rows, Order r := by
  intro r h
  have k : (recent.den w db ch s (Row.full [])).Keeps id
      ((staging.den w db (((ch.kid 0).kid 0).kid 0) ((((s.at 0).under true).at 0)) (Row.full [])).rows.map (rowOf (exprsOf w.env (Row.full []) (Merge.cols 6)))) :=
    .project <| .filter <| .apply (.refl _) fun r hr' v => by
      obtain ⟨n, b, c, d, e, f, rfl⟩ := staged hr ho r hr'; rfl
  obtain ⟨r', h', e⟩ := List.mem_map.1 (k.mem h)
  obtain ⟨n, b, c, d, e', f, rfl⟩ := staged hr ho r' h'
  exact ⟨n, b, c, d, e', f, e.symm⟩

/-- What QUALIFY ROW_NUMBER() = 1 leaves: rows of the source, one for each number. -/
theorem newest_keyed {q : Rel} (hq : ∀ ch s, ∀ r ∈ (q.den w db ch s (Row.full [])).rows, Order r)
    (he : ((Rel.project five (newest q)).den w db ch s (Row.full [])).errs = []) :
    Good ((Rel.project five (newest q)).den w db ch s (Row.full [])).rows ∧ ∀ r ∈ ((Rel.project five (newest q)).den w db ch s (Row.full [])).rows, Read r := by
  obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) he
  obtain ⟨-, kept, r2, nd, -, hk⟩ := Rel.first_rows (o := []) h1 (fun r hr => by obtain ⟨n, b, c, d, e, f, rfl⟩ := hq _ _ r hr; rfl)
  have ord : ∀ k ∈ kept, Order k := fun k h => hq _ _ k (hk k h).1
  rw [r1, r2, List.map_map]
  have rd : ∀ r ∈ kept.map (rowOf (exprsOf w.env (Row.full []) five) ∘ (· ++ [some (.int 1)])), Read r := by
    intro r hr; obtain ⟨k, h, rfl⟩ := List.mem_map.1 hr
    obtain ⟨n, b, c, d, e, f, rfl⟩ := ord k h; exact ⟨n, b, c, d, e, rfl⟩
  refine ⟨⟨fun r hr => by obtain ⟨n, b, c, d, e, rfl⟩ := rd r hr; exact ⟨n, rfl⟩, ?_⟩, rd⟩
  rw [List.map_map]
  refine List.pairwise_map.2 ((List.pairwise_map.1 nd).imp_of_mem fun {a b} ha hb ne e => ne ?_)
  obtain ⟨n, _, _, _, _, _, rfl⟩ := ord a ha
  obtain ⟨m, _, _, _, _, _, rfl⟩ := ord b hb
  exact congrArg (fun x => [x]) (Option.some.inj e)

/-- `Rel.reads_variable` for a query with one SELECT list around the variable. -/
theorem source_risks {D : Decls} {v : Value} {c : Cells} (hV : db flag = some [[v]]) : source.Risks D w db ch s c := by
  have one : ∀ {ch : Choice} {s : Site} {c : Cells}, ((Rel.scan flag).den w db ch s c).rows.length ≤ 1 := by
    intro ch s c; rw [(Rel.scan_rows hV).length_eq]; exact Nat.le_refl 1
  exact ⟨⟨Rel.quiet_risks _ (by decide) _ _ _, trivial, fun _ _ _ _ => one, fun _ _ _ => ⟨trivial, fun _ _ _ => one⟩⟩, exprsSafe_static (by decide)⟩

/-- The rows the MERGE reads: one for each number. -/
theorem source_rows (hr : db raw = some rows) (ho : ∀ r ∈ rows, Order r) (he : (source.den w db ch s (Row.full [])).errs = []) :
    (∀ b ∈ (source.den w db ch s (Row.full [])).rows, b.length = 6) ∧ Good (source.den w db ch s (Row.full [])).rows := by
  obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) he
  obtain ⟨h2, -, r2⟩ := Rel.apply_rows (o := []) h1
  obtain ⟨⟨-, nd⟩, rd⟩ := newest_keyed (fun _ _ => recent_rows hr ho) h2
  rw [r1, r2, List.map_map]
  have rd' : ∀ x ∈ ((Rel.project five (newest recent)).den w db ((ch.kid 0).kid 0) ((s.at 0).at 0) (Row.full [])).rows.zipIdx, Read x.1 :=
    fun x hx => rd x.1 (List.fst_mem_of_mem_zipIdx hx)
  refine ⟨fun b hb => ?_, fun b hb => ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb; rfl
  · obtain ⟨⟨x, i⟩, hx, rfl⟩ := List.mem_map.1 hb
    obtain ⟨n, b, c, d, e, h⟩ := rd' _ hx; cases h; exact ⟨n, rfl⟩
  · rw [List.map_map, ← zipIdx_map_fst' (·[0]?)] at *
    refine (List.map_congr_left fun x hx => ?_) ▸ nd
    obtain ⟨x, i⟩ := x
    obtain ⟨n, b, c, d, e, h⟩ := rd' _ hx; cases h; rfl

theorem keyedAt {t : Table} (h : Good t) : KeyedAt 0 t := ⟨fun r hr => let ⟨_, e⟩ := h.1 r hr; ⟨_, e, rfl⟩, h.2⟩

theorem good_perm {t u : Table} (p : t.Perm u) (h : Good t) : Good u := ⟨fun r hr => h.1 r (p.mem_iff.2 hr), (p.map _).nodup_iff.1 h.2⟩

theorem order_of {r : Row} (h : InputRow (Goals.program.inputs.head (by decide)) r) : Order r := by
  have nn := h.notNull (i := 0) (by decide)
  have ty : Row.Typed r [.int64, .int64, .string, .numeric, .timestamp, .timestamp] := h.stored.typed
  match r, ty.length with
  | [none, _, _, _, _, _], _ => exact absurd rfl nn
  | [some a, b, c, d, e, f], _ =>
    simp only [Row.Typed, Datum.FieldsHaveType, Datum.optHasType_iff] at ty
    have h := ty.1 a rfl
    cases a <;> simp [Datum.HasType] at h
    exact ⟨_, b, c, d, e, f, rfl⟩

theorem goal (b : Branch) : Closure.Goal ((Goals.program.at fun _ => b).decls []) (Goals.program.at fun _ => b).required (Goals.program.at fun _ => b).nodes
    (Goals.program.at fun _ => b).target (assumeOf (Goals.program.at fun _ => b) [goodBefore]) (postOf goodAfter table) := by
  rcases b with ⟨_ | _, _ | _⟩
  case true.false =>
    refine Closure.Goal.tables fun E db _ _ _ ha => ?_
    obtain ⟨rows, hr, ho⟩ := inputsConform_iff.1 ha.1.1 _ List.mem_cons_self
    obtain ⟨old, hT, hold⟩ := inputsConform_iff.1 ha.1.1 _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))
    have ho := fun r h => order_of (ho r h)
    have go : Good old := stateSatisfies_holds.1 (ha.1.2 goodBefore List.mem_cons_self) old hT
    refine Closure.Steps.coin fun v => ?_
    refine Merge.unique_key (T := table) (SRC := source) rfl 0 0 (·.take 5) Good [.int64, .int64, .string, .numeric, .timestamp]
      (old := old) hT (fun a h => (hold a h).stored.typed)
      (fun db' same ch s => ⟨source_risks (v := v) (same flag (by decide)), source_rows ((same raw (by decide)).trans hr) ho⟩)
      (fun _ => keyedAt) ?_ ?_ fun src t _ _ hs up => ⟨t, rfl, fun r h => ?_, up.keyed go.2⟩
    · exact Merge.each (n := 6) fun _ _ _ _ _ _ => ⟨rfl, rfl, Merge.each (n := 5) fun _ _ _ _ _ _ => rfl⟩
    · exact Merge.each (n := 5) fun _ _ _ _ _ => rfl
    · rcases up.mem r h with h | ⟨b, hb, rfl⟩
      · exact go.1 r h
      · obtain ⟨n, e⟩ := hs.1 b hb
        exact ⟨n, by rw [List.getElem?_take_of_lt (by decide), e]⟩
  all_goals
    refine Closure.Goal.tables fun E db _ _ _ ha => ?_
    obtain ⟨rows, hr, ho⟩ := inputsConform_iff.1 ha.1.1 _ List.mem_cons_self
    refine Closure.Steps.table (.project five (newest staging)) fun ch => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun he t hp => ⟨t, rfl, ?_⟩⟩
    exact good_perm hp (newest_keyed (fun _ _ => staged hr fun r h => order_of (ho r h)) he).1

theorem goals : Goals.program.runGoal [] [goodBefore] ∧ Goals.program.postGoal [] goodAfter [goodBefore] :=
  Program.goals_by_branch table goal

theorem good_post : Goals.«R-01.good».post := goals.2
theorem runs : Goals.normalExecution := goals.1

theorem premises_sat : Goals.program.satShown [] [goodBefore] .empty := by
  refine ⟨fun _ => ⟨true, false⟩, fun _ _ => rfl, satShown_empty (by decide) nofun (by decide) fun a ha db empty => ?_⟩
  obtain rfl := List.mem_singleton.1 ha
  intro t h; rw [empty _ t h]; exact ⟨nofun, .nil⟩

def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "R-01.good", proof := ``Shop.good_post, used := [``goodBefore], witness := ``Shop.premises_sat },
    { proposition := "flowtract:normal-execution", kind := .success, proof := ``Shop.runs, used := [``goodBefore], witness := ``Shop.premises_sat } ]

end Shop
