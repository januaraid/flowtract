import Contracts.ReviewEmbeddings.Goals
import Flowtract.GoogleSql.Core.OneRow
import Flowtract.GoogleSql.Core.Several

/-!
# Contracts.ReviewEmbeddings.Proofs — every review has one row, and no call can fail

The contract permits a failure for a text that is NULL. The SQL passes `IFNULL(body, '')`, so the
argument of a call is never NULL, also on rows an engine computes early.
-/

namespace Contracts.ReviewEmbeddings.Proofs

open Flowtract Flowtract.Verify Flowtract.GoogleSql.Core

/-- The query of the final table. -/
abbrev plan : Rel :=
  -- the new columns come first (`placement`), and the SELECT list reads the columns by name
  .project [.col 3, .col 0] (.project [.col 2, .col 3, .col 4, .col 0, .col 1] (.rowwise ⟨"ML.GENERATE_EMBEDDING", some "flowtract-fixture.ml.text_embedding", ""⟩ [some (.struct [some (.bool true)])] [1] 3 (.project [.col 0, .ifNull (.col 1) (.lit .string (Value.str ""))] (.scan "flowtract-fixture.raw.reviews"))))

/-- The first column of the stored rows, if every row can be written and keeps its first value. -/
theorem written_first {β : Type} {cols : List SqlType} {g : β → Row} {k : β → Option Value} : ∀ {l : List β},
    (∀ x ∈ l, ∃ r, (g x).write cols = some r ∧ r[0]? = k x) → ((l.map g).filterMap (·.write cols)).map (·[0]?) = l.map k
  | [], _ => rfl
  | x :: l, h => by
    obtain ⟨r, h1, h2⟩ := h x List.mem_cons_self
    simp only [List.map_cons, List.filterMap_cons, h1, h2, written_first fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem written_cons (a : Value) {ys zs : Row} {ts : List SqlType} (h : Row.write ys ts = some zs) :
    Row.write (a :: ys) (.int64 :: ts) = some (a :: zs) := by
  unfold Row.write at h ⊢
  cases a <;> simp only [Datum.writeFields, h, SqlType.writtenNull, Datum.write_asIs _ .int64 rfl, Option.map_some]

/-- Normal execution and the statement, as one proposition (`goals_iff`). -/
theorem both : Closure.Goal (Contracts.ReviewEmbeddings.Goals.model.decls contracts) Contracts.ReviewEmbeddings.Goals.model.required Contracts.ReviewEmbeddings.Goals.model.nodes Contracts.ReviewEmbeddings.Goals.model.target
    (assumeOf Contracts.ReviewEmbeddings.Goals.model []) (postOf everyReviewOnce) := by
  refine Closure.Goal.storedTables fun E db hE _ _ ha => ?_
  obtain ⟨given, hc, hrows⟩ := inputsConform_iff.1 ha.1.1 _ (List.mem_singleton.2 rfl)
  replace hc : db "flowtract-fixture.raw.reviews" = some given := hc
  have typed : ∀ r ∈ given, r.Typed [.int64, .string] := fun r hr => (hrows r hr).stored.typed
  -- the argument of a call is a number and a text that is not NULL
  have arg : ∀ (env : Env) (x : Row), x.Typed [.int64, .string] → ∃ a s,
      rowOf (exprsOf env (Row.full []) [.col 0, .ifNull (.col 1) (.lit .string (Value.str ""))]) x = [a, some (.str s)] ∧
        Row.Typed [a, some (.str s)] [.int64, .string] ∧ x[0]? = some a := fun env x hx => by
    match x, hx with
    | [a, none], h => exact ⟨a, "", rfl, ⟨h.1, trivial, trivial⟩, rfl⟩
    | [a, some (.str s)], h => exact ⟨a, s, rfl, h, rfl⟩
  refine Closure.StoredSteps.table plan fun ch => ⟨⟨⟨⟨⟨trivial, exprsSafe_static (by decide)⟩, fun c hcon y hy r hr => ?_⟩,
    exprsSafe_static (by decide)⟩, exprsSafe_static (by decide)⟩, fun he => ?_⟩
  · -- the contract permits a failure for a text that is NULL only
    cases hcon
    obtain ⟨z, hz, rfl⟩ := Rel.project_reach hy
    obtain ⟨x, hx, rfl⟩ := Rel.scan_reach hc hz
    obtain ⟨b, rfl⟩ : ∃ b : String, r = [some (.str b)] := by
      match x, typed x hx with
      | [_, none], _ => exact ⟨_, Option.some.inj (hr.symm.trans rfl)⟩
      | [_, some (.str _)], _ => exact ⟨_, Option.some.inj (hr.symm.trans rfl)⟩
    rintro ⟨r', hr', i, hi, e⟩
    cases List.mem_singleton.1 hr'
    cases List.mem_singleton.1 hi
    cases e
  obtain ⟨he, h1⟩ := Rel.project_rows (o := []) he
  obtain ⟨he, h1'⟩ := Rel.project_rows (o := []) he
  obtain ⟨he', -, -⟩ := Rel.rowwise_rows (o := []) he
  obtain ⟨-, h2⟩ := Rel.project_rows (o := []) he'
  have scan := Rel.scan_rows (w := E.at "flowtract-fixture.mart.review_embeddings") (ch := (((ch.kid 0).kid 0).kid 0).kid 0)
    (s := (((Site.at (.top "flowtract-fixture.mart.review_embeddings") 0).at 0).at 0).at 0) (out := Row.full []) hc
  -- every review once, with an embedding that has no NULL element
  obtain ⟨added, hadd, h3⟩ := Rel.rowwise_once (o := []) (hE "flowtract-fixture.mart.review_embeddings")
    (show (Contracts.ReviewEmbeddings.Goals.model.decls contracts).contract?
      ⟨"ML.GENERATE_EMBEDDING", some "flowtract-fixture.ml.text_embedding", ""⟩ = some textEmbedding from rfl) rfl rfl (by decide)
    (ts := [.int64, .string]) rfl
    (fun r hr => by
      rw [h2] at hr
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
      obtain ⟨a, s, h, ht, -⟩ := arg _ x (typed x (scan.mem_iff.1 hx))
      rw [h]; exact ht) he
  have row : ∀ x ∈ ((Rel.project [.col 0, .ifNull (.col 1) (.lit .string (Value.str ""))] (.scan "flowtract-fixture.raw.reviews")).den
      (E.at "flowtract-fixture.mart.review_embeddings") db (((ch.kid 0).kid 0).kid 0)
      (((Site.at (.top "flowtract-fixture.mart.review_embeddings") 0).at 0).at 0) (Row.full [])).rows.zipIdx,
      ∃ r, (rowOf (exprsOf (E.at "flowtract-fixture.mart.review_embeddings").env (Row.full []) [.col 3, .col 0])
        (rowOf (exprsOf (E.at "flowtract-fixture.mart.review_embeddings").env (Row.full []) [.col 2, .col 3, .col 4, .col 0, .col 1]) (x.1 ++ added x))).write
        [.int64, .array .float64] = some r ∧ r[0]? = x.1[0]? := fun x hx => by
    have hm := List.fst_mem_of_mem_zipIdx hx
    rw [h2] at hm
    obtain ⟨y, hy, e⟩ := List.mem_map.1 hm
    obtain ⟨a, s, h, -, -⟩ := arg _ y (typed y (scan.mem_iff.1 hy))
    rw [← e, h]
    obtain ⟨ht, hall⟩ := hadd x hx
    replace hall := hall _ (List.mem_singleton.2 rfl)
    match added x, ht, hall with
    | [none, _, _], _, _ => exact ⟨_, written_cons a (zs := [some (.arr [])]) rfl, rfl⟩
    | [some (.arr xs), _, _], _, hall =>
      obtain ⟨ys, hy⟩ := Datum.write_floats (hall xs rfl)
      refine ⟨_, written_cons a (zs := [some (.arr ys)]) ?_, rfl⟩
      show Datum.writeFields [some (.arr xs)] [.array .float64] = _
      simp only [Datum.writeFields, hy]
  rw [h1, h1', h3]
  generalize ((Rel.project [.col 0, .ifNull (.col 1) (.lit .string (Value.str ""))] (.scan "flowtract-fixture.raw.reviews")).den
      (E.at "flowtract-fixture.mart.review_embeddings") db (((ch.kid 0).kid 0).kid 0)
      (((Site.at (.top "flowtract-fixture.mart.review_embeddings") 0).at 0).at 0) (Row.full [])).rows = rows at row h2
  rw [List.map_map, List.map_map]
  refine ⟨fun r hr e => ?_, fun t ht => ⟨t, by simp [Database.set, Contracts.ReviewEmbeddings.Goals.model], given, hc, ?_⟩⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
    obtain ⟨r, h, -⟩ := row x hx
    rw [Function.comp_apply, Function.comp_apply, h] at e; cases e
  · refine (ht.map _).symm.trans ((List.Perm.of_eq (written_first row)).trans ?_)
    rw [zipIdx_map_with (fun r : Row => r[0]?), h2, List.map_map]
    refine .trans (.of_eq (List.map_congr_left fun r hr => ?_)) (scan.map _)
    obtain ⟨a, s, h, -, h0⟩ := arg _ r (typed r (scan.mem_iff.1 hr))
    rw [Function.comp_apply, h, h0]; rfl


theorem statement_post : Contracts.ReviewEmbeddings.Goals.«EMBED-01.every-review».post := (goals_iff.2 both).2

theorem normalExecution_run : Contracts.ReviewEmbeddings.Goals.normalExecution := (goals_iff.2 both).1

/-- The premises can hold together, the contract included, for a review without a text. -/
theorem premises_sat : satShown Contracts.ReviewEmbeddings.Goals.model contracts [] .filled := by
  refine satShown_of_input (by decide) (fun c hc => ?_) (by decide)
    (fun n => if n = "flowtract-fixture.raw.reviews" then some [[Value.int 1, none]] else none)
    ⟨inputsConform_iff.2 fun t ht => ?_, nofun⟩ (by unfold AllFilled Contracts.ReviewEmbeddings.Goals.model; decide)
  · obtain rfl := List.mem_singleton.1 (show c ∈ [textEmbedding] from hc)
    exact textEmbedding.realizable_of_row [none, none, none] (by decide) (by simp [textEmbedding]) fun _ _ r hr xs h => by
      rw [(List.mem_replicate.1 hr).2] at h; cases h
  · obtain rfl := List.mem_singleton.1 ht
    exact ⟨_, rfl, by decide⟩

end Contracts.ReviewEmbeddings.Proofs

namespace Contracts.ReviewEmbeddings

/-- 意味: この最終テーブルの証拠の一覧。 -/
def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "EMBED-01.every-review", proof := ``Contracts.ReviewEmbeddings.Proofs.statement_post,
      witness := ``Contracts.ReviewEmbeddings.Proofs.premises_sat },
    { proposition := "flowtract:normal-execution", kind := .success,
      proof := ``Contracts.ReviewEmbeddings.Proofs.normalExecution_run, witness := ``Contracts.ReviewEmbeddings.Proofs.premises_sat } ]

end Contracts.ReviewEmbeddings
