import Flowtract.GoogleSql.Core.Merge.Forms
import Flowtract.GoogleSql.Core.ClockUse

/-!
# Flowtract.GoogleSql.Core.Cases.MergeFiltered — a MERGE whose ON condition reads the current date

An incremental table of Dataform with

    uniqueKey: ["reading_id"],
    bigquery: { partitionBy: "d", updatePartitionFilter: "d >= DATE_SUB(CURRENT_DATE(), INTERVAL 7 DAY)" }

    SELECT reading_id, level_mm, d FROM raw WHERE d >= DATE_SUB(CURRENT_DATE(), INTERVAL 7 DAY)

is written by `MERGE daily T USING (…) S ON T.reading_id = S.reading_id AND T.d >= DATE_SUB(CURRENT_DATE(), INTERVAL 7 DAY)`. The three queries are those of the
goals module `instruct` writes for it, with shorter names of the tables.

`DATE_SUB` can fail, so `Merge.steps` and the lemmas on one key do not apply; `Merge.steps_fixed` does (`merged`). A row from before that the filter leaves out has no
partner, and a source row with its key is inserted beside it. So no key is there twice only if the day of a reading never changes, which is a premise about the
data (`once`).
-/

namespace Flowtract.GoogleSql.Core.Cases.MergeFiltered

/-- The columns of the table: `reading_id`, `level_mm`, `d`. -/
abbrev cols : List SqlType := [.int64, .int64, .date]

def oldQ : Rel := .window [] [] .rowNumber []
    (.scan "daily")

def actsQ : Rel := .project [(.col 3), (.col 9), (.ite (.call .eq [(.col 9), (.lit .int64 (some (.int (1))))]) (.col 5) (.ite (.call .eq [(.col 9), (.lit .int64 (some (.int (2))))]) (.col 5) (.lit .int64 none))), (.ite (.call .eq [(.col 9), (.lit .int64 (some (.int (1))))]) (.col 6) (.ite (.call .eq [(.col 9), (.lit .int64 (some (.int (2))))]) (.col 6) (.lit .int64 none))), (.ite (.call .eq [(.col 9), (.lit .int64 (some (.int (1))))]) (.col 7) (.ite (.call .eq [(.col 9), (.lit .int64 (some (.int (2))))]) (.col 7) (.lit .date none)))]
    (.project [(.col 0), (.col 1), (.col 2), (.col 3), (.col 4), (.col 5), (.col 6), (.col 7), (.col 8), (.ite (.col 4) (.ite (.col 8) (.ite (.lit .bool (some (.bool true))) (.lit .int64 (some (.int (1)))) (.lit .int64 (some (.int (0))))) (.lit .int64 (some (.int (0))))) (.ite (.lit .bool (some (.bool true))) (.lit .int64 (some (.int (2)))) (.lit .int64 (some (.int (0))))))]
      (.join .full 5 4 (.conn false [(.call .eq [(.col 0), (.col 5)]), (.call .le [(.call (.lib (.time (.unshift .day))) [(.call .currentDate []), (.lit .int64 (some (.int (7))))]), (.col 2)])])
        (.project [(.col 0), (.col 1), (.col 2), (.col 3), (.lit .bool (some (.bool true)))]
          (.scan "daily@after#old"))
        (.project [(.col 0), (.col 1), (.col 2), (.lit .bool (some (.bool true)))]
          (.filter (.call .le [(.call (.lib (.time (.unshift .day))) [(.call .currentDate []), (.lit .int64 (some (.int (7))))]), (.col 2)])
            (.scan "raw")))))

def afterQ : Rel := .union
    (.project [(.col 0), (.col 1), (.col 2)]
      (.filter (.ite (.col 4) (.lit .bool (some (.bool false))) (.lit .bool (some (.bool true))))
        (.project [(.col 0), (.col 1), (.col 2), (.col 3), (.col 4)]
          (.apply .exists 4
            (.project [(.col 0)]
              (.filter (.ite (.call .eq [(.col 0), (.outer 3)]) (.ite (.call .eq [(.col 1), (.lit .int64 (some (.int (0))))]) (.lit .bool (some (.bool false))) (.lit .bool (some (.bool true)))) (.lit .bool (some (.bool false))))
                (.project [(.col 0), (.col 1)]
                  (.scan "daily@after#acts"))))
            (.scan "daily@after#old")))))
    (.project [(.col 2), (.col 3), (.col 4)]
      (.filter (.ite (.call .eq [(.col 1), (.lit .int64 (some (.int (1))))]) (.lit .bool (some (.bool true))) (.ite (.call .eq [(.col 1), (.lit .int64 (some (.int (2))))]) (.lit .bool (some (.bool true))) (.lit .bool (some (.bool false)))))
        (.project [(.col 0), (.col 1), (.col 2), (.col 3), (.col 4), (.col 5), (.ite (.ite (.call .eq [(.col 1), (.lit .int64 (some (.int (1))))]) (.lit .bool (some (.bool true))) (.ite (.call .eq [(.col 1), (.lit .int64 (some (.int (2))))]) (.lit .bool (some (.bool true))) (.lit .bool (some (.bool false))))) (.col 6) (.lit .int64 (some (.int (0)))))]
          (.apply .scalar 6
            (.project [(.col 0)]
              (.filter (.ite (.call .eq [(.col 0), (.outer 0)]) (.ite (.call .eq [(.col 1), (.lit .int64 (some (.int (0))))]) (.lit .bool (some (.bool false))) (.lit .bool (some (.bool true)))) (.lit .bool (some (.bool false))))
                (.project [(.col 0), (.col 1)]
                  (.scan "daily@after#acts"))))
            (.project [(.col 0), (.col 1), (.col 2), (.col 3), (.col 4), (.ite (.lit .bool (some (.bool false))) (.col 5) (.lit .int64 (some (.int (0)))))]
              (.apply .scalar 5
                (.filter (.ite (.call .eq [(.outer 1), (.lit .int64 (some (.int (0))))]) (.lit .bool (some (.bool false))) (.ite (.call .eq [(.col 0), (.outer 0)]) (.lit .bool (some (.bool true))) (.lit .bool (some (.bool false)))))
                  (.project [(.col 0)]
                    (.scan "daily@after#acts")))
                (.scan "daily@after#acts")))))))

def merge : Closure := [("daily@after#old", .table oldQ (cols ++ [.int64])), ("daily@after#acts", .table actsQ ([.int64, .int64] ++ cols)), ("daily@after", .table afterQ cols)]

/-- `DATE_SUB(CURRENT_DATE(), INTERVAL 7 DAY)`: the only expression that can fail. -/
def cutoff : Expr := .call (.lib (.time (.unshift .day))) [.call .currentDate [], .lit .int64 (some (.int 7))]

/-- The filter of the source. -/
def filter : Expr := .conn false [.call .le [cutoff, .col 2]]

/-- The source of the MERGE. -/
def source : Rel := .filter filter (.scan "raw")

/-- What the MERGE compares and writes, read off the plans. -/
abbrev shape : Merge.Shape := (Merge.Shape.read (actsQ.push []) (afterQ.push [])).1

/-- 意味: 行の日付が、実行の日の 7 日前か、それより後であること。 -/
def Recent (env : Env) (r : Row) : Prop := ∃ d : Int, r[2]? = some (some (.date d)) ∧ env.today - 7 ≤ d

/-- 意味: 行が、番号、値、日付の 3 列で、番号が NULL でないこと。 -/
def Reading (r : Row) : Prop := ∃ (n : Int) (v : Value) (d : Option Int), r = [some (.int n), v, d.map .date]

/-- 意味: どの行にも番号があること。 -/
def Given (t : Table) : Prop := ∀ r ∈ t, ∃ n : Int, r[0]? = some (some (.int n))

theorem reading {t : Table} (typed : ∀ r ∈ t, r.Typed cols) (h : Given t) : ∀ r ∈ t, Reading r := fun r hr => by
  obtain ⟨n, hn⟩ := h r hr
  match r, typed r hr, hn with
  | [_, v, d], ht, rfl =>
    simp only [Row.Typed, Datum.FieldsHaveType, Datum.optHasType_iff] at ht
    rcases d with _ | d
    · exact ⟨n, v, none, rfl⟩
    · cases d <;> first | exact ⟨n, v, some _, rfl⟩ | (have := ht.2.2.1; simp [Value.HasType, Datum.HasType] at this)

section
variable {env : Env} (now : env.toClock.InService)
include now

/-- The date does not fail, because the run begins in the time the goal assumes. -/
theorem cutoff_eval (o c : Cells) : cutoff.eval env o c = .pure (some (.date (env.today - 7))) := by
  have h := now.subDays (env := env) (n := 7) (by omega)
  have today : Fn.app env .currentDate [] = .ok (some (.date env.today)) := rfl
  simp [cutoff, Expr.eval, Expr.evalList, EDen.call, EDen.pure, EDen.ofRes, today, h]

theorem recent_eval {b : Row} (hb : Reading b) : (filter.eval env [] b.full).val.isTrue = true ↔ Recent env b := by
  obtain ⟨n, v, d, rfl⟩ := hb
  have le : Fn.app env .le = cmp leD := rfl
  simp only [filter, Expr.eval, Expr.evalList, cutoff_eval now, Recent]
  cases d with
  | none => simp [cellAt, Row.full, EDen.call, EDen.pure, EDen.ofRes, EDen.conn, EDen.is, Value.isBoolish, le, cmp, strict2, Value.isTrue]
  | some d => by_cases h : env.today - 7 ≤ d <;>
      simp [cellAt, Row.full, EDen.call, EDen.pure, EDen.ofRes, EDen.conn, EDen.is, Value.isBoolish, le, cmp, strict2, leD, Value.isTrue, h]

/-- The ON condition: the same number, and a day of the last week in the table. -/
theorem on_iff {a b : Row} (ha : Reading a) (hb : Reading b) : (shape.rules env).on a b = true ↔ a[0]? = b[0]? ∧ Recent env a := by
  obtain ⟨n, v, d, rfl⟩ := ha
  obtain ⟨m, w, e, rfl⟩ := hb
  have le : Fn.app env .le = cmp leD := rfl
  have eq : Fn.app env .eq = equal := rfl
  show ((Expr.conn false [.call .eq [.col 0, .col 5], .call .le [cutoff, .col 2]]).eval env [] _).val.isTrue = true ↔ _
  simp only [Expr.eval, Expr.evalList, cutoff_eval now, Recent]
  by_cases k : n = m <;> cases d with
  | none => simp [Merge.pair, cellAt, Row.full, EDen.call, EDen.pure, EDen.ofRes, EDen.conn, EDen.is, Value.isBoolish, le, eq, equal, cmp, strict2, eqD, Value.isTrue, k]
  | some d => by_cases h : env.today - 7 ≤ d <;>
      simp [Merge.pair, cellAt, Row.full, EDen.call, EDen.pure, EDen.ofRes, EDen.conn, EDen.is, Value.isBoolish, le, eq, equal, cmp, strict2, eqD, leD, Value.isTrue, k, h]

end

/-- The tables there are before the MERGE. -/
def decls : Decls := { tables := fun n => if n = "daily" ∨ n = "raw" then some cols else none }

variable {E : RunWorld} {db : Database} {old raw : Table}

/-- 題名: 実行の日を読む `updatePartitionFilter` のある MERGE は失敗せず、直近 7 日の行のうち同じ番号の行がソースの行に替わる

意味: できるテーブルは、対応するソースの行が無い前からの行と、ソースのすべての行からなる。前からの行 `a` がソースの行 `b` に対応するのは、番号が同じで、`a` の日付が直近 7 日のときである。

変数:
* `old` — 更新前のテーブルの行
* `raw` — 元データの行 -/
theorem merged (hE : E.Conforms decls.contracts) (hf : decls.Fits db) (now : (E.at "daily@after#acts").env.toClock.InService)
    (hT : db "daily" = some old) (hR : db "raw" = some raw) (gOld : Given old) (kOld : (old.map (·[0]?)).Nodup) (gRaw : Given raw) (kRaw : (raw.map (·[0]?)).Nodup) :
    Closure.Steps E (fun db => ∃ src t, db "daily@after" = some t ∧
      (∀ b, b ∈ src ↔ b ∈ raw ∧ Recent (E.at "daily@after#acts").env b) ∧ (src.map (·[0]?)).Nodup ∧
      ∃ on : Row → Row → Bool, (∀ a ∈ old, ∀ b ∈ src, on a b = true ↔ a[0]? = b[0]? ∧ Recent (E.at "daily@after#acts").env a) ∧
        t.Perm ((old.filter fun a => !src.any (on a)) ++ src)) decls [] merge db := by
  obtain ⟨_, e₁, tOld⟩ := hf.typed "daily" cols rfl
  obtain ⟨_, e₂, tRaw⟩ := hf.typed "raw" cols rfl
  cases hT.symm.trans e₁; cases hR.symm.trans e₂
  have rOld := reading tOld gOld
  have rRaw := reading tRaw gRaw
  let S : Table → Prop := fun src => (∀ b, b ∈ src ↔ b ∈ raw ∧ Recent (E.at "daily@after#acts").env b) ∧ (src.map (·[0]?)).Nodup
  have width : ∀ {r : Row}, Reading r → r.length = 3 := fun ⟨_, _, _, h⟩ => h ▸ rfl
  have cut : ∀ o c, (cutoff.eval (E.at "daily@after#acts").env o c).errs = [] := fun o c => by rw [cutoff_eval now]; rfl
  refine Merge.steps_fixed shape source [] S hT (fun a ha => width (rOld a ha)) hE hf.given ?_ (fun _ _ => rfl) (fun db' same ch s => ⟨⟨trivial, ?_⟩, fun he => ?_⟩) ?_ ?_
  · -- the one expression that can fail
    intro k hk
    obtain rfl : k = cutoff := by simpa using (show k ∈ [cutoff] from hk)
    exact cut _ _
  · -- the filter of the source
    refine exprsSafe_fixed (os := []) (ts := cols) (us := [.bool]) (cellsTyped_full.2 trivial) (fun c hc => ?_) rfl rfl fun k hk => ?_
    · obtain ⟨r, hr, rfl⟩ := Rel.scan_reach ((same "raw" (by decide)).trans hR) hc
      exact cellsTyped_full.2 (tRaw r hr)
    · obtain rfl : k = cutoff := by simpa using (show k ∈ [cutoff] from hk)
      exact cut _ _
  · -- the rows of the source
    obtain ⟨-, r⟩ := Rel.filter_rows (o := []) he
    have p := Rel.scan_rows (w := E.at "daily@after#acts") (ch := ch.kid 0) (s := s.under filter.drops) (out := Row.full []) ((same "raw" (by decide)).trans hR)
    have mem : ∀ b, b ∈ (source.den (E.at "daily@after#acts") db' ch s (Row.full [])).rows ↔ b ∈ raw ∧ Recent (E.at "daily@after#acts").env b := fun b => by
      unfold source; rw [r, List.mem_filter, p.mem_iff]
      exact and_congr_right fun h => recent_eval now (rRaw b h)
    refine ⟨fun b hb => width (rRaw b ((mem b).1 hb).1), mem, ?_⟩
    unfold source; rw [r]
    exact (List.filter_sublist.map _).nodup ((p.map _).nodup_iff.2 kRaw)
  · -- one partner at most: the source has every number once
    intro src hs a ha
    exact .inl (Merge.Rules.one_of_key (k := (·[0]?)) (k' := (·[0]?)) hs.2
      (fun a ha b hb h => ((on_iff now (rOld a ha) (rRaw b ((hs.1 b).1 hb).1)).1 h).1) a ha)
  · intro src t t₁ t₂ hs ht
    have on := fun a ha b hb => on_iff now (a := a) (b := b) (rOld a ha) (rRaw b ((hs.1 b).1 hb).1)
    refine ⟨src, t, rfl, hs.1, hs.2, _, on, ht.trans ?_⟩
    refine (Merge.Rules.upsert_rows (sel := id) (fun a ha b hb _ => ?_) (fun a ha => ?_) (fun b hb => ?_) rfl rfl rfl
      (Merge.Rules.one_of_key (k := (·[0]?)) (k' := (·[0]?)) hs.2 fun a ha b hb h => ((on a ha b hb).1 h).1)
      (Merge.Rules.once_of_key (k := (·[0]?)) (k' := (·[0]?)) kOld fun a ha b hb h => ((on a ha b hb).1 h).1)).trans (.of_eq (by rw [List.map_id]))
    · obtain ⟨_, _, _, rfl⟩ := rOld a ha; obtain ⟨_, _, _, rfl⟩ := rRaw b ((hs.1 b).1 hb).1; rfl
    · obtain ⟨_, _, _, rfl⟩ := rOld a ha; rfl
    · obtain ⟨_, _, _, rfl⟩ := rRaw b ((hs.1 b).1 hb).1; rfl

/-- 題名: 測定の日付が後から変わらなければ、この MERGE の後も、同じ番号の行は 2 つ無い

`days` is the premise about the data without which it is false: a reading that is in the table with an old day and in the source with a new one is then there twice.

変数:
* `days` — 元データにある番号の行がテーブルにもあれば、日付は同じであること -/
theorem once {env : Env} {src t : Table} {on : Row → Row → Bool} (kOld : (old.map (·[0]?)).Nodup) (days : ∀ a ∈ old, ∀ b ∈ raw, a[0]? = b[0]? → a[2]? = b[2]?)
    (hs : ∀ b, b ∈ src ↔ b ∈ raw ∧ Recent env b) (ks : (src.map (·[0]?)).Nodup)
    (hon : ∀ a ∈ old, ∀ b ∈ src, on a b = true ↔ a[0]? = b[0]? ∧ Recent env a) (ht : t.Perm ((old.filter fun a => !src.any (on a)) ++ src)) :
    (t.map (·[0]?)).Nodup := by
  refine (ht.map _).nodup_iff.2 ?_
  rw [List.map_append]
  refine List.nodup_append.2 ⟨(List.filter_sublist.map _).nodup kOld, ks, ?_⟩
  rintro x hx y hy rfl
  obtain ⟨a, ha, e⟩ := List.mem_map.1 hx
  obtain ⟨b, hb, e'⟩ := List.mem_map.1 hy
  obtain ⟨ha, hn⟩ := List.mem_filter.1 ha
  obtain ⟨hr, d, hd, le⟩ := (hs b).1 hb
  have same := e.trans e'.symm
  have : on a b = true := (hon a ha b hb).2 ⟨same, d, (days a ha b hr same).trans hd, le⟩
  simp only [Bool.not_eq_true', List.any_eq_false] at hn
  exact hn b hb this

end Flowtract.GoogleSql.Core.Cases.MergeFiltered
