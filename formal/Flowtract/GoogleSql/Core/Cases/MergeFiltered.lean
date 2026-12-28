import Flowtract.GoogleSql.Core.Merge.UniqueFixed
import Flowtract.GoogleSql.Core.ClockUse

/-!
# Flowtract.GoogleSql.Core.Cases.MergeFiltered — a MERGE whose ON condition reads the current date

An incremental table of Dataform with

    uniqueKey: ["reading_id"],
    bigquery: { partitionBy: "d", updatePartitionFilter: "d >= DATE_SUB(CURRENT_DATE(), INTERVAL 7 DAY)" }

    SELECT reading_id, level_mm, d FROM raw WHERE d >= DATE_SUB(CURRENT_DATE(), INTERVAL 7 DAY)

is written by `MERGE daily T USING (…) S ON T.reading_id = S.reading_id AND T.d >= DATE_SUB(CURRENT_DATE(), INTERVAL 7 DAY)`. The three queries are those of the
goals module `instruct` writes for it, with shorter names of the tables and the type of `level_mm` (`t`) left open.

`DATE_SUB` can fail, so `Merge.steps` and `Merge.unique_key` do not apply; `Merge.unique_key_fixed` does (`merged`), and with a FLOAT64 column
`Merge.unique_key_fixed_stored` (`merged_float`). A row from before that the filter leaves out has no
partner, and a source row with its key is inserted beside it. So no key is there twice only if the day of a reading never changes, which is a premise about the
data (`once`).
-/

namespace Flowtract.GoogleSql.Core.Cases.MergeFiltered

/-- The columns of the table: `reading_id`, `level_mm`, `d`. -/
abbrev cols (t : SqlType) : List SqlType := [.int64, t, .date]

def oldQ : Rel := .window [] [] .rowNumber []
    (.scan "daily")

def actsQ (t : SqlType) : Rel := .project [(.col 3), (.col 9), (.ite (.call .eq [(.col 9), (.lit .int64 (some (.int (1))))]) (.col 5) (.ite (.call .eq [(.col 9), (.lit .int64 (some (.int (2))))]) (.col 5) (.lit .int64 none))), (.ite (.call .eq [(.col 9), (.lit .int64 (some (.int (1))))]) (.col 6) (.ite (.call .eq [(.col 9), (.lit .int64 (some (.int (2))))]) (.col 6) (.lit t none))), (.ite (.call .eq [(.col 9), (.lit .int64 (some (.int (1))))]) (.col 7) (.ite (.call .eq [(.col 9), (.lit .int64 (some (.int (2))))]) (.col 7) (.lit .date none)))]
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

def merge (t : SqlType) : Closure := [("daily@after#old", .table oldQ (cols t ++ [.int64])), ("daily@after#acts", .table (actsQ t) ([.int64, .int64] ++ cols t)), ("daily@after", .table afterQ (cols t))]

/-- `DATE_SUB(CURRENT_DATE(), INTERVAL 7 DAY)`: the only expression that can fail. -/
def cutoff : Expr := .call (.lib (.time (.unshift .day))) [.call .currentDate [], .lit .int64 (some (.int 7))]

/-- The filter of the source. -/
def filter : Expr := .conn false [.call .le [cutoff, .col 2]]

/-- The source of the MERGE. -/
def source : Rel := .filter filter (.scan "raw")

/-- 意味: 行の日付が、実行の日の 7 日前か、それより後であること。 -/
def Recent (env : Env) (r : Row) : Prop := ∃ d : Int, r[2]? = some (some (.date d)) ∧ env.today - 7 ≤ d

/-- 意味: `Recent` を計算する関数。 -/
def recent (env : Env) (r : Row) : Bool := match (r[2]? : Option Value) with
  | some (some (Datum.date d)) => decide (env.today - 7 ≤ d)
  | _ => false

theorem recent_iff {env : Env} {r : Row} : recent env r = true ↔ Recent env r := by
  unfold recent Recent
  split <;> simp_all

/-- 意味: 行が、番号、値、日付の 3 列で、番号が NULL でないこと。 -/
def Reading (r : Row) : Prop := ∃ (n : Int) (v : Value) (d : Option Int), r = [some (.int n), v, d.map .date]

/-- 意味: どの行にも番号があること。 -/
def Given (t : Table) : Prop := ∀ r ∈ t, ∃ n : Int, r[0]? = some (some (.int n))

theorem reading {u : SqlType} {t : Table} (typed : ∀ r ∈ t, r.Typed (cols u)) (h : Given t) : ∀ r ∈ t, Reading r := fun r hr => by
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

/-- The condition of the ON beside the key: a day of the last week in the table. -/
theorem recent_on {t : SqlType} {a : Row} (ha : a.Typed (cols t)) (b : Row) :
    (Expr.eval env [] (Merge.pair a b).full (.call .le [cutoff, .col 2])).is (some (.bool true)) = recent env a := by
  have le : Fn.app env .le = cmp leD := rfl
  obtain ⟨d, hd, td⟩ := ha.get (i := 2) (t := .date) rfl
  have hp : (Merge.pair a b)[2]? = some d := by rw [Merge.pair_left (List.getElem?_eq_some_iff.1 hd).1, hd]
  simp only [Expr.eval, Expr.evalList, cutoff_eval now, cellAt_full hp, recent, hd]
  have shape : d = none ∨ ∃ n : Int, d = some (Datum.date n) := by
    rcases d with _ | d
    · exact .inl rfl
    · cases d <;> first | exact .inr ⟨_, rfl⟩ | simp [Value.HasType, Datum.HasType] at td
  rcases shape with rfl | ⟨d, rfl⟩ <;> simp [EDen.call, EDen.pure, EDen.ofRes, EDen.is, le, cmp, strict2, leD]

end

/-- The tables there are before the MERGE. -/
def decls (t : SqlType) : Decls := { tables := fun n => if n = "daily" ∨ n = "raw" then some (cols t) else none }

/-- 意味: `src` の行が、元データ `raw` の行のうち直近 7 日のもの全部で、番号が重複しないこと。 -/
def Sourced (env : Env) (raw src : Table) : Prop := (∀ b, b ∈ src ↔ b ∈ raw ∧ Recent env b) ∧ (src.map (·[0]?)).Nodup

theorem keyed {env : Env} {raw src : Table} (g : Given raw) (h : Sourced env raw src) : KeyedAt 0 src :=
  ⟨fun b hb => let ⟨_, e⟩ := g b ((h.1 b).1 hb).1; ⟨_, e, rfl⟩, h.2⟩

/-- 意味: MERGE の後のテーブル `t` が、直近 7 日より古い前からの行と、残りの行についての `Merge.Upserted` の行（`keep` は保存された形にする関数）からなること。
古い行は、同じ番号のソースの行があっても残り、ソースの行はもう 1 行として加わる。 -/
def Merged (env : Env) (keep : Row → Row) (old src t : Table) : Prop :=
  ∃ t', Merge.Upserted 0 0 keep (old.filter (recent env)) src t' ∧ t.Perm (old.filter (!recent env ·) ++ t')

section
variable {t : SqlType} {w : World} {db : Database} {raw : Table} (now : w.env.toClock.InService) (hR : db "raw" = some raw)
include now hR

/-- The filter of the source reads the date too: it does not fail for the same reason (`exprsSafe_fixed`). -/
theorem source_safe {D : Decls} (typed : ∀ r ∈ raw, r.Typed (cols t)) (ch : Choice) (s : Site) : source.Risks D w db ch s (Row.full []) := by
  refine ⟨trivial, exprsSafe_fixed (os := []) (ts := cols t) (us := [.bool]) (cellsTyped_full.2 trivial) (fun c hc => ?_) rfl rfl fun k hk => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := Rel.scan_reach hR hc
    exact cellsTyped_full.2 (typed r hr)
  · obtain rfl : k = cutoff := by simpa using (show k ∈ [cutoff] from hk)
    rw [cutoff_eval now]; rfl

theorem source_rows (rRaw : ∀ r ∈ raw, Reading r) (kRaw : (raw.map (·[0]?)).Nodup) (ch : Choice) (s : Site)
    (he : (source.den w db ch s (Row.full [])).errs = []) :
    (∀ b ∈ (source.den w db ch s (Row.full [])).rows, b.length = 3) ∧ Sourced w.env raw (source.den w db ch s (Row.full [])).rows := by
  obtain ⟨-, r⟩ := Rel.filter_rows (o := []) he
  have p := Rel.scan_rows (w := w) (ch := ch.kid 0) (s := s.under filter.drops) (out := Row.full []) hR
  have mem : ∀ b, b ∈ (source.den w db ch s (Row.full [])).rows ↔ b ∈ raw ∧ Recent w.env b := fun b => by
    unfold source; rw [r, List.mem_filter, p.mem_iff]
    exact and_congr_right fun h => recent_eval now (rRaw b h)
  refine ⟨fun b hb => let ⟨_, _, _, h⟩ := rRaw b ((mem b).1 hb).1; h ▸ rfl, mem, ?_⟩
  unfold source; rw [r]
  exact (List.filter_sublist.map _).nodup ((p.map _).nodup_iff.2 kRaw)

end

variable {E : RunWorld} {db : Database} {old raw : Table}

/-- 題名: 実行の日を読む `updatePartitionFilter` のある MERGE は失敗せず、番号の同じ行は、直近 7 日のものだけがソースの行に替わり、それより古いものは残って、ソースの行が加わる

意味: `Merged` のとおり。前提は、元データ（直近 7 日に限らない全部）に、番号が NULL の行と、番号の重複が無いことである。更新前のテーブルの番号については、何も仮定しない。

変数:
* `old` — 更新前のテーブルの行
* `raw` — 元データの行 -/
theorem merged (hE : E.Conforms (decls .int64).contracts) (hf : (decls .int64).Fits db) (now : (E.at "daily@after#acts").env.toClock.InService)
    (hT : db "daily" = some old) (hR : db "raw" = some raw) (gRaw : Given raw) (kRaw : (raw.map (·[0]?)).Nodup) :
    Closure.Steps E (fun db => ∃ src t, db "daily@after" = some t ∧ Sourced (E.at "daily@after#acts").env raw src ∧
      Merged (E.at "daily@after#acts").env id old src t) (decls .int64) [] (merge .int64) db := by
  obtain ⟨_, e₁, tOld⟩ := hf.typed "daily" (cols .int64) rfl
  obtain ⟨_, e₂, tRaw⟩ := hf.typed "raw" (cols .int64) rfl
  cases hT.symm.trans e₁; cases hR.symm.trans e₂
  refine Merge.unique_key_fixed (SRC := source) rfl 0 0 id (recent (E.at "daily@after#acts").env) (Sourced (E.at "daily@after#acts").env raw) (cols .int64) hT tOld hE hf.given
    ?_ (fun a ha b _ => by
      show List.all [Expr.call .le [cutoff, .col 2]] _ = _
      rw [List.all_cons, List.all_nil, Bool.and_true, recent_on now ha b])
    (fun db' same ch s => ⟨source_safe now ((same _ (by decide)).trans hR) tRaw ch s, source_rows now ((same _ (by decide)).trans hR) (reading tRaw gRaw) kRaw ch s⟩)
    (fun _ hs => keyed gRaw hs) ?_ ?_ fun src t t' _ _ hs h ht => ⟨src, t, rfl, hs, t', h, ht⟩
  · intro k hk          -- the one expression that can fail
    obtain rfl : k = cutoff := by simpa using (show k ∈ [cutoff] from hk)
    rw [cutoff_eval now]; rfl
  · exact Merge.each (n := 3) fun _ _ _ => ⟨rfl, rfl, Merge.each (n := 3) fun _ _ _ _ => rfl⟩
  · exact Merge.each (n := 3) fun _ _ _ => rfl

/-- 題名: FLOAT64 の列があるテーブルでも、同じことが、保存された形の行について成り立つ

意味: `merged` の `level_mm` が FLOAT64 の場合。ソースの行は、保存された形（`Row.kept`）で加わる。前提は `merged` と同じである。

変数: `merged` と同じ。 -/
theorem merged_float (hE : E.Conforms (decls .float64).contracts) (hf : (decls .float64).Fits db) (now : (E.at "daily@after#acts").env.toClock.InService)
    (hT : db "daily" = some old) (hR : db "raw" = some raw) (gRaw : Given raw) (kRaw : (raw.map (·[0]?)).Nodup) :
    Closure.StoredSteps E (fun db => ∃ src t, db "daily@after" = some t ∧ Sourced (E.at "daily@after#acts").env raw src ∧
      Merged (E.at "daily@after#acts").env (Row.kept (cols .float64)) old src t) (decls .float64) [] (merge .float64) db := by
  obtain ⟨_, e₁, sOld⟩ := hf "daily" (cols .float64) rfl
  replace sOld := fun r hr => (sOld r hr).lasting (by decide)
  obtain ⟨_, e₂, tRaw⟩ := hf.typed "raw" (cols .float64) rfl
  cases hT.symm.trans e₁; cases hR.symm.trans e₂
  refine Merge.unique_key_fixed_stored (SRC := source) rfl 0 0 id (recent (E.at "daily@after#acts").env) (Sourced (E.at "daily@after#acts").env raw) (cols .float64) hT sOld hE hf.given
    ?_ (fun a ha b _ => by
      show List.all [Expr.call .le [cutoff, .col 2]] _ = _
      rw [List.all_cons, List.all_nil, Bool.and_true, recent_on now ha b])
    (fun db' same ch s => ⟨source_safe now ((same _ (by decide)).trans hR) tRaw ch s, source_rows now ((same _ (by decide)).trans hR) (reading tRaw gRaw) kRaw ch s⟩)
    (fun _ hs => keyed gRaw hs) (fun _ _ _ _ => Row.write_always (by decide) _) (fun _ _ => Row.write_always (by decide) _) ?_ ?_
    fun src t t' _ _ hs h ht => ⟨src, t, rfl, hs, t', h, ht⟩
  · intro k hk
    obtain rfl : k = cutoff := by simpa using (show k ∈ [cutoff] from hk)
    rw [cutoff_eval now]; rfl
  · exact Merge.each (n := 3) fun _ _ _ => ⟨rfl, rfl, Merge.each (n := 3) fun _ _ _ _ => rfl⟩
  · exact Merge.each (n := 3) fun _ _ _ => rfl

/-- 題名: 更新の前に番号が重複せず、測定の日付が後から変わらなければ、この MERGE の後も、同じ番号の行は 2 つ無い

`days` is the premise about the data without which it is false: a reading that is in the table with an old day and in the source with a new one is then there twice.

変数:
* `kOld` — 更新前のテーブルに、同じ番号の行が 2 つ無いこと
* `days` — ソースにある番号（直近 7 日の元データの行のもの）の行が、前からのテーブルにもあれば、日付は同じであること
* `key` — 保存された形にしても、番号が変わらないこと -/
theorem once {env : Env} {keep : Row → Row} {src t : Table} (kOld : (old.map (·[0]?)).Nodup) (days : ∀ a ∈ old, ∀ b ∈ src, a[0]? = b[0]? → a[2]? = b[2]?)
    (key : ∀ b ∈ src, (keep b)[0]? = b[0]?) (hs : Sourced env raw src) (h : Merged env keep old src t) : (t.map (·[0]?)).Nodup := by
  obtain ⟨t', h, ht⟩ := h
  refine h.keyed_split ht kOld (fun a ha old b hb e => ?_) key
  obtain ⟨-, d, hd, le⟩ := (hs.1 b).1 hb
  exact Bool.eq_false_iff.1 old (recent_iff.2 ⟨d, (days a ha b hb e).trans hd, le⟩)

end Flowtract.GoogleSql.Core.Cases.MergeFiltered
