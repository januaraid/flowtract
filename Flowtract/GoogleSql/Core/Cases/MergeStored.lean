import Flowtract.GoogleSql.Core.Merge.Forms
import Flowtract.GoogleSql.Core.Merge.UniqueStored

/-!
# Flowtract.GoogleSql.Core.Cases.MergeStored — the lemmas about a MERGE on one key, on a plan as `instruct` writes it

    MERGE orders T USING (SELECT order_id, customer_id, amount, is_cancelled, updated_at FROM raw WHERE updated_at > (SELECT MAX(updated_at) FROM orders)) S
    ON T.order_id = S.order_id
    WHEN MATCHED THEN UPDATE SET … WHEN NOT MATCHED THEN INSERT …

The three queries are those of the goals module of the fixture `Shop.IncrementalTest`, with shorter names of the tables, the type of `amount` (`t`) and the value a matched row
gets in `customer_id` (`c`) left open. Shown is that the arguments the lemmas prove themselves (`rfl`, `decide`) go through for a FLOAT64 (`Merge.unique_key_stored`), for an
ARRAY (`Merge.unique_key_arrays`), and for an UPDATE that leaves `customer_id` as it is (`Merge.unique_key_columns`, `Merge.unique_key_columns_stored`,
`Merge.unique_key_columns_arrays`); for a key of two columns (`two_columns`, `two_columns_float`); and the INSERT of the same rows
(`Merge.append_stored`, `Merge.append_arrays`).
-/

namespace Flowtract.GoogleSql.Core.Cases.MergeStored

/-- The columns of the table. -/
abbrev cols (t : SqlType) : List SqlType := [.int64, .int64, t, .bool, .timestamp]

def oldQ : Rel := .window [] [] .rowNumber []
    (.scan "orders")

/-- `on` is the ON condition; that of the statement above, unless another is given. -/
def actsQ (t : SqlType) (c : Expr) (on : Expr := .call .eq [.col 0, .col 7]) : Rel := .project [(.col 5), (.col 13),
    (.ite (.call .eq [(.col 13), (.lit .int64 (some (.int (1))))]) (.col 7) (.ite (.call .eq [(.col 13), (.lit .int64 (some (.int (2))))]) (.col 7) (.lit .int64 none))),
    (.ite (.call .eq [(.col 13), (.lit .int64 (some (.int (1))))]) c (.ite (.call .eq [(.col 13), (.lit .int64 (some (.int (2))))]) (.col 8) (.lit .int64 none))),
    (.ite (.call .eq [(.col 13), (.lit .int64 (some (.int (1))))]) (.col 9) (.ite (.call .eq [(.col 13), (.lit .int64 (some (.int (2))))]) (.col 9) (.lit t none))),
    (.ite (.call .eq [(.col 13), (.lit .int64 (some (.int (1))))]) (.col 10) (.ite (.call .eq [(.col 13), (.lit .int64 (some (.int (2))))]) (.col 10) (.lit .bool none))),
    (.ite (.call .eq [(.col 13), (.lit .int64 (some (.int (1))))]) (.col 11) (.ite (.call .eq [(.col 13), (.lit .int64 (some (.int (2))))]) (.col 11) (.lit .timestamp none)))]
    (.project [(.col 0), (.col 1), (.col 2), (.col 3), (.col 4), (.col 5), (.col 6), (.col 7), (.col 8), (.col 9), (.col 10), (.col 11), (.col 12), (.ite (.col 6) (.ite (.col 12) (.ite (.lit .bool (some (.bool true))) (.lit .int64 (some (.int (1)))) (.lit .int64 (some (.int (0))))) (.lit .int64 (some (.int (0))))) (.ite (.lit .bool (some (.bool true))) (.lit .int64 (some (.int (2)))) (.lit .int64 (some (.int (0))))))]
      (.join .full 7 6 on
        (.project [(.col 0), (.col 1), (.col 2), (.col 3), (.col 4), (.col 5), (.lit .bool (some (.bool true)))]
          (.scan "orders@after#old"))
        (.project [(.col 0), (.col 1), (.col 2), (.col 3), (.col 4), (.lit .bool (some (.bool true)))]
          (.project [(.col 0), (.col 1), (.col 2), (.col 3), (.col 5)]
            (.project [(.col 0), (.col 1), (.col 2), (.col 3), (.col 4), (.col 5)]
              (.filter (.call .lt [(.col 6), (.col 5)])
                (.apply .scalar 6
                  (.agg [] [⟨.max, [(.col 4)]⟩]
                    (.scan "orders"))
                  (.scan "raw"))))))))

def afterQ : Rel := .union
    (.project [(.col 0), (.col 1), (.col 2), (.col 3), (.col 4)]
      (.filter (.ite (.col 6) (.lit .bool (some (.bool false))) (.lit .bool (some (.bool true))))
        (.project [(.col 0), (.col 1), (.col 2), (.col 3), (.col 4), (.col 5), (.col 6)]
          (.apply .exists 6
            (.project [(.col 0)]
              (.filter (.ite (.call .eq [(.col 0), (.outer 5)]) (.ite (.call .eq [(.col 1), (.lit .int64 (some (.int (0))))]) (.lit .bool (some (.bool false))) (.lit .bool (some (.bool true)))) (.lit .bool (some (.bool false))))
                (.project [(.col 0), (.col 1)]
                  (.scan "orders@after#acts"))))
            (.scan "orders@after#old")))))
    (.project [(.col 2), (.col 3), (.col 4), (.col 5), (.col 6)]
      (.filter (.ite (.call .eq [(.col 1), (.lit .int64 (some (.int (1))))]) (.lit .bool (some (.bool true))) (.ite (.call .eq [(.col 1), (.lit .int64 (some (.int (2))))]) (.lit .bool (some (.bool true))) (.lit .bool (some (.bool false)))))
        (.project [(.col 0), (.col 1), (.col 2), (.col 3), (.col 4), (.col 5), (.col 6), (.col 7), (.ite (.ite (.call .eq [(.col 1), (.lit .int64 (some (.int (1))))]) (.lit .bool (some (.bool true))) (.ite (.call .eq [(.col 1), (.lit .int64 (some (.int (2))))]) (.lit .bool (some (.bool true))) (.lit .bool (some (.bool false))))) (.col 8) (.lit .int64 (some (.int (0)))))]
          (.apply .scalar 8
            (.project [(.col 0)]
              (.filter (.ite (.call .eq [(.col 0), (.outer 0)]) (.ite (.call .eq [(.col 1), (.lit .int64 (some (.int (0))))]) (.lit .bool (some (.bool false))) (.lit .bool (some (.bool true)))) (.lit .bool (some (.bool false))))
                (.project [(.col 0), (.col 1)]
                  (.scan "orders@after#acts"))))
            (.project [(.col 0), (.col 1), (.col 2), (.col 3), (.col 4), (.col 5), (.col 6), (.ite (.lit .bool (some (.bool false))) (.col 7) (.lit .int64 (some (.int (0)))))]
              (.apply .scalar 7
                (.filter (.ite (.call .eq [(.outer 1), (.lit .int64 (some (.int (0))))]) (.lit .bool (some (.bool false))) (.ite (.call .eq [(.col 0), (.outer 0)]) (.lit .bool (some (.bool true))) (.lit .bool (some (.bool false)))))
                  (.project [(.col 0)]
                    (.scan "orders@after#acts")))
                (.scan "orders@after#acts")))))))

/-- The nodes of the MERGE. -/
def merge (t : SqlType) (c : Expr) (on : Expr := .call .eq [.col 0, .col 7]) : Closure :=
  [("orders@after#old", .table oldQ (cols t ++ [.int64])), ("orders@after#acts", .table (actsQ t c on) (.int64 :: .int64 :: cols t)),
    ("orders@after", .table afterQ (cols t))]

/-- What the SQL selects from an order. -/
abbrev picked : List Expr := [.col 0, .col 1, .col 2, .col 3, .col 5]

/-- The source of the MERGE. -/
abbrev source : Rel :=
  .project picked (.project (Merge.cols 6) (.filter (.conn false [.call .lt [.col 6, .col 5]])
    (.apply .scalar 6 (.agg [] [⟨.max, [.col 4]⟩] (.scan "orders")) (.scan "raw"))))

/-- The rows of the source are orders, each at most once: they have five columns, and their keys are there and unique. -/
theorem source_rows {w : World} {db : Database} {orders : Table} (ho : db "raw" = some orders) (six : ∀ r ∈ orders, r.length = 6)
    (hk : KeyedAt 0 orders) (ch : Choice) (s : Site) :
    (∀ b ∈ (source.den w db ch s (Row.full [])).rows, b.length = 5) ∧ KeyedAt 0 (source.den w db ch s (Row.full [])).rows := by
  have six : ∀ r ∈ orders, ∃ a b c d e f, r = [a, b, c, d, e, f] := fun r hr => match r, six r hr with | [a, b, c, d, e, f], _ => ⟨a, b, c, d, e, f, rfl⟩
  let pick := rowOf (exprsOf w.env [] picked)
  have h : (source.den w db ch s []).Keeps id (orders.map fun r => pick (rowOf (exprsOf w.env [] (Merge.cols 6)) r)) :=
    .project <| .project <| .filter <| .apply (.scan ho) fun r hr v => by
      obtain ⟨a, b, c, d, e, f, rfl⟩ := six r ((Rel.scan_rows ho).mem_iff.1 hr); rfl
  rw [Den.Keeps, List.map_id, List.map_congr_left (g := pick) fun r hr => by obtain ⟨a, b, c, d, e, f, rfl⟩ := six r hr; rfl] at h
  have key : ∀ r ∈ orders, (pick r)[0]? = r[0]? := fun r hr => by obtain ⟨a, b, c, d, e, f, rfl⟩ := six r hr; rfl
  refine ⟨fun b hb => ?_, fun b hb => ?_, ?_⟩
  · obtain ⟨r, -, rfl⟩ := List.mem_map.1 (h.mem hb); rfl
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (h.mem hb)
    rw [key r hr]; exact hk.1 r hr
  · have h' := h.map (·[0]?)
    rw [List.map_map, List.map_congr_left (f := (·[0]?) ∘ pick) (g := (·[0]?)) key] at h'
    exact h'.nodup hk.2

variable {E : RunWorld} {D : Decls} {db : Database} {old orders : Table}

/-- 題名: FLOAT64 の列を持つテーブルへの MERGE -/
theorem float (hT : db "orders" = some old) (typed : ∀ a ∈ old, a.Stored (cols .float64)) (ho : db "raw" = some orders)
    (six : ∀ r ∈ orders, r.length = 6) (hk : KeyedAt 0 orders) :
    Closure.StoredSteps E (fun db => ∃ src t, db "orders@after" = some t ∧ Merge.Upserted 0 0 (Row.kept (cols .float64)) old src t) D []
      (merge .float64 (.col 8)) db := by
  refine Merge.unique_key_stored (SRC := source) rfl 0 0 id (KeyedAt 0) (cols .float64) hT typed
    (fun db' same ch s => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun _ => source_rows ((same _ (by decide)).trans ho) six hk ch s⟩) (fun _ h => h) ?_ ?_
    fun src t _ _ _ h => ⟨src, t, rfl, h⟩
  · exact Merge.each (n := 5) fun _ _ _ _ _ => ⟨rfl, rfl, Merge.each (n := 5) fun _ _ _ _ _ _ => rfl⟩
  · exact Merge.each (n := 5) fun _ _ _ _ _ => rfl

/-- 題名: 配列の列を持つテーブルへの MERGE。書く行の配列に、NULL の要素が無いことが要る -/
theorem array (hT : db "orders" = some old) (typed : ∀ a ∈ old, a.Stored (cols (.array .string))) (ho : db "raw" = some orders)
    (six : ∀ r ∈ orders, r.length = 6) (hk : KeyedAt 0 orders)
    (fits : ∀ ch s, ∀ b ∈ (source.den (E.at "orders@after#acts") db ch s (Row.full [])).rows, b.write (cols (.array .string)) ≠ none) :
    Closure.StoredSteps E (fun db => ∃ src t, db "orders@after" = some t ∧ Merge.Upserted 0 0 (Row.kept (cols (.array .string))) old src t) D []
      (merge (.array .string) (.col 8)) db := by
  refine Merge.unique_key_arrays (SRC := source) rfl 0 0 id (fun src => KeyedAt 0 src ∧ ∀ b ∈ src, b.write (cols (.array .string)) ≠ none)
    (cols (.array .string)) hT typed
    (fun db' same ch s => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun _ => ?_⟩) (fun _ h => h.1) (fun _ h => h.2) ?_ ?_ ?_
    fun src t _ _ _ h => ⟨src, t, rfl, h⟩
  · have h := source_rows (w := E.at "orders@after#acts") ((same _ (by decide)).trans ho) six hk ch s
    have e : source.den (E.at "orders@after#acts") db' ch s (Row.full []) = source.den (E.at "orders@after#acts") db ch s (Row.full []) := by
      simp only [Rel.den, same "raw" (by decide), same "orders" (by decide)]
    exact ⟨h.1, h.2, e ▸ fits ch s⟩
  · exact Merge.each (n := 5) fun _ _ _ _ _ => Option.some_ne_none _
  · exact Merge.each (n := 5) fun _ _ _ _ _ => ⟨rfl, rfl, Merge.each (n := 5) fun _ _ _ _ _ _ => rfl⟩
  · exact Merge.each (n := 5) fun _ _ _ _ _ => rfl

/-- 題名: `customer_id` を更新しない MERGE では、前からの行の `customer_id` が残る -/
theorem columns (hT : db "orders" = some old) (typed : ∀ a ∈ old, a.Typed (cols .int64)) (ho : db "raw" = some orders)
    (six : ∀ r ∈ orders, r.length = 6) (hk : KeyedAt 0 orders) :
    Closure.Steps E (fun db => ∃ src t, db "orders@after" = some t ∧
      Merge.Patched 0 0 (fun a b => b.take 1 ++ (a.drop 1).take 1 ++ b.drop 2) id old src t) D [] (merge .int64 (.col 1)) db := by
  refine Merge.unique_key_columns (SRC := source) rfl 0 0 _ id (KeyedAt 0) (cols .int64) hT typed
    (fun db' same ch s => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun _ => source_rows ((same _ (by decide)).trans ho) six hk ch s⟩) (fun _ h => h) ?_ ?_
    fun src t _ _ _ h => ⟨src, t, rfl, h⟩
  · exact Merge.each (n := 5) fun _ _ _ _ _ => ⟨rfl, Merge.each (n := 5) fun _ _ _ _ _ => rfl⟩
  · exact Merge.each (n := 5) fun _ _ _ _ _ => rfl

/-- 題名: FLOAT64 の列を持つテーブルでも、更新しない `customer_id` が残り、キーは重複しない -/
theorem columns_float (hT : db "orders" = some old) (typed : ∀ a ∈ old, a.Stored (cols .float64)) (ko : KeyedAt 0 old) (ho : db "raw" = some orders)
    (six : ∀ r ∈ orders, r.length = 6) (hk : KeyedAt 0 orders) :
    Closure.StoredSteps E (fun db => ∃ src t, db "orders@after" = some t ∧ (t.map (·[0]?)).Nodup ∧
      Merge.Patched 0 0 (fun a b => Row.kept (cols .float64) (b.take 1 ++ (a.drop 1).take 1 ++ b.drop 2)) (Row.kept (cols .float64)) old src t) D []
      (merge .float64 (.col 1)) db := by
  refine Merge.unique_key_columns_stored (SRC := source) rfl 0 0 (fun a b => b.take 1 ++ (a.drop 1).take 1 ++ b.drop 2) id
    (fun src => (∀ b ∈ src, b.length = 5) ∧ KeyedAt 0 src) (cols .float64) hT typed
    (fun db' same ch s => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun _ =>
      ⟨(source_rows ((same _ (by decide)).trans ho) six hk ch s).1, source_rows ((same _ (by decide)).trans ho) six hk ch s⟩⟩) (fun _ h => h.2) ?_ ?_
    fun src t _ _ hS h => ⟨src, t, rfl, h.keyed (fun a _ b hb e => ?_) (fun b _ => Row.kept_get (t := .int64) rfl rfl rfl) hS.2.2 ko.2, h⟩
  · exact Merge.each (n := 5) fun _ _ _ _ _ => ⟨rfl, Merge.each (n := 5) fun _ _ _ _ _ => rfl⟩
  · exact Merge.each (n := 5) fun _ _ _ _ _ => rfl
  · refine (Row.kept_get (t := .int64) rfl rfl rfl).trans (Eq.trans ?_ e.symm)
    match b, hS.1 b hb with
    | _ :: _, _ => rfl

/-- 題名: 配列の列を持つテーブルでも、同じことが言える。ソースの行の配列に、NULL の要素が無いことが要る -/
theorem columns_array (hT : db "orders" = some old) (typed : ∀ a ∈ old, a.Stored (cols (.array .string))) (ho : db "raw" = some orders)
    (six : ∀ r ∈ orders, r.length = 6) (hk : KeyedAt 0 orders)
    (fits : ∀ ch s, ∀ b ∈ (source.den (E.at "orders@after#acts") db ch s (Row.full [])).rows, b.write (cols (.array .string)) ≠ none) :
    Closure.StoredSteps E (fun db => ∃ src t, db "orders@after" = some t ∧ Merge.Patched 0 0
      (fun a b => Row.kept (cols (.array .string)) (b.take 1 ++ (a.drop 1).take 1 ++ b.drop 2)) (Row.kept (cols (.array .string))) old src t) D []
      (merge (.array .string) (.col 1)) db := by
  refine Merge.unique_key_columns_arrays (SRC := source) rfl 0 0 (fun a b => b.take 1 ++ (a.drop 1).take 1 ++ b.drop 2) id
    (fun src => (∀ b ∈ src, b.length = 5) ∧ KeyedAt 0 src ∧ ∀ b ∈ src, b.write (cols (.array .string)) ≠ none) (cols (.array .string)) hT typed
    (fun db' same ch s => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun _ => ?_⟩) (fun _ h => h.2.1)
    (fun src h b hb => ⟨h.2.2 b hb, fun a ha _ => ?_⟩) ?_ ?_ ?_ fun src t _ _ _ h => ⟨src, t, rfl, h⟩
  · have h := source_rows (w := E.at "orders@after#acts") ((same _ (by decide)).trans ho) six hk ch s
    have e : source.den (E.at "orders@after#acts") db' ch s (Row.full []) = source.den (E.at "orders@after#acts") db ch s (Row.full []) := by
      simp only [Rel.den, same "raw" (by decide), same "orders" (by decide)]
    exact ⟨h.1, h.1, h.2, e ▸ fits ch s⟩
  · -- the only column that can fail is the array, and it comes from the source
    have hw := h.2.2 b hb
    match a, b, (typed a ha).typed.length, h.1 b hb with
    | [_, _, _, _, _], [_, _, _, _, _], _, _ => exact (Row.write_cons_iff rfl).2 ((Row.write_cons_iff rfl).2 ((Row.write_cons_iff rfl).1 ((Row.write_cons_iff rfl).1 hw)))
  · exact Merge.each (n := 5) fun _ _ _ _ _ => Option.some_ne_none _
  · exact Merge.each (n := 5) fun _ _ _ _ _ => ⟨rfl, Merge.each (n := 5) fun _ _ _ _ _ => rfl⟩
  · exact Merge.each (n := 5) fun _ _ _ _ _ => rfl

/-- 意味: `ON S.order_id = T.order_id AND S.customer_id = T.customer_id`。`unique_key` に 2 つの列を書いた dbt のモデルの ON。 -/
def onTwo : Expr := .conn false [.call .eq [.col 7, .col 0], .call .eq [.col 8, .col 1]]

/-- 意味: 上の ON の前に、dbt が `require_partition_filter` のあるテーブルについて加える `T.updated_at IS NULL OR T.updated_at IS NOT NULL` を置いたもの。 -/
def onFilter : Expr :=
  .conn false [.conn true [.call .isNull [.col 4], .call .not [.call .isNull [.col 4]]], .call .eq [.col 7, .col 0], .call .eq [.col 8, .col 1]]

/-- 題名: 2 つの列をキーとする MERGE は、キーの列の位置を一覧で渡せば、1 つの列のときと同じように進む -/
theorem two_columns (hT : db "orders" = some old) (typed : ∀ a ∈ old, a.Typed (cols .int64)) (ko : KeyHolds [0, 1] old)
    (hs : ∀ ch s, (∀ b ∈ (source.den (E.at "orders@after#acts") db ch s (Row.full [])).rows, b.length = 5) ∧
      KeyHolds [0, 1] (source.den (E.at "orders@after#acts") db ch s (Row.full [])).rows) :
    Closure.Steps E (fun db => ∃ t, db "orders@after" = some t ∧ KeyHolds [0, 1] t) D [] (merge .int64 (.col 8) onTwo) db := by
  refine Merge.unique_key (SRC := source) rfl [0, 1] [0, 1] id (KeyHolds [0, 1]) (cols .int64) hT typed
    (fun db' same ch s => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun _ => ?_⟩) (fun _ h => h) ?_ ?_
    fun src t _ _ hS h => ⟨t, rfl, fun r hr => ?_, h.keyed ko.2⟩
  · have e : source.den (E.at "orders@after#acts") db' ch s (Row.full []) = source.den (E.at "orders@after#acts") db ch s (Row.full []) := by
      simp only [Rel.den, same "raw" (by decide), same "orders" (by decide)]
    exact e ▸ hs ch s
  · exact Merge.each (n := 5) fun _ _ _ _ _ => ⟨rfl, rfl, Merge.each (n := 5) fun _ _ _ _ _ _ => rfl⟩
  · exact Merge.each (n := 5) fun _ _ _ _ _ => rfl
  · rcases h.mem r hr with hr | ⟨_, hb, rfl⟩
    · exact ko.1 r hr
    · exact hS.1 _ hb

/-- 題名: 2 つの列のキーで、FLOAT64 の列があり、dbt がパーティションの条件を加えていても、同じように進む -/
theorem two_columns_float (hT : db "orders" = some old) (typed : ∀ a ∈ old, a.Stored (cols .float64))
    (hs : ∀ ch s, (∀ b ∈ (source.den (E.at "orders@after#acts") db ch s (Row.full [])).rows, b.length = 5) ∧
      KeyHolds [0, 1] (source.den (E.at "orders@after#acts") db ch s (Row.full [])).rows) :
    Closure.StoredSteps E (fun db => ∃ src t, db "orders@after" = some t ∧ Merge.Upserted [0, 1] [0, 1] (Row.kept (cols .float64)) old src t) D []
      (merge .float64 (.col 8) onFilter) db := by
  refine Merge.unique_key_stored (SRC := source) rfl [0, 1] [0, 1] id (KeyHolds [0, 1]) (cols .float64) hT typed
    (fun db' same ch s => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun _ => ?_⟩) (fun _ h => h) ?_ ?_ fun src t _ _ _ h => ⟨src, t, rfl, h⟩
  · have e : source.den (E.at "orders@after#acts") db' ch s (Row.full []) = source.den (E.at "orders@after#acts") db ch s (Row.full []) := by
      simp only [Rel.den, same "raw" (by decide), same "orders" (by decide)]
    exact e ▸ hs ch s
  · exact Merge.each (n := 5) fun _ _ _ _ _ => ⟨rfl, rfl, Merge.each (n := 5) fun _ _ _ _ _ _ => rfl⟩
  · exact Merge.each (n := 5) fun _ _ _ _ _ => rfl

/-- 題名: FLOAT64 の列を持つテーブルへの INSERT -/
theorem inserted (hT : db "orders" = some old) (typed : ∀ a ∈ old, a.Stored (cols .float64)) (ho : db "raw" = some orders)
    (six : ∀ r ∈ orders, r.length = 6) (hk : KeyedAt 0 orders) :
    Closure.StoredSteps E (fun db => ∃ new t, db "orders@after" = some t ∧ KeyedAt 0 new ∧ t.Perm (old ++ new.map (Row.kept (cols .float64)))) D []
      [("orders@after", .table (.union (.scan "orders") source) (cols .float64))] db :=
  Merge.append_stored source (KeyedAt 0) hT typed
    (fun ch s => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun _ => (source_rows ho six hk ch s).2⟩) fun new t hn h => ⟨new, t, rfl, hn, h⟩

end Flowtract.GoogleSql.Core.Cases.MergeStored
