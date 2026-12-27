import Flowtract.GoogleSql.Core.DateFilter
import Flowtract.GoogleSql.Core.Merge.Variable

/-!
# Flowtract.GoogleSql.Core.DateWindow — the rows of an incremental model from the newest date on

`FROM q WHERE d >= DATE_SUB((SELECT MAX(d) FROM t), INTERVAL 3 DAY)` as the conversion writes it: a filter over `Rel.apply`, which puts the newest date beside
every row of `q`. `Rel.daysBack_safe` speaks about the subquery alone; here is what a proof needs of the whole.

* `Rel.reach_typed` — the types of everything an expression above a query may meet;
* `Rel.newest_reach` — the newest value beside a row, also before all rows are read;
* `Rel.fromNewest_safe` — the filter does not fail;
* `Rel.fromNewest_mem` — which rows it keeps;
* `Rel.agg_count` — `COUNT(*)` in a row of a GROUP BY.
-/

namespace Flowtract.GoogleSql.Core

variable {w : World} {db : Database} {ch : Choice} {s : Site} {old : Table}

/-- 題名: 問い合わせの上で計算する式が出会う行は、途中のものも含めて、問い合わせの列の型を持つ

外部の契約を使わない問い合わせについての、`Rel.den_typed` の使いやすい形。

変数:
* `T` — 問い合わせが読むテーブルの名前と、列の型。例: `[("p.raw.events", [.int64, .date])]`
* `h` — どのテーブルも在り、行が型の付いたものであること
* `ht` — 問い合わせの列の型。計画と `T` が決まっていれば `by decide` -/
theorem Rel.reach_typed {q : Rel} {ts : List SqlType} (T : List (String × List SqlType))
    (h : ∀ x ∈ T, ∃ t, db x.1 = some t ∧ ∀ r ∈ t, r.Typed x.2) (ht : q.type? { tables := fun n => (T.find? (·.1 = n)).map (·.2) } [] = some ts) :
    ∀ c ∈ (q.den w db ch s (Row.full [])).reach, CellsTyped c ts := by
  refine Rel.den_given (D := { tables := fun n => (T.find? (·.1 = n)).map (·.2) }) (fun _ h => nomatch h) (fun n us hn => ?_) q ht ch s (o := Row.full []) trivial
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hn
  have e : x.1 = n := by simpa using List.find?_some hx
  exact e ▸ h x (List.mem_of_find?_eq_some hx)

/-- 題名: `(SELECT MAX(列) FROM t)` の値を足した行の上で計算する式が出会うのは、元の行か、まだ何も無い行に、まだ無い値か、NULL か、`t` のどれかの行の値を付けたものだけである

変数:
* `T`、`old`、`k` — 最大値を読むテーブルと、その行、列の番号
* `q`、`m` — 行を持つ問い合わせと、その列の数
* `c` — 式が出会う行 -/
theorem Rel.newest_reach {T : String} {k m : Nat} {q : Rel} {out c : Cells} (hT : db T = some old) (hk : ∀ r ∈ old, k < r.length)
    (hc : c ∈ ((Rel.apply .scalar m (.agg [] [⟨.max, [.col k]⟩] (.scan T)) q).den w db ch s out).reach) :
    ∃ (y : Cells) (x : Cell), (y ∈ (q.den w db (ch.kid 0) (s.at 0) out).reach ∨ y = absent m) ∧ OneOf old k [x] ∧ c = y ++ [x] := by
  let sub : Rel := .agg [] [⟨.max, [.col k]⟩] (.scan T)
  have head : ∀ {ch : Choice} {s : Site} {c x : Cells}, x ∈ (sub.den w db ch s c).reach → OneOf old k [x.headD none] := by
    intro ch s c x hx
    rcases Rel.agg_max_reach (old := old) (fun c h => Rel.scan_reach hT h) hk hx with rfl | rfl | ⟨r, hr, v, hv, rfl⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨r, hr, v, hv, rfl⟩)
  have more : ∀ {ch : Choice} {s : Site} {c : Cells} {x : Cell}, x ∈ Den.subMore .scalar (sub.den w db ch s c) → OneOf old k [x] := by
    intro ch s c x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact head hy
  have value : ∀ {ch : Choice} {s : Site} {c : Cells}, OneOf old k [(Den.subVal .scalar (sub.den w db ch s c)).cell] := by
    intro ch s c
    have h := @head ch s c
    generalize sub.den w db ch s c = d at h
    dsimp only [Den.subVal]
    split
    · exact .inl rfl
    · split
      · exact .inr (.inl rfl)
      · rename_i r e
        have := h (Den.rows_reach (e ▸ List.mem_singleton.2 rfl : r ∈ d.rows))
        rcases r with _ | ⟨v, r⟩
        · exact .inr (.inl rfl)
        · exact this
      · exact .inl rfl
  have gone : ∀ {ch : Choice} {s : Site} {c : Cells} {x : Cell}, x ∈ subGone w .scalar sub ch s c → OneOf old k [x] := by
    intro ch s c x hx
    unfold subGone at hx
    split at hx
    · obtain rfl := List.mem_singleton.1 hx
      refine .inr (.inl ?_)
      show [some (extreme _ (firstCol ((ch.here.order _).run [])))] = _
      rw [List.Perm.eq_nil ((ch.here.order _).perm [])]
      rfl
    · cases hx
  simp only [Rel.den, Den.apply] at hc
  have core := fun c => Den.append_reach (one := fun i c => Den.subVal .scalar (sub.den w db (ch.kid (i + 1 + 1)) ((s.at 1).at (i + 1)) c))
    (more := fun i c => Den.subMore .scalar (sub.den w db (ch.kid (i + 1 + 1)) ((s.at 1).at (i + 1)) c) ++
      subGone w .scalar sub (ch.kid (i + 1 + 1)) ((s.at 1).at (i + 1)) c)
    (part := ch.here.part) (place := ch.here.place) (d := q.den w db (ch.kid 0) (s.at 0) out) (P := fun x => OneOf old k [x]) (c := c)
    (fun i x => value) (fun i x a ha => (List.mem_append.1 ha).elim more gone) (.inl rfl)
  have core : ∀ c ∈ _, ∃ (y : Cells) (x : Cell), (y ∈ (q.den w db (ch.kid 0) (s.at 0) out).reach ∨ y = absent m) ∧ OneOf old k [x] ∧ c = y ++ [x] :=
    fun c h => let ⟨x, hx, v, hv, e⟩ := core c h; ⟨x, v, .inl hx, hv, e⟩
  rcases Den.mem_reach.1 hc with h | h | h
  · exact core _ (Den.mem_reach.2 (.inl h))
  · exact core _ (Den.mem_reach.2 (.inr (.inl h)))
  · rcases List.mem_append.1 h with h | h
    · exact core _ (Den.mem_reach.2 (.inr (.inr h)))
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
      exact ⟨_, _, .inr rfl, more (ch := ch.kid 1) (s := (s.at 1).at 0) (c := absent m) hx, rfl⟩

private theorem date_reads {us : List SqlType} {k : Nat} (hk : us[k]? = some .date) {r : Row} (h : r.Typed us) :
    r[k]? = some none ∨ ∃ d, r[k]? = some (some (.date d)) ∧ dateMin ≤ d ∧ d ≤ dateMax := by
  obtain ⟨u, hu, tu⟩ := h.get hk
  rcases Value.date_cases tu with rfl | ⟨d, rfl⟩
  · exact .inl hu
  · exact .inr ⟨d, hu, by simpa [Value.HasType, Datum.HasType] using tu⟩

/-- 意味: 列 `m` の日付の `n` 日前。`DATE_SUB(列 m, INTERVAL n DAY)`。証明の中では、書き下した式と同じものとして扱われる（`abbrev`）。 -/
abbrev daysBefore (m : Nat) (n : Int) : Expr := .call (.lib (.time (.unshift .day))) [.col m, .lit .int64 (some (.int n))]

/-- 題名: `WHERE d >= DATE_SUB((SELECT MAX(d) FROM t), INTERVAL n DAY)` は、`t` の日付がどれも `n` 日戻せるなら、失敗しない

**The whole date filter of an incremental model does not fail**, as the filter asks it (`Rel.Risks`). `>` instead of `>=` is `f := .lt`.

変数:
* `T`、`old`、`us`、`k` — 最も新しい日付を読むテーブルと、その行、列の型、日付の列の番号
* `n` — 日数。例: 3
* `q`、`ts`、`c` — 絞る前の行を持つ問い合わせと、その列の型、比べる日付の列の番号
* `low` — 前からの日付が、どれも `n` 日戻せること。型からは出ない。作成者が前提として書く
* `hq` — 式が出会う `q` の行に型が付いていること。`Rel.reach_typed` から出る -/
theorem Rel.fromNewest_safe {T : String} {us ts : List SqlType} {k c m : Nat} {n : Int} {q : Rel} {out : Cells} {f : Fn} (hT : db T = some old)
    (typed : ∀ r ∈ old, r.Typed us) (hk : us[k]? = some .date) (low : ∀ r ∈ old, ∀ d, r[k]? = some (some (.date d)) → dateMin + n ≤ d)
    (hq : ∀ y ∈ (q.den w db (ch.kid 0) (s.at 0) out).reach, CellsTyped y ts) (hc : ts[c]? = some .date) (hm : m = ts.length := by decide)
    (hf : f = .le ∨ f = .lt := by decide) (h0 : 0 ≤ n := by decide) (hn : InInt64 n := by decide) :
    ExprsSafe w.env out [.conn false [.call f [daysBefore m n, .col c]]]
      ((Rel.apply .scalar m (.agg [] [⟨.max, [.col k]⟩] (.scan T)) q).den w db ch s out).reach := by
  intro e he _ z hz
  obtain rfl := List.mem_singleton.1 he
  have wide : ∀ r ∈ old, k < r.length := fun r hr => by
    obtain ⟨u, hu, -⟩ := (typed r hr).get hk; exact (List.getElem?_eq_some_iff.1 hu).1
  obtain ⟨y, x, hy, hx, rfl⟩ := Rel.newest_reach hT wide hz
  have ty : CellsTyped y ts := by
    rcases hy with hy | rfl
    · exact hq y hy
    · exact hm ▸ cellsTyped_absent ts
  obtain ⟨b, hb, tb⟩ := ty.get hc
  have e1 : (y ++ [x])[m]? = some x := by rw [hm, ← ty.length]; simp
  have e2 : (y ++ [x])[c]? = some b := by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hb).1, hb]
  have hb : cellAt (y ++ [x]) c = .absent ∨ cellAt (y ++ [x]) c = .pure none ∨ ∃ d, cellAt (y ++ [x]) c = .pure (some (.date d)) := by
    unfold cellAt
    rw [e2]
    rcases b with _ | v
    · exact .inl rfl
    · rcases Value.date_cases (tb v rfl) with rfl | ⟨d, rfl⟩
      · exact .inr (.inl rfl)
      · exact .inr (.inr ⟨d, rfl⟩)
  have hx : x = none ∨ x = some none ∨ ∃ d : Int, x = some (some (.date d)) ∧ dateMin + n ≤ d ∧ d ≤ dateMax := by
    rcases hx with h | h | ⟨r, hr, v, hv, h⟩
    · cases h; exact .inl rfl
    · cases h; exact .inr (.inl rfl)
    · cases h
      rcases date_reads hk (typed r hr) with e | ⟨d, e, -, h2⟩ <;> cases hv.symm.trans e
      · exact .inr (.inl rfl)
      · exact .inr (.inr ⟨d, rfl, low r hr d e, h2⟩)
  have ha : (daysBefore m n).eval w.env out (y ++ [x]) = .absent ∨ (daysBefore m n).eval w.env out (y ++ [x]) = .pure none ∨
      ∃ d, (daysBefore m n).eval w.env out (y ++ [x]) = .pure (some (.date d)) := by
    simp only [Expr.eval, Expr.evalList, cellAt, e1]
    rcases hx with rfl | rfl | ⟨d, rfl, h1, h2⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨d - n, by
        simp [EDen.call, EDen.pure, EDen.ofRes, dateSub_days (env := w.env) (d := d) (n := n) ⟨by omega, h2⟩ hn ⟨by omega, by omega⟩]⟩)
  have none' : (EDen.conn false [EDen.call (Fn.app w.env f) [(daysBefore m n).eval w.env out (y ++ [x]), cellAt (y ++ [x]) c]]).errs = [] := by
    generalize (daysBefore m n).eval w.env out (y ++ [x]) = A at ha
    generalize cellAt (y ++ [x]) c = B at hb
    rcases hf with rfl | rfl <;> rcases ha with rfl | rfl | ⟨a, rfl⟩ <;> rcases hb with rfl | rfl | ⟨b, rfl⟩ <;> try rfl
    · by_cases x : a ≤ b <;> simp [EDen.call, EDen.pure, EDen.ofRes, EDen.conn, EDen.is, Value.isBoolish, show Fn.app w.env .le = cmp leD from rfl, cmp, strict2, leD, x]
    · by_cases x : a < b <;> simp [EDen.call, EDen.pure, EDen.ofRes, EDen.conn, EDen.is, Value.isBoolish, show Fn.app w.env .lt = cmp ltD from rfl, cmp, strict2, ltD, x]
  intro e he
  rw [show (Expr.conn false [.call f [daysBefore m n, .col c]]).eval w.env out (y ++ [x]) =
    EDen.conn false [EDen.call (Fn.app w.env f) [(daysBefore m n).eval w.env out (y ++ [x]), cellAt (y ++ [x]) c]] by simp only [Expr.eval, Expr.evalList], none'] at he
  cases he

/-- The value beside a row, where nothing fails: NULL if the table has no date, otherwise the newest date. -/
private theorem newest_beside {T : String} {us : List SqlType} {k m : Nat} {q : Rel} (hT : db T = some old) (typed : ∀ r ∈ old, r.Typed us)
    (hk : us[k]? = some .date) (h : ((Rel.apply .scalar m (.agg [] [⟨.max, [.col k]⟩] (.scan T)) q).den w db ch s (Row.full [])).errs = []) :
    let one := fun x : Row × Nat => (Den.subVal .scalar ((Rel.agg [] [⟨.max, [.col k]⟩] (.scan T)).den w db (ch.kid (x.2 + 1 + 1)) ((s.at 1).at (x.2 + 1)) x.1.full)).val
    ((Rel.apply .scalar m (.agg [] [⟨.max, [.col k]⟩] (.scan T)) q).den w db ch s (Row.full [])).rows =
        (q.den w db (ch.kid 0) (s.at 0) (Row.full [])).rows.zipIdx.map (fun x => x.1 ++ [one x]) ∧
      ∀ x ∈ (q.den w db (ch.kid 0) (s.at 0) (Row.full [])).rows.zipIdx,
        (one x = none ∧ ∀ r ∈ old, ∀ d, r[k]? ≠ some (some (.date d))) ∨
        ∃ d, one x = some (.date d) ∧ (∃ r ∈ old, r[k]? = some (some (.date d))) ∧ ∀ r ∈ old, ∀ d', r[k]? = some (some (.date d')) → d' ≤ d := by
  intro one
  obtain ⟨-, sub, rows⟩ := Rel.apply_rows (o := []) h
  refine ⟨rows, fun x hx => ?_⟩
  have wide : ∀ r ∈ old, k < r.length := fun r hr => by
    obtain ⟨u, hu, -⟩ := (typed r hr).get hk; exact (List.getElem?_eq_some_iff.1 hu).1
  have big := fun v => Rel.newest_val (v := v) hT (sub x hx)
  have here : x.1 ++ [one x] ∈ _ := rows ▸ List.mem_map_of_mem (f := fun x : Row × Nat => x.1 ++ [one x]) hx
  obtain ⟨y, c, -, new, e⟩ := Rel.newest_reach hT wide (Den.rows_reach here)
  have e : some (one x) = c := by simpa [Row.full] using congrArg List.getLast? e
  subst e
  change ∀ v : Value, _ → _ → Value.le v (one x) = true at big
  generalize one x = v at big new
  have none_of : v = none → ∀ r ∈ old, ∀ d, r[k]? ≠ some (some (.date d)) := fun e r hr d hd => by
    have := big _ ⟨r, hr, hd⟩ rfl
    rw [e] at this
    simp [Value.le, Value.key] at this
  rcases new with h | h | ⟨r, hr, u, hu, h⟩
  · cases h
  · cases h; exact .inl ⟨rfl, none_of rfl⟩
  · cases h
    rcases date_reads hk (typed r hr) with e | ⟨d, e, -, -⟩ <;> cases hu.symm.trans e
    · exact .inl ⟨rfl, none_of rfl⟩
    · refine .inr ⟨d, rfl, ⟨r, hr, e⟩, fun r' hr' d' h' => ?_⟩
      have := big _ ⟨r', hr', h'⟩ rfl
      simp only [Value.le, Value.key, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
      have h : ("" : String) ≤ "" := Std.le_refl _
      grind

/-- 題名: `WHERE d >= DATE_SUB((SELECT MAX(d) FROM t), INTERVAL n DAY)` に残るのは、`t` に日付があり、そのどれからも `n` 日より前でない日付の行である

**Which rows an incremental model reads**: without a date in `t`, none, so that a table that is there and empty stays empty. The rows below the filter have the newest
date beside them; `Rel.project_rows` takes it away again where the plan has the select list above.

変数:
* `T`、`old`、`us`、`k`、`n`、`low` — `Rel.fromNewest_safe` と同じ
* `h` — フィルタが失敗しないこと
* `r`、`d` — 絞る前の行と、その日付 -/
theorem Rel.fromNewest_mem {T : String} {us : List SqlType} {k c m : Nat} {n : Int} {q : Rel} (hT : db T = some old)
    (typed : ∀ r ∈ old, r.Typed us) (hk : us[k]? = some .date) (low : ∀ r ∈ old, ∀ d, r[k]? = some (some (.date d)) → dateMin + n ≤ d)
    (h : ((Rel.filter (.conn false [.call .le [daysBefore m n, .col c]]) (.apply .scalar m (.agg [] [⟨.max, [.col k]⟩] (.scan T)) q)).den w db ch s (Row.full [])).errs = [])
    {r : Row} (hr : r ∈ (q.den w db ((ch.kid 0).kid 0) ((s.under (Expr.conn false [.call .le [daysBefore m n, .col c]]).drops).at 0) (Row.full [])).rows)
    (hm : r.length = m) {d : Int} (hd : r[c]? = some (some (.date d))) (h0 : 0 ≤ n := by decide) (hn : InInt64 n := by decide) :
    (∃ v, r ++ [v] ∈ ((Rel.filter (.conn false [.call .le [daysBefore m n, .col c]]) (.apply .scalar m (.agg [] [⟨.max, [.col k]⟩] (.scan T)) q)).den w db ch s (Row.full [])).rows) ↔
      (∃ a ∈ old, ∃ e, a[k]? = some (some (.date e))) ∧ ∀ a ∈ old, ∀ e, a[k]? = some (some (.date e)) → e - n ≤ d := by
  obtain ⟨h1, r1⟩ := Rel.filter_rows (o := []) h
  obtain ⟨r2, val⟩ := newest_beside hT typed hk h1
  have test : ∀ v : Value, ((Expr.conn false [.call .le [daysBefore m n, .col c]]).eval w.env (Row.full []) (r ++ [v]).full).val.isTrue =
      (EDen.conn false [EDen.call (cmp leD) [EDen.call (Fn.app w.env (.lib (.time (.unshift .day)))) [.pure v, .pure (some (.int n))], .pure (some (.date d))]]).val.isTrue := by
    intro v
    have e1 : (r ++ [v])[m]? = some v := by simp [← hm]
    have e2 : (r ++ [v])[c]? = some (some (.date d)) := by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hd).1, hd]
    simp only [Expr.eval, Expr.evalList, cellAt_full e1, cellAt_full e2]
    rfl
  have date : ∀ e : Int, (∃ a ∈ old, a[k]? = some (some (.date e))) →
      ((Expr.conn false [.call .le [daysBefore m n, .col c]]).eval w.env (Row.full []) (r ++ [some (Datum.date e)]).full).val.isTrue = decide (e - n ≤ d) := by
    rintro e ⟨a, ha, he⟩
    have up : e ≤ dateMax := by
      rcases date_reads hk (typed a ha) with x | ⟨d', x, -, h2⟩ <;> cases he.symm.trans x
      exact h2
    have lo := low a ha e he
    rw [test]
    by_cases x : e - n ≤ d <;>
      simp [EDen.call, EDen.pure, EDen.ofRes, dateSub_days (env := w.env) (d := e) (n := n) ⟨by omega, up⟩ hn ⟨by omega, by omega⟩, cmp, strict2, leD, EDen.conn, EDen.is,
        Value.isTrue, x]
  rw [r1, r2]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨hv, ht⟩ := List.mem_filter.1 hv
    obtain ⟨x, hx, e⟩ := List.mem_map.1 hv
    obtain ⟨-, e⟩ := List.append_inj' e rfl
    obtain rfl := List.singleton_inj.1 e
    rcases val x hx with ⟨e, -⟩ | ⟨e, e', hin, all⟩
    · rw [e, test] at ht; cases ht
    · rw [e', date e hin] at ht
      have ht := of_decide_eq_true ht
      exact ⟨hin.imp fun a h => ⟨h.1, e, h.2⟩, fun a ha e2 h2 => by have := all a ha e2 h2; omega⟩
  · rintro ⟨⟨a, ha, e, he⟩, all⟩
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
    have hx := List.mk_mem_zipIdx_iff_getElem?.2 hi
    refine ⟨_, List.mem_filter.2 ⟨List.mem_map_of_mem hx, ?_⟩⟩
    rcases val _ hx with ⟨-, no⟩ | ⟨e, e', hin, -⟩
    · exact absurd he (no a ha e)
    · obtain ⟨a, ha, he⟩ := hin
      show Value.isTrue (EDen.val (Expr.eval _ _ (r ++ [_]).full _)) = true
      rw [e', date e ⟨a, ha, he⟩]
      exact decide_eq_true (all a ha e he)

/-- 題名: GROUP BY の行の `COUNT(*)` は、キーがその行と同じ行の数で、1 以上である

**The value of `COUNT(*)` in a row of a GROUP BY.** キーの無い集計では `Rel.count_rows` を使う（0 もありうる）。

変数:
* `m` — `COUNT(*)` は何番目の集計か（0 から）
* `row` — 集計の結果の行。先頭の `keys.length` 個がキー、その後に集計の値が並ぶ -/
theorem Rel.agg_count {keys : List Expr} {aggs : List AggCall} {q : Rel} (h : ((Rel.agg keys aggs q).den w db ch s (Row.full [])).errs = [])
    (hk : keys ≠ []) {m : Nat} (ha : aggs[m]? = some ⟨.countStar, []⟩) {row : Row} (hr : row ∈ ((Rel.agg keys aggs q).den w db ch s (Row.full [])).rows) :
    ∃ n : Nat, row[keys.length + m]? = some (some (.int n)) ∧ 1 ≤ n ∧
      n = ((q.den w db (ch.kid 0) (s.at 0) (Row.full [])).rows.filter fun x => decide (rowOf (exprsOf w.env (Row.full []) keys) x = row.take keys.length)).length := by
  obtain ⟨-, h1, h2⟩ := Rel.agg_rows (o := []) h
  rw [h2] at hr
  obtain ⟨⟨⟨k, g⟩, i⟩, hx, rfl⟩ := List.mem_map.1 hr
  have hg := List.fst_mem_of_mem_zipIdx hx
  have hne : (exprsOf w.env (Row.full []) keys).isEmpty = false := by
    cases keys with
    | nil => exact absurd rfl hk
    | cons => rfl
  simp only [Den.keptGroups, hne, Bool.false_eq_true, ↓reduceIte] at hg
  obtain ⟨⟨r, hr, e⟩, e'⟩ := Den.mem_groups hg
  dsimp only at e e'
  have hl : k.length = keys.length := by rw [← e]; simp [rowOf, exprsOf]
  have cell : ((aggSpec w aggs ch s (Row.full [])).kept i g)[m]? = some (sizeDen .count g.length) := by
    simp only [aggSpec, Den.AggSpec.kept, List.getElem?_map, List.getElem?_zipIdx, ha, Option.map_some]
    simp [AggFn.run]
  have fits : (sizeDen .count g.length).errs = [] := h1 _ hx _ (List.mem_of_getElem? cell)
  have val : (sizeDen .count g.length).val = some (.int g.length) := by
    unfold sizeDen at fits ⊢
    split at fits
    · rename_i h5; rw [ite_eq_left h5]; rfl
    · cases fits
  refine ⟨g.length, ?_, List.length_pos_iff.2 (List.ne_nil_of_mem (e' ▸ Den.mem_groupOf.2 ⟨hr, e⟩)), ?_⟩
  · dsimp only
    rw [List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left, List.getElem?_map, cell, Option.map_some, val]
  · dsimp only
    rw [List.take_left' hl, e']
    rfl

end Flowtract.GoogleSql.Core
