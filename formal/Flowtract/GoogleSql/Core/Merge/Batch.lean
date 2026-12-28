import Flowtract.GoogleSql.Core.Merge.Forms

/-!
# Flowtract.GoogleSql.Core.Merge.Batch — one batch of a dbt microbatch model

A microbatch model runs once per batch, and which batch a run treats is not fixed: the conversion draws it. Three tables hold the draw — an hour,
the start of the batch it lies in, and its end, which is the start of the next batch or the start itself (a batch without rows) —, and every table
the model reads is cut to the rows whose time lies between start and end.

`Batch.window_steps` settles the three tables at once, for every batch size; `Batch.source_rows` says which rows the model then reads. `Batch.select_risks` says that this cannot fail.
-/

namespace Flowtract.GoogleSql.Core

/-- **One table without array columns, in a pipeline that has some elsewhere.** As `Closure.Steps.table`, and the rest is still `StoredSteps`. -/
theorem Closure.StoredSteps.plain {E : RunWorld} {inv : Database → Prop} {D : Decls} {vs : Views} {n : String} {q : Rel} {cols : List SqlType}
    {rest : Closure} {db : Database} (plan : Rel)
    (h : ∀ ch, plan.Risks D (E.at n) db ch (.top n) (Row.full []) ∧
      ((plan.den (E.at n) db ch (.top n) (Row.full [])).errs = [] →
        ∀ t, (plan.den (E.at n) db ch (.top n) (Row.full [])).rows.Perm t → StoredSteps E inv (D.set n cols) vs rest (db.set n t)))
    (hc : cols.all SqlType.storedAsIs = true := by decide) (hp : (vs.plan q).push [] = plan := by rfl) :
    StoredSteps E inv D vs ((n, .table q cols) :: rest) db :=
  Closure.StoredSteps.table plan (fun ch => ⟨(h ch).1, fun he => ⟨fun r _ => by simp [Row.write_asIs hc], fun t ht => (h ch).2 he t (by
    rwa [show (fun r : Row => r.write cols) = some from funext (Row.write_asIs hc), List.filterMap_some] at ht)⟩⟩) hp

section
variable {w : World} {db : Database} {ch : Choice} {s : Site}

/-- A table of one row, read: there is nothing else to evaluate.

意味: 1 行だけのテーブルを読んだ結果は、その行である。 -/
theorem Rel.scan_one {V : String} {r : Row} (h : db V = some [r]) {out : Cells} : (Rel.scan V).den w db ch s out = ⟨[r], true, [], [], []⟩ := by
  obtain ⟨t, ht, e⟩ := Rel.scan_den (w := w) (ch := ch) (s := s) (out := out) h
  rw [e, List.perm_singleton.1 ht]

/-- 題名: 変数の値を行に足すことは、変数の行が 1 つなら失敗しない

変数:
* `V` — 変数のテーブル
* `q` — 行を持つ問い合わせ -/
theorem Rel.variable_risks {D : Decls} {V : String} {v : Value} {n : Nat} {q : Rel} {c : Cells} (hV : db V = some [[v]])
    (h : q.Risks D w db (ch.kid 0) (s.at 0) c) : (Rel.apply .scalar n (.scan V) q).Risks D w db ch s c := by
  have one : ∀ {ch : Choice} {s : Site} {c : Cells}, ((Rel.scan V).den w db ch s c).rows.length ≤ 1 := by
    intro ch s c; rw [(Rel.scan_rows hV).length_eq]; exact Nat.le_refl 1
  exact ⟨h, trivial, fun _ _ _ _ => one, fun _ _ _ => ⟨trivial, fun _ _ _ => one⟩⟩

/-- 題名: 変数の値を足した行は、元の行の末尾に変数の値を付けたものである

変数:
* `V` — 変数のテーブル
* `v` — 変数の値
* `q` — 行を持つ問い合わせ -/
theorem Rel.variable_rows {V : String} {v : Value} {n : Nat} {q : Rel} {o : Row} (hV : db V = some [[v]])
    (h : ((Rel.apply .scalar n (.scan V) q).den w db ch s o.full).errs = []) : (q.den w db (ch.kid 0) (s.at 0) o.full).errs = [] ∧
      ((Rel.apply .scalar n (.scan V) q).den w db ch s o.full).rows = (q.den w db (ch.kid 0) (s.at 0) o.full).rows.map (· ++ [v]) := by
  obtain ⟨h1, -, h2⟩ := Rel.apply_rows h
  refine ⟨h1, h2.trans ?_⟩
  simp only [Rel.scan_one hV]
  generalize (q.den w db (ch.kid 0) (s.at 0) o.full).rows = rows
  rw [show (fun x : Row × Nat => x.1 ++ [(Den.subVal .scalar ⟨[[v]], true, [], [], []⟩).val]) = (· ++ [v]) ∘ Prod.fst from rfl, ← List.map_map, List.zipIdx_map_fst]

/-- The variable of a script, read by an expression without a FROM.

意味: 1 行だけのテーブル `V` の値を、FROM の無い SELECT の行に足した問い合わせ。1 つの変数を 2 か所以上で読む式は、この形になる。 -/
abbrev Rel.withVar (V : String) : Rel := .project [.col 0] (.apply .scalar 0 (.scan V) (.values [] [[]]))

private theorem added_den {V : String} {v : Value} (h : db V = some [[v]]) {out : Cells} :
    ∃ l, (Rel.apply .scalar 0 (.scan V) (.values [] [[]])).den w db ch s out = ⟨[[v]], true, [], [], l⟩ ∧ ∀ c ∈ l, c = [some v] ∨ c = [none] ∨ c = [some none] := by
  have one : (fun (i : Nat) c => (Rel.scan V).den w db (ch.kid (i + 1)) ((s.at 1).at i) c) = fun _ _ => ⟨[[v]], true, [], [], []⟩ :=
    funext fun _ => funext fun _ => Rel.scan_one h
  have gone : ∀ (i : Nat) (c : Cells), ∀ x ∈ subGone w .scalar (.scan V) (ch.kid (i + 1)) ((s.at 1).at i) c, x = some none := by
    intro i c x hx
    unfold subGone at hx
    split at hx
    · exact List.mem_singleton.1 hx
    · cases hx
  rw [Rel.den, one, Rel.den]
  obtain ⟨g, hg⟩ : ∃ g, g = fun (i : Nat) c => subGone w .scalar (.scan V) (ch.kid (i + 1)) ((s.at 1).at i) c := ⟨_, rfl⟩
  have gone : ∀ (i : Nat) (c : Cells), ∀ x ∈ g i c, x = some none := by subst hg; exact gone
  rw [← hg]
  refine ⟨_, by simp only [Den.apply, Den.append, Den.settle, Den.subVal, Den.reach]; rfl, fun c hc => ?_⟩
  simp only [Den.subMore, Den.reach, absent, Row.full] at hc
  simp at hc
  have more : ∀ i, (∃ a, a ∈ g i [] ∧ [a] = c) → c = [some none] := fun i ⟨a, ha, e⟩ => by rw [← e, gone _ _ _ ha]
  rcases hc with hc | hc | hc | hc | hc | hc | hc
  all_goals first | exact .inl hc | exact .inr (.inl hc) | exact .inr (.inr (more _ hc))

/-- Its row is the value; the expressions above may also meet the row before the value is there, or NULL. -/
theorem Rel.withVar_den {V : String} {v : Value} (h : db V = some [[v]]) {out : Cells} :
    ∃ l, (Rel.withVar V).den w db ch s out = ⟨[[v]], true, [], [], l⟩ ∧ ∀ c ∈ l, c = [some v] ∨ c = [none] ∨ c = [some none] := by
  obtain ⟨l, e, hl⟩ := added_den (w := w) (ch := ch.kid 0) (s := s.at 0) (out := out) h
  have cells : ∀ c ∈ l, cellsOf (exprsOf w.env out [.col 0]) c = c ∧ errsOn (exprsOf w.env out [.col 0]) [c] = [] := fun c hc => by
    rcases hl c hc with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have errs : errsOn (exprsOf w.env out [.col 0]) l = [] := List.flatMap_eq_nil_iff.2 fun c hc => by
    have := (cells c hc).2; simpa [errsOn] using this
  have he : errsOn (exprsOf w.env out [.col 0]) (Den.reach ⟨[[v]], true, [], [], l⟩) = [] := errs
  refine ⟨l, ?_, hl⟩
  rw [Rel.withVar, Rel.den, e]
  unfold Den.project
  rw [he]
  show Den.mk [[v]] true [] [] (l.map _) = _
  rw [List.map_congr_left fun c hc => (cells c hc).1, List.map_id']

/-- Where an expression above may be computed. -/
theorem Rel.withVar_reach {V : String} {v : Value} (h : db V = some [[v]]) {out c : Cells} (hc : c ∈ ((Rel.withVar V).den w db ch s out).reach) :
    c = [some v] ∨ c = [none] ∨ c = [some none] := by
  obtain ⟨l, e, hl⟩ := Rel.withVar_den (w := w) (ch := ch) (s := s) (out := out) h
  rw [e] at hc
  rcases Den.mem_reach.1 hc with ⟨r, hr, rfl⟩ | h | h
  · rw [List.mem_singleton.1 hr]; exact .inl rfl
  · cases h
  · exact hl _ h

/-- One variable read is a plan that cannot fail. -/
theorem Rel.withVar_risks {D : Decls} {V : String} {v : Value} (h : db V = some [[v]]) {c : Cells} : (Rel.withVar V).Risks D w db ch s c := by
  have one : ∀ {ch : Choice} {s : Site} {c : Cells}, ((Rel.scan V).den w db ch s c).rows.length ≤ 1 := by
    intro ch s c; rw [Rel.scan_one h]; exact Nat.le_refl 1
  exact ⟨⟨trivial, trivial, fun _ _ _ _ => one, fun _ _ _ => ⟨trivial, fun _ _ _ => one⟩⟩, exprsSafe_static rfl⟩

/-- Where the expressions over a window function may be evaluated: on a row of the input, with one column more. -/
theorem Rel.window_reach {part : List Expr} {order : List (Expr × Dir)} {f : WinFn} {args : List Expr} {q : Rel} {out c : Cells}
    (hc : c ∈ ((Rel.window part order f args q).den w db ch s out).reach) :
    ∃ c' ∈ (q.den w db (ch.kid 0) (s.at 0) out).reach, ∃ x, c = c' ++ [x] := by
  simp only [Rel.den, Den.window] at hc
  generalize q.den w db (ch.kid 0) (s.at 0) out = d at hc ⊢
  rcases Den.mem_reach.1 hc with ⟨r, hr, rfl⟩ | h | h
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
    have := Den.windowOf_perm.mem_iff.1 (List.mem_map_of_mem (f := (·.1)) hx)
    exact ⟨_, Den.settle_reach_mem (Den.mem_reach.2 (.inl ⟨_, this, rfl⟩)), _, by simp [Row.full]; rfl⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    have := Den.windowOf_perm.mem_iff.1 (List.mem_map_of_mem (f := (·.1)) hx)
    exact ⟨_, Den.settle_reach_mem (Den.mem_reach.2 (.inr (.inl this))), _, rfl⟩
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
      have := Den.windowOf_perm.mem_iff.1 (List.mem_map_of_mem (f := (·.1)) hx)
      exact ⟨_, Den.settle_reach_mem (Den.mem_reach.2 (.inr (.inl this))), _, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
      exact ⟨x, Den.settle_reach_mem hx, _, rfl⟩

/-- `SELECT (sub)`: the value of a scalar subquery.

意味: スカラー副問い合わせ `sub` の値だけを返す、FROM の無い SELECT。`SET x = (SELECT …)` は、この形になる。 -/
def Rel.alone (sub : Rel) : Rel := .project [.col 0] (.apply .scalar 0 sub (.values [] [[]]))

/-- It does not fail where the subquery does not, and gives at most one row. -/
theorem Rel.alone_risks {D : Decls} {sub : Rel} (h : ∀ ch s, sub.Risks D w db ch s [] ∧
    ((sub.den w db ch s []).ok = true → (sub.den w db ch s []).rows.length ≤ 1)) {out : Cells} : (Rel.alone sub).Risks D w db ch s out := by
  refine ⟨⟨trivial, (h _ _).1, fun _ _ _ => (h _ _).2, fun i c hc => ?_⟩, exprsSafe_static rfl⟩
  have : c = [] := by simpa [Rel.den, Den.reach, Row.full] using hc
  subst this
  exact ⟨(h _ _).1, fun _ _ => (h _ _).2⟩

/-- 題名: スカラー副問い合わせだけの SELECT は 1 行を返し、その値は副問い合わせの値である -/
theorem Rel.alone_rows {sub : Rel} {o : Row} (h : ((Rel.alone sub).den w db ch s o.full).errs = []) :
    ∃ ch' s', (sub.den w db ch' s' []).errs = [] ∧ (sub.den w db ch' s' []).rows.length ≤ 1 ∧
      ((Rel.alone sub).den w db ch s o.full).rows = [[((sub.den w db ch' s' []).rows.headD []).headD none]] := by
  obtain ⟨h1, h2⟩ := Rel.project_rows h
  obtain ⟨-, h3, h4⟩ := Rel.apply_rows h1
  have e : ((Rel.values [] [[]]).den w db ((ch.kid 0).kid 0) ((s.at 0).at 0) o.full).rows = [[]] := rfl
  rw [e] at h3 h4
  have h3 := h3 ([], 0) (by simp)
  have good := sub.den_good w db ((ch.kid 0).kid (0 + 1 + 1)) (((s.at 0).at 1).at (0 + 1)) []
  refine ⟨((ch.kid 0).kid (0 + 1 + 1)), (((s.at 0).at 1).at (0 + 1)), ?_⟩
  rw [show Rel.alone sub = .project [.col 0] (.apply .scalar 0 sub (.values [] [[]])) from rfl, h2, h4]
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, show Row.full [] = [] from rfl] at h3 good ⊢
  generalize sub.den w db _ _ [] = d at h3 good ⊢
  unfold Den.subVal at h3 ⊢
  match hr : d.rows, hk : d.ok with
  | _, false => simp only [hk, Bool.not_false, ↓reduceIte] at h3; simp [good h3] at hk
  | [], true => simp only [hr, hk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h3; exact ⟨h3, by simp, rfl⟩
  | [r], true => simp only [hr, hk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h3; exact ⟨h3, by simp, rfl⟩
  | _ :: _ :: _, true => simp [hr, hk] at h3

/-- 意味: 副問い合わせ `sub` の値を、項目 1 つの STRUCT に入れて受け取り、その項目を取り出す問い合わせ。`SET (x) = (SELECT AS STRUCT …)` は、この形になる。 -/
def Rel.fieldOf (sub : Rel) : Rel := .project [.call (.field 0) [.col 0]] (.alone (.project [.call (.struct [""]) [.col 0]] sub))

/-- 題名: STRUCT の項目 1 つを取り出す問い合わせは 1 行を返し、その値は、STRUCT に入れた副問い合わせの値である -/
theorem Rel.fieldOf_rows {sub : Rel} {o : Row} (h : ((Rel.fieldOf sub).den w db ch s o.full).errs = []) :
    ∃ ch' s', (sub.den w db ch' s' []).errs = [] ∧ (sub.den w db ch' s' []).rows.length ≤ 1 ∧
      ((Rel.fieldOf sub).den w db ch s o.full).rows = [[((sub.den w db ch' s' []).rows.headD []).headD none]] := by
  obtain ⟨h1, r1⟩ := Rel.project_rows h
  obtain ⟨ch', s', h2, h3, r2⟩ := Rel.alone_rows h1
  obtain ⟨h4, r3⟩ := Rel.project_rows (o := []) h2
  rw [show (Row.full [] : Cells) = [] from rfl] at h4 r3
  refine ⟨ch'.kid 0, s'.at 0, h4, by rw [r3, List.length_map] at h3; exact h3, ?_⟩
  rw [show Rel.fieldOf sub = .project _ _ from rfl, r1, r2, r3]
  rcases (sub.den w db (ch'.kid 0) (s'.at 0) []).rows with _ | ⟨_ | ⟨v, r⟩, t⟩ <;> rfl

/-- The rows of a selection, for rows that are known up to their order. -/
theorem Rel.project_perm {w : World} {db : Database} {ch : Choice} {s : Site} {es : List Expr} {q : Rel} {o : Row} {xs : List Row}
    (h : ((Rel.project es q).den w db ch s o.full).errs = [])
    (hq : (q.den w db (ch.kid 0) (s.at 0) o.full).errs = [] → (q.den w db (ch.kid 0) (s.at 0) o.full).rows.Perm xs) :
    ((Rel.project es q).den w db ch s o.full).rows.Perm (xs.map (rowOf (exprsOf w.env o.full es))) := by
  obtain ⟨h1, r1⟩ := Rel.project_rows h
  exact r1 ▸ (hq h1).map _

/-- 意味: `SELECT (sub) AS c` の値を、もう一度選び直した問い合わせ。`SET x = (SELECT …)` を書き換えると、この形になる。 -/
def Rel.assigned (sub : Rel) : Rel := .project [.col 0] (.alone sub)

/-- It does not fail where the subquery does not, and gives at most one row. -/
theorem Rel.assigned_risks {D : Decls} {sub : Rel} (h : ∀ ch s, sub.Risks D w db ch s [] ∧
    ((sub.den w db ch s []).ok = true → (sub.den w db ch s []).rows.length ≤ 1)) {out : Cells} : (Rel.assigned sub).Risks D w db ch s out :=
  ⟨Rel.alone_risks h, exprsSafe_static rfl⟩

/-- 題名: 副問い合わせの値を変数に入れる文は、1 行を返し、その値は副問い合わせの値である -/
theorem Rel.assigned_rows {sub : Rel} {o : Row} (h : ((Rel.assigned sub).den w db ch s o.full).errs = []) :
    ∃ ch' s', (sub.den w db ch' s' (Row.full [])).errs = [] ∧ (sub.den w db ch' s' (Row.full [])).rows.length ≤ 1 ∧
      ((Rel.assigned sub).den w db ch s o.full).rows = [[((sub.den w db ch' s' (Row.full [])).rows.headD []).headD none]] := by
  obtain ⟨h1, h2⟩ := Rel.project_rows h
  obtain ⟨ch', s', h3, h4, h5⟩ := Rel.alone_rows h1
  exact ⟨ch', s', h3, h4, by rw [show Rel.assigned sub = .project [.col 0] _ from rfl, h2, h5]; rfl⟩

end

namespace Batch

/-! ## The functions of time -/

/-- The time zone UTC has the offset 0. -/
theorem zone_utc : zoneOf "UTC" = some (.fixed 0) := by decide +kernel

/-- TIMESTAMP_TRUNC with the time zone UTC. -/
theorem known_trunc_utc {p : TimePart} {t : Int} (hp : p.truncTotal = true) (h : TimeFn.InMicros t) (F : Fns) :
    F.value (.time (.truncAt p)) [some (.timestamp t), some (.str "UTC")] = .ok (some (.timestamp (truncMicros p t))) := by
  have h' := TimeFn.trunc_range hp h
  have a : TimeFact.answer (.truncAt p) [.timestamp t, .str "UTC"] = some (some (.timestamp (truncMicros p t))) := by
    simp only [TimeFn.InMicros] at h
    simp [TimeFact.answer, TimeFact.answer.local?, zone_utc, Zone.toLocal, Zone.minutes, Zone.toUtc, h]
    exact fun _ => by omega
  have k : (BuiltinFn.time (.truncAt p)).entry.known [some (.timestamp t), some (.str "UTC")] = some (.ok (some (.timestamp (truncMicros p t)))) := by
    have : (BuiltinFn.time (.truncAt p)).entry.known = TimeFact.known (.truncAt p) := rfl
    rw [this]
    simp only [TimeFn.InMicros] at h'
    simp [TimeFact.known, a, TimeFact.result, TimeFact.fact, Datum.HasType, h']
  simp only [Fns.value, k]

/-- Adding whole units to a TIMESTAMP, within its range. -/
theorem app_shift {env : Env} {p : TimePart} {t n : Int} (hp : p.isTime = true ∨ p = .day) (h : TimeFn.InMicros (t + n * p.micros)) :
    Fn.app env (.lib (.time (.shift p))) [some (.timestamp t), some (.int n)] = .ok (some (.timestamp (t + n * p.micros))) := by
  show Checked.on (TimeFn.shift p) [.timestamp t, .int n] = _
  simp only [TimeFn.InMicros] at h
  rcases hp with hp | rfl
  · cases p <;> simp only [TimePart.isTime, Bool.false_eq_true] at hp <;>
    simp [Checked.on, Checked.table, TimeFn.table, TimePart.shifts, TimePart.isTime, Datum.kind, Checked.raw, TimeFn.raw, Datum.HasType, h]
  · simp [Checked.on, Checked.table, TimeFn.table, TimePart.shifts, TimePart.isTime, Datum.kind, Checked.raw, TimeFn.raw, Datum.HasType, h]
/-- TIMESTAMP_SECONDS, within the range of TIMESTAMP. -/
theorem app_ofSeconds {env : Env} {n : Int} (h : TimeFn.InMicros (n * 1000000)) :
    Fn.app env (.lib (.time .ofSeconds)) [some (.int n)] = .ok (some (.timestamp (n * 1000000))) := by
  show Checked.on TimeFn.ofSeconds [.int n] = _
  simp only [TimeFn.InMicros] at h
  simp [Checked.on, Checked.table, TimeFn.table, Datum.kind, Checked.raw, TimeFn.raw, Datum.HasType, h]
/-- A product within INT64. -/
theorem app_mul {env : Env} {a b : Int} (h : InInt64 (a * b)) :
    Fn.app env (.lib (.number .mul)) [some (.int a), some (.int b)] = .ok (some (.int (a * b))) := by
  show int64? (a * b) = _
  simp [int64?, h]
/-- A difference within INT64. -/
theorem app_sub {env : Env} {a b : Int} (h : InInt64 (a - b)) :
    Fn.app env (.lib (.number .sub)) [some (.int a), some (.int b)] = .ok (some (.int (a - b))) := by
  show int64? (a - b) = _
  simp [int64?, h]

section
variable {w : World} {db : Database} {ch : Choice} {s : Site}

/-! ## The draw of a batch -/

/-- 意味: 整数の定数。 -/
def lit (n : Int) : Expr := .lit .int64 (some (.int n))
/-- 意味: 文字列 'UTC'。 -/
def utc : Expr := .lit .string (some (.str "UTC"))

/-- 意味: `flowtract_batch_hour` を作る問い合わせ。UUID の先頭 7 桁を 16 進数として読んだ整数で、任意の時間を表す。読めなければ 0。 -/
def hourPlan : Rel :=
  .project [.col 0] (.project [.ifNull (.safe (.builtin (.cast .stringToInt)) [.call .concat [.lit .string (some (.str "0x")),
    .call (.lib (.text .substr)) [.col 0, lit 1, lit 7]]]) (lit 0)] (.window [] [] (.pos (.fresh .uuid) 0 none []) [] (.values [] [[]])))

/-- SAFE_CAST gives NULL where the text is no number, so nothing can fail. -/
theorem hour_risks {D : Decls} : hourPlan.Risks D w db ch s (Row.full []) := by
  refine ⟨⟨⟨trivial, exprsSafe_static rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩, fun e he _ c hc => ?_⟩, exprsSafe_static rfl⟩
  obtain rfl := List.mem_singleton.1 he
  have ty := Rel.den_typed (D := ⟨fun _ => none, []⟩) (w := w) (db := db) (by intro c hc; cases hc) nofun _ (os := []) (ts := [.string])
    rfl _ _ (o := []) trivial c hc
  match c, ty with
  | [x], ty =>
  have sub : ∃ d : EDen, (Expr.call .concat [.lit .string (some (.str "0x")), .call (.lib (.text .substr)) [.col 0, lit 1, lit 7]]).eval w.env (Row.full []) [x] = d ∧
      d.errs = [] := by
    refine ⟨_, rfl, ?_⟩
    rcases x with _ | _ | x
    · rfl
    · rfl
    · have := hasType_some.1 (ty.1 _ rfl)
      cases x <;> simp only [Datum.HasType] at this
      rfl
  obtain ⟨d, h1, h2⟩ := sub
  have h3 : (EDen.safeCall (Fn.app w.env (.builtin (.cast .stringToInt))) [d]).errs = [] := by
    simp only [EDen.safeCall, EDen.call, EDen.ofRes, h2, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    split
    · split
      · rfl
      · rename_i h
        split at h
        · rename_i h'; cases w.env.fns.value_error h'
        · cases h
    · rfl
  have h4 : ((Expr.ifNull (.safe (.builtin (.cast .stringToInt)) [.call .concat [.lit .string (some (.str "0x")),
      .call (.lib (.text .substr)) [.col 0, lit 1, lit 7]]]) (lit 0)).eval w.env (Row.full []) [x]).errs = [] := by
    rw [Expr.eval, Expr.eval, Expr.evalList, Expr.evalList, h1]
    unfold EDen.ifNull
    split
    · exact h3
    · split
      · rw [h3]; rfl
      · exact h3
  rw [h4]; exact .nil

/-- 題名: 任意の時間を選ぶ問い合わせは、整数の列を 1 つ持つ 1 行を返す -/
theorem hour_rows (h : (hourPlan.den w db ch s (Row.full [])).errs = []) :
    ∃ v : Value, v.HasType .int64 ∧ (hourPlan.den w db ch s (Row.full [])).rows = [[v]] := by
  have ty := (Rel.den_typed (D := ⟨fun _ => none, []⟩) (w := w) (db := db) (by intro c hc; cases hc) nofun hourPlan (os := []) (ts := [.int64])
    rfl ch s (o := []) trivial).rows
  have e : ∃ v, (hourPlan.den w db ch s (Row.full [])).rows = [[v]] := by
    obtain ⟨h1, h2⟩ := Rel.project_rows h
    obtain ⟨h3, h4⟩ := Rel.project_rows h1
    obtain ⟨-, -, h6⟩ := Rel.window_rows h3
    have hl := congrArg List.length h6
    rw [List.length_map, ← List.length_map (f := Prod.fst), Den.windowOf_perm.length_eq] at hl
    rw [show hourPlan = .project [.col 0] _ from rfl, h2, h4]
    generalize (Rel.den w db (Rel.window ..) _ _ _).rows = t at hl
    match t, hl with
    | [r], _ => exact ⟨_, rfl⟩
  obtain ⟨v, e⟩ := e
  have := (ty [v] (by rw [show ([] : Cells) = Row.full [] from rfl, e]; exact .head _)).1
  exact ⟨v, Datum.optHasType_iff.1 this, e⟩

/-- 意味: 選んだ時間の番号から、バッチの始まりを計算する式。範囲の外の番号は 0 とする。0001-01-01 00:00 UTC から数えた時間を、`p` の始まりに切り捨てる。 -/
def startE (p : TimePart) : Expr :=
  .call (.builtin (.time (.truncAt p))) [.call (.lib (.time .ofSeconds)) [.call (.lib (.number .sub)) [.call (.lib (.number .mul))
    [.ite (.conn false [.call .le [lit 0, .col 0], .call .lt [.col 0, lit 87640656]]) (.col 0) (lit 0), lit 3600], lit 62135596800]], utc]

/-- 意味: `flowtract_batch_start` を作る問い合わせ。 -/
def startPlan (p : TimePart) (H : String) : Rel := Rel.assigned (.project [startE p] (Rel.withVar H))

/-- 意味: `t` が、`p` の大きさのバッチの始まりであること。0001 年から 9998 年の終わりまでのどれかの時刻を、`p` の始まりに切り捨てた時刻である。 -/
def IsStart (p : TimePart) (t : Int) : Prop := ∃ h : Int, (0 ≤ h ∧ h < 87640656) ∧ t = truncMicros p (h * 3600000000 - 62135596800000000)

/-- Every hour gives the start of a batch, and no step leaves the range of TIMESTAMP. -/
theorem startE_eval {p : TimePart} (hp : p.truncTotal = true) {env : Env} {out : Cells} {v : Value} (hv : v.HasType .int64) :
    ∃ t, IsStart p t ∧ (startE p).eval env out [some v] = .pure (some (.timestamp t)) := by
  have key : ∃ h : Int, (0 ≤ h ∧ h < 87640656) ∧
      (Expr.ite (.conn false [.call .le [lit 0, .col 0], .call .lt [.col 0, lit 87640656]]) (.col 0) (lit 0)).eval env out [some v] = .pure (some (.int h)) := by
    rcases v with _ | v
    · exact ⟨0, by omega, by rfl⟩
    · have hv := hasType_some.1 hv
      cases v <;> simp only [Datum.HasType] at hv
      rename_i h _
      by_cases h1 : 0 ≤ h <;> by_cases h2 : h < 87640656
      · refine ⟨h, ⟨h1, h2⟩, ?_⟩
        simp [Expr.eval, Expr.evalList, lit, cellAt, EDen.call, EDen.pure, EDen.ofRes, EDen.conn, EDen.ite, EDen.is, Fn.app, cmp, strict2, leD, ltD, h1, h2, Value.isBoolish, Value.isTrue]
      all_goals
        refine ⟨0, by omega, ?_⟩
        simp [Expr.eval, Expr.evalList, lit, cellAt, EDen.call, EDen.pure, EDen.ofRes, EDen.conn, EDen.ite, EDen.is, Fn.app, cmp, strict2, leD, ltD, h1, h2, Value.isBoolish, Value.isTrue]
  obtain ⟨h, hh, e⟩ := key
  refine ⟨_, ⟨h, hh, rfl⟩, ?_⟩
  have r : TimeFn.InMicros ((h * 3600 - 62135596800) * 1000000) := by simp only [TimeFn.InMicros, timestampMin, timestampMax, dateMin, dateMax]; omega
  unfold startE
  simp only [Expr.eval, Expr.evalList] at e ⊢
  rw [e]
  simp only [lit, utc, Expr.eval, EDen.call, EDen.pure, EDen.ofRes, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_self, ↓reduceIte,
    app_mul (env := env) (a := h) (b := 3600) (by simp only [InInt64, int64Min, int64Max]; omega), List.flatMap_cons, List.flatMap_nil, List.append_nil,
    app_sub (env := env) (a := h * 3600) (b := 62135596800) (by simp only [InInt64, int64Min, int64Max]; omega), app_ofSeconds (env := env) r]
  have k := known_trunc_utc hp r env.fns
  simp only [Fn.app, k]
  rw [show (h * 3600 - 62135596800) * 1000000 = h * 3600000000 - 62135596800000000 from by omega]

/-- Nothing fails either where the variable is not there yet. -/
theorem startE_absent {p : TimePart} {env : Env} {out : Cells} : ((startE p).eval env out [none]).errs = [] := by
  simp [startE, Expr.eval, Expr.evalList, lit, utc, cellAt, EDen.call, EDen.pure, EDen.ofRes, EDen.conn, EDen.ite, EDen.is, EDen.absent, Value.isBoolish]

/-- 題名: バッチの始まりを決める問い合わせは失敗せず、`p` の始まりの時刻を 1 つ返す -/
theorem start_step {D : Decls} {p : TimePart} (hp : p.truncTotal = true) {H : String} {v : Value} (hv : v.HasType .int64) (hH : db H = some [[v]]) :
    (startPlan p H).Risks D w db ch s (Row.full []) ∧ (((startPlan p H).den w db ch s (Row.full [])).errs = [] →
      ∃ t, IsStart p t ∧ ((startPlan p H).den w db ch s (Row.full [])).rows = [[some (.timestamp t)]]) := by
  have rows : ∀ (ch s) (o : Row), ((Rel.project [startE p] (Rel.withVar H)).den w db ch s o.full).errs = [] →
      ∃ t, IsStart p t ∧ ((Rel.project [startE p] (Rel.withVar H)).den w db ch s o.full).rows = [[some (.timestamp t)]] := fun ch s o h => by
    obtain ⟨t, ht, e⟩ := startE_eval (env := w.env) (out := o.full) hp hv
    refine ⟨t, ht, ?_⟩
    obtain ⟨l, el, -⟩ := Rel.withVar_den (w := w) (ch := ch.kid 0) (s := s.at 0) (out := o.full) hH
    rw [(Rel.project_rows h).2, el]
    simp [rowOf, exprsOf, Row.full, e, EDen.pure]
  refine ⟨Rel.assigned_risks (sub := .project [startE p] (Rel.withVar H)) fun ch s => ⟨⟨Rel.withVar_risks hH, fun e he _ c hc => ?_⟩, fun _ => ?_⟩, fun h => ?_⟩
  · obtain rfl := List.mem_singleton.1 he
    obtain ⟨t, -, e⟩ := startE_eval (env := w.env) (out := []) hp hv
    obtain ⟨u, -, e'⟩ := startE_eval (env := w.env) (out := []) hp (v := none) nofun
    rcases Rel.withVar_reach hH hc with rfl | rfl | rfl
    · rw [e]; exact .nil
    · rw [startE_absent]; exact .nil
    · rw [e']; exact .nil
  · obtain ⟨l, el, -⟩ := Rel.withVar_den (w := w) (ch := ch.kid 0) (s := s.at 0) (out := []) hH
    show ((Den.project _ _ ((Rel.withVar H).den w db _ _ _)).rows.length ≤ 1)
    rw [el]; simp only [Den.project, List.length_map, Den.settle]; split <;> simp
  · obtain ⟨ch', s', h1, -, h2⟩ := Rel.assigned_rows (o := []) h
    obtain ⟨t, ht, e⟩ := rows ch' s' [] h1
    refine ⟨t, ht, ?_⟩
    rw [show startPlan p H = Rel.assigned _ from rfl, h2, e]; rfl

/-- 意味: 問い合わせの行に、乱数の列を足した問い合わせ。 -/
def draw : Rel → Rel := .window [] [] (.pos (.fresh .rand) 0 none []) []

/-- 意味: 始まりの時刻から、次のバッチの始まりを計算する式。月と年は、31 日、366 日を足してから切り捨てる。 -/
def nextE : TimePart → Expr
  | .month => .call (.builtin (.time (.truncAt .month))) [.call (.lib (.time (.shift .day))) [.col 0, lit 31], utc]
  | .year => .call (.builtin (.time (.truncAt .year))) [.call (.lib (.time (.shift .day))) [.col 0, lit 366], utc]
  | p => .call (.lib (.time (.shift p))) [.col 0, lit 1]

/-- 意味: 始まりが `t` のバッチの、次のバッチの始まり。 -/
def next : TimePart → Int → Int
  | .month, t => truncMicros .month (t + 31 * dayMicros)
  | .year, t => truncMicros .year (t + 366 * dayMicros)
  | p, t => t + p.micros

/-- 意味: バッチの終わりを計算する式。乱数で、始まりと同じ時刻（空のバッチ）か、次のバッチの始まりを選ぶ。 -/
def endE (p : TimePart) : Expr :=
  .ite (.call .lt [.col 1, .lit .float64 (some (.float (.ofBits 4602678819172646912)))]) (.col 0) (nextE p)

/-- 意味: `flowtract_batch_end` を作る問い合わせ。 -/
def endPlan (p : TimePart) (B : String) : Rel := Rel.assigned (.project [endE p] (draw (Rel.withVar B)))

/-- 意味: dbt の microbatch の、バッチの大きさ（`batch_size`）。 -/
def sizes : List TimePart := [.hour, .day, .month, .year]

/-- Below the first hour of 9999 a year begins in 9998 at the latest. -/
theorem yearStart_le {d : Int} (h : d < 2932532) : yearStart d ≤ 2932167 := by
  have h1 : monthStart (9999 * 12) = 2932532 := by decide +kernel
  have h2 : monthStart (9998 * 12) = 2932167 := by decide +kernel
  have h3 := (yearStart_spec d).2.1
  rw [← h2]
  refine monthStart_mono ?_
  by_cases hy : 9999 * 12 ≤ (civil d).1 * 12
  · have h4 := monthStart_mono hy
    rw [h1] at h4
    have : monthStart ((civil d).1 * 12) ≤ d := h3
    omega
  · omega

/-- The next batch begins within the range of TIMESTAMP, and so does everything computed on the way. -/
theorem next_range {p : TimePart} (hp : p ∈ sizes) {t : Int} (ht : IsStart p t) :
    TimeFn.InMicros (next p t) ∧ TimeFn.InMicros t ∧ (p = .month → TimeFn.InMicros (t + 31 * dayMicros)) ∧
      (p = .year → TimeFn.InMicros (t + 366 * dayMicros)) := by
  obtain ⟨h, hh, rfl⟩ := ht
  have r : TimeFn.InMicros (h * 3600000000 - 62135596800000000) := by
    simp only [TimeFn.InMicros, timestampMin, timestampMax, dateMin, dateMax]; omega
  generalize hx : h * 3600000000 - 62135596800000000 = x at r ⊢
  have hx' : x < 2932532 * 86400000000 := by omega
  simp only [sizes, List.mem_cons, List.not_mem_nil, or_false] at hp
  have up : TimeFn.InMicros (truncMicros p x) ∧ truncMicros p x ≤ x := by
    rcases hp with rfl | rfl | rfl | rfl <;> refine ⟨TimeFn.trunc_range rfl r, ?_⟩
    · simp only [truncMicros, TimePart.isTime, ↓reduceIte, TimePart.micros]; omega
    · simp only [truncMicros, TimePart.isTime, Bool.false_eq_true, ↓reduceIte, truncDate, dayMicros]; omega
    · have := truncMonth_le (x / dayMicros)
      simp only [truncMicros, TimePart.isTime, Bool.false_eq_true, ↓reduceIte, truncDate, dayMicros] at this ⊢; omega
    · have := (yearStart_spec (x / dayMicros)).2.1
      simp only [truncMicros, TimePart.isTime, Bool.false_eq_true, ↓reduceIte, truncDate, dayMicros] at this ⊢; omega
  have small : ∀ n, 0 ≤ n → n ≤ 31 * 86400000000 → TimeFn.InMicros (truncMicros p x + n) := fun n h0 h1 => by
    simp only [TimeFn.InMicros, timestampMin, timestampMax, dateMin, dateMax] at *; omega
  have m : p = .month → TimeFn.InMicros (truncMicros p x + 31 * dayMicros) := fun _ =>
    small _ (by simp only [dayMicros]; omega) (by simp only [dayMicros]; omega)
  have y : p = .year → TimeFn.InMicros (truncMicros p x + 366 * dayMicros) := fun hp => by
    subst hp
    have := yearStart_le (d := x / dayMicros) (by simp only [dayMicros]; omega)
    have := up.1
    simp only [TimeFn.InMicros, timestampMin, timestampMax, dateMin, dateMax, truncMicros, TimePart.isTime, Bool.false_eq_true, ↓reduceIte, truncDate,
      dayMicros] at *; omega
  refine ⟨?_, up.1, m, y⟩
  rcases hp with rfl | rfl | rfl | rfl
  · exact small _ (by simp [TimePart.micros]) (by simp [TimePart.micros])
  · exact small _ (by simp [TimePart.micros, dayMicros]) (by simp [TimePart.micros, dayMicros])
  · exact TimeFn.trunc_range rfl (m rfl)
  · exact TimeFn.trunc_range rfl (y rfl)

/-- The expression computes `next`, without an error. -/
theorem nextE_eval {p : TimePart} (hp : p ∈ sizes) {env : Env} {out : Cells} {t : Int} {x : Cell} (ht : IsStart p t) :
    (nextE p).eval env out [some (some (.timestamp t)), x] = .pure (some (.timestamp (next p t))) := by
  have hr := next_range hp ht
  simp only [sizes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · have := app_shift (env := env) (p := .hour) (t := t) (n := 1) (.inl rfl) (by simpa [next, TimePart.micros] using hr.1)
    simp only [nextE, lit, Expr.eval, Expr.evalList, cellAt, List.getElem?_cons_zero, EDen.call, EDen.pure, EDen.ofRes, List.map_cons, List.map_nil,
      List.all_cons, List.all_nil, Bool.and_self, ↓reduceIte, this]
    simp [next]
  · have := app_shift (env := env) (p := .day) (t := t) (n := 1) (.inr rfl) (by simpa [next, TimePart.micros] using hr.1)
    simp only [nextE, lit, Expr.eval, Expr.evalList, cellAt, List.getElem?_cons_zero, EDen.call, EDen.pure, EDen.ofRes, List.map_cons, List.map_nil,
      List.all_cons, List.all_nil, Bool.and_self, ↓reduceIte, this]
    simp [next]
  · have h1 := app_shift (env := env) (p := .day) (t := t) (n := 31) (.inr rfl) (hr.2.2.1 rfl)
    have h2 := known_trunc_utc (p := .month) rfl (hr.2.2.1 rfl) env.fns
    simp only [nextE, lit, utc, Expr.eval, Expr.evalList, cellAt, List.getElem?_cons_zero, EDen.call, EDen.pure, EDen.ofRes, List.map_cons, List.map_nil,
      List.all_cons, List.all_nil, Bool.and_self, ↓reduceIte, h1]
    simp only [Fn.app, TimePart.micros, h2]
    simp [next]
  · have h1 := app_shift (env := env) (p := .day) (t := t) (n := 366) (.inr rfl) (hr.2.2.2 rfl)
    have h2 := known_trunc_utc (p := .year) rfl (hr.2.2.2 rfl) env.fns
    simp only [nextE, lit, utc, Expr.eval, Expr.evalList, cellAt, List.getElem?_cons_zero, EDen.call, EDen.pure, EDen.ofRes, List.map_cons, List.map_nil,
      List.all_cons, List.all_nil, Bool.and_self, ↓reduceIte, h1]
    simp only [Fn.app, TimePart.micros, h2]
    simp [next]

/-- The comparison with a half never fails, whatever number is drawn. -/
theorem lt_eval {env : Env} {out : Cells} {v b : Cell} (hb : ∀ y, b = some y → y.HasType .float64) :
    ∃ d : EDen, (Expr.call .lt [.col 1, .lit .float64 (some (.float (.ofBits 4602678819172646912)))]).eval env out [v, b] = d ∧ d.errs = [] ∧
      d.val.isBoolish = true ∧ ((∃ y, b = some y) → d.ok = true) := by
  refine ⟨_, rfl, ?_⟩
  rcases b with _ | _ | b
  · exact ⟨rfl, rfl, fun ⟨_, h⟩ => nomatch h⟩
  · exact ⟨rfl, rfl, fun _ => rfl⟩
  · have := hasType_some.1 (hb _ rfl)
    cases b <;> simp only [Datum.HasType] at this
    exact ⟨rfl, rfl, fun _ => rfl⟩

/-- 題名: バッチの終わりを決める問い合わせは失敗せず、始まりと同じ時刻か、次のバッチの始まりを返す -/
theorem end_step {D : Decls} {p : TimePart} (hp : p ∈ sizes) {B : String} {t : Int} (ht : IsStart p t)
    (hB : db B = some [[some (.timestamp t)]]) :
    (endPlan p B).Risks D w db ch s (Row.full []) ∧ (((endPlan p B).den w db ch s (Row.full [])).errs = [] →
      ∃ e, (e = t ∨ e = next p t) ∧ ((endPlan p B).den w db ch s (Row.full [])).rows = [[some (.timestamp e)]]) := by
  have cell : ∀ ch s, ∀ c ∈ ((draw (Rel.withVar B)).den w db ch s []).reach, ∃ a b, c = [a, b] ∧ (a = none ∨ a = some none ∨ a = some (some (.timestamp t))) ∧
      ∀ y, b = some y → y.HasType .float64 := fun ch s c hc => by
    have ty := Rel.den_typed (D := ⟨fun n => if n = B then some [.timestamp] else none, []⟩) (w := w) (db := db) (by intro c hc; cases hc)
      (fun n ts h => by
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨_, hB, fun r hr => ?_⟩
        obtain rfl := List.mem_singleton.1 hr
        exact Row.Stored.held ((Row.stored_asIs rfl).2 ⟨(next_range hp ht).2.1, trivial⟩)) (draw (Rel.withVar B)) (os := []) (ts := [.timestamp, .float64])
      (by simp [draw, Rel.withVar, Rel.type?, Row.Typed, Datum.FieldsHaveType, Expr.types?, WinFn.type?]; rfl) ch s (o := []) trivial c hc
    obtain ⟨c', hc', x, rfl⟩ := Rel.window_reach hc
    rcases Rel.withVar_reach hB hc' with rfl | rfl | rfl
    · exact ⟨_, _, rfl, .inr (.inr rfl), ty.2.1⟩
    · exact ⟨_, _, rfl, .inl rfl, ty.2.1⟩
    · exact ⟨_, _, rfl, .inr (.inl rfl), ty.2.1⟩
  have rows : ∀ (ch s), ((Rel.project [endE p] (draw (Rel.withVar B))).den w db ch s (Row.full [])).errs = [] →
      ∃ e, (e = t ∨ e = next p t) ∧ ((Rel.project [endE p] (draw (Rel.withVar B))).den w db ch s (Row.full [])).rows = [[some (.timestamp e)]] :=
    fun ch s h => by
    obtain ⟨h1, h2⟩ := Rel.project_rows h
    obtain ⟨-, -, h6⟩ := Rel.window_rows h1
    obtain ⟨l, el, -⟩ := Rel.withVar_den (w := w) (ch := (ch.kid 0).kid 0) (s := (s.at 0).at 0) (out := Row.full []) hB
    have first : ∀ r ∈ ((draw (Rel.withVar B)).den w db (ch.kid 0) (s.at 0) (Row.full [])).rows, ∃ y, r = [some (.timestamp t), y] := fun r hr => by
      rw [show ((draw (Rel.withVar B)).den w db (ch.kid 0) (s.at 0) (Row.full [])).rows = _ from h6] at hr
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
      have := Den.windowOf_perm.mem_iff.1 (List.mem_map_of_mem (f := (·.1)) hx)
      rw [el] at this
      exact ⟨_, by rw [List.mem_singleton.1 this]; rfl⟩
    have hl : ((draw (Rel.withVar B)).den w db (ch.kid 0) (s.at 0) (Row.full [])).rows.length = 1 := by
      refine (congrArg List.length h6).trans ?_
      rw [List.length_map, ← List.length_map (f := Prod.fst), Den.windowOf_perm.length_eq, el]; rfl
    have cell : ∀ c ∈ ((draw (Rel.withVar B)).den w db (ch.kid 0) (s.at 0) (Row.full [])).reach, _ := cell (ch.kid 0) (s.at 0)
    rw [h2]
    generalize hr : ((draw (Rel.withVar B)).den w db (ch.kid 0) (s.at 0) (Row.full [])).rows = t' at hl first
    match t', hl with
    | [r], _ =>
      obtain ⟨y, rfl⟩ := first r (.head _)
      obtain ⟨a, b, e, -, hb⟩ := cell (Row.full _) (Den.mem_reach.2 (.inl ⟨_, by rw [hr]; exact .head _, rfl⟩))
      simp only [Row.full, List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨d, e1, e2, e3, e4⟩ := lt_eval (env := w.env) (out := Row.full []) (v := some (some (.timestamp t))) hb
      have en := nextE_eval hp (env := w.env) (out := Row.full []) (x := some y) ht
      have : ((endE p).eval w.env (Row.full []) [some (some (.timestamp t)), some y]).val = some (.timestamp t) ∨
          ((endE p).eval w.env (Row.full []) [some (some (.timestamp t)), some y]).val = some (.timestamp (next p t)) := by
        rw [endE, Expr.eval, e1, en]
        have ok := e4 ⟨_, rfl⟩
        unfold EDen.ite
        simp only [ok, e3, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        split
        · exact .inl rfl
        · exact .inr rfl
      rcases this with h | h
      · exact ⟨_, .inl rfl, congrArg (fun v => [[v]]) h⟩
      · exact ⟨_, .inr rfl, congrArg (fun v => [[v]]) h⟩
  refine ⟨Rel.assigned_risks (sub := .project [endE p] (draw (Rel.withVar B))) fun ch s => ⟨⟨⟨Rel.withVar_risks hB, exprsSafe_static rfl,
    fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩, fun e he _ c hc => ?_⟩, fun _ => ?_⟩, fun h => ?_⟩
  · obtain rfl := List.mem_singleton.1 he
    obtain ⟨a, b, rfl, ha, hb⟩ := cell _ _ c hc
    obtain ⟨d, e1, e2, e3, e4⟩ := lt_eval (env := w.env) (out := []) (v := a) hb
    have ea : ((Expr.col 0).eval w.env [] [a, b]).errs = [] := by rcases ha with rfl | rfl | rfl <;> rfl
    have en : ((nextE p).eval w.env [] [a, b]).errs = [] := by
      rcases ha with rfl | rfl | rfl
      · simp only [sizes, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> rfl
      · simp only [sizes, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> rfl
      · rw [nextE_eval hp ht]; rfl
    have : ((endE p).eval w.env [] [a, b]).errs = [] := by
      rw [endE, Expr.eval, e1]
      simp only [EDen.ite, e3, e2]
      (repeat' split) <;> simp_all
    rw [this]; exact .nil
  · have hl : ((draw (Rel.withVar B)).den w db (ch.kid 0) (s.at 0) []).rows.length ≤ 1 := by
      obtain ⟨l, el, -⟩ := Rel.withVar_den (w := w) (ch := (ch.kid 0).kid 0) (s := (s.at 0).at 0) (out := []) hB
      rw [draw, Rel.den, el]
      simp only [Den.window, List.length_map]
      rw [← List.length_map (f := Prod.fst), Den.windowOf_perm.length_eq]
      unfold Den.settle; split <;> simp
    show (Den.project _ _ ((draw (Rel.withVar B)).den w db _ _ _)).rows.length ≤ 1
    simp only [Den.project, List.length_map, Den.settle]; split
    · exact hl
    · simp
  · obtain ⟨ch', s', h1, -, h2⟩ := Rel.assigned_rows (o := []) h
    obtain ⟨e, he, e'⟩ := rows ch' s' h1
    refine ⟨e, he, ?_⟩
    rw [show endPlan p B = Rel.assigned _ from rfl, h2, e']; rfl

/-! ## The rows of the batch -/

/-- 意味: 時刻 `v` が、`s` 以後で `e` より前であること。NULL は入らない。 -/
def inWindow (s e : Int) : Value → Bool
  | some (.timestamp u) => decide (s ≤ u) && decide (u < e)
  | _ => false

/-- A row in the batch has a time. -/
theorem inWindow_some {s e : Int} {v : Value} (h : inWindow s e v = true) : ∃ u, v = some (.timestamp u) ∧ s ≤ u ∧ u < e := by
  unfold inWindow at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨_, rfl, h⟩
  · cases h

/-- 意味: 元データ `src` の行のうち、時刻 `T` がバッチの中にある行を読む問い合わせ。dbt は `ref` や `source` を、この条件を付けた副問い合わせに
置き換える。`n` は元データの列の数、`N` と `B` は、バッチの終わりと始まりの変数のテーブル。結果の行は、元データの列に、終わりと始まりを足したもの。 -/
def sourcePlan (n : Nat) (T : Expr) (src N B : String) : Rel :=
  .filter (.conn false [.call .le [.col (n + 1), T], .call .lt [T, .col n]])
    (.project (Merge.cols (n + 2)) (.apply .scalar (n + 1) (.scan B) (.project (Merge.cols (n + 1)) (.apply .scalar n (.scan N) (.scan src)))))

/-- The condition of the window, on a row of the source with the end and the start beside it. -/
theorem window_isTrue {env : Env} {o c : Cells} {T : Expr} {n : Nat} {v : Value} {b e : Int} (hT : T.eval env o c = .pure v) (hv : v.HasType .timestamp)
    (hn : c[n]? = some (some (some (.timestamp e)))) (hb : c[n + 1]? = some (some (some (.timestamp b)))) :
    ((Expr.conn false [.call .le [.col (n + 1), T], .call .lt [T, .col n]]).eval env o c).val.isTrue = inWindow b e v := by
  have h1 : cellAt c n = .pure (some (.timestamp e)) := by simp [cellAt, hn]
  have h2 : cellAt c (n + 1) = .pure (some (.timestamp b)) := by simp [cellAt, hb]
  simp only [Expr.eval, Expr.evalList, hT, h1, h2]
  rcases v with _ | v
  · rfl
  · have hv := hasType_some.1 hv
    cases v <;> simp only [Datum.HasType] at hv
    rename_i u _
    show (EDen.conn false [.pure (some (.bool (decide (b ≤ u)))), .pure (some (.bool (decide (u < e))))]).val.isTrue = (decide (b ≤ u) && decide (u < e))
    cases decide (b ≤ u) <;> cases decide (u < e) <;> rfl

/-- 題名: バッチの問い合わせが読む行は、元データの行のうち、時刻がバッチの中にあるもの、ちょうどである

A row whose time is NULL is in no batch.

変数:
* `T` — 時刻の列、または時刻を計算する式。元データの列だけを読み、失敗しない -/
theorem source_rows {n : Nat} {T : Expr} {src N B : String} {events : Table} {b e : Int} (hs : db src = some events)
    (hN : db N = some [[some (.timestamp e)]]) (hB : db B = some [[some (.timestamp b)]]) (wid : ∀ r ∈ events, r.length = n)
    (ht : ∀ r ∈ events, ∃ v : Value, T.eval w.env [] r.full = .pure v ∧ v.HasType .timestamp) (hT : T.colsAll (· < n) = true)
    (h : ((sourcePlan n T src N B).den w db ch s (Row.full [])).errs = []) :
    ((sourcePlan n T src N B).den w db ch s (Row.full [])).rows.Perm
      ((events.filter fun r => inWindow b e (T.eval w.env [] r.full).val).map (· ++ [some (.timestamp e), some (.timestamp b)])) := by
  obtain ⟨h0, r0⟩ := Rel.filter_rows h
  have all : ∀ (x y : Value), ((events.map (· ++ [x])).map (rowOf (exprsOf w.env [] (Merge.cols (n + 1))))).map (· ++ [y]) = events.map (· ++ [x, y]) := fun x y => by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun r hr => ?_
    have l : (r ++ [x]).length = n + 1 := by simp [wid r hr]
    simp only [Function.comp]
    rw [Merge.rowOf_cols_take (Nat.le_of_eq l.symm), List.take_of_length_le (Nat.le_of_eq l), List.append_assoc]
    rfl
  have rows := Rel.project_perm (xs := events.map (· ++ [some (.timestamp e), some (.timestamp b)])) h0 fun h1 => by
    obtain ⟨h2, r2⟩ := Rel.variable_rows hB h1
    rw [r2]
    refine ((Rel.project_perm h2 fun h3 => ?_).map (· ++ [some (.timestamp b)])).trans (.of_eq (all (some (.timestamp e)) _))
    rw [(Rel.variable_rows hN h3).2]
    exact (Rel.scan_rows hs).map _
  rw [show (sourcePlan n T src N B) = .filter _ _ from rfl, r0]
  refine (rows.filter _).trans (.of_eq ?_)
  have same : (events.map (· ++ [some (.timestamp e), some (.timestamp b)])).map (rowOf (exprsOf w.env [] (Merge.cols (n + 2)))) =
      events.map (· ++ [some (.timestamp e), some (.timestamp b)]) := by
    rw [List.map_map]
    refine List.map_congr_left fun r hr => ?_
    have l : (r ++ [some (Datum.timestamp e), some (.timestamp b)]).length = n + 2 := by simp [wid r hr]
    simp only [Function.comp]
    rw [Merge.rowOf_cols_take (Nat.le_of_eq l.symm), List.take_of_length_le (Nat.le_of_eq l)]
  rw [show (Row.full [] : Cells) = [] from rfl, same, List.filter_map]
  refine congrArg (List.map _) (List.filter_congr fun r hr => ?_)
  obtain ⟨v, e1, e2⟩ := ht r hr
  have l := wid r hr
  have key : T.eval w.env [] (Row.full (r ++ [some (Datum.timestamp e), some (.timestamp b)])) = .pure v := by
    rw [show Row.full (r ++ [some (Datum.timestamp e), some (.timestamp b)]) = Row.full r ++ Row.full [some (.timestamp e), some (.timestamp b)] from List.map_append, ← e1]
    exact Expr.eval_left _ _ _ _ _ (by rw [show (Row.full r).length = n by simp [Row.full, l]]; exact hT)
  rw [Function.comp, window_isTrue (b := b) (e := e) key e2 (by simp [Row.full, ← l]) (by simp [Row.full, ← l]), e1]
  rfl

/-- 題名: バッチの行から選んだ列は、時刻がバッチの中にある元データの行の、その列である

dbt puts the filter into a subquery, `SELECT es FROM (SELECT * FROM src WHERE …)`; `es` reads columns of the source only. -/
theorem select_rows {n : Nat} {T : Expr} {src N B : String} {events : Table} {b e : Int} {es : List Expr}
    (hs : db src = some events)
    (hN : db N = some [[some (.timestamp e)]]) (hB : db B = some [[some (.timestamp b)]]) (wid : ∀ r ∈ events, r.length = n)
    (ht : ∀ r ∈ events, ∃ v : Value, T.eval w.env [] r.full = .pure v ∧ v.HasType .timestamp) (hT : T.colsAll (· < n) = true)
    (h : ((Rel.project es (.project (Merge.cols n) (sourcePlan n T src N B))).den w db ch s (Row.full [])).errs = []) :
    ((Rel.project es (.project (Merge.cols n) (sourcePlan n T src N B))).den w db ch s (Row.full [])).rows.Perm
      ((events.filter fun r => inWindow b e (T.eval w.env [] r.full).val).map (rowOf (exprsOf w.env [] es))) := by
  refine (Rel.project_perm h fun h => Rel.project_perm h fun h => source_rows hs hN hB wid ht hT h).trans (.of_eq ?_)
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun r hr => congrArg (rowOf (exprsOf w.env [] es)) ?_
  have l := wid r (List.mem_filter.1 hr).1
  subst l
  refine List.ext_getElem? fun i => ?_
  simp only [rowOf, exprsOf, Merge.cols, List.map_map, List.getElem?_map]
  by_cases hi : i < r.length
  · simp [hi, Expr.eval, cellAt, Row.full, List.getElem?_append_left]; rfl
  · simp [hi]

/-- 題名: バッチの行から列を選ぶ問い合わせは、失敗しない

The start and the end of the batch are variables of one row each, so reading them cannot fail.

変数:
* `T` — 時刻の列、または時刻を計算する式。失敗しない
* `es` — 選ぶ列。どれも失敗しない -/
theorem select_risks {D : Decls} {n : Nat} {T : Expr} {src N B : String} {b e : Value} {es : List Expr} {c : Cells}
    (hN : db N = some [[e]]) (hB : db B = some [[b]]) (h : (T.static && es.all (·.static)) = true := by decide) :
    (Rel.project es (.project (Merge.cols n) (sourcePlan n T src N B))).Risks D w db ch s c := by
  obtain ⟨hT, he⟩ := Bool.and_eq_true_iff.1 h
  exact ⟨⟨⟨⟨Rel.variable_risks hB ⟨Rel.variable_risks hN trivial, exprsSafe_static Merge.cols_static⟩, exprsSafe_static Merge.cols_static⟩,
    exprsSafe_static (by simp only [List.all_cons, List.all_nil, Expr.static, Expr.staticAll, hT]; rfl)⟩, exprsSafe_static Merge.cols_static⟩, exprsSafe_static he⟩

/-- 題名: バッチを決める 3 つのテーブルは失敗せず、残りのノードについては、どのバッチが選ばれた場合についても示せばよい

The three tables are the same for every microbatch model. What comes after them sees the start `b` and the end `e`; every other table is as before.

変数:
* `H`、`B`、`N` — 任意の時間、バッチの始まり、バッチの終わりのテーブル
* `next` — 残りのノードについて示すこと。`db'` は、3 つのテーブルを作った後のデータベース -/
theorem window_steps {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {H B N : String} {q₁ q₂ q₃ : Rel} {rest : Closure}
    {db : Database} (p : TimePart) (hp : p ∈ sizes)
    (next : ∀ (b e : Int) (db' : Database), IsStart p b → (e = b ∨ e = Batch.next p b) → db' B = some [[some (.timestamp b)]] →
      db' N = some [[some (.timestamp e)]] → (∀ m, m ≠ H → m ≠ B → m ≠ N → db' m = db m) →
      Closure.StoredSteps E inv (((D.set H [.int64]).set B [.timestamp]).set N [.timestamp]) views rest db')
    (hBN : B ≠ N := by decide)
    (h₁ : (views.plan q₁).push [] = hourPlan := by rfl)
    (h₂ : (views.plan q₂).push [] = startPlan p H := by rfl)
    (h₃ : (views.plan q₃).push [] = endPlan p B := by rfl) :
    Closure.StoredSteps E inv D views ((H, .table q₁ [.int64]) :: (B, .table q₂ [.timestamp]) :: (N, .table q₃ [.timestamp]) :: rest) db := by
  have hp' : p.truncTotal = true := by
    simp only [sizes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> rfl
  refine Closure.StoredSteps.plain hourPlan (fun ch => ⟨hour_risks, fun he t ht => ?_⟩) rfl h₁
  obtain ⟨v, hv, r1⟩ := hour_rows he
  obtain rfl := List.perm_singleton.1 (r1 ▸ ht).symm
  have hH : (db.set H [[v]]) H = some [[v]] := by simp [Database.set]
  refine Closure.StoredSteps.plain (startPlan p H) (fun ch => ⟨(start_step hp' hv hH).1, fun he t ht => ?_⟩) rfl h₂
  obtain ⟨b, hb, r2⟩ := (start_step (D := D) hp' hv hH).2 he
  obtain rfl := List.perm_singleton.1 (r2 ▸ ht).symm
  have hB : ((db.set H [[v]]).set B [[some (.timestamp b)]]) B = some [[some (.timestamp b)]] := by simp [Database.set]
  refine Closure.StoredSteps.plain (endPlan p B) (fun ch => ⟨(end_step hp hb hB).1, fun he t ht => ?_⟩) rfl h₃
  obtain ⟨e, h, r3⟩ := (end_step (D := D) hp hb hB).2 he
  obtain rfl := List.perm_singleton.1 (r3 ▸ ht).symm
  exact next b e _ hb h (by simp [Database.set, hBN]) (by simp [Database.set]) fun m h1 h2 h3 => by simp [Database.set, h1, h2, h3]

end

end Batch

end Flowtract.GoogleSql.Core
