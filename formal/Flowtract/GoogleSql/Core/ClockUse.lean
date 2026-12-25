import Flowtract.GoogleSql.Core.Exact
import Flowtract.GoogleSql.Core.Paths

/-!
# Flowtract.GoogleSql.Core.ClockUse — which pipelines use the current time, and what the premise about it gives

CURRENT_DATE, CURRENT_DATETIME, CURRENT_TIME and CURRENT_TIMESTAMP read the clock of the run. Dates of the model reach from the year 1 to the
year 9999, and in the year 1 "two days ago" is an error. No run takes place then, so Flowtract states itself, as a premise that is shown,
that the run happens in a wide range of years (`Clock.InService`).

* `Closure.readsClock` — whether the premise applies: some plan calls a function that reads the clock (`Fn.readsClock`). Every other function
  gives the same result at every moment (`Fn.app_env`), so nothing that depends on the clock is missed: `Closure.run_in_service`.
* `Stages.clocked` — the same for a pipeline with several cases: the statements that read the clock, with the nodes they belong to.
* The rest is for authors: under the premise, a date or a time near the current one is in the range of its type.
-/

namespace Flowtract.GoogleSql.Core

namespace Closure

/-- 意味: 対象を作るために評価するどれかの計画が、現在の日付か時刻を求めること。ビューの問い合わせは、読む側の計画に入れて調べる。 -/
def readsClock (nodes : Closure) (target : String) : Bool := !plans (fun q => !q.uses Fn.readsClock) nodes target

/-- 題名: 現在の日付や時刻を求めないパイプラインの実行は、前提の範囲の時点での実行と、結果もエラーも同じである

**The premise takes no run away from a pipeline that does not use the current time**: its run is the run of the same world at a moment of the
range.

変数:
* `nodes`、`target` — パイプラインのノードの並びと、対象の名前
* `E` — 実行の時点と、外部の処理の答え。例: 1970-01-01 の実行 -/
theorem run_in_service {nodes : Closure} {target : String} (h : readsClock nodes target = false) (E : RunWorld) (st : Nat → Step) (db : Database) :
    run { E with day := fun _ => .sample } nodes target st db = run E nodes target st db :=
  run_uses (E := { E with day := fun _ => .sample }) (E' := E) (p := Fn.readsClock) (by simpa [readsClock] using h) (fun _ _ hf => Fn.app_env (.inl hf) (.inr rfl)) rfl st db

end Closure

namespace Stages

/-- 意味: 現在の日付か時刻を求める、書き込みを行う文。属するノードと、モデルの中での文の名前の組。ビューの中の文は、それを読むノードのもの
になる。どの場合の文も数える。 -/
def clocked.go : Views → Stages → List (String × String)
  | _, [] => []
  | vs, (n, .view q _) :: rest => go ((n, vs.plan q) :: vs) rest
  | vs, (n, .table q _) :: rest => own vs n [(n, q)] ++ go vs rest
  | vs, (n, .script s _) :: rest => own vs n (s.map fun x => (x.1, x.2.rel)) ++ go vs rest
  | vs, (n, .update u) :: rest => own vs n ((u.create ++ u.update ++ u.refresh.getD []).map fun x => (x.1, x.2.rel)) ++ go vs rest
where own (vs : Views) (n : String) (qs : List (String × Rel)) : List (String × String) :=
  (qs.filter fun x => ((vs.plan x.2).push []).uses Fn.readsClock).map fun x => (n, x.1)

/-- 意味: 現在の日付か時刻を求める文の一覧。属するノードと、文の名前の組。1 つも無ければ、時点についての前提は要らない。閉包が論理ビュー
だけなら、対象のビューの計画だけを調べる。 -/
def clocked (es : Stages) (target : String) : List (String × String) :=
  if es.states = [] ∧ (es.closure fun _ => ⟨true, false⟩).all (·.2.isView) = true then
    if Closure.readsClock (es.closure fun _ => ⟨true, false⟩) target then [(target, target)] else []
  else (clocked.go [] es).eraseDups

private theorem own_nil {vs : Views} {n : String} {qs : List (String × Rel)} (h : clocked.go.own vs n qs = []) :
    ∀ q ∈ qs.map (·.2), ((vs.plan q).push []).uses Fn.readsClock = false := by
  intro q hq
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
  have := List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1 h) x hx
  simpa using this

private theorem segment_plans (vs : Views) (rest : Closure) : ∀ s : Segment,
    (∀ q ∈ s.map (·.2.rel), ((vs.plan q).push []).uses Fn.readsClock = false) →
    Closure.eachPlan (fun q => !q.uses Fn.readsClock) vs rest = true → Closure.eachPlan (fun q => !q.uses Fn.readsClock) vs (s.closure ++ rest) = true
  | [], _, h => h
  | x :: s, hs, h => by
    simp only [List.map_cons, List.mem_cons, forall_eq_or_imp] at hs
    have := segment_plans vs rest s hs.2 h
    simp only [Segment.closure, Made.node, List.map_cons, List.cons_append, Closure.eachPlan, Bool.and_eq_true, Bool.not_eq_true'] at this ⊢
    exact ⟨hs.1, this⟩

private theorem clocked_closure {p : String → Branch} : ∀ (es : Stages) (vs : Views), clocked.go vs es = [] →
    Closure.eachPlan (fun q => !q.uses Fn.readsClock) vs (es.closure p) = true
  | [], _, _ => rfl
  | (n, x) :: rest, vs, h => by
    have ih := clocked_closure (p := p) rest
    rw [closure_cons]
    cases x with
    | view q cols => exact ih _ h
    | table q cols =>
      obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.1 h
      simp only [Stage.closure, List.cons_append, List.nil_append, Closure.eachPlan, Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨own_nil h1 q (.head _), ih _ h2⟩
    | script s outs =>
      obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.1 h
      exact segment_plans vs _ s (fun q hq => own_nil h1 q (by simpa [Function.comp_def] using hq)) (ih _ h2)
    | update u =>
      obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.1 h
      refine segment_plans vs _ (u.segment (p n)) (fun q hq => own_nil h1 q ?_) (ih _ h2)
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hq
      refine List.mem_map.2 ⟨(y.1, y.2.rel), List.mem_map.2 ⟨y, ?_, rfl⟩, rfl⟩
      simp only [List.mem_append]
      rcases u.segment_cases (p n) with e | ⟨-, e⟩ | ⟨s, hs, e⟩ <;> rw [e] at hy
      · exact .inl (.inl hy)
      · exact .inl (.inr hy)
      · exact .inr (by simpa [hs] using hy)

/-- 題名: 現在の日付や時刻を求める文が一覧に無ければ、どの場合の実行も、それを求めない

変数:
* `es` — パイプラインのノード
* `t` — ある場合に評価する対象。例: `mart.sales` の、実行の後のテーブル
* `t'` — パイプラインの対象の名前。例: `mart.sales` -/
theorem unclocked {D : Decls} {es : Stages} {p : String → Branch} (h : WellTyped D es) (t t' : String) (ht : es.states = [] → t = t')
    (hn : es.clocked t' = []) : Closure.readsClock (es.closure p) t = false := by
  unfold clocked at hn
  split at hn
  · rename_i he
    rw [closure_const he.1 p fun _ => ⟨true, false⟩, ht he.1]
    split at hn
    · cases hn
    · rename_i hc; simpa using hc
  · rename_i he
    have hv : (es.closure p).all (·.2.isView) = false := by
      by_cases hs : es.states = []
      · rw [closure_const hs p fun _ => ⟨true, false⟩]
        simpa [hs] using he
      · exact closure_not_views h hs
    simp only [Closure.readsClock, Closure.plans, hv, Bool.false_eq_true, ↓reduceIte, clocked_closure es [] (List.eq_nil_iff_forall_not_mem.2 fun x hx => by have := List.mem_eraseDups.2 hx; rw [hn] at this; cases this), Bool.not_true]

end Stages

/-! ## What an author uses -/

section
variable {c : Clock}

example : (civil 10957, civil 47481) = ((2000, 1, 1), (2099, 12, 31)) := by decide

/-- 題名: 前提の範囲の時点では、CURRENT_DATE の値は 2000-01-01 から 2099-12-31 までにある -/
theorem Clock.InService.today (h : c.InService) : 10957 ≤ c.today ∧ c.today ≤ 47481 := by
  simp only [Clock.InService, serviceStart, serviceEnd, Clock.today, dayMicros] at *; omega

/-- 題名: 前提の範囲の時点から 700,000 日以内だけ離れた時刻は、TIMESTAMP の範囲にある -/
theorem Clock.InService.near (h : c.InService) {d : Int} (hd : -(700000 * dayMicros) ≤ d ∧ d ≤ 700000 * dayMicros) :
    timestampMin ≤ c.now + d ∧ c.now + d ≤ timestampMax := by
  simp only [Clock.InService, serviceStart, serviceEnd, timestampMin, timestampMax, dateMin, dateMax, dayMicros] at *; omega

/-- 題名: 前提の範囲の時点では、`TIMESTAMP_SUB(CURRENT_TIMESTAMP(), INTERVAL n …)` は、離れすぎない限り失敗せず、その分だけ前の時刻になる

変数:
* `c` — 実行の時点
* `p` — 時間の単位。例: DAY
* `n` — 単位の数。例: 2
* `env` — 関数の値を決める環境 -/
theorem Clock.InService.sub (h : c.InService) {env : Env} {p : TimePart} {n : Int}
    (hn : -(700000 * dayMicros) ≤ n * p.micros ∧ n * p.micros ≤ 700000 * dayMicros) (hi : InInt64 n := by decide)
    (hs : Checked.sig (TimeFn.unshift p) [.timestamp, .int64] = some .timestamp := by decide) :
    Fn.app env (.lib (.time (.unshift p))) [some (.timestamp c.now), some (.int n)] = .ok (some (.timestamp (c.now - n * p.micros))) := by
  have := h.near (d := -(n * p.micros)) (by omega)
  refine (Checked.on_eq (ds := [.timestamp c.now, .int n]) hs ⟨c.now_ok, hi, trivial⟩).trans ?_
  exact ite_eq_left (show timestampMin ≤ c.now - n * p.micros ∧ c.now - n * p.micros ≤ timestampMax by omega)

/-- 題名: 前提の範囲の時点では、`TIMESTAMP_ADD(CURRENT_TIMESTAMP(), INTERVAL n …)` は、離れすぎない限り失敗せず、その分だけ後の時刻になる -/
theorem Clock.InService.add (h : c.InService) {env : Env} {p : TimePart} {n : Int}
    (hn : -(700000 * dayMicros) ≤ n * p.micros ∧ n * p.micros ≤ 700000 * dayMicros) (hi : InInt64 n := by decide)
    (hs : Checked.sig (TimeFn.shift p) [.timestamp, .int64] = some .timestamp := by decide) :
    Fn.app env (.lib (.time (.shift p))) [some (.timestamp c.now), some (.int n)] = .ok (some (.timestamp (c.now + n * p.micros))) :=
  (Checked.on_eq (ds := [.timestamp c.now, .int n]) hs ⟨c.now_ok, hi, trivial⟩).trans (ite_eq_left (h.near hn))

example (h : c.InService) (env : Env) : Fn.app env (.lib (.time (.unshift .day))) [some (.timestamp c.now), some (.int 2)] =
    .ok (some (.timestamp (c.now - 2 * dayMicros))) := h.sub (by decide)

/-- 題名: 前提の範囲の時点では、別のタイムゾーンでの CURRENT_DATE は失敗せず、1999-12-31 から 2100-01-01 までの日付になる

タイムゾーンの日付は、UTC の日付と、前か後に 1 日ずれうる。タイムゾーンの名前が確かなものであることは要る。

変数:
* `z` — タイムゾーンの名前。例: `Asia/Tokyo` -/
theorem Clock.InService.dateAt (h : c.InService) {env : Env} {z : String} (hz : isZone z = true) :
    ∃ d, Fn.app env (.builtin (.time .dateAt)) [some (.timestamp c.now), some (.str z)] = .ok (some (.date d)) ∧ 10956 ≤ d ∧ d ≤ 47482 := by
  have ht : Row.Typed [some (.timestamp c.now), some (.str z)] [.timestamp, .string] := ⟨c.now_ok, trivial, trivial⟩
  have ha := env.fns.value_allowed (f := .time .dateAt) (u := .date) (by decide) ht
  have hi : inner c.now = true := decide_eq_true (by
    simp only [Clock.InService, serviceStart, serviceEnd, timestampMin, timestampMax, dateMin, dateMax, dayMicros] at *; omega)
  have hf : (BuiltinFn.time .dateAt).entry.fails [some (.timestamp c.now), some (.str z)] = false := by
    show (!(isZone z && inner c.now)) = false
    rw [hz, hi]; rfl
  obtain ⟨v, hv⟩ := ha.succeeds hf
  refine (show Fn.app env (.builtin (.time .dateAt)) _ = _ from hv) ▸ ?_
  rw [hv] at ha
  match v, ha with
  | none, ha => simp [BuiltinFn.entry, Partly.entry, TimeFact.entry, Entry.Allows] at ha
  | some d, ⟨_, h1, h2⟩ =>
    cases d with
    | date d =>
      refine ⟨d, rfl, ?_⟩
      have h2 : c.now / dayMicros - 1 ≤ d ∧ d ≤ c.now / dayMicros + 1 := of_decide_eq_true h2
      have := h.today
      simp only [Clock.today] at this
      omega
    | _ => exact absurd h1 (by simp [BuiltinFn.entry, Partly.entry, TimeFact.entry, TimeFact.result, Datum.HasType])

end

end Flowtract.GoogleSql.Core
