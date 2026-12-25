import Flowtract.GoogleSql.Core.Exact
import Flowtract.GoogleSql.Core.Paths
import Flowtract.GoogleSql.Core.Tables

/-!
# Flowtract.GoogleSql.Core.ClockUse — which pipelines use the current time, and what the premise about it gives

CURRENT_DATE, CURRENT_DATETIME, CURRENT_TIME and CURRENT_TIMESTAMP read the clock of the run. Dates of the model reach from the year 1 to the
year 9999, and in the year 1 "two days ago" is an error. No run takes place then, so Flowtract states itself, as a premise that is shown,
that the run happens in a wide range of years (`Clock.InService`).

* `Closure.readsClock` — whether the premise applies: some plan calls a function that reads the clock (`Fn.readsClock`). Every other function
  gives the same result at every moment (`Fn.app_env`), so nothing that depends on the clock is missed: `Closure.run_in_service`.
* `Stages.clocked` — the same for a pipeline with several cases: the statements that read the clock, with the nodes they belong to.
* `Stages.order` — which of these statements begin before which: the statements of a node follow each other, and a node begins after the
  nodes it reads (`Stages.order_sound`). `MomentsFit` is the premise with both parts.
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
  | vs, (n, .result q _) :: rest => own vs n [(n, q)] ++ go vs rest
  | vs, (n, .cached q _) :: rest => own vs n [(refreshOf n, q)] ++ go ((n, vs.plan q) :: vs) rest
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
    | result q cols | cached q cols =>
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

/-! ## The order of the moments -/

/-- A materialized view may be refreshed at any time, so nothing is said about the order of its refresh (`refreshOf`).

意味: ノードの文の、モデルの中での名前。場合ごとに、実行する順の並び。マテリアライズドビューの更新は、いつ行われるか分からないので、挙げない。 -/
def Stage.runs (n : String) : Stage → List (List String)
  | .result .. | .view .. | .cached .. => [[n]]
  | .script s _ => [s.map (·.1)]
  | .update u => [u.create.map (·.1), u.update.map (·.1), (u.refresh.getD []).map (·.1)]

/-- 意味: 後のノードが、このノードの結果として読める名前。 -/
def Stage.gives (n : String) : Stage → List String
  | .result .. | .view .. | .cached .. => [n]
  | .script _ outs => outs.map (·.version)
  | .update _ => [after n]

/-- 意味: ノードの、どれかの文が読むテーブルの名前。 -/
def Stage.reads : Stage → List String
  | .result q d => q.tables ++ d.reads
  | .view q _ | .cached q _ => q.tables
  | .script s _ => s.flatMap (·.2.reads)
  | .update u => (u.create ++ u.update ++ u.refresh.getD []).flatMap (·.2.reads)

namespace Stages

/-- 意味: 文の並び `xs` のうち `marked` にあるものについて、直前に始まるものとの組の一覧と、並びの後で、最も後に始まったもの。`now` は、並び
の前に、最も後に始まったもの。 -/
def order.chain (marked : List String) : List String → List String → List (String × String) × List String
  | now, [] => ([], now)
  | now, x :: xs =>
    if x ∈ marked then (now.map (·, x) ++ (chain marked [x] xs).1, (chain marked [x] xs).2) else chain marked now xs

/-- 意味: `past` は、これまでのノードの結果ごとの、それより前に始まる文のうち最も後のもの。 -/
def order.go (marked : List String) : List (String × List String) → Stages → List (String × String)
  | _, [] => []
  | past, (n, x) :: rest =>
    let now := (x.reads.flatMap fun t => (past.lookup t).getD []).eraseDups
    let runs := (x.runs n).map (chain marked now)
    runs.flatMap (·.1) ++ go marked ((x.gives n).map (·, (runs.flatMap (·.2)).eraseDups) ++ past) rest

/-- **Which of the marked statements begin before which.**

意味: 文の名前の組の一覧。どの組でも、前のものは、後のものより後には始まらない。1 つのノードの文は順に始まり、ノードは、読むノードの
どの文よりも前には始まらない。ほかの組をたどって分かる組は、一覧に入れない。 -/
def order (marked : List String) (es : Stages) : List (String × String) := (order.go marked [] es).eraseDups

/-- 意味: ノード `y` が、ノード `x` の結果を読むこと。 -/
def ReadsFrom (es : Stages) (y x : String × Stage) : Prop := x ∈ es ∧ y ∈ es ∧ ∃ t ∈ y.2.reads, t ∈ x.2.gives x.1

/-- 意味: 文 `a` が、文 `b` より先に進むこと。同じノードの同じ場合の、前の文であるか、`b` のノードが、直接または間接に読むノードの文である。 -/
def GoesAhead (es : Stages) (a b : String) : Prop :=
  (∃ y ∈ es, ∃ s ∈ y.2.runs y.1, [a, b].Sublist s) ∨
    ∃ x y, Relation.TransGen es.ReadsFrom y x ∧ (∃ s ∈ x.2.runs x.1, a ∈ s) ∧ ∃ s ∈ y.2.runs y.1, b ∈ s

private theorem chain_spec (marked : List String) : ∀ xs now,
    (∀ z ∈ (order.chain marked now xs).1, (z.1 ∈ now ∧ z.2 ∈ xs) ∨ [z.1, z.2].Sublist xs) ∧
      ∀ a ∈ (order.chain marked now xs).2, a ∈ now ∨ a ∈ xs
  | [], now => ⟨nofun, fun _ h => .inl h⟩
  | x :: xs, now => by
    unfold order.chain
    split
    · obtain ⟨h1, h2⟩ := chain_spec marked xs [x]
      refine ⟨fun z hz => ?_, fun a ha => .inr ?_⟩
      · rcases List.mem_append.1 hz with hz | hz
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
          exact .inl ⟨ha, .head _⟩
        · rcases h1 z hz with ⟨h, h'⟩ | h
          · rw [List.mem_singleton.1 h]
            exact .inr ((List.singleton_sublist.2 h').cons_cons x)
          · exact .inr (h.cons x)
      · rcases h2 a ha with h | h
        · rw [List.mem_singleton.1 h]; exact .head _
        · exact .tail _ h
    · obtain ⟨h1, h2⟩ := chain_spec marked xs now
      exact ⟨fun z hz => (h1 z hz).imp (fun h => ⟨h.1, .tail _ h.2⟩) (·.cons x), fun a ha => (h2 a ha).imp_right (.tail _)⟩

/-- What is kept of the nodes before: a statement kept for a result is one of the node that gives it, or of a node that one reads. -/
private def Kept (es : Stages) (past : List (String × List String)) : Prop :=
  ∀ z ∈ past, ∀ a ∈ z.2, ∃ x ∈ es, z.1 ∈ x.2.gives x.1 ∧
    ∃ y, (y = x ∨ Relation.TransGen es.ReadsFrom x y) ∧ ∃ s ∈ y.2.runs y.1, a ∈ s

private theorem lookup_mem {β : Type} {k : String} {v : β} : ∀ {l : List (String × β)}, l.lookup k = some v → (k, v) ∈ l
  | (k', v') :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; rw [eq_of_beq e]; exact .head _
    · exact .tail _ (lookup_mem h)

private theorem order_go (marked : List String) (es : Stages) : ∀ rest past, (∀ x ∈ rest, x ∈ es) → Kept es past →
    ∀ z ∈ order.go marked past rest, es.GoesAhead z.1 z.2
  | [], _, _, _, _, h => nomatch h
  | (n, x) :: rest, past, hin, hk, z, hz => by
    have hx := hin _ (.head _)
    have before : ∀ a ∈ (x.reads.flatMap fun t => (past.lookup t).getD []).eraseDups,
        ∃ y, Relation.TransGen es.ReadsFrom (n, x) y ∧ ∃ s ∈ y.2.runs y.1, a ∈ s := by
      intro a ha
      obtain ⟨t, ht, ha⟩ := List.mem_flatMap.1 (List.mem_eraseDups.1 ha)
      cases hl : past.lookup t with
      | none => rw [hl] at ha; cases ha
      | some l =>
        rw [hl] at ha
        obtain ⟨w, hw, hg, y, hy, hs⟩ := hk _ (lookup_mem hl) a ha
        have step : es.ReadsFrom (n, x) w := ⟨hw, hx, t, ht, hg⟩
        rcases hy with rfl | hy
        · exact ⟨_, .single step, hs⟩
        · exact ⟨y, .trans (.single step) hy, hs⟩
    rcases List.mem_append.1 hz with hz | hz
    · obtain ⟨r, hr, hz⟩ := List.mem_flatMap.1 hz
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
      rcases (chain_spec marked s _).1 z hz with ⟨h1, h2⟩ | h
      · obtain ⟨y, hy, ha⟩ := before _ h1
        exact .inr ⟨y, (n, x), hy, ha, s, hs, h2⟩
      · exact .inl ⟨(n, x), hx, s, hs, h⟩
    · refine order_go marked es rest _ (fun y hy => hin y (.tail _ hy)) (fun w hw a ha => ?_) z hz
      rcases List.mem_append.1 hw with hw | hw
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hw
        refine ⟨(n, x), hx, hg, ?_⟩
        obtain ⟨r, hr, ha⟩ := List.mem_flatMap.1 (List.mem_eraseDups.1 ha)
        obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
        rcases (chain_spec marked s _).2 a ha with h | h
        · obtain ⟨y, hy, ha⟩ := before a h
          exact ⟨y, .inr hy, ha⟩
        · exact ⟨(n, x), .inl rfl, s, hs, h⟩
      · exact hk w hw a ha

/-- 題名: 時点の順についての前提は、同じノードの前後の文と、読む側と読まれる側のノードの文についてだけ述べる

**No pair is listed that the run does not put in this order.** Nodes that do not depend on each other may run at the same time, and nothing is
said about them.

変数:
* `marked` — 時点が問題になる文の名前。例: `mart.sales@after`
* `es` — パイプラインのノード
* `z` — 一覧の組。例: `staging.orders` の文と `mart.sales@after` -/
theorem order_sound (marked : List String) (es : Stages) : ∀ z ∈ es.order marked, es.GoesAhead z.1 z.2 :=
  fun z hz => order_go marked es es [] (fun _ h => h) nofun z (List.mem_eraseDups.1 hz)

end Stages

/-- **The premise about the moments of the run, in full**: the one definition the goals, the listed premise and the check of counterexamples use.

意味: 世界 `E` で、文 `clocks` のどれを始める時点も、UTC で 2000-01-01 以後、2100-01-01 より前であり、組 `order` のどれについても、前の文を始める
時点が、後の文を始める時点より後でないこと。入力データの中の日付や時刻については、何も述べない。 -/
structure MomentsFit (clocks : List String) (order : List (String × String)) (E : RunWorld) : Prop where
  inService : ∀ n ∈ clocks, (E.day n).InService
  ordered : ∀ x ∈ order, (E.day x.1).now ≤ (E.day x.2).now

instance {clocks : List String} {order : List (String × String)} {E : RunWorld} : Decidable (MomentsFit clocks order E) :=
  decidable_of_iff (_ ∧ _) ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem MomentsFit.same {clocks : List String} {order : List (String × String)} {E E' : RunWorld} (h : MomentsFit clocks order E)
    (he : ∀ n, E'.day n = E.day n) : MomentsFit clocks order E' :=
  ⟨fun n hn => by rw [he]; exact h.1 n hn, fun x hx => by rw [he, he]; exact h.2 x hx⟩

/-- 題名: 実行の順に並ぶ文は、後のものほど、早くは始まらない

The list `order` holds only neighbours. This gives the order of two statements that are further apart, by the statements between them.

変数:
* `h` — 時点についての前提。証明目標では、前提の最後の部分
* `a`、`b` — 前の文と後の文。例: スナップショットの差分を求める文と、最終テーブルを作る文
* `via` — その間の文。隣どうしなら空 -/
theorem MomentsFit.before {clocks : List String} {order : List (String × String)} {E : RunWorld} (h : MomentsFit clocks order E) (a b : String) :
    ∀ (via : List String := []) (_ : ((a :: via).zip (via ++ [b])).all (order.contains ·) = true := by decide), (E.day a).now ≤ (E.day b).now
  | [], hp => h.ordered (a, b) (by simpa using hp)
  | c :: via, hp => by
    simp only [List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, List.contains_iff_mem] at hp
    exact Int.le_trans (h.ordered (a, c) hp.1) (MomentsFit.before h c b via hp.2)

theorem momentsFit_nil {E : RunWorld} : MomentsFit [] [] E := ⟨nofun, nofun⟩

/-- 題名: どの文も同じ時点に始まる実行は、その時点が前提の範囲にあれば、時点についての前提を満たす

So the order of the moments never contradicts the range. -/
theorem MomentsFit.of_const {clocks : List String} {order : List (String × String)} {E : RunWorld} {c : Clock} (hc : c.InService)
    (h : ∀ n, E.day n = c) : MomentsFit clocks order E :=
  ⟨fun n _ => by rw [h]; exact hc, fun x _ => by rw [h, h]; exact Int.le_refl _⟩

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

/-- 題名: 前提の範囲の時点では、`DATE_SUB(CURRENT_DATE(), INTERVAL n DAY)` は、離れすぎない限り失敗せず、その日数だけ前の日付になる

変数:
* `n` — 日数。例: 7 -/
theorem Clock.InService.subDays (h : c.InService) {env : Env} {n : Int} (hn : -700000 ≤ n ∧ n ≤ 700000) :
    Fn.app env (.lib (.time (.unshift .day))) [some (.date c.today), some (.int n)] = .ok (some (.date (c.today - n))) := by
  have := h.today
  refine (Checked.on_eq (f := TimeFn.unshift .day) (ts := [.date, .int64]) (u := .date) (ds := [.date c.today, .int n]) (by decide)
    ⟨show dateMin ≤ c.today ∧ c.today ≤ dateMax by simp only [dateMin, dateMax]; omega, show InInt64 n by simp only [InInt64, int64Min, int64Max]; omega, trivial⟩).trans ?_
  exact ite_eq_left (show dateMin ≤ c.today + -n ∧ c.today + -n ≤ dateMax by simp only [dateMin, dateMax]; omega)

/-- 題名: 前提の範囲の時点では、`DATE_ADD(CURRENT_DATE(), INTERVAL n DAY)` は、離れすぎない限り失敗せず、その日数だけ後の日付になる -/
theorem Clock.InService.addDays (h : c.InService) {env : Env} {n : Int} (hn : -700000 ≤ n ∧ n ≤ 700000) :
    Fn.app env (.lib (.time (.shift .day))) [some (.date c.today), some (.int n)] = .ok (some (.date (c.today + n))) := by
  have := h.today
  refine (Checked.on_eq (f := TimeFn.shift .day) (ts := [.date, .int64]) (u := .date) (ds := [.date c.today, .int n]) (by decide)
    ⟨show dateMin ≤ c.today ∧ c.today ≤ dateMax by simp only [dateMin, dateMax]; omega, show InInt64 n by simp only [InInt64, int64Min, int64Max]; omega, trivial⟩).trans ?_
  exact ite_eq_left (show dateMin ≤ c.today + n ∧ c.today + n ≤ dateMax by simp only [dateMin, dateMax]; omega)

/-- 題名: 前提の範囲の時点では、`TIMESTAMP_ADD(CURRENT_TIMESTAMP(), INTERVAL n …)` は、離れすぎない限り失敗せず、その分だけ後の時刻になる -/
theorem Clock.InService.add (h : c.InService) {env : Env} {p : TimePart} {n : Int}
    (hn : -(700000 * dayMicros) ≤ n * p.micros ∧ n * p.micros ≤ 700000 * dayMicros) (hi : InInt64 n := by decide)
    (hs : Checked.sig (TimeFn.shift p) [.timestamp, .int64] = some .timestamp := by decide) :
    Fn.app env (.lib (.time (.shift p))) [some (.timestamp c.now), some (.int n)] = .ok (some (.timestamp (c.now + n * p.micros))) :=
  (Checked.on_eq (ds := [.timestamp c.now, .int n]) hs ⟨c.now_ok, hi, trivial⟩).trans (ite_eq_left (h.near hn))

example (h : c.InService) (env : Env) : Fn.app env (.lib (.time (.unshift .day))) [some (.timestamp c.now), some (.int 2)] =
    .ok (some (.timestamp (c.now - 2 * dayMicros))) := h.sub (by decide)

/-- 題名: 範囲の端から離れた時刻では、名前の確かなタイムゾーンでの日付への変換は失敗しない

端に近い時刻では、タイムゾーンの差で日付が範囲を出ることがあり、失敗しうる。テーブルの列については、この範囲を前提に書く。

変数:
* `lo`、`hi` — 時刻が、およそ 2 年 2 月から 9999 年 12 月 30 日までであること。1970-01-01 からのマイクロ秒で表す
* `hz` — `z` がタイムゾーンの名前であること。具体的な名前なら `by decide +kernel` -/
theorem Fn.dateAt_ok {env : Env} {t : Int} {z : String} (lo : -62101036800000000 ≤ t) (hi : t ≤ 253402214399999999) (hz : isZone z = true) :
    ∃ v, Fn.app env (.builtin (.time .dateAt)) [some (.timestamp t), some (.str z)] = .ok v := by
  have ht : Row.Typed [some (.timestamp t), some (.str z)] [.timestamp, .string] :=
    ⟨show timestampMin ≤ t ∧ t ≤ timestampMax by simp only [timestampMin, timestampMax, dateMin, dateMax]; omega, trivial, trivial⟩
  have hn : inner t = true := decide_eq_true (by simp only [timestampMin, timestampMax, dateMin, dateMax, dayMicros]; omega)
  have hf : (BuiltinFn.time .dateAt).entry.fails [some (.timestamp t), some (.str z)] = false := by
    show (!(isZone z && inner t) && _) = false
    rw [hz, hn]; rfl
  exact (env.fns.value_allowed (f := .time .dateAt) (u := .date) (by decide) ht).succeeds hf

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
    show (!(isZone z && inner c.now) && _) = false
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
