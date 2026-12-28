import Flowtract.Verify.EndToEnd

/-!
# Flowtract.Verify.RunMoments — the premise about the moments, for the statements that run

The goals are about every case, so their premise about the moments (`MomentsFit`) lists the statements of all cases: those that create a table and
those that update it. A run executes the statements of one case, and only their moments are something a person can confirm. `RunMomentsFit` speaks about
these alone. `moments_filled` gives the statements that do not run the world of one that does, in the order of the list, and a run does not
notice it: `Closure.run_at` for the model, `Tree.Pipeline.ev_at` for the trees.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 文の一覧 `ran` のどれについても、`E` と `E'` で、実行の環境と外部の処理の答えが同じこと。 -/
def RunWorld.SameAt (E E' : RunWorld) (ran : List String) : Prop := E'.ext = E.ext ∧ ∀ n ∈ ran, E'.env n = E.env n

theorem RunWorld.SameAt.at {E E' : RunWorld} {ran : List String} (h : E.SameAt E' ran) {n : String} (hn : n ∈ ran) : E'.at n = E.at n := by
  simp only [RunWorld.at, h.1, h.2 n hn]

theorem RunWorld.SameAt.day {E E' : RunWorld} {ran : List String} (h : E.SameAt E' ran) {n : String} (hn : n ∈ ran) : E'.day n = E.day n :=
  congrArg Env.toClock (h.2 n hn)

namespace Closure

/-- 意味: 閉包の実行が、時点を読みうる文の名前。ノードの名前と、対象の名前。 -/
def ran (nodes : Closure) (target : String) : List String := target :: nodes.map (·.1)

private theorem runNodes_at {E E' : RunWorld} : ∀ (nodes : Closure) (vs : Views) (st : Nat → Step) (db : Database), (∀ x ∈ nodes, E'.at x.1 = E.at x.1) →
    runNodes E' vs nodes st db = runNodes E vs nodes st db
  | [], _, _, _, _ => rfl
  | (_, .view ..) :: rest, _, _, _, h => runNodes_at rest _ _ _ fun x hx => h x (.tail _ hx)
  | (n, .result ..) :: rest, vs, st, db, h => by
    unfold runNodes
    simp only [h _ (.head _), runNodes_at rest _ _ _ fun x hx => h x (.tail _ hx)]

/-- 題名: 閉包の実行は、その文と対象の、実行の環境と外部の処理の答えだけで決まる

変数:
* `E`、`E'` — 2 つの実行の世界
* `nodes`、`target` — パイプラインのノードの並びと、対象の名前 -/
theorem run_at {E E' : RunWorld} {nodes : Closure} {target : String} (h : E.SameAt E' (ran nodes target)) (st : Nat → Step) (db : Database) :
    run E' nodes target st db = run E nodes target st db := by
  unfold run
  rw [h.at (.head _), runNodes_at nodes [] st db fun x hx => h.at (.tail _ (List.mem_map_of_mem hx))]

end Closure

/-- **The premise about the moments, for the statements of one run.**

意味: 一覧 `clocks` の文のうち、この実行で実行するもの（`ran`）のどれを始める時点も、UTC で 2000-01-01 以後、2100-01-01 より前であり、組 `order` を
たどって `a` が `b` より先に進むと分かる、この実行のどの 2 つの文についても、`a` を始める時点が、`b` を始める時点より後でないこと。実行しない文の時点に
ついては、何も述べない。 -/
structure RunMomentsFit (clocks : List String) (order : List (String × String)) (ran : List String) (E : RunWorld) : Prop where
  inService : ∀ n ∈ clocks, n ∈ ran → (E.day n).InService
  ordered : ∀ a ∈ ran, ∀ b ∈ ran, Relation.TransGen (fun x y => (x, y) ∈ order) a b → (E.day a).now ≤ (E.day b).now

private theorem least {α : Type} (f : α → Int) : ∀ l : List α, l ≠ [] → ∃ a ∈ l, ∀ b ∈ l, f a ≤ f b
  | [], h => absurd rfl h
  | [a], _ => ⟨a, .head _, fun b hb => by rw [List.mem_singleton.1 hb]; exact Int.le_refl _⟩
  | a :: c :: l, _ => by
    obtain ⟨m, hm, h⟩ := least f (c :: l) (by simp)
    by_cases e : f a ≤ f m
    · refine ⟨a, .head _, fun b hb => ?_⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · exact Int.le_refl _
      · exact Int.le_trans e (h b hb)
    · refine ⟨m, .tail _ hm, fun b hb => ?_⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · omega
      · exact h b hb

/-- 題名: この実行の文の時点が前提を満たせば、実行しない文にも、一覧の全体の前提を満たすように時点を与えられる

**Nothing has to be confirmed about a statement that does not run.** Each of them gets the world of a statement that does: the last one that
goes ahead of it, or the first one of all.

変数:
* `clocks`、`order` — 時点が問題になる文の名前と、その順の組。どの場合の文も含む
* `ran` — この実行の文の名前
* `E` — 実行の世界
* `hc` — この実行の文のどれかの時点が問題になること。例: 対象を作る文
* `hin` — `order` の組のどの文も、`clocks` にあること -/
theorem moments_filled {clocks : List String} {order : List (String × String)} {ran : List String} {E : RunWorld} (h : RunMomentsFit clocks order ran E)
    (hc : ∃ n ∈ clocks, n ∈ ran) (hin : ∀ z ∈ order, z.1 ∈ clocks ∧ z.2 ∈ clocks) :
    ∃ E' : RunWorld, E.SameAt E' ran ∧ (∀ n, ∃ m ∈ ran, E'.env n = E.env m) ∧ MomentsFit clocks order E' := by
  classical
  let goes := Relation.TransGen fun x y => (x, y) ∈ order
  let R := ran.filter (· ∈ clocks)
  have mem : ∀ {a}, a ∈ R ↔ a ∈ ran ∧ a ∈ clocks := by simp [R]
  have hR : R ≠ [] := by
    obtain ⟨n, h1, h2⟩ := hc
    exact List.ne_nil_of_mem (mem.2 ⟨h2, h1⟩)
  -- the statement whose world the statement `k` gets
  have pick : ∀ k, ∃ a ∈ R, (goes a k ∨ ∀ b ∈ R, (E.day a).now ≤ (E.day b).now) ∧ ∀ b ∈ R, goes b k → (E.day b).now ≤ (E.day a).now := by
    intro k
    by_cases hk : R.filter (goes · k) = []
    · obtain ⟨a, ha, hm⟩ := least (fun a => (E.day a).now) R hR
      exact ⟨a, ha, .inr hm, fun b hb hg => absurd (List.mem_filter.2 ⟨hb, decide_eq_true hg⟩) (hk ▸ List.not_mem_nil)⟩
    · obtain ⟨a, ha, hm⟩ := least (fun a => -(E.day a).now) _ hk
      obtain ⟨ha, hg⟩ := List.mem_filter.1 ha
      exact ⟨a, ha, .inl (of_decide_eq_true hg), fun b hb hg => by have := hm b (List.mem_filter.2 ⟨hb, decide_eq_true hg⟩); omega⟩
  let of (k : String) : String := if k ∈ ran then k else (pick k).choose
  have of_ran : ∀ {k}, k ∈ ran → of k = k := fun hk => ite_eq_left hk
  have of_not : ∀ {k}, k ∉ ran → of k = (pick k).choose := fun hk => ite_eq_right hk
  let E' : RunWorld := { E with day := fun k => E.day (of k), own := fun k => E.own (of k) }
  have env : ∀ k, E'.env k = E.env (of k) := fun _ => rfl
  refine ⟨E', ⟨rfl, fun n hn => by rw [env, of_ran hn]⟩, fun n => ⟨of n, ?_, env n⟩, fun n hn => ?_, fun z hz => ?_⟩
  · by_cases hr : n ∈ ran
    · rw [of_ran hr]; exact hr
    · rw [of_not hr]; exact (mem.1 (pick n).choose_spec.1).1
  · show (E.day (of n)).InService
    by_cases hr : n ∈ ran
    · rw [of_ran hr]; exact h.inService n hn hr
    · rw [of_not hr]
      have := mem.1 (pick n).choose_spec.1
      exact h.inService _ this.2 this.1
  · show (E.day (of z.1)).now ≤ (E.day (of z.2)).now
    have step : goes z.1 z.2 := .single hz
    -- the statement of the first is one of this run, and goes ahead of the second or begins before all
    have first : of z.1 ∈ R ∧ (goes (of z.1) z.2 ∨ ∀ b ∈ R, (E.day (of z.1)).now ≤ (E.day b).now) := by
      by_cases hr : z.1 ∈ ran
      · rw [of_ran hr]; exact ⟨mem.2 ⟨hr, (hin z hz).1⟩, .inl step⟩
      · rw [of_not hr]
        obtain ⟨h1, h2, -⟩ := (pick z.1).choose_spec
        exact ⟨h1, h2.imp_left fun g => .trans g step⟩
    by_cases hr : z.2 ∈ ran
    · rw [of_ran hr]
      rcases first.2 with g | g
      · exact h.ordered _ (mem.1 first.1).1 _ hr g
      · exact g _ (mem.2 ⟨hr, (hin z hz).2⟩)
    · rw [of_not hr]
      obtain ⟨h1, -, h3⟩ := (pick z.2).choose_spec
      exact first.2.elim (h3 _ first.1) fun g => g _ h1

namespace Stages

private theorem chain_marked (marked : List String) : ∀ xs now, (∀ a ∈ now, a ∈ marked) →
    (∀ z ∈ (order.chain marked now xs).1, z.1 ∈ marked ∧ z.2 ∈ marked) ∧ ∀ a ∈ (order.chain marked now xs).2, a ∈ marked
  | [], _, h => ⟨nofun, h⟩
  | x :: xs, now, h => by
    unfold order.chain
    split
    · rename_i hx
      obtain ⟨h1, h2⟩ := chain_marked marked xs [x] fun a ha => List.mem_singleton.1 ha ▸ hx
      refine ⟨fun z hz => ?_, h2⟩
      rcases List.mem_append.1 hz with hz | hz
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
        exact ⟨h a ha, hx⟩
      · exact h1 z hz
    · exact chain_marked marked xs now h

private theorem go_marked (marked : List String) : ∀ (es : Stages) (past : List (String × List String)), (∀ z ∈ past, ∀ a ∈ z.2, a ∈ marked) →
    ∀ z ∈ order.go marked past es, z.1 ∈ marked ∧ z.2 ∈ marked
  | [], _, _, _, h => nomatch h
  | (n, x) :: rest, past, hp, z, hz => by
    have now : ∀ a ∈ (x.reads.flatMap fun t => (past.lookup t).getD []).eraseDups, a ∈ marked := by
      intro a ha
      obtain ⟨t, -, ha⟩ := List.mem_flatMap.1 (List.mem_eraseDups.1 ha)
      cases hl : past.lookup t with
      | none => rw [hl] at ha; cases ha
      | some l =>
        rw [hl] at ha
        obtain ⟨l1, l2, e, -⟩ := List.lookup_eq_some_iff.1 hl
        exact hp (t, l) (by simp [e]) a ha
    rcases List.mem_append.1 hz with hz | hz
    · obtain ⟨r, hr, hz⟩ := List.mem_flatMap.1 hz
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 hr
      exact (chain_marked marked s _ now).1 z hz
    · refine go_marked marked rest _ (fun w hw a ha => ?_) z hz
      rcases List.mem_append.1 hw with hw | hw
      · obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
        obtain ⟨r, hr, ha⟩ := List.mem_flatMap.1 (List.mem_eraseDups.1 ha)
        obtain ⟨s, -, rfl⟩ := List.mem_map.1 hr
        exact (chain_marked marked s _ now).2 a ha
      · exact hp w hw a ha

/-- 題名: 順の組の文は、どちらも、時点が問題になる文である -/
theorem order_marked (marked : List String) (es : Stages) : ∀ z ∈ es.order marked, z.1 ∈ marked ∧ z.2 ∈ marked :=
  fun z hz => go_marked marked es [] nofun z (List.mem_eraseDups.1 hz)

end Stages

end Flowtract.GoogleSql.Core

namespace Flowtract.GoogleSql.Tree

private theorem Nodes.ev_at {T : Tables} {M M' : String → Meaning} : ∀ {nodes : List Node} {its res}, (∀ x ∈ nodes, M' x.name = M x.name) →
    Nodes.Ev T M its nodes res → Nodes.Ev T M' its nodes res
  | [], _, _, _, .nil => .nil
  | _ :: _, _, _, hm, .view h => .view (Nodes.ev_at (fun x hx => hm x (.tail _ hx)) h)
  | _ :: _, _, _, hm, .table h1 h => .table (by have := hm _ (.head _); rwa [this]) (Nodes.ev_at (fun x hx => hm x (.tail _ hx)) h)
  | _ :: _, _, _, hm, .fail h => .fail (by have := hm _ (.head _); rwa [this])

theorem Pipeline.conv_names {D : Decls} {nodes : List Node} {target : String} {cl : Core.Closure} (h : Pipeline.conv D nodes target = .ok cl) :
    cl.map (·.1) = nodes.map (·.name) := by
  unfold Pipeline.conv at h
  repeat' split at h
  all_goals first | cases h; done | skip
  all_goals
    have := congrArg (List.map Prod.fst) (nodesConv_names nodes h).1
    simpa [List.map_map, Function.comp_def] using this

/-- 題名: 解析木の意味での実行は、その文と対象の、関数の意味だけで決まる

変数:
* `T` — 入力テーブルの内容
* `M`、`M'` — ノードごとの、関数の意味
* `nodes`、`target` — パイプラインのノードの並びと、対象の名前 -/
theorem Pipeline.ev_at {T : Tables} {M M' : String → Meaning} {nodes : List Node} {target : String} {res} (hm : ∀ x ∈ nodes, M' x.name = M x.name)
    (ht : M' target = M target) (h : Pipeline.Ev T M nodes target res) : Pipeline.Ev T M' nodes target res := by
  cases h with
  | content h1 h2 => exact .content (Nodes.ev_at hm h1) (by rwa [ht])
  | fail h => exact .fail (Nodes.ev_at hm h)

end Flowtract.GoogleSql.Tree

namespace Flowtract.Verify

open GoogleSql.Core (RunWorld Closure Database RunMomentsFit)
open Translate (Delivered StepInput step contractsOf step_separate)

/-- 意味: 場合 `c` の実行で実行する文と、対象の、モデルの中での名前。 -/
def Program.ran (P : Program) (c : Case) : List String := Closure.ran (P.at c).nodes (P.at c).target

/-- **The premise about the moments, of the statements of one run**: what the printed sentences ask to confirm.

意味: 場合 `c` の実行で実行する文のうち、時点が問題になるものについての前提（`RunMomentsFit`）。 -/
def Program.RunClockFits (P : Program) (c : Case) (E : RunWorld) : Prop := RunMomentsFit P.clocks P.order (P.ran c) E

variable {sha : ByteArray → String} {si : StepInput} {format : Cli.Format} {toFile : Bool} {U : Type}

/-- 題名: 大きさについての前提は、この実行の文について同じ、どの世界でも成り立つ

変数:
* `P` — パイプラインの形式モデル
* `c` — 場合
* `E`、`E'` — この実行の文について同じ、2 つの世界
* `db` — 入力のデータベース -/
theorem Program.fits_at (P : Program) {c : Case} {E E' : RunWorld} {db : Database} (h1 : E.SameAt E' (P.ran c)) (hs : ∀ E', E.Varies E' → ∀ st, (P.at c).Fits E' db st) :
    ∀ E'', E'.Varies E'' → ∀ st, (P.at c).Fits E'' db st := by
  intro E'' hv st k hk
  let E1 : RunWorld := { E with ext := E''.ext }
  have v1 : E.Varies E1 := ⟨rfl, fun s f a => by have := hv.2 s f a; rwa [h1.1] at this⟩
  have same : E1.SameAt E'' (P.ran c) := ⟨rfl, fun n hn => (congrFun hv.1 n).trans (h1.2 n hn)⟩
  have := hs E1 v1 st k hk
  unfold Closure.SizeFits at this ⊢
  rwa [Closure.run_at same]

/-- 題名: 実行しない文の時点を選び直して、その場合の実行についての前提だけから、証明目標の前提を満たす世界を作れる

**What has to be confirmed of the moments is about the statements that run.** The world `E'` is `E` for each of them.

変数:
* `P` — パイプラインの形式モデル
* `all` — プロジェクトの契約の定数
* `c` — 場合。例: どのテーブルも既に在り、全件更新は求められていない
* `E` — 実行の世界 -/
theorem Program.world_of_run (P : Program) {all : List GoogleSql.Core.Contract} {c : Case} {E : RunWorld}
    (hc : E.Conforms ((P.at c).contractsOf all)) (hm : P.RunClockFits c E) :
    ∃ E' : RunWorld, E.SameAt E' (P.ran c) ∧ (∀ n, ∃ m ∈ P.ran c, E'.env n = E.env m) ∧ E'.Conforms ((P.at c).contractsOf all) ∧
      (P.at c).ClockFits E' := by
  have filled : ∃ E' : RunWorld, E.SameAt E' (P.ran c) ∧ (∀ n, ∃ m ∈ P.ran c, E'.env n = E.env m) ∧ GoogleSql.Core.MomentsFit P.clocks P.order E' := by
    by_cases hk : P.clocks = []
    · let of (n : String) : String := if n ∈ P.ran c then n else (P.at c).target
      refine ⟨{ E with day := fun n => E.day (of n), own := fun n => E.own (of n) }, ⟨rfl, fun n hn => ?_⟩, fun n => ⟨of n, ?_, rfl⟩, ?_⟩
      · show E.env (of n) = E.env n
        rw [show of n = n from ite_eq_left hn]
      · by_cases hn : n ∈ P.ran c
        · rw [show of n = n from ite_eq_left hn]; exact hn
        · rw [show of n = _ from ite_eq_right hn]; exact .head _
      · have ho : P.order = [] := by unfold Program.order; exact ite_eq_left hk
        rw [hk, ho]; exact GoogleSql.Core.momentsFit_nil
    · refine GoogleSql.Core.moments_filled hm ⟨P.nodes.final P.target, ?_, .head _⟩ fun z hz => ?_
      · unfold Program.clocks at hk ⊢
        split
        · rename_i h; exact absurd (ite_eq_left h) hk
        · exact List.mem_eraseDups.2 (List.mem_append_right _ (.head _))
      · unfold Program.order at hz
        rw [ite_eq_right hk] at hz
        exact GoogleSql.Core.Stages.order_marked _ _ z hz
  obtain ⟨E', h1, h2, h3⟩ := filled
  refine ⟨E', h1, h2, fun n => ?_, h3⟩
  obtain ⟨m, -, e⟩ := h2 n
  have := hc m
  rwa [show E'.at n = E.at m by simp only [RunWorld.at, h1.1, e]]

/-- 題名: 今回の SQL の実行は、実行しない文の時点によらない

変数:
* `sha`、`si`、`format`、`toFile` — 変換の段の引数と、出力の指定
* `T` — 渡された変換
* `ts` — 要件の文だけが名前を挙げる、宣言されたテーブル
* `c` — 場合
* `E`、`E'` — この実行の文について同じ、2 つの実行の世界
* `H`、`F` — 文ごとに見つけるテーブルの内容と、それを読み取りの名前で持つデータベース
* `res` — 許される結果 -/
theorem sqlRun_at {T : Delivered} {ts : List Schema.Table} (h : step sha si = .done format toFile T) {c : Case} {E E' : RunWorld} (he : E.SameAt E' ((modelOf T ts).ran c))
    {H : String → Translate.FullTables U} {F : Translate.FullTables U} (hH : T.Holds c H F) {res} (hv : SqlRun sha si T c E H res) : SqlRun sha si T c E' H res := by
  obtain ⟨cs, hcs, hv⟩ := hv
  have hG := goal_sound h hcs
  refine ⟨cs, hcs, ((step_separate h hcs).ev c E' hH res).2 ?_⟩
  have h1 := ((step_separate h hcs).ev c E hH res).1 hv
  have hn := (GoogleSql.Tree.Pipeline.conv_names (hG.converts c))
  refine GoogleSql.Tree.Pipeline.ev_at (fun x hx => ?_) ?_ h1
  · rw [he.at (.tail _ (show x.name ∈ (T.goal.stages.closure c).map (·.1) by rw [hn]; exact List.mem_map_of_mem hx))]
  · rw [he.at (show T.goal.trees.final T.goal.target ∈ _ by rw [← hG.final, T.goal_same.1]; exact .head _)]

end Flowtract.Verify
