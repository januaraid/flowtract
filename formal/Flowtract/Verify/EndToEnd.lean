import Flowtract.Translate.Graph
import Flowtract.Verify.Run
import Flowtract.Translate.Faithful
import Flowtract.GoogleSql.Core.Proper

/-!
# Flowtract.Verify.EndToEnd — from the answers of this run to the statement about its SQL

The theorems of this file compose what is proved about the path the product runs. Their only
hypothesis about the translation is that **the conversion step delivered it**
(`Translate.step sha si = .done format toFile T` for the hand-over `si` of the run).

## The chain

1. **Answers to trees.** Every tree of a delivered translation is what `GoogleSql.Tree.read` reads of the
   answer this call was handed for the compiled SQL of the node (`step_origin`,
   `Proto.decode_faithful`). The output columns are those of the tree (`step_columns`).
2. **Trees to the model, case by case.** A case says which tables are there before the run and which are fully refreshed. In
   every case, what holds of every run of the delivered pipeline holds of every run the trees permit (`step_preserved`).
3. **Verification to goals.** Exit code 0 means that every goal holds, if the facts the kernel established
   are true (`FactsHold`, `established_goals`). `verified_core`: for every postcondition proposition this is all that the
   core demands of an established verification, in every case (`Core.Closure.Goal`).
4. `verified_run` composes 1, 2 and 3.

## What the chain does not contain (trust boundaries, stated in `Flowtract.TrustBoundary`)

* That the analyzer's answer is the resolution BigQuery makes of the SQL of the node against the
  catalog of the request, and that an answer belongs to its request (matched by identifier).
* That the meaning of the trees (`GoogleSql.Tree.Pipeline.Ev`) is what GoogleSQL, the framework and BigQuery do.
* That the external processing behaves as its contract says, that the measured sizes fit, that the real environment
  satisfies the declared premises.
* That the fact table is true: the Lean kernel and the verifier's use of it.
* That the shell handed `step` the bytes the module answered, the WebAssembly runtime, the operating system.
-/

namespace Flowtract.Verify

open Flowtract.GoogleSql.Core Flowtract.Pipeline Flowtract.Translate

variable {U : Type} {sha : ByteArray → String} {si : StepInput} {format : Cli.Format} {toFile : Bool}

/-! ## The runs of the SQL -/

/-- The model of a delivered translation is well typed in every case. -/
theorem delivered_typed {T : Delivered} (h : step sha si = .done format toFile T) {all : List GoogleSql.Core.Contract}
    (hc : T.goal.ContractsOk all) (p : Case) : Closure.WellTyped (T.goal.declsAt all p) (T.goal.stages.closure p) := by
  obtain ⟨_, hcs, -⟩ := step_contracts h
  have hf := (step_separate h hcs).fit (step_checked h)
  exact Program.WellTyped.at (P := readModel T) ⟨hf.wellTyped hc, hf.states, fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨h1, h2, h3⟩ := (step_separate h hcs).among_goal x hx
      have more : ∀ {n}, n ∈ T.goal.inputs.map (·.table) → n ∈ (T.goal.inputs ++ T.goal.states).map (·.table) := fun h => List.map_append ▸ List.mem_append_left _ h
      exact ⟨more h1, h2, fun r hr => more (h3 r hr)⟩
    · obtain ⟨h1, h2, h3⟩ := T.goal.tied_states x hx
      have more : ∀ {n}, n ∈ T.goal.states.map (·.table) → n ∈ (T.goal.inputs ++ T.goal.states).map (·.table) := fun h => List.map_append ▸ List.mem_append_right _ h
      exact ⟨more h1, h2, fun r hr => more (h3 r hr)⟩⟩ p

/-- The rows that earlier runs left have two names, and the input of a run gives both the same rows. -/
theorem tied_kept {T : Delivered} {ts : List Schema.Table} {p : Case} {all : List GoogleSql.Core.Contract} {as : List AssumptionDef} {E : RunWorld} {db : Database} {st : Nat → Step}
    (hr : Runs ((modelOf T ts).at p) all as E db st) (states : T.goal.states = T.states) {F : FullTables U} (h0 : (modelOf T ts).Matches p F.kept)
    (hk : ∀ t ∈ T.goal.present p, F.kept t.table = db t.table) : ∀ x ∈ T.tied, ∀ m ∈ x.2, F.kept x.1 = F.kept m := by
  have hm := Program.matches_of_runs hr
  have here : ∀ n ∈ T.goal.states.map (·.table), F.kept n = db n := by
    intro n hn
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hn
    cases hp : (p t.table).present with
    | true => exact hk t (List.mem_filter.2 ⟨ht, hp⟩)
    | false =>
      have a := h0 t ht
      have b := hm t ht
      rw [hp] at a b
      rw [Option.isSome_eq_false_iff.1 a.symm |> Option.isNone_iff_eq_none.1, Option.isSome_eq_false_iff.1 b.symm |> Option.isNone_iff_eq_none.1]
  intro x hx m hx'
  rw [show T.tied = T.goal.tied by unfold Delivered.tied; rw [states]] at hx
  obtain ⟨h1, -, h3⟩ := T.goal.tied_states x hx
  rw [here _ h1, here _ (h3 m hx')]
  exact Program.InCase.same (P := modelOf T ts) (List.mem_append_right _ (Delivered.tied_one hx hx' ▸ hx)) ⟨hm, hr.named⟩

/-- What the conversion theorems need of the translation the goals are about. -/
theorem goal_sound {T : Delivered} (h : step sha si = .done format toFile T) {cs : List ContractDecl} (hcs : contractsOf sha si = .ok cs) : T.goal.Sound cs :=
  (step_separate h hcs).sound (step_sound h hcs)

theorem goal_target {T : Delivered} (h : step sha si = .done format toFile T) (p : Case) :
    (T.goal.stages.closure p).HasTarget (T.goal.stages.final T.target) := by
  obtain ⟨cs, hcs, -⟩ := step_contracts h
  have hs := goal_sound h hcs
  have := GoogleSql.Tree.Pipeline.conv_target (hs.converts p)
  rwa [← hs.final, T.goal_same.1] at this

/-- **A premise the verification itself states about an input table is one the verdict accepts.** The schema of every input table is a premise of
every goal; a declared table that no statement names is no input, so its declaration cannot stop a verification.

題名: 今回の変換の外部の入力テーブルは、どれも、前提が宣言してよい正当な入力である

だから、スキーマの前提が、前提の対象の検査に落ちることは無い。SQL の読まない依存先を宣言しても、検証は妨げられない。

変数:
* `sha`、`si`、`format`、`toFile` — 変換の段の引数と、出力の指定
* `T` — 渡された変換
* `t` — 外部の入力テーブル。例: `raw.orders` -/
theorem inputs_legitimate {T : Delivered} (h : step sha si = .done format toFile T) :
    ∀ t ∈ T.inputs, legitimateInput T.graph (T.nodes.map (·.name)) t.table = true := by
  intro t ht
  obtain ⟨h1, h2⟩ := step_apart h
  obtain ⟨n, hn, h3⟩ := step_inputs_read h t ht
  have hs : t.table ∈ T.inputs.map (·.table) := List.mem_map_of_mem ht
  have hres := Delivered.graph_resolve (step_names_apart h) (List.mem_append_right _ hs)
  -- no operation of the closure leaves an input
  have hmk := Delivered.maker_input (step_checked h).ordered hs
  have hne : t.table ≠ n.name := fun e => h2 t ht (e ▸ List.mem_map_of_mem hn)
  unfold legitimateInput
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true]
  refine .inl ⟨List.contains_iff_mem.2 hs, n.name, List.mem_map_of_mem hn, ?_⟩
  rw [Delivered.graph_find h1 hn]
  simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
  have hv : t.table ∈ n.versions ++ n.files → t.table ∈ T.versionsOf n := fun h => List.mem_filter.2 ⟨h, List.contains_iff_mem.2 hs⟩
  replace h3 : (t.table ∈ n.reads ∧ t.table ∈ n.dependencies) ∨ t.table ∈ n.versions ++ n.files :=
    h3.elim (fun h => .inr (List.mem_append_right _ h)) (·.imp id fun h => List.mem_append_left _ h.1)
  refine ⟨List.contains_iff_mem.2 (List.mem_append.2 (h3.imp (fun h => List.mem_filter.2 ⟨List.mem_map.2 ⟨t.table, h.2, hmk⟩, ?_⟩) hv)), t.table,
    List.mem_append_left _ (List.mem_append.2 (h3.imp (fun h => List.mem_map.2 ⟨t.table, h.1, hmk⟩) hv)), hres⟩
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, List.contains_iff_mem]
  exact ⟨hne, .inl hs⟩

/-- 題名: 今回の証明目標の入力テーブルは、読み取りの名前のものも含めて、どれも、スキーマの前提の対象として受け付けられる

読み取りの名前は、その入力テーブルを指すものとして見る。テーブル名だけの内容も、読み取りごとの内容も、宣言のとおりのスキーマを持つことが、目標の前提である。

変数:
* `sha`、`si`、`format`、`toFile` — 変換の段の引数と、出力の指定
* `T` — 渡された変換
* `cs` — 渡された契約の全体
* `t` — 目標の入力テーブル。例: `raw.orders@mart.sales` -/
theorem readings_legitimate {T : Delivered} (h : step sha si = .done format toFile T) {cs : List ContractDecl} (hc : contractsOf sha si = .ok cs) :
    ∀ t ∈ T.goal.inputs, (inputOf T.readings .inputSchema [t.table] t.table).any (legitimateInput T.graph (T.nodes.map (·.name))) = true := by
  intro t ht
  have h1 := List.all_eq_true.1 (step_separate h hc).named t ht
  obtain ⟨u, hu, e⟩ := List.mem_map.1 (List.contains_iff_mem.1 h1)
  unfold inputOf
  rw [ite_eq_right (by simp), ← e]
  exact inputs_legitimate h u hu

/-- 題名: 渡された変換では、目標の入力テーブルの名前も、文の読み取りの名前も、ノードの名前も、操作が後のノードへ残すテーブルの名前も、スクリプトの変数のテーブルの名前ではない

変数のテーブルを読むときは、SQL の副問い合わせより、起こりうる値が少ない。入力の読み取りが変数と取り違えられて、起こりうるエラーが目標から消えることは無い。ノードの中で作るテーブルの名前については、`Tree.Scope.createOf_not_variable` が述べる。

変数:
* `sha`、`si`、`format`、`toFile` — 変換の段の引数と、出力の指定
* `T` — 渡された変換
* `cs` — 渡された契約の全体 -/
theorem inputs_not_variables {T : Delivered} (h : step sha si = .done format toFile T) {cs : List ContractDecl} (hc : contractsOf sha si = .ok cs) :
    (∀ t ∈ T.goal.inputs, GoogleSql.Core.isVariable t.table = false) ∧ (∀ n ∈ T.readers.added.map (·.2), GoogleSql.Core.isVariable n = false) ∧
      (∀ n ∈ T.trees.map (·.1), GoogleSql.Core.isVariable n = false) ∧ ∀ n ∈ T.trees.leaves, GoogleSql.Core.isVariable n = false := by
  have hs := step_separate h hc
  have key : ∀ n ∈ T.inputs.map (·.table) ++ T.trees.map (·.1) ++ T.trees.leaves ++ T.readers.added.map (·.2), GoogleSql.Core.isVariable n = false := fun n hn => by
    simpa using List.all_eq_true.1 (Bool.and_eq_true_iff.1 hs.noVariables).1 n hn
  refine ⟨fun t ht => ?_, fun n hn => key n (List.mem_append_right _ hn), fun n hn => key n (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hn))),
    fun n hn => key n (List.mem_append_left _ (List.mem_append_right _ hn))⟩
  have own : ∀ u ∈ T.inputs, GoogleSql.Core.isVariable u.table = false := fun u hu =>
    key _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hu))))
  rcases hs.goal with ⟨-, e⟩ | ⟨-, -, e, -⟩
  · rw [e] at ht; exact own t ht
  · rw [e] at ht
    obtain ⟨u, hu, ht⟩ := List.mem_flatMap.1 ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact own _ hu
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 hx)
      exact key _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.1 ha).1))

/-- 題名: 今回の変換のモデルの実行で起こりうるエラーは、どれも SQL の処理が起こす種類である

**No run of a delivered model meets a fault of the plan** (an unknown column or table, values of the wrong types), for input tables of
the declared types and answers the contracts permit. So the goal of normal execution never fails for such a reason alone.

変数:
* `sha`、`si`、`format`、`toFile` — 変換の段の引数と、出力の指定
* `T` — 渡された変換
* `all` — プロジェクトの契約の定数
* `p` — 場合。例: どのテーブルもまだ無い
* `E` — 実行の世界。例: 予測の関数が契約どおりに答える世界
* `st` — エンジンの選択。例: 並べ替えをしない選択 -/
theorem run_errors_of_sql {T : Delivered} (h : step sha si = .done format toFile T) {all : List GoogleSql.Core.Contract}
    (hc : T.goal.ContractsOk all) (p : Case) {E : RunWorld} (hE : E.Conforms (T.goal.declsAt all p).contracts) {db : Database} (hf : (T.goal.declsAt all p).Fits db)
    (st : Nat → Step) : ∀ e ∈ (((readModel T).at p).run E db st).errs, e.ofPlan = false := by
  exact Closure.run_proper (delivered_typed h hc p) (goal_target h p) hE hf st

/-- **What the SQL of this run may leave in the target**, as the resolved trees say it. `E` gives the day and the
answers of external processing.

意味: 場合 `p` に、この実行の SQL を実行した後の、対象の内容か、エラーとして許されるもの。各ノードの解析木の意味だけで述べ、形式モデルを
使わない。`H` は、文ごとに、その見つける入力テーブルと実行の前の状態の内容で、値の意味を持たない型の列も含めて、宣言された列をすべて持つ。入力の内容は、文ごとに違ってよい。 -/
def SqlRun (sha : ByteArray → String) (si : StepInput) (T : Delivered) (p : Case) (E : RunWorld) (H : String → FullTables U)
    (res : Except Err Table) : Prop :=
  ∃ cs, contractsOf sha si = .ok cs ∧ T.EvAt cs p E H res

/-- The tables no statement reads leave the declared inputs of the SQL as they are. -/
theorem inputsConform_read {T : Delivered} {ts : List Schema.Table} {p : Case} {db : Database} (h : inputsConform ((modelOf T ts).at p) db) :
    inputsConform ((readModel T).at p) db := inputsConform_iff.2 fun t ht => inputsConform_iff.1 h t (by
  simp only [modelOf, Program.at, List.mem_append] at ht ⊢
  exact ht.imp_left .inl)

/-- **The surroundings of a run that every goal supposes**, whatever the author assumes.

意味: 場合 `p` の実行で、Flowtract が自分で置く前提がすべて成り立つ状況。`ts` は、要件の文だけが名前を挙げ、SQL が読まない、宣言されたテーブル。
* `matching` — 実行の前の状態を持つテーブルの有無が、`p` のとおりである。
* `rows`、`input` — 入力テーブルと、在る状態のテーブルと `ts` のテーブルの行は、宣言されたすべての列を持ち、宣言に合う（`InputRow`）。
* `world` — 外部の処理は、宣言された契約に従う。
* `sizes` — 測られる大きさは、どの実行でも INT64 に収まる。`E'` は、同じ呼び出しに、`E` と同じノードのどこかでの答えを返す世界。
* `clock` — 現在の日付や時刻を使う文を始める時点は、2000 年から 2099 年まで（UTC）にある。
* `named` — 複数の文が読む入力の、テーブル名だけの名前は、読み取りのどれか、`p` に起こるものの内容を指す。どれを指すようにも選べる（`Delivered.Separate.named_any`）。前までの実行が残した内容の名前は、行を持ち越すテーブルでは、そのテーブルの実行の前の状態と同じものを指す（`Delivered.tied`）。どちらも、実行の始まりの、同じテーブルの内容である。 -/
structure Setting (T : Delivered) (ts : List Schema.Table) (all : List GoogleSql.Core.Contract) (p : Case) (E : RunWorld) (F : FullTables U) : Prop where
  matching : (modelOf T ts).Matches p F.kept
  rows : F.Fits (T.goal.inputs ++ T.goal.present p)
  input : inputsConform ((modelOf T ts).at p) F.kept
  world : E.Conforms (((modelOf T ts).at p).contractsOf all)
  sizes : ∀ E', E.Varies E' → ∀ st, ((modelOf T ts).at p).Fits E' F.kept st
  clock : ((modelOf T ts).at p).ClockFits E
  named : NamedBy ((modelOf T ts).amongAt p) F.kept

/-- A table the case says is not there is not in the input. -/
theorem Setting.absent {T : Delivered} {ts : List Schema.Table} {all : List GoogleSql.Core.Contract} {p : Case} {E : RunWorld} {F : FullTables U} (hs : Setting T ts all p E F) :
    ∀ n ∈ ((modelOf T ts).at p).absent, F.kept n = none := by
  intro n hn
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hn
  obtain ⟨ht, hp⟩ := List.mem_filter.1 ht
  have := hs.matching t ht
  cases hk : F.kept t.table with
  | none => rfl
  | some _ => rw [hk] at this; simp [this] at hp

/-- 意味: 1 つの入力と実行の状況について、形式モデルのどの実行にも、起こりうるエラーが無いこと。`E'` は、同じ呼び出しに、`E` と同じ
ノードのどこかでの答えを返す世界。

例: `100 / amount` を計算する SQL なら、金額が 0 の行が無い入力。 -/
def ErrorFree (m : Model) (E : RunWorld) (db : Database) : Prop := ∀ E', E.Varies E' → ∀ st, (m.run E' db st).errs = []

/-- Worlds that give the answers of external calls at other places of the same nodes begin the statements at the same moments. -/
theorem moment_varies {P : Program} {E E' : RunWorld} (h : E.Varies E') : P.moment E' = P.moment E :=
  by
  rw [Program.moment, Program.moment, show E'.day = E.day from funext fun n => congrArg Env.toClock (congrFun h.1 n)]

/-- 題名: 事後条件が証明されていれば、その証明が使う前提を満たし、形式モデルでエラーが起こりえない入力では、この実行の SQL のどの実行も成功し、対象は要件の文の条件を満たす

**A proved postcondition by itself is a statement about the SQL of this run**, under the assumptions of its own proof only: for every input
that satisfies them and on which the model has no error. Normal execution need not be proved.

述べていないこと: エラーが起こりうる入力で、それでも成功した実行の結果。

変数:
* `sha`、`si`、`format`、`toFile` — 変換の段の引数と、出力の指定
* `T` — 渡された変換。例: `mart.valid_orders` の変換
* `ts` — 要件の文だけが名前を挙げる、宣言されたテーブル。例: SQL が結合を忘れた `raw.refunds`
* `all` — プロジェクトの契約の定数。例: 契約が無ければ空の一覧
* `rd` — 要件の文。例: 「金額はすべて正」
* `as` — 事後条件の証明が使う前提。例: なし
* `p` — 場合。例: どのテーブルも既に在り、全件更新は求められていない
* `E` — 実行日と、外部の処理の答え
* `F` — 宣言されたすべての列を持つ、証明目標の語るテーブル。文ごとに内容の違いうる入力は、読み取りの名前ごとに 1 つある
* `H` — 文ごとに、その見つけるテーブルの内容。どの読み取りの内容も、`F` がその名前で持つ
* `res` — 許される結果 -/
theorem postGoal_run {T : Delivered} {ts : List Schema.Table} (h : step sha si = .done format toFile T) {all : List GoogleSql.Core.Contract}
    (hc : T.goal.ContractsOk all) {rd : ReqDef} {as : List AssumptionDef}
    (hp : (modelOf T ts).postGoal all rd as) {p : Case} {E : RunWorld} {F : FullTables U} (hs : Setting T ts all p E F)
    {H : String → FullTables U} (hH : T.Holds p H F) (ha : ∀ a ∈ as, @a.holds ((modelOf T ts).moment E) F.kept) (he : ErrorFree ((modelOf T ts).at p) E F.kept) {res : Except Err Table} (hv : SqlRun sha si T p E H res) :
    ∃ t, res = .ok t ∧ @rd.post ((modelOf T ts).moment E) F.kept t := by
  obtain ⟨cs, hcs, hv⟩ := hv
  have hG := goal_sound h hcs
  refine hG.preserved p hc hs.world hs.rows (inputsConform_read hs.input).fits (fun E' hE' => ?_) (((step_separate h hcs).ev p E hH res).1 hv)
  rw [← hG.final, T.goal_same.1]
  refine Closure.holds_iff.2 fun st => ⟨he E' hE' st, ?_⟩
  have hm : (modelOf T ts).moment E' = (modelOf T ts).moment E := moment_varies hE'
  rw [← hm] at ha ⊢
  refine hp p E' _ st ?_ (Closure.run_good st (he E' hE' st))
  exact ⟨GoogleSql.Tree.varies_conforms hE' hs.world, ⟨hs.input, ha⟩, hs.absent, hs.sizes E' hE' st, hs.clock.same fun n => congrArg Env.toClock (congrFun hE'.1 n), hs.named⟩

/-- 題名: 正常実行が証明されていれば、その前提を満たす入力では、形式モデルでエラーが起こりえない

**A proof of normal execution excludes every error** on the inputs that satisfy its assumptions. -/
theorem runGoal_errorFree {T : Delivered} {ts : List Schema.Table} {all : List GoogleSql.Core.Contract} {bs : List AssumptionDef}
    (hr : (modelOf T ts).runGoal all bs) {p : Case} {E : RunWorld} {F : FullTables U} (hs : Setting T ts all p E F) (hb : ∀ b ∈ bs, @b.holds ((modelOf T ts).moment E) F.kept) :
    ErrorFree ((modelOf T ts).at p) E F.kept := fun E' hE' st =>
  hr p E' _ st ⟨GoogleSql.Tree.varies_conforms hE' hs.world, ⟨hs.input, by rw [show ((modelOf T ts).at p).moment E' = (modelOf T ts).moment E from moment_varies hE']; exact hb⟩, hs.absent, hs.sizes E' hE' st, hs.clock.same fun n => congrArg Env.toClock (congrFun hE'.1 n), hs.named⟩

/-- 題名: 正常実行と事後条件が証明されていれば、この実行の SQL のどの実行も成功し、対象は要件の文の条件を満たす

**The goals are statements about the SQL of this run.** `as` are the assumptions the postcondition was proved
under, `bs` those of normal execution.

解析木の意味で許される実行があることは `Translate.step_run` が示す。

変数:
* `sha`、`si`、`format`、`toFile` — 変換の段の引数と、出力の指定
* `T` — 渡された変換。例: `mart.valid_orders` の変換
* `ts` — 要件の文だけが名前を挙げる、宣言されたテーブル。例: SQL が結合を忘れた `raw.refunds`
* `all` — プロジェクトの契約の定数。例: 契約が無ければ空の一覧
* `rd` — 要件の文。例: 「金額はすべて正」
* `as` — 事後条件の証明が使う前提。例: なし
* `bs` — 正常実行の証明が使う前提。例: なし
* `p` — 場合。例: どのテーブルも既に在り、全件更新は求められていない
* `E` — 実行日と、外部の処理の答え
* `F` — 宣言されたすべての列を持つ、証明目標の語るテーブル。文ごとに内容の違いうる入力は、読み取りの名前ごとに 1 つある
* `H` — 文ごとに、その見つけるテーブルの内容。どの読み取りの内容も、`F` がその名前で持つ
* `res` — 許される結果 -/
theorem goals_run {T : Delivered} {ts : List Schema.Table} (h : step sha si = .done format toFile T) {all : List GoogleSql.Core.Contract}
    (hc : T.goal.ContractsOk all) {rd : ReqDef} {as bs : List AssumptionDef} (hr : (modelOf T ts).runGoal all bs)
    (hp : (modelOf T ts).postGoal all rd as) {p : Case} {E : RunWorld} {F : FullTables U} (hs : Setting T ts all p E F)
    {H : String → FullTables U} (hH : T.Holds p H F) (ha : ∀ a ∈ as, @a.holds ((modelOf T ts).moment E) F.kept) (hb : ∀ b ∈ bs, @b.holds ((modelOf T ts).moment E) F.kept) {res : Except Err Table} (hv : SqlRun sha si T p E H res) :
    ∃ t, res = .ok t ∧ @rd.post ((modelOf T ts).moment E) F.kept t :=
  postGoal_run h hc hp hs hH ha (runGoal_errorFree hr hs hb) hv

/-- 題名: 今回の変換では、テーブル名だけの名前が指す読み取りを、入力ごとに自由に選べる

**`named_any` for what the conversion delivered.** What is left of its hypotheses speaks about the database only: it holds what the statements find, fits the declared
schemas, and has the tables that keep their content exactly in the cases that say so.

変数:
* `sha` — バイト列の SHA-256 を求める関数
* `si` — 変換に渡したもの
* `T` — 渡された変換。例: `mart.sales` の変換
* `p` — 場合
* `H` — 文ごとに、その見つける内容
* `F` — 証明目標の語るデータベース
* `chosen` — 入力ごとに選んだ読み取り。例: `raw.orders` に `raw.orders@mart.sales`
* `F'` — テーブル名だけの名前が、選んだ読み取りの内容を持つデータベース
* `U` — 値の意味を持たない列の値 -/
theorem plain_names_any {T : Delivered} (h : step sha si = .done format toFile T) {p : Case} {H : String → FullTables U} {F : FullTables U} (hH : T.Holds p H F)
    (hF : F.Fits (T.goal.inputs ++ T.goal.present p)) (ha : ∀ t ∈ T.goal.states, (p t.table).present = (F t.table).isSome)
    (chosen : String → String) (hc : ∀ x ∈ T.among, chosen x.1 ∈ x.2) :
    ∃ F' : FullTables U, T.Holds p H F' ∧ F'.Fits (T.goal.inputs ++ T.goal.present p) ∧ (∀ t ∈ T.goal.states, (p t.table).present = (F' t.table).isSome) ∧
      (∀ x ∈ T.among, F' x.1 = F (chosen x.1)) ∧ ∀ n, n ∉ T.among.map (·.1) → F' n = F n :=
  have ⟨_, hcs, _⟩ := step_contracts h
  (step_separate h hcs).named_any (step_tables h) hH hF ha chosen hc

/-! ## The input of a counterexample -/

/-- 意味: モデルの行に、モデルに入らない列を補った行。補う値は、すべて `u` である。 -/
def fillRow (u : U) : List Schema.Column → Row → FullRow U
  | [], _ => []
  | c :: cs, r => if (columnType? c).isSome then .inl (r.headD none) :: fillRow u cs r.tail else .inr u :: fillRow u cs r

theorem fillRow_fits (u : U) : ∀ (cs : List Schema.Column) (r : Row), (fillRow u cs r).Fits cs
  | [], _ => trivial
  | c :: cs, r => by
    unfold fillRow
    split
    · rename_i h; exact ⟨h, fillRow_fits u cs _⟩
    · rename_i h; exact ⟨by simpa using h, fillRow_fits u cs _⟩

theorem fillRow_kept (u : U) : ∀ (cs : List Schema.Column) (r : Row),
    r.length = (cs.filterMap fun c => (columnType? c).map (c, ·)).length → (fillRow u cs r).kept = r
  | [], r, h => by cases r with | nil => rfl | cons => simp at h
  | c :: cs, r, h => by
    unfold fillRow
    cases hc : columnType? c with
    | none =>
      simp only [List.filterMap_cons, hc, Option.map_none] at h
      exact fillRow_kept u cs r h
    | some t =>
      simp only [List.filterMap_cons, hc, Option.map_some, List.length_cons] at h
      cases r with
      | nil => simp at h
      | cons v r => simpa [FullRow.kept] using fillRow_kept u cs r (by simpa using h)

theorem table_realizable (u : U) {t : Schema.Table} {db : Database} (h : ∃ rows, db t.table = some rows ∧ ∀ r ∈ rows, InputRow t r) :
    ∃ rows : List (FullRow U), (∀ r ∈ rows, r.Fits t.columns) ∧ db t.table = some (rows.map FullRow.kept) := by
  obtain ⟨rows, h1, h2⟩ := h
  refine ⟨rows.map (fillRow u t.columns), fun r hr => ?_, ?_⟩
  · obtain ⟨r', -, rfl⟩ := List.mem_map.1 hr
    exact fillRow_fits u t.columns r'
  · rw [h1, List.map_map]
    exact congrArg some ((List.map_congr_left fun r hr => fillRow_kept u t.columns r (by simpa [modelColumns] using (h2 r hr).stored.typed.length)).trans (List.map_id _)).symm

theorem same_table : ∀ {ts : List Schema.Table}, (ts.map (·.table)).Nodup → ∀ {t t' : Schema.Table}, t ∈ ts → t' ∈ ts → t.table = t'.table → t = t'
  | [], _, _, _, h, _, _ => nomatch h
  | x :: ts, hn, t, t', h, h', he => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 h with e | h1 <;> rcases List.mem_cons.1 h' with e' | h2
    · exact e.trans e'.symm
    · exact absurd (List.mem_map.2 ⟨t', h2, he.symm.trans (congrArg _ e)⟩) hn.1
    · exact absurd (List.mem_map.2 ⟨t, h1, he.trans (congrArg _ e')⟩) hn.1
    · exact same_table hn.2 h1 h2 he

/-- 題名: 宣言に合う入力には、宣言されたすべての列を持つ完全なテーブルが、形式モデルの上に存在する

**An input of the model is the view of full tables**, so the input of a counterexample is not an artefact of leaving columns out.
The cells of the columns outside the value model all hold `u`. A table that keeps its content and is not there before the run is not there in
the full tables either.

述べていないこと: 値の意味を持たない型の列に、宣言されたとおりの BigQuery の値があること。実際の環境にそのようなデータが在ること。

変数:
* `sha`、`si`、`format`、`toFile` — 変換の段の引数と、出力の指定
* `T` — 渡された変換。例: `mart.valid_orders` の変換
* `p` — 場合。例: どのテーブルもまだ無い
* `db` — モデルの入力。例: `raw.orders` に行が 1 つ
* `u` — 値の意味を持たない列に入れる中身。例: TIMESTAMP の値を表すもの -/
theorem input_realizable {T : Delivered} (h : step sha si = .done format toFile T) {p : Case} {db : Database} (hm : (readModel T).Matches p db)
    (hc : inputsConform ((readModel T).at p) db) (u : U) :
    ∃ F : FullTables U, (readModel T).Matches p F.kept ∧ F.Fits (T.goal.inputs ++ T.goal.present p) ∧ inputsConform ((readModel T).at p) F.kept ∧
      (∀ t ∈ T.goal.inputs ++ T.goal.present p, F.kept t.table = db t.table) ∧ ∀ n, n ∉ (T.goal.inputs ++ T.goal.states).map (·.table) → F n = none := by
  have hall : ((T.goal.inputs ++ T.goal.states).map (·.table)).Nodup := by
    obtain ⟨_, hcs, -⟩ := step_contracts h
    exact (step_separate h hcs).tables (step_tables h)
  have hsub : (T.goal.inputs ++ T.goal.present p).Sublist (T.goal.inputs ++ T.goal.states) := (List.Sublist.refl _).append List.filter_sublist
  let F : FullTables U := fun n => match (T.goal.inputs ++ T.goal.present p).find? (·.table = n) with
    | some t => (db n).map (·.map (fillRow u t.columns))
    | none => none
  have hF : ∀ t ∈ T.goal.inputs ++ T.goal.present p, F t.table = (db t.table).map (·.map (fillRow u t.columns)) := by
    intro t ht
    cases hf : (T.goal.inputs ++ T.goal.present p).find? (·.table = t.table) with
    | none => exact absurd (List.find?_eq_none.1 hf t ht) (by simp)
    | some t' =>
      obtain rfl := same_table ((hsub.map _).nodup hall) (List.mem_of_find?_eq_some hf) ht (by simpa using List.find?_some hf)
      simp only [F, hf]
  have hk : ∀ t ∈ T.goal.inputs ++ T.goal.present p, F.kept t.table = db t.table := by
    intro t ht
    obtain ⟨rows, h1, h2⟩ := inputsConform_iff.1 hc t ht
    rw [FullTables.kept, hF t ht, h1, Option.map_some, Option.map_some, List.map_map]
    refine congrArg some ((List.map_congr_left fun r hr => ?_).trans (List.map_id _))
    exact fillRow_kept u t.columns r (by simpa [modelColumns] using (h2 r hr).stored.typed.length)
  refine ⟨F, fun t ht => ?_, fun t ht => ?_, inputsConform_iff.2 fun t ht => ?_, hk, fun n hn => ?_⟩
  · cases hp : (p t.table).present with
    | true => rw [hk t (List.mem_append_right _ (List.mem_filter.2 ⟨ht, hp⟩)), ← hp]; exact hm t ht
    | false =>
      have hn : F t.table = none := by
        cases hf : (T.goal.inputs ++ T.goal.present p).find? (·.table = t.table) with
        | none => simp only [F, hf]
        | some t' =>
          have hx := List.mem_of_find?_eq_some hf
          obtain rfl := same_table hall (hsub.subset hx) (List.mem_append_right _ ht) (by simpa using List.find?_some hf)
          rcases List.mem_append.1 hx with hx | hx
          · rw [List.map_append] at hall
            exact absurd rfl ((List.nodup_append.1 hall).2.2 _ (List.mem_map_of_mem hx) _ (List.mem_map_of_mem ht))
          · rw [(List.mem_filter.1 hx).2] at hp; cases hp
      simp [FullTables.kept, hn]
  · obtain ⟨rows, h1, h2⟩ := inputsConform_iff.1 hc t ht
    refine ⟨rows.map (fillRow u t.columns), by rw [hF t ht, h1]; rfl, fun r hr => ?_⟩
    obtain ⟨r', -, rfl⟩ := List.mem_map.1 hr
    exact fillRow_fits u t.columns r'
  · rw [hk t ht]; exact inputsConform_iff.1 hc t ht
  · cases hf : (T.goal.inputs ++ T.goal.present p).find? (·.table = n) with
    | none => simp only [F, hf]
    | some t =>
      exact absurd (List.mem_map.2 ⟨t, hsub.subset (List.mem_of_find?_eq_some hf), by simpa using List.find?_some hf⟩) hn

/-- 題名: 書かれた順の評価で起こると確認された事後条件への反例の結果は、変換の前の、解析器の木の意味でも許される結果である

**The run of a counterexample is a run of the SQL**, not an artefact of the conversion: what the data show, the resolved trees of this run
permit, in a world that keeps to the contracts and answers as the data say, on every full tables whose view is the input of the data.

意味: 確認された反例が、書かれた順の評価で起こるもの（`Reference.written`）で、成功した実行の結果を示すなら、同じ入力、同じ実行日、外部の処理の
同じ答えの下で、この実行の SQL の解析木の意味でも、その結果（行の並びも同じ）が許される。

述べていないこと: 早い評価に依る反例が、解析木の意味でも許されること。BigQuery で再現すること。エラーを示す反例については
`counterexample_run_failed`。

変数:
* `sha`、`si`、`format`、`toFile` — 変換の段の引数と、出力の指定
* `T` — 渡された変換。例: WHERE の条件を外した `mart.valid_orders` の変換
* `all` — プロジェクトの契約の定数。例: 契約が無ければ空の一覧
* `as` — 前提の並び。例: 前提なし
* `cx` — 反例のデータ。例: 金額が `0` の注文 1 件と、その注文を含む出力
* `base`、`st` — データに書いていない外部の答えと、エンジンの選択
* `t` — 反例が示す、対象の内容
* `F` — すべての列を持つ、証明目標の語るテーブルで、モデルから見た内容が反例の入力であるもの
* `H` — 文ごとに、その見つけるテーブルの内容。どの読み取りの内容も、`F` がその名前で持つ -/
theorem counterexample_run {T : Delivered} {ts : List Schema.Table} (h : step sha si = .done format toFile T) {all : List GoogleSql.Core.Contract}
    (hc : T.goal.ContractsOk all) {as : List AssumptionDef} {cx : Counterexample} {base : RunWorld} {st : Nat → Step}
    (hp : cx.Presents (cx.model (modelOf T ts)) all as base st) (hr : cx.reference = .written) {t : Table} (ht : cx.shown = .success t)
    {F : FullTables U} (hF : F.Fits (T.goal.inputs ++ T.goal.present cx.case)) (hk : ∀ x ∈ T.goal.inputs ++ T.goal.present cx.case, F.kept x.table = cx.db x.table)
    {H : String → FullTables U} (hH : T.Holds cx.case H F) :
    (cx.world base).Conforms (((modelOf T ts).at cx.case).contractsOf all) ∧ SqlRun sha si T cx.case (cx.world base) H (.ok t) := by
  obtain ⟨cs, hcs, -⟩ := step_contracts h
  obtain ⟨st', hw⟩ := hp.written hr
  have h1 := hw base
  simp only [Counterexample.WrittenShows, ht] at h1
  refine ⟨hp.runs.world, cs, hcs, ?_⟩
  have hG := goal_sound h hcs
  have := hG.realized cx.case hc hp.runs.world hF hk (inputsConform_read hp.runs.input.1).fits st' (by rw [← hG.final, T.goal_same.1]; exact h1.1)
  rw [← hG.final, T.goal_same.1] at this
  rw [show ((T.goal.stages.closure cx.case).written (cx.world base) (T.goal.stages.final T.target) st' cx.db).rows = t from h1.2] at this
  exact ((step_separate h hcs).ev _ _ hH _).2 this

/-- 題名: 書かれた順の評価で起こると確認された、エラーを示す反例の入力では、変換の前の、解析器の木の意味でも、エラーになる実行が許される

**A failing counterexample is a failure of the SQL**, not an artefact of the conversion: on every full tables whose view is the input of the
data, on the same days and with the same answers to every call the contracts speak about, the resolved trees of this run permit an error.

述べていないこと: 解析木の意味で許されるエラーが、反例の示すエラーと同じ種類で、同じ場所にあること（モデルの書かれた順の評価については
`counterexample_error_placed` が述べる）。早い評価に依る反例。BigQuery で再現すること。

変数:
* `sha`、`si`、`format`、`toFile` — 変換の段の引数と、出力の指定
* `T` — 渡された変換。例: `金額 + 1` を出力する `mart.valid_orders` の変換
* `all` — プロジェクトの契約の定数。例: 契約が無ければ空の一覧
* `as` — 前提の並び。例: 前提なし
* `cx` — 反例のデータ。例: 金額が INT64 の最大の値である注文 1 件と、桁あふれ
* `base`、`st` — データに書いていない外部の答えと、エンジンの選択
* `e` — 反例が示すエラー
* `F` — すべての列を持つ、証明目標の語るテーブルで、モデルから見た内容が反例の入力であるもの
* `H` — 文ごとに、その見つけるテーブルの内容。どの読み取りの内容も、`F` がその名前で持つ -/
theorem counterexample_run_failed {T : Delivered} {ts : List Schema.Table} (h : step sha si = .done format toFile T) {all : List GoogleSql.Core.Contract}
    (hc : T.goal.ContractsOk all) {as : List AssumptionDef} {cx : Counterexample} {base : RunWorld} {st : Nat → Step}
    (hp : cx.Presents (cx.model (modelOf T ts)) all as base st) (hr : cx.reference = .written) {e : Err} (he : cx.shown = .failure e)
    {F : FullTables U} (hF : F.Fits (T.goal.inputs ++ T.goal.present cx.case)) (hk : ∀ x ∈ T.goal.inputs ++ T.goal.present cx.case, F.kept x.table = cx.db x.table)
    {H : String → FullTables U} (hH : T.Holds cx.case H F) :
    ∃ E : RunWorld, E.env = (cx.world base).env ∧ E.Conforms (((modelOf T ts).at cx.case).contractsOf all) ∧
      (∀ c ∈ ((modelOf T ts).at cx.case).contractsOf all, ∀ s a, c.TypedArgs a → E.ext s c.callee a = (cx.world base).ext s c.callee a) ∧
      ∃ e', SqlRun sha si T cx.case E H (.error e') := by
  obtain ⟨cs, hcs, -⟩ := step_contracts h
  obtain ⟨st', hw⟩ := hp.written hr
  have h1 := hw base
  simp only [Counterexample.WrittenShows, he] at h1
  obtain ⟨-, ⟨c, h1, -⟩, -⟩ := h1
  have ht := goal_target h cx.case
  have hG := goal_sound h hcs
  obtain ⟨E, h2, h3, h4, e', h5⟩ := hG.failed cx.case hc hp.runs.world hF hk (inputsConform_read hp.runs.input.1).fits st'
    (by rw [← hG.final, T.goal_same.1]; exact Bool.eq_false_iff.2 fun hk => List.ne_nil_of_mem h1 ((Closure.failures_told _ ht _ _).1 hk))
  exact ⟨E, h2, h3, h4, e', cs, hcs, ((step_separate h hcs).ev _ _ hH _).2 h5⟩

/-- 題名: 今回の変換のモデルについて確認された、エラーを示す反例の、示すエラーは、その実行の中のある場所が起こすもので、SQL の処理が起こす種類であり、書かれた順で起こると述べるなら、書かれた順の評価が結果を持たない原因の 1 つで、Flowtract がスクリプトから計算したことの確認の失敗ではない

**The kind of error a confirmed counterexample of this run shows is raised at a place of the query**: a node, an operator
of its plan and, where it is an expression, the call and the row. It is never an entry that only says that a run
failed, and never a fault of the plan; so an error shown as a division by zero is one, also where the data state no cause.
For data that claim the evaluation as written, that evaluation has no result and this error is a reason: one that only an
early evaluation of a row a condition drops could raise is not confirmed so. A stated cause is that of the same evaluation.

述べていないこと: その場所がただ 1 つであること。データが原因を述べていない反例の、場所がどこか。

変数:
* `sha`、`si`、`format`、`toFile` — 変換の段の引数と、出力の指定
* `T` — 渡された変換。例: `DIV(10, 金額)` を出力するテーブルの変換
* `all` — プロジェクトの契約の定数。例: 契約が無ければ空の一覧
* `as` — 前提の並び。例: 前提なし
* `cx` — 反例のデータ。例: 金額が 0 の注文 1 件と、0 による除算
* `c` — データが述べた原因。例: 射影の 2 番目の式と、その行 -/
theorem counterexample_error_placed {T : Delivered} {ts : List Schema.Table} (h : step sha si = .done format toFile T) {all : List GoogleSql.Core.Contract}
    {as : List AssumptionDef} {cx : Counterexample} (hr : (modelOf T ts).runRefutes all as cx) :
    ∃ e, cx.shown = .failure e ∧ e.ofPlan = false ∧
      (∃ base st, Runs (cx.model (modelOf T ts)) all as (cx.world base) cx.db st ∧
        ∃ c ∈ Closure.causes (cx.world base) (cx.model (modelOf T ts)).nodes (cx.model (modelOf T ts)).target st cx.db, c.at_.err = e) ∧
      (cx.reference = .written → ∃ E st, E.Conforms (((modelOf T ts).at cx.case).contractsOf all) ∧ ((cx.model (modelOf T ts)).written E cx.db st).ok = false ∧
        (∃ c ∈ Closure.failures E (cx.model (modelOf T ts)).nodes (cx.model (modelOf T ts)).target st cx.db, c.at_.err = e) ∧
        (∀ c, cx.cause = some c → c.at_.err = e ∧ c ∈ Closure.failures E (cx.model (modelOf T ts)).nodes (cx.model (modelOf T ts)).target st cx.db) ∧
        ∀ c ∈ Closure.failures E (cx.model (modelOf T ts)).nodes (cx.model (modelOf T ts)).target st cx.db, isGuess c.node = false) := by
  have ht := goal_target h cx.case
  obtain ⟨e, he, h1, h2⟩ := runRefutes_placed (m := cx.model (modelOf T ts)) ht hr.2
  refine ⟨e, he, h1, h2, fun hw => ?_⟩
  obtain ⟨e', he', E, st, h3, h4, -, h5⟩ := runRefutes_written (m := cx.model (modelOf T ts)) ht hr.2 hw
  rw [he] at he'; cases he'
  exact ⟨E, st, h3, h4, h5⟩

/-- 題名: （カーネルの答えが正しいという仮定のもとで）確認された反例は、完全な入力テーブルを持つ入力で、要件に反する実行を示す

**A confirmed counterexample, as one statement about the run**: `confirmed_counterexample` with the full tables of
`input_realizable`; a table only a statement of a requirement names has full rows, too. The run that violates the requirement is one the **formal model** of the SQL permits; where the data claim the
evaluation as written, the **resolved trees** of the SQL permit the result shown, too (`counterexample_run`), or an error
(`counterexample_run_failed`).

述べていないこと: 早い評価に依る反例について、解析木の意味がその実行を許すこと。解析木の意味で許されるエラーの種類と場所。形式モデルは、解析木の意味で許される
どの実行も落とさないように作ってあり（`step_preserved`）、それより多くの実行を許すことがある。BigQuery で再現すること。

変数:
* `sha`、`si`、`format`、`toFile` — 変換の段の引数と、出力の指定
* `i`、`L`、`en` — `confirmed_counterexample` と同じ
* `u` — 値の意味を持たない列に入れる中身 -/
theorem confirmed_counterexample_realizable (i : Input) (L : Project)
    (hstep : step sha si = .done format toFile i.translation) (hd : certDeclared L.contracts i.model.toTree)
    (en : Entry) (hen : en ∈ entries i) (hr : en.refutes = true) (hh : en.RefutationHolds i L) (u : U) :
    ∃ (sp : Spec.Proposition) (cx : Counterexample) (ds : List AssumptionDef),
      propositionOf i.system en.evidence = some sp ∧
      en.fact.bind (·.counterexample) = some cx ∧
      ((i.system.commonAssumptions ++ sp.assumptions).map (Spec.refOf i.consts)).map L.assume = ds.map (some ·.toPremise) ∧
      (∃ (F : FullTables U) (H : String → FullTables U), i.translation.Holds cx.case H F ∧ i.translation.History cx.case H ∧ i.model.Matches cx.case F.kept ∧ F.Fits (i.translation.goal.inputs ++ i.translation.goal.present cx.case) ∧ inputsConform (cx.model (readModel i.translation)) F.kept ∧
        (∀ t ∈ i.translation.goal.inputs ++ i.translation.goal.present cx.case, F.kept t.table = cx.db t.table) ∧
        (∀ t, cx.reference = .written → cx.shown = .success t →
          ∃ E : RunWorld, E.Conforms ((cx.model i.model).contractsOf L.contracts) ∧ SqlRun sha si i.translation cx.case E H (.ok t)) ∧
        ∀ e, cx.reference = .written → cx.shown = .failure e →
          ∃ E : RunWorld, E.Conforms ((cx.model i.model).contractsOf L.contracts) ∧ ∃ e', SqlRun sha si i.translation cx.case E H (.error e')) ∧
      (∀ t ∈ i.unread, ∃ rows : List (FullRow U), (∀ r ∈ rows, r.Fits t.columns) ∧ cx.db t.table = some (rows.map FullRow.kept)) ∧
      (∃ base st, cx.Presents (cx.model i.model) L.contracts ds base st) ∧
      match sp.kind with
      | .post => ∃ rd, L.req (Spec.refOf i.consts sp.statement).2 = some rd ∧
          ∃ t, cx.shown = .success t ∧ ∀ base, ¬ @rd.post (i.model.moment (cx.world base)) cx.db t
      | .success => ∃ e, cx.shown = .failure e := by
  obtain ⟨sp, cx, ds, hsp, hfact, hds, -, ⟨base, st, hp⟩, hk⟩ := confirmed_counterexample i L en hen hr hh
  obtain ⟨F, h0, h1, h2, h3, h4⟩ := input_realizable hstep (fun _ _ => rfl) (inputsConform_read hp.runs.input.1) u
  obtain ⟨_, hcs, -⟩ := step_contracts hstep
  have states : i.translation.goal.states = i.translation.states := by
    rcases (step_separate hstep hcs).goal with ⟨-, e⟩ | ⟨-, -, -, -, -, e, -⟩
    · rw [e]
    · exact e
  obtain ⟨H, hH, hh⟩ := (step_separate hstep hcs).history (step_tables hstep) h1
    (fun t ht => by have := h0 t ht; rwa [show (F.kept t.table).isSome = (F t.table).isSome from Option.isSome_map] at this)
    h4 (tied_kept (ts := i.unread) hp.runs states h0 fun t ht => h3 t (List.mem_append_right _ ht))
  refine ⟨sp, cx, ds, hsp, hfact, hds, ⟨F, H, hH, hh, h0, h1, h2, h3, fun t hr ht =>
    ⟨_, counterexample_run hstep ((certDeclared_iff _ _).1 hd).describes hp hr ht h1 h3 hH⟩, fun e hr he =>
    let ⟨E, _, h4, _, h5⟩ := counterexample_run_failed hstep ((certDeclared_iff _ _).1 hd).describes hp hr he h1 h3 hH
    ⟨E, h4, h5⟩⟩, fun t ht => table_realizable u (inputsConform_iff.1 hp.runs.input.1 t (List.mem_append_left _ (List.mem_append_right _ ht))), ⟨base, st, hp⟩, ?_⟩
  cases hkind : sp.kind with
  | post =>
    rw [hkind] at hk
    obtain ⟨rd, hrd, ht, -⟩ := hk
    exact ⟨rd, hrd, ht⟩
  | success =>
    rw [hkind] at hk
    exact hk.1

/-- 題名: 検証が確認した反例のどれについても、複数の文が読む入力の名前だけの行は、反例の実行で実際に起こる読み取りの内容である

**Every counterexample that the verification confirms rests on readings that happen.** If a statement of the run reads the input, the plain name has the rows of a
reading whose statement the run carries out.

述べていないこと: 起こる読み取りが 2 つ以上あるとき、名前だけの行が、そのどれの内容であるか。

変数:
* `i`、`L`、`en` — `confirmed_counterexample` と同じ
* `sp` — 証拠が挙げる命題
* `cx` — 反例のデータ
* `ds` — 命題に明示された前提の定義
* `E`、`st` — 反例の実行の、世界と選択 -/
theorem confirmed_names (i : Input) (L : Project) (en : Entry) (hen : en ∈ entries i) (hr : en.refutes = true) (hh : en.RefutationHolds i L) :
    ∃ (sp : Spec.Proposition) (cx : Counterexample) (ds : List AssumptionDef), propositionOf i.system en.evidence = some sp ∧
      en.fact.bind (·.counterexample) = some cx ∧ ((i.system.commonAssumptions ++ sp.assumptions).map (Spec.refOf i.consts)).map L.assume = ds.map (some ·.toPremise) ∧
      ∃ E st, Runs (cx.model i.model) L.contracts ds E cx.db st ∧ cx.shown.Of ((cx.model i.model).run E cx.db st) ∧ cx.NamesHappen (cx.model i.model) E st := by
  obtain ⟨sp, cx, ds, h1, h2, h3, -, ⟨base, st, hp⟩, -⟩ := confirmed_counterexample i L en hen hr hh
  exact ⟨sp, cx, ds, h1, h2, h3, cx.world base, st, hp.runs, (hp.shows base).1, hp.names⟩

/-! ## The output columns -/

/-- 意味: ノード `node` の列が、どの場合でも、そのテーブルを作る文の解析木の出力の列として、名前・型・順序のとおり `cs` であること。1 つの
問い合わせのノードでは、その文は、その問い合わせである。 -/
def SqlColumns (T : Delivered) (node : String) (cs : List OutputColumn) : Prop :=
  ∀ p, ∃ y ∈ T.trees.nodes p, y.name = T.trees.final node ∧ y.stmt.output.map (·.1) = cs.map (·.name) ∧
    y.stmt.output.mapM (fun c => GoogleSql.Tree.sqlType c.2.type) = .ok (cs.map (·.type))

/-- 題名: 検証が比べる出力の列は、どの場合でも、今回の答えから読んだ、そのノードのテーブルを作る文の、名前・型・順序のとおりの出力の列である

変数:
* `sha`、`si`、`format`、`toFile` — 変換の段の引数と、出力の指定
* `T` — 渡された変換。例: `mart.valid_orders` の変換
* `node` — ノードの名前。自分の名前のテーブルもビューも残さない操作（出力を宣言していないもの、モデルや索引だけを作るもの）は除く。例: `mart.valid_orders`
* `cs` — 読み取った出力の列。例: `order_id`、`customer_id`、`amount_cents`（どれも INT64） -/
theorem outputColumns_of_run {T : Delivered} (h : step sha si = .done format toFile T)
    (node : String) (cs : List OutputColumn) (hown : ∀ n ∈ T.nodes, n.name = node → n.source.own? n.name ≠ none) (hcs : outputColumnsOf T node = some cs) :
    (∃ n ∈ T.nodes, n.name = node) ∧ SqlColumns T node cs := by
  unfold outputColumnsOf at hcs
  cases hf : T.nodes.find? (·.name == node) with
  | none => simp [hf] at hcs
  | some n =>
    simp only [hf, Option.map_some, Option.some.injEq] at hcs
    have hn : n ∈ T.nodes := List.mem_of_find?_eq_some hf
    obtain rfl : n.name = node := by simpa using List.find?_some hf
    subst hcs
    refine ⟨⟨n, hn, rfl⟩, fun p => ?_⟩
    obtain ⟨y, hy, h1, h2, h3⟩ := step_outputs h n hn (hown n hn rfl) p
    exact ⟨y, hy, h1, by simpa [Function.comp_def] using h2, by simpa [Function.comp_def] using h3⟩

/-- 題名: 終了コード 0 のとき、今回の SQL の最終テーブルの出力の列は、名前・型・順序のすべてで、どの命題の文が述べる列とも一致する

**Exit code 0 says that the SQL of the run has the stated columns.** For every proposition the
verification decides on (the proposition of normal execution included), the columns its
statement states are the output columns of the resolved tree that makes the target, in every case: the same
number, in the same order, with the same names — letter case included — and the same types. No
fact of the kernel is used.

述べていないこと: 実際のテーブルの列、下流のビュー、列の説明、STRUCT の中の列、枠組みや BigQuery による
名前の変更。

変数:
* `sha`、`si`、`format`、`toFile` — 変換の段の引数と、出力の指定
* `i` — 検証の入力。例: `mart.valid_orders` の検証の入力
* `L` — プロジェクトの実際の定義
* `p` — 検証の対象の命題。例: `R-01.positive` -/
theorem verified_output_columns (i : Input) (L : Project)
    (hstep : step sha si = .done format toFile i.translation)
    (hshape : L.toReqLib.shape = (libOf i.consts).toReqLib.shape) (h : Cli.exitCode (outcome i) = 0) :
    ∀ p ∈ i.spec.propositions, ∃ rd, L.req p.statement = some rd ∧
      SqlColumns i.translation i.translation.target rd.columns := by
  intro p hp
  have h' : Cli.exitCode (outcomeWith i L) = 0 := by
    rw [outcome_lib_irrelevant i L (libOf i.consts) hshape]
    exact h
  have hv := (verify_iff _ _).1 (outcome_zero i L h')
  obtain ⟨rd, hrd, hc⟩ := hv.columns p hp
  have htarget : (request i).spec.target = i.translation.target := hv.target
  rw [htarget] at hc
  have hread : (checkers i L).outputColumns (request i).impl.version.compiledArtifact i.translation.target =
      outputColumnsOf i.translation i.translation.target := by
    simp only [checkers]
    exact ite_eq_left rfl
  rw [hread] at hc
  exact ⟨rd, hrd, (outputColumns_of_run hstep _ _ (step_target_own hstep) hc).2⟩

/-- 題名: 終了コード 0 のとき、同じ最終テーブルについてのどの 2 つの命題の文も、同じ列（名前・型・順序）を述べている

変数:
* `i` — 検証の入力。例: `mart.valid_orders` の検証の入力
* `L` — プロジェクトの実際の定義
* `p` — 検証の対象の命題の 1 つ。例: `R-01.positive`
* `q` — 検証の対象の命題のもう 1 つ
* `rd` — `p` の文の定義
* `rd'` — `q` の文の定義 -/
theorem verified_columns_agree (i : Input) (L : Project)
    (hshape : L.toReqLib.shape = (libOf i.consts).toReqLib.shape) (h : Cli.exitCode (outcome i) = 0)
    (p q : PropSpec) (hp : p ∈ i.spec.propositions) (hq : q ∈ i.spec.propositions)
    (rd rd' : ReqDef) (hrd : L.req p.statement = some rd) (hrd' : L.req q.statement = some rd') :
    rd.columns = rd'.columns := by
  have h' : Cli.exitCode (outcomeWith i L) = 0 := by
    rw [outcome_lib_irrelevant i L (libOf i.consts) hshape]
    exact h
  have hv := (verify_iff _ _).1 (outcome_zero i L h')
  obtain ⟨a, ha, hca⟩ := hv.columns p hp
  obtain ⟨b, hb, hcb⟩ := hv.columns q hq
  have ha' : L.req p.statement = some a := ha
  have hb' : L.req q.statement = some b := hb
  rw [hrd] at ha'; rw [hrd'] at hb'
  cases ha'; cases hb'
  rw [hca] at hcb
  exact Option.some.inj hcb

/-! ## What the kernel's answers amount to -/

/-- **The kernel's answers about the satisfiability theorems of an item of evidence are
right**: what it accepted is the certified goal it was asked about.

意味: 証拠 1 件の、前提が同時に成り立ちうることの定理についてのカーネルの答えが正しいこと。受理した
定理について、問うた目標（木で述べた充足可能性の目標）が成り立つ。`Entry.ProofHolds` の、充足可能性の
定理についてのもの。 -/
def Entry.WitnessHolds (i : Input) (L : Project) (en : Entry) : Prop :=
  ∀ f x, en.fact = some f → en.expected = some x →
    (f.witness.accepted x.witness = true → f.witness.clean = true →
      x.witness.Certified i.consts L i.model.toTree) ∧
    (∀ w t, f.usedWitness = some w → x.usedWitness = some t → w.accepted t = true →
      w.clean = true → t.Certified i.consts L i.model.toTree)

/-- **What the report says about the rows of the witness is true**, if the kernel's answer is right: the accepted
satisfiability theorem of the stated assumptions proves the form the fact table names (`satShown`).

意味: 前提の両立の定理について、報告が述べる「入力テーブルの行の有無」が正しいこと。受理された定理は、事実の表が挙げる形の命題
（`certShown`）を、今回の実行のモデルの木について証明している。 -/
def Entry.WitnessShows (i : Input) (L : Project) (en : Entry) : Prop :=
  ∀ f x as, en.fact = some f → en.expected = some x → f.witness.accepted x.witness = true → x.witness = .sat as →
    ∃ ds, (as.map (Spec.refOf i.consts)).map L.assume = ds.map (some ·.toPremise) ∧ certShown L.contracts i.model.toTree ds f.witnessRows

/-- 補助定理: 命題 `p` に明示された前提の両立を示す証拠が受理されていれば、そのすべてを同時に満たす実行がある。検証全体が成立したかどうかには依らない。 -/
theorem witness_sat (i : Input) (L : Project) (hwit : ∀ en ∈ entries i, en.WitnessHolds i L) {p : PropSpec} {en : Entry} (hen : en ∈ entries i) {d : Digest}
    (hw : en.witnesses (i.spec.statedFor p) d = true) : ∃ (user : AssumptionSet) (as : List AssumptionDef),
      i.spec.statedFor p = i.premises ++ user ∧ user.map L.assume = as.map (some ·.toPremise) ∧ i.model.satGoal L.contracts as := by
  have hW := hwit en hen
  simp only [entries, List.mem_map] at hen
  obtain ⟨⟨e, k⟩, -, rfl⟩ := hen
  simp only [Entry.witnesses, Bool.and_eq_true, Option.isNone_iff_eq_none] at hw
  obtain ⟨hcx, hw⟩ := hw
  cases hf : (i.facts[k]?).join with
  | none => simp [hf] at hw
  | some f =>
    cases hx : expected i.system e with
    | none => simp [hf, hx] at hw
    | some x =>
      obtain ⟨h1, h2⟩ := hW f x hf hx
      have hx' := hx
      simp only [expected, hcx, Option.map_eq_some_iff] at hx'
      obtain ⟨sp, hsp, rfl⟩ := hx'
      simp only [hf, hx, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hw
      rcases hw with ⟨⟨⟨hst, -⟩, hacc⟩, hcl⟩ | ⟨hu, hw⟩
      · obtain ⟨ds, hds, hg⟩ := h1 hacc hcl
        refine ⟨_, ds, ?_, hds, (certSat_iff _ _ _).1 hg⟩
        rw [propOf_propositionOf, hsp] at hst
        simp only [Option.map_some, Option.some.injEq] at hst
        rw [← hst]
        simp [SpecIdentity.statedFor, Input.spec, Spec.System.identity]
      · cases huw : f.usedWitness with
        | none => simp [huw] at hw
        | some w =>
          cases hew : e.usedWitness with
          | none => simp [huw, hew] at hw
          | some t =>
            simp only [huw, hew, Option.map_some, Bool.and_eq_true] at hw
            obtain ⟨ds, hds, hg⟩ := h2 w (.sat e.used) huw (by simp [hew]) hw.1.2 hw.2
            exact ⟨_, ds, hu.symm, hds, (certSat_iff _ _ _).1 hg⟩

/-- 題名: 終了コード 0 のとき、どの命題でも、明示された前提と、実行が自分で置く前提の、すべてを同時に満たす実行がある（受理された事実が正しいという仮定のもとで）

**An established verification is not vacuous**: for every proposition, the one of normal
execution included, some run satisfies the declared schemas, the contracts, the capacity of the environment and every assumption stated for
the proposition. This holds for closures with logical views, too.

変数:
* `i` — 検証の入力
* `L` — プロジェクトの実際の定義
* `en` — 証拠と事実の組
* `p` — 検証が判定する命題
* `user` — その命題に、名前で挙げて明示された前提の参照
* `as` — その前提の定義 -/
theorem established_satisfiable (i : Input) (L : Project)
    (hwit : ∀ en ∈ entries i, en.WitnessHolds i L)
    (h : Cli.exitCode (outcomeWith i L) = 0) :
    ∀ p ∈ i.spec.propositions, ∃ (user : AssumptionSet) (as : List AssumptionDef),
      i.spec.statedFor p = i.premises ++ user ∧ user.map L.assume = as.map (some ·.toPremise) ∧
        i.model.satGoal L.contracts as := by
  intro p hp
  obtain ⟨-, -, -, d, en, hen, hw⟩ := established_accepted i L h p hp
  exact witness_sat i L hwit hen hw

/-- **The kernel's answers of a run are right.** This is the whole trust the theorems below put in the proof check.

意味: この実行でのカーネルの答えが正しいこと。
* `proofs` — 受理した証明の定理が、問うた目標を証明していること。
* `witnesses` — 受理した充足可能性の定理が、問うた目標を証明していること。
* `declared` — 契約と型付けについての問いを受理したなら、それが成り立つこと。
* `schemas` — 入力テーブルの宣言の読み取りについての問いを受理したなら、定数の木と読み取った値の木が等しいこと。 -/
structure FactsHold (i : Input) (L : Project) : Prop where
  proofs : ∀ en ∈ entries i, en.proofAccepted = true → en.proofClean = true → en.ProofHolds i L
  witnesses : ∀ en ∈ entries i, en.WitnessHolds i L
  shown : ∀ en ∈ entries i, en.WitnessShows i L
  declared : i.certificates.declared = .yes → certDeclared L.contracts i.model.toTree
  schemas : i.certificates.schemas = .yes → schemasTree L.schemas = schemasTree i.declared

theorem FactsHold.model {i : Input} {L : Project} (hf : FactsHold i L) (h : Cli.exitCode (outcomeWith i L) = 0) : Declared i.model L.contracts :=
  (certDeclared_iff _ _).1 (hf.declared (by rw [established_certified i L h]))

/-- 題名: （カーネルの答えが正しいという仮定のもとで）終了コード 0 のとき、証明目標が置いた外部入力テーブルのスキーマは、どれも、プロジェクトの定数の宣言に、ほかの宣言が同じ行について述べる期限を加えたものか、閉包の操作が作る外部テーブルの、書かれた列を持つファイルの行である

**The schemas the goals state are the ones the project declares.** Every input table of the translation other than the files of an external table that an operation
of the closure makes (their columns are those of the CREATE EXTERNAL TABLE statement, and nothing else is said of their rows), with its columns, types and
modes, is the one declaration of that table in the project's constant; only the expiration can be another: where a declaration of the same rows under another
name (a wildcard table and one of its tables) states one, any row may be gone (`Translate.aged`), which permits more runs, never fewer. So a goal has no premise about a column (that it is not NULL,
for example) that the author did not declare, whatever the program that read the constant made of it.

述べていないこと: 実環境のテーブルが、この宣言のとおりであること。

変数:
* `i` — 検証の入力。例: `mart.valid_orders` の検証の入力
* `L` — プロジェクトの実際の定義
* `t` — 閉包が読む外部入力テーブルの、今回の実行での宣言。例: `raw.orders` の 6 列 -/
theorem verified_schemas (i : Input) (L : Project) (hf : FactsHold i L) (h : Cli.exitCode (outcomeWith i L) = 0) :
    ∀ t ∈ i.translation.inputs, (L.schemas.filter (·.table = t.table)).map (Translate.aged (Translate.agesOf L.schemas)) = [t] ∨
      ∃ n ∈ i.translation.nodes, ∃ cols, Translate.filesOf? n.name n.source = some cols ∧ t = Translate.filesTable n.name cols := by
  rw [schemasTree_injective (hf.schemas (by rw [established_certified i L h]))]
  exact established_inputs i L h

/-- 題名: 変換が渡したものは、検証が最初に確かめ直すことを、いつも満たす

**What the conversion delivers is never refused as something it would not deliver** (`deliverable`), whatever the project declares. The verification reads the
declarations again; `hd` says that it read what the conversion was given; `hu` that the tables no statement reads were computed as defined.

**`hd` is not proved of the program.** The program compares the SHA-256 of the documents written from the two lists (`Schema.toJson`, `Json.render`). That
equal digests mean equal documents is the assumption about SHA-256; that equal documents mean equal declarations is proved nowhere. If it failed, this
check could refuse a right translation (exit code 5). It could establish nothing wrongly: the schemas of an established verification are compared with
the constant of the project itself (`verified_schemas`).

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが変換に渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `v` — その変換の結果を受け取った検証の入力 -/
theorem deliverable_of_step {sha : ByteArray → String} {i : Translate.StepInput} {format : Cli.Format} {toFile : Bool} {v : Input}
    (h : Translate.step sha i = .done format toFile v.translation) (hd : Schema.ofJson i.schemas = .ok v.declared)
    (hu : v.unread = unreadOf v.translation v.declared (lookedNames v.system v.consts)) : deliverable v = true := by
  obtain ⟨declared, h1, h2⟩ := Translate.step_inputs_declared h
  cases hd.symm.trans h1
  exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨decide_eq_true (Translate.step_checked h), List.all_eq_true.2 fun t ht => Bool.or_eq_true_iff.2 ((h2 t ht).imp (decide_eq_true ·) Delivered.isFiles_iff.2)⟩, decide_eq_true hu⟩

/-- 意味: 要件体系が名前で挙げた前提すべて（共通の前提と、すべての命題の前提。重複なく）の、検証での参照。正常実行は、このすべての
もとで証明する。 -/
def Input.stated (i : Input) : AssumptionSet := (i.system.commonAssumptions ++ i.system.runAssumptions).map (Spec.refOf i.consts)

/-- An assumption stated for a proposition the verification decides on, other than a premise the run states itself, is one
of the assumptions the requirement system names. -/
theorem Input.statedFor_sub (i : Input) (p : PropSpec) (hp : p ∈ i.spec.propositions)
    (a : String × Digest) (ha : a ∈ i.spec.statedFor p) (hn : a ∉ i.premises) : a ∈ i.stated := by
  simp only [Input.spec, Spec.System.identity, List.mem_map] at hp
  obtain ⟨sp, hsp, rfl⟩ := hp
  simp only [SpecIdentity.statedFor, Input.spec, Spec.System.identity, List.mem_append,
    List.mem_map] at ha
  refine List.mem_map.2 ?_
  rcases ha with (ha | ⟨n, hn', rfl⟩) | ⟨n, hn', rfl⟩
  · exact absurd ha hn
  · exact ⟨n, List.mem_append_left _ hn', rfl⟩
  · refine ⟨n, (Spec.System.mem_runAssumptions _ _).2 ?_, rfl⟩
    rcases List.mem_append.1 hsp with h | h
    · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨sp, h, hn'⟩)
    · simp only [Spec.System.runProposition, Option.toList_map, List.mem_map] at h
      obtain ⟨q, -, rfl⟩ := h
      exact (Spec.System.mem_runAssumptions _ _).1 (List.mem_append_right _ hn')

theorem toPremise_inj {a b : AssumptionDef} (h : a.toPremise = b.toPremise) : a = b := by
  obtain ⟨t, p⟩ := a; obtain ⟨t', q⟩ := b
  simp only [AssumptionDef.toPremise, Premise.mk.injEq, true_and] at h
  obtain ⟨rfl, h⟩ := h
  have e : @p = @q := by
    funext m
    exact congrFun (congrFun h m) ⟨fun _ => .sample, .plain, fun _ _ _ => .error .external, fun _ => .plain⟩
  subst e
  rfl

/-- The definitions of assumptions among the stated ones are among the definitions of all. -/
theorem defs_sub {L : ReqLib} {stated user : AssumptionSet} {as bs : List AssumptionDef} (hsub : ∀ a ∈ user, a ∈ stated)
    (has : user.map L.assume = as.map (some ·.toPremise)) (hbs : stated.map L.assume = bs.map (some ·.toPremise)) :
    ∀ d ∈ as, d ∈ bs := by
  intro d hd
  have h1 : some d.toPremise ∈ user.map L.assume := has ▸ List.mem_map.2 ⟨d, hd, rfl⟩
  obtain ⟨a, ha, hda⟩ := List.mem_map.1 h1
  have h2 : some d.toPremise ∈ bs.map (some ·.toPremise) := hbs ▸ List.mem_map.2 ⟨a, hsub a ha, hda⟩
  obtain ⟨d', hd', he⟩ := List.mem_map.1 h2
  have := toPremise_inj (Option.some.inj he)
  exact this ▸ hd'

/-! ## One verification, end to end -/

/-- 題名: （カーネルの答えが正しいという仮定のもとで）終了コード 0 のとき、作成者のどの命題についても、中核が検証の成立に求めることがすべてそろっている

**Exit code 0 means what the core calls an established verification**, for every postcondition proposition: the queries are typed, no
callee has two contracts, one run in which every table that keeps its content is there meets every premise together, and in every case (which of
these tables are there, which are fully refreshed) no run of the model can fail and every result satisfies the statement.
`bs` are the definitions of all assumptions the requirement system states. The premises the run states itself are part of the core's goal.

変数:
* `i` — 検証の入力。例: `mart.valid_orders` の検証の入力
* `L` — プロジェクトの実際の定義
* `p` — 作成者の命題。例: `R-01.positive`
* `bs` — 要件体系が挙げる前提の全体の定義。例: 「`order_id` は重複しない」
* `rd` — 命題の文の定義。例: 「金額はすべて正」 -/
theorem verified_core (i : Input) (L : Project) (hf : FactsHold i L) (h : Cli.exitCode (outcomeWith i L) = 0) :
    ∃ bs : List AssumptionDef, i.stated.map L.assume = bs.map (some ·.toPremise) ∧ i.model.runGoal L.contracts bs ∧
      ((i.model.decls L.contracts).contracts.map (·.callee)).Nodup ∧ i.model.satGoal L.contracts bs ∧
      ∀ p ∈ i.spec.propositions, p.kind = .post → ∃ rd, L.req p.statement = some rd ∧ ∀ c : Case,
        Closure.WellTyped ((i.model.at c).decls L.contracts) (i.model.at c).nodes ∧
          Closure.Goal ((i.model.at c).decls L.contracts) (i.model.at c).required (i.model.at c).nodes (i.model.at c).target
            (assumeOf (i.model.at c) bs) (postOf rd (i.model.at c).target) := by
  have hne : i.system.propositions ≠ [] := fun hnil => no_proposition_not_established i L hnil h
  obtain ⟨pr, hpr, -, hprk, hpra⟩ := (Spec.System.mem_allPropositions i.system).2 hne
  have hpr' : (⟨pr.id, pr.kind, (Spec.refOf i.consts pr.statement).2,
      pr.assumptions.map (Spec.refOf i.consts)⟩ : PropSpec) ∈ i.spec.propositions := by
    simp only [Input.spec, Spec.System.identity]
    exact List.mem_map_of_mem hpr
  obtain ⟨all, bs, hall, hbs, hsat⟩ := established_satisfiable i L hf.witnesses h _ hpr'
  have hst : all = i.stated := by
    have : i.premises ++ i.stated = i.premises ++ all := by
      rw [← hall]; simp [SpecIdentity.statedFor, Input.spec, Spec.System.identity, Input.stated, hpra]
    exact (List.append_cancel_left this).symm
  subst hst
  obtain ⟨_, _, _, hsub, hnp, -, hasm, hgr⟩ := established_goals_named i L hf.proofs h _ hpr'
  simp only [hprk] at hgr
  have hrun' : i.model.runGoal L.contracts bs :=
    Program.runGoal_mono (defs_sub (fun a ha => Input.statedFor_sub i _ hpr' a (hsub a ha) (hnp a ha)) hasm hbs) hgr
  have hd := hf.model h
  refine ⟨bs, hbs, hrun', hd.distinct, hsat, fun p hp hk => ?_⟩
  obtain ⟨user, rd, as, hsub, hnp, hreq, hasm, hgoal⟩ := established_goals_named i L hf.proofs h p hp
  rw [hk] at hgoal
  exact ⟨rd, hreq, Program.established hd.typed hrun'
    (defs_sub (fun a ha => Input.statedFor_sub i p hp a (hsub a ha) (hnp a ha)) hasm hbs) hgoal⟩

/-- 題名: （カーネルの答えが正しいという仮定のもとで）終了コード 0 のとき、前提をすべて満たす入力で、今回の SQL のどの実行も成功し、どの事後条件も満たし、出力の列は文が述べる列と一致する

**What exit code 0 of a verification says about the SQL of the run.** Let the translation of the input be the one the conversion step
delivered for the hand-over `si` of this run, and let the kernel's answers be right. Then, for every surroundings in which the premises the
run states itself hold (`Setting`) and on whose tables **every assumption the requirement system states** holds:

* the formal model has a run that succeeds, and none that can fail;
* every run the resolved trees permit succeeds;
* for every postcondition proposition, what it leaves in the target satisfies the statement, and the output columns of the SQL are the columns
  the statement states.

解析木の意味で許される実行があることは `verified_run_exists` が示す。

述べていないこと（信頼境界）: 解析器の答えが BigQuery の解決と同じである
こと。解析木の意味が GoogleSQL・枠組み・BigQuery の実際であること。形式意味論が持たない失敗（資源の上限、権限など）が起こらないこと。
前提が実際のデータで成り立つこと。要件の文が正しい要件であること。

変数:
* `sha`、`si`、`format`、`toFile` — 変換の段の引数と、出力の指定
* `i` — 検証の入力。例: `mart.valid_orders` の検証の入力
* `L` — プロジェクトの実際の定義（形は、プログラムが読んだものと同じ）。例: `Shop.amountsPositive` の定義を持つもの
* `c` — 場合。例: どのテーブルも既に在り、全件更新は求められていない
* `E` — 実行日と、外部の処理の答え。例: 2026-12-14
* `F` — 証明目標の語る、宣言されたすべての列を持つテーブル。例: `raw.orders` に 6 列の行が 3 つ
* `H` — 文ごとに、その見つけるテーブルの内容。どの読み取りの内容も、`F` がその名前で持つ。例: どの文にも、同じ `raw.orders`
* `a`、`d` — 要件体系が明示した前提の参照と、その定義。例: `Shop.ordersUnique`
* `res` — この実行の SQL に許される結果。例: 2 行
* `p`、`rd` — 事後条件の命題（検証での識別）と、その文の定義。例: `R-01.positive`、「金額はすべて正」 -/
theorem verified_run (i : Input) (L : Project)
    (hstep : step sha si = .done format toFile i.translation)
    (hshape : L.toReqLib.shape = (libOf i.consts).toReqLib.shape) (hf : FactsHold i L) (h : Cli.exitCode (outcome i) = 0)
    (c : Case) (E : RunWorld) (F : FullTables U) (hs : Setting i.translation i.unread L.contracts c E F)
    {H : String → FullTables U} (hH : i.translation.Holds c H F)
    (ha : ∀ a ∈ i.stated, ∀ d : AssumptionDef, L.assume a = some d.toPremise → @d.holds (i.model.moment E) F.kept) :
    (∀ st, ((i.model.at c).run E F.kept st).ok = true ∧ ((i.model.at c).run E F.kept st).errs = []) ∧
    (∀ res, SqlRun sha si i.translation c E H res → ∃ t, res = .ok t) ∧
    ∀ p ∈ i.spec.propositions, p.kind = .post → ∃ rd, L.req p.statement = some rd ∧
      SqlColumns i.translation i.translation.target rd.columns ∧
      ∀ res, SqlRun sha si i.translation c E H res → ∃ t, res = .ok t ∧ @rd.post (i.model.moment E) F.kept t := by
  have h' : Cli.exitCode (outcomeWith i L) = 0 := by
    rw [outcome_lib_irrelevant i L (libOf i.consts) hshape]
    exact h
  obtain ⟨bs, hbs, hr, -, -, hall⟩ := verified_core i L hf h'
  have hb : ∀ b ∈ bs, @b.holds (i.model.moment E) F.kept := by
    intro b hb
    have h1 : some b.toPremise ∈ i.stated.map L.assume := hbs ▸ List.mem_map.2 ⟨b, hb, rfl⟩
    obtain ⟨a, h1, h2⟩ := List.mem_map.1 h1
    exact ha a h1 b h2
  have hc : i.translation.goal.ContractsOk L.contracts := (hf.model h').describes
  have hR : ∀ st, Runs (i.model.at c) L.contracts bs E F.kept st := fun st =>
    ⟨hs.world, ⟨hs.input, hb⟩, hs.absent, hs.sizes E (GoogleSql.Tree.varies_refl E) st, hs.clock, hs.named⟩
  refine ⟨fun st => ⟨Verify.runGoal.ok (hr c) (hR st), hr c E _ st (hR st)⟩, fun res hv => ?_, fun p hp hk => ?_⟩
  · obtain ⟨t, ht, -⟩ := goals_run (rd := ⟨"", [], fun _ _ => True⟩) hstep hc hr (fun _ _ _ _ _ _ => trivial) hs hH hb hb hv
    exact ⟨t, ht⟩
  · obtain ⟨rd, hreq, he⟩ := hall p hp hk
    obtain ⟨rd', hreq', hcols⟩ := verified_output_columns i L hstep hshape h p hp
    rw [hreq] at hreq'
    cases hreq'
    exact ⟨rd, hreq, hcols, fun res hv => goals_run hstep hc hr (fun c => (goals_iff.2 (he c).2).2) hs hH hb hb hv⟩

/-- 題名: （カーネルの答えが正しいという仮定のもとで）終了コード 0 のとき、どの事後条件についても、その証明が使う前提だけを満たし、形式モデルでエラーが起こりえない入力なら、今回の SQL のどの実行も成功し、その事後条件を満たす

**What exit code 0 says about each postcondition by itself.** `verified_run` speaks about inputs that satisfy every stated assumption. Here
an input only has to satisfy the assumptions the proof of this one postcondition uses; that the model has no error on it takes the place of the others,
which normal execution may need.

述べていないこと: ほかの前提が成り立たず、エラーが起こりうる入力で、それでも成功した実行の結果。

変数:
* `sha`、`si`、`format`、`toFile` — 変換の段の引数と、出力の指定
* `i`、`L`、`c`、`E`、`F`、`H` — `verified_run` と同じ
* `p` — 事後条件の命題（検証での識別）。例: `R-01.positive`
* `user`、`as` — その証明が使う前提の参照と、その定義。例: なし
* `rd` — その文の定義。例: 「金額はすべて正」
* `res` — この実行の SQL に許される結果 -/
theorem verified_post (i : Input) (L : Project)
    (hstep : step sha si = .done format toFile i.translation)
    (hshape : L.toReqLib.shape = (libOf i.consts).toReqLib.shape) (hf : FactsHold i L) (h : Cli.exitCode (outcome i) = 0) :
    ∀ p ∈ i.spec.propositions, p.kind = .post → ∃ (user : AssumptionSet) (rd : ReqDef) (as : List AssumptionDef),
      (∀ a ∈ user, a ∈ i.spec.statedFor p) ∧ (∀ a ∈ user, a ∉ i.premises) ∧ L.req p.statement = some rd ∧
      user.map L.assume = as.map (some ·.toPremise) ∧
      ∀ (c : Case) (E : RunWorld) (F : FullTables U), Setting i.translation i.unread L.contracts c E F → ∀ H : String → FullTables U, i.translation.Holds c H F → (∀ a ∈ as, @a.holds (i.model.moment E) F.kept) →
        ErrorFree (i.model.at c) E F.kept → ∀ res, SqlRun sha si i.translation c E H res → ∃ t, res = .ok t ∧ @rd.post (i.model.moment E) F.kept t := by
  intro p hp hk
  have h' : Cli.exitCode (outcomeWith i L) = 0 := by
    rw [outcome_lib_irrelevant i L (libOf i.consts) hshape]
    exact h
  obtain ⟨user, rd, as, hsub, hnp, hreq, hasm, hgoal⟩ := established_goals_named i L hf.proofs h' p hp
  rw [hk] at hgoal
  exact ⟨user, rd, as, hsub, hnp, hreq, hasm, fun c E F hs H hH ha he res hv =>
    postGoal_run hstep (hf.model h').describes hgoal hs hH ha he hv⟩

/-- 題名: （カーネルの答えが正しいという仮定のもとで）終了コード 0 のとき、前提を満たすどの入力と実行の状況でも、今回の SQL には、成功する実行が許されている

**The statement of `verified_run` about the SQL is not empty**: in the very surroundings it speaks about, the resolved trees permit a run, and
one that succeeds. It is the evaluation in which every condition stays where the SQL has it, whatever the engine chooses.

変数:
* `sha`、`si`、`format`、`toFile` — 変換の段の引数と、出力の指定
* `i`、`L`、`c`、`E`、`F`、`H` — `verified_run` と同じ
* `st` — エンジンの選択。例: 行を書かれた順に処理するもの -/
theorem verified_run_exists (i : Input) (L : Project)
    (hstep : step sha si = .done format toFile i.translation)
    (hshape : L.toReqLib.shape = (libOf i.consts).toReqLib.shape) (hf : FactsHold i L) (h : Cli.exitCode (outcome i) = 0)
    (c : Case) (E : RunWorld) (F : FullTables U) (hs : Setting i.translation i.unread L.contracts c E F)
    {H : String → FullTables U} (hH : i.translation.Holds c H F)
    (ha : ∀ a ∈ i.stated, ∀ d : AssumptionDef, L.assume a = some d.toPremise → @d.holds (i.model.moment E) F.kept) (st : Nat → Step) :
    SqlRun sha si i.translation c E H (.ok ((i.model.at c).written E F.kept st).rows) := by
  have hd := hf.model (L := L) (by rw [outcome_lib_irrelevant i L (libOf i.consts) hshape]; exact h)
  obtain ⟨cs, hcs, -⟩ := step_contracts hstep
  obtain ⟨hr, -⟩ := verified_run i L hstep hshape hf h c E F hs hH ha
  have hw := (Closure.written_of_clean (hd.typed.at c) hs.world hs.input.fits (fun st => (hr st).2) st).1
  have hG := goal_sound hstep hcs
  have := hG.realized c hd.describes hs.world hs.rows (fun _ _ => rfl) (inputsConform_read hs.input).fits st (by rw [← hG.final, i.translation.goal_same.1]; exact hw)
  rw [← hG.final, i.translation.goal_same.1] at this
  exact ⟨cs, hcs, ((step_separate hstep hcs).ev _ _ hH _).2 this⟩

end Flowtract.Verify
