import Flowtract.Verify.Run
import Flowtract.Proto.Faithful

/-!
# Flowtract.Verify.EndToEnd — from the bytes of this run to the statement about its SQL

The theorems of this file compose what is proved about the path the product runs. Their
only hypothesis about the translation is that **`Translate.step` delivered it**:
`Translate.step sha si = .done format toFile T` for the hand-over `si` of the run. No
premise of a meaning-preservation theorem is left as a hypothesis.

## The chain

1. **Bytes to message.** Every answer of the analyzer is decoded with the descriptor set
   of the run. `Proto.decode_faithful`: the answer is an encoding of the decoded message,
   and two answers that decode to the same message carry the same content
   (`Proto.WireEquiv`). Decoding loses nothing.
2. **Message to statement.** The decoded message is read by rules that can be written
   back. `Resolved.read_written`: an accepted message is exactly what the rules write
   back from what they read; `Resolved.read_determines`: two messages read as the same
   statement differ only in the listed ignorable information (`Resolved.Ignorable`; the
   list and its reasons are in the head of `Flowtract.Resolved.Read`);
   `Resolved.read_refuses_unwritten`: a message with anything else is refused.
   `step_statements_faithful` (below) states 1 and 2 for the statements of a delivered
   translation.
3. **Statement to query, node by node, and the closure.** `Translate.step_translated`:
   a delivered translation satisfies every premise of the closure theorem, and each of
   its statements is `Resolved.read` of `Proto.decode` of the answer this call was
   handed for the request `analyze:<node>`. `Translate.step_sound`: on every database
   that conforms to the declared schemas, running those statements (a table statement
   stores its result, a view statement stores nothing and is evaluated by its reader)
   permits exactly the outcomes of the delivered model under `Pipeline.closureSem`.
4. **Model to goal.** The goal of a proposition is `Verify.postGoal` or
   `Verify.successGoal` of `Verify.modelOf T`, whose nodes are `T.model` itself and whose
   meaning is `Pipeline.closureSem` (`modelSem`). `postGoal_run`, `successGoal_run`: a
   goal that holds is a statement about every run of the resolved statements.
5. **Verification to goals.** `Verify.established_goals`: exit code 0 means that every
   goal holds, if the facts the kernel established are true. `verified_run` composes 3,
   4 and 5: exit code 0 of a run whose translation `step` delivered, and true facts,
   give for every proposition the statement about the resolved statements of this run.

## What the chain does not contain (trust boundaries, stated in `Flowtract.TrustBoundary`)

* That the analyzer's answer is the resolution BigQuery makes of the SQL of the node
  against the catalog of the request, and that an answer belongs to its request (matched
  by identifier).
* That `Resolved.QueryStmt.sem` and the run of the statements (`closureStmtsSem`) are
  what GoogleSQL, the framework and BigQuery do; the reasons why the ignorable
  information of step 2 is ignorable are part of this.
* That the fact table is true: the Lean kernel and the verifier's use of it.
* That the shell handed `step` the bytes the module answered, the WebAssembly runtime,
  the operating system, and that the real environment satisfies the declared premises.
-/

namespace Flowtract.Verify

open Flowtract.Sql Flowtract.Pipeline Flowtract.Translate Flowtract.Resolved

variable {U : Type}

/-- The layout of the databases a delivered translation speaks about: for every declared
input table and every node, the positions of the columns the value model keeps.

意味: 変換が対象にするデータベースのレイアウト。宣言された入力テーブルと各ノードのテーブルに
ついて、値のモデルに残す列の位置。 -/
def layout (T : Translation) : Layout := layoutOf (schemasAfter T.sources T.items)

/-! ## The statements of a delivered translation are faithful readings of the answers -/

/-- **Every statement of a delivered translation is read, without loss, from the bytes of
the answer of this call.** If `step` delivered `T`, the descriptor set of the hand-over
is readable as `ds`, and for every node `n` of `T` there are the answer `payload` the
call was handed for the request `analyze:<node>` and its decoded message `m` such that

* `payload` is an encoding of `m`, and every other input that decodes to `m` carries the
  same content (`Proto.WireEquiv`);
* the statement of the node is `Resolved.read m`, and every message that is read as the
  same statement differs from `m` only in the ignorable information
  (`Resolved.Ignorable`).

So the statements the meaning-preservation theorems speak of are functions of the answer
bytes that lose only what the list of ignorable information names.

**`step` が渡した変換のどの文も、今回の呼び出しに渡された答えのバイト列から、情報を落とさずに読んだ
ものである。** `step` が `T` を渡したなら、渡された記述子集合は表 `ds` として読め、`T` のどのノード
`n` についても、要求 `analyze:<ノード>` への答えのバイト列 `payload` と、それを復号したメッセージ `m` が
あって、(1) `payload` は `m` の符号化であり、`m` に復号される入力はどれも同じ内容を運ぶ
（`Proto.WireEquiv`）。(2) ノードの文は `Resolved.read m` であり、同じ文に読まれるメッセージは、`m` と、
無視してよい情報（`Resolved.Ignorable`）だけで違う。

述べていないこと: 答えが、そのノードの SQL の解決であること。無視してよい情報の一覧の理由が正しい
こと（解決済みの木の意味論への信頼の一部）。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `si` — シェルが渡したもの全体。例: `mart.valid_orders` を対象とする最後の段の入力
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか。例: JSON、書かない
* `T` — 渡された変換。例: `mart.valid_orders` 1 ノードの変換
* `n` — そのノード。例: `mart.valid_orders`
* `b'` — `m` に復号される別の入力。例: フィールドの並べ方だけが違うバイト列
* `m'` — 同じ文に読まれる別のメッセージ。例: テーブルの別名だけが違う答え -/
theorem step_statements_faithful (sha : ByteArray → String) (si : StepInput) (format : Cli.Format)
    (toFile : Bool) (T : Translation) (h : step sha si = .done format toFile T) :
    ∃ ds, Proto.Descriptors.ofFileDescriptorSet si.descriptor = .ok ds ∧
      ∀ n ∈ T.nodes, ∃ resp payload m,
        si.responses.find? (·.id == analyzeId n.name) = some resp ∧
        resp.reply = .answer 0 payload ∧
        Proto.decode ds Analyzer.Entry.analyze.responseType payload = .ok m ∧
        Resolved.read m = .ok n.stmt ∧
        Proto.Encodes ds Analyzer.Entry.analyze.responseType m payload ∧
        (∀ b', Proto.decode ds Analyzer.Entry.analyze.responseType b' = .ok m →
          Proto.WireEquiv ds Analyzer.Entry.analyze.responseType payload b') ∧
        ∀ m', Resolved.read m' = .ok n.stmt → Resolved.Ignorable m m' := by
  obtain ⟨ds, hds, hall⟩ := (step_translated sha si format toFile T h).analysed
  refine ⟨ds, hds, fun n hn => ?_⟩
  obtain ⟨-, resp, payload, m, hf, hr, hd, hread⟩ := hall n hn
  exact ⟨resp, payload, m, hf, hr, hd, hread, (Proto.decode_faithful hds hd hd).1,
    fun b' hb' => (Proto.decode_faithful hds hd hb').2,
    fun m' hm' => Resolved.read_determines hread hm'⟩

/-! ## The schema premise of a goal, from the full database -/

/-- **A full database that conforms to the declarations and has every declared input table
gives a value model that satisfies the schema premises of the goals.**

**宣言に合っていて、宣言された入力テーブルがどれも存在するデータベースの値のモデルは、証明目標の
スキーマの前提を満たす。**

変数:
* `T` — `step` が渡した変換。例: `mart.valid_orders` の変換
* `db` — 宣言されたすべての列を持つ入力データベース。例: `raw.orders` に 6 列の行が 3 つ -/
theorem inputsConform_erase (sha : ByteArray → String) (si : StepInput) (format : Cli.Format)
    (toFile : Bool) (T : Translation) (h : step sha si = .done format toFile T)
    (db : FullDb U) (hdb : FullConforms T.sources db)
    (hex : ∀ t ∈ T.sources, (db t.table).isSome = true) :
    inputsConform (modelOf T) (erase (layout T) db) := by
  have e := step_translated sha si format toFile T h
  have hG : ((schemasAfter T.sources T.items).map (·.table)).Nodup := by
    have : (T.items.map Item.table).map (·.table) = T.items.map (·.name) := by
      simp [Item.table, internalTable]
    simpa [schemasAfter, this] using e.nodup
  refine (inputsConform_iff _ _).2 fun t ht => ?_
  have ht' : t ∈ T.sources := ht
  have hfind : (schemasAfter T.sources T.items).find? (·.table == t.table) = some t :=
    find_of_mem hG (List.mem_append_left _ ht')
  -- the same database, seen through the declared input tables only
  let db' : FullDb U := fun n => if n ∈ T.sources.map (·.table) then db n else none
  have hin : ∀ n, n ∈ T.sources.map (·.table) → db' n = db n := fun n hn => by
    simp only [db', hn, ↓reduceIte]
  have hout : ∀ n, n ∉ T.sources.map (·.table) → db' n = none := fun n hn => by
    simp only [db', hn, ↓reduceIte]
  have htn : t.table ∈ T.sources.map (·.table) := List.mem_map_of_mem ht'
  have hdb' : FullConforms (schemasAfter T.sources T.items) db' := by
    intro s hs rows hrows
    by_cases hn : s.table ∈ T.sources.map (·.table)
    · rcases List.mem_append.1 hs with hsrc | hitem
      · rw [hin _ hn] at hrows
        exact hdb s hsrc rows hrows
      · exfalso
        obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hitem
        exact (List.nodup_append.1 e.nodup).2.2 _ hn _ (List.mem_map_of_mem hit)
          (by simp [Item.table, internalTable])
    · rw [hout _ hn] at hrows
      cases hrows
  have hsame : erase (layout T) db t.table = erase (layout T) db' t.table := by
    unfold layout
    rw [erase_eq hfind, erase_eq hfind, hin _ htn]
  cases hrows : db t.table with
  | none =>
    have := hex t ht'
    rw [hrows] at this
    cases this
  | some rowsF =>
    have hrows' : db' t.table = some rowsF := by rw [hin _ htn]; exact hrows
    obtain ⟨rows, hrows0⟩ := conforms_eraseRows hfind hdb' hrows'
    have herase : erase (layout T) db' t.table = some rows := by
      unfold layout
      rw [erase_eq hfind, hrows']
      exact hrows0
    exact ⟨rows, hsame.trans herase, erase_hasSchema hfind hdb' herase⟩

/-! ## A goal that holds speaks about the resolved statements of the run -/

/-- **A postcondition goal of a run speaks about the resolved statements of that run.**
Let `step` have delivered the translation `T`, and let the postcondition goal for the
model of `T` hold. Then, in every execution context, on every database with all declared
columns that conforms to the declared schemas, has every declared input table, and whose
value model satisfies the listed assumptions: every successful outcome of running the
resolved statements of this run for the target — the statements read from the answers of
this call (`step_statements_faithful`) — gives a table that satisfies the statement.

The only hypothesis about the translation is that `step` delivered it.

**実行の事後条件の証明目標は、その実行の解決済みの文について述べている。** `step` が変換 `T` を渡し、
`T` のモデルについて事後条件の証明目標が成り立つとする。このとき、どの実行時の文脈でも、宣言された
すべての列を持ち、宣言に合っていて、宣言された入力テーブルがどれも存在し、値のモデルが並べた前提を
満たすデータベースについて、今回の実行の解決済みの文（今回の呼び出しに渡された答えから読んだ文）を
実行して成功したときの対象のテーブルは、要件の文の条件を満たす。

変換についての前提は、`step` がそれを渡したことだけである。

述べていないこと: 解決済みの文のこの実行が、枠組みと BigQuery の実際の実行であること。解析器の
答えが、その SQL の解決であること。実際の環境が、宣言と前提を満たすこと。

変数:
* `sha`、`si`、`format`、`toFile`、`T` — `step_statements_faithful` と同じ
* `rd` — 要件の文。例: 「金額はすべて正」
* `as` — 前提の定義の並び。例: 前提なし
* `ctx` — 実行時の文脈。例: 現在時刻 2026-12-14 09:00 (UTC)
* `db` — 宣言されたすべての列を持つ入力データベース。例: `raw.orders` に 6 列の行が 3 つ
* `t` — 解決済みの文の実行が成功して得た対象のテーブル。例: 2 行 -/
theorem postGoal_run (sha : ByteArray → String) (si : StepInput) (format : Cli.Format)
    (toFile : Bool) (T : Translation) (h : step sha si = .done format toFile T)
    (rd : ReqDef) (as : List AssumptionDef) (hgoal : postGoal (modelOf T) rd as)
    (ctx : Ctx) (db : FullDb U) (hdb : FullConforms T.sources db)
    (hex : ∀ t ∈ T.sources, (db t.table).isSome = true)
    (has : ∀ a ∈ as, a.holds (erase (layout T) db)) (t : Table)
    (hrun : closureStmtsSem (coreEnv ctx) (layout T) T.stmts T.target db (.success t)) :
    rd.post (erase (layout T) db) t :=
  hgoal ctx _ t ⟨inputsConform_erase sha si format toFile T h db hdb hex, has⟩
    ((step_sound sha si format toFile T h ctx db hdb (.success t)).1 hrun)

/-- **A success goal of a run speaks about the resolved statements of that run.** Under
the hypotheses of `postGoal_run`, with the success goal in place of the postcondition
goal: running the resolved statements of this run for the target has a successful
outcome, and no failing and no diverging one.

**実行の成功の保証の証明目標は、その実行の解決済みの文について述べている。** `postGoal_run` と同じ
前提で、成功の保証の証明目標が成り立つなら、今回の実行の解決済みの文の実行は、対象について成功する
結果を持ち、失敗する結果も終わらない結果も持たない。

変数は `postGoal_run` と同じ。`o` は対象についての任意の結果。 -/
theorem successGoal_run (sha : ByteArray → String) (si : StepInput) (format : Cli.Format)
    (toFile : Bool) (T : Translation) (h : step sha si = .done format toFile T)
    (rd : ReqDef) (as : List AssumptionDef) (hgoal : successGoal (modelOf T) rd as)
    (ctx : Ctx) (db : FullDb U) (hdb : FullConforms T.sources db)
    (hex : ∀ t ∈ T.sources, (db t.table).isSome = true)
    (has : ∀ a ∈ as, a.holds (erase (layout T) db)) :
    (∃ t, closureStmtsSem (coreEnv ctx) (layout T) T.stmts T.target db (.success t)) ∧
      ∀ o, closureStmtsSem (coreEnv ctx) (layout T) T.stmts T.target db o → ∃ t, o = .success t := by
  obtain ⟨⟨t, ht⟩, hall⟩ := hgoal ctx _
    ⟨inputsConform_erase sha si format toFile T h db hdb hex, has⟩
  exact ⟨⟨t, (step_sound sha si format toFile T h ctx db hdb (.success t)).2 ht⟩,
    fun o ho => hall o ((step_sound sha si format toFile T h ctx db hdb o).1 ho)⟩

/-! ## One verification, end to end -/

/-- **What exit code 0 of a verification says about the SQL of the run.** Let the
translation of the input be the one `Translate.step` delivered for the hand-over `si` of
this run, let the verification end with exit code 0, and let the accepted facts be true
(`hproof`: whenever the fact table accepts a proof theorem with allowed axioms, the
concrete goal it was compared with holds, `Entry.ProofHolds`; `L` is the library of what
the named constants are, with the shapes the program read). Then for every proposition of
the requirement system there are assumptions `user` among those stated for it, defined by
`L` as `as`, and the definition `rd` of its statement, such that in every execution
context, on every database with all declared columns that conforms to the declared
schemas, has every declared input table and whose value model satisfies `as`:

* for a postcondition proposition, every successful outcome of running the resolved
  statements of this run for the target gives a table that satisfies `rd`;
* for a success proposition, running them has a successful outcome and no other.

The resolved statements are the ones read from the answer bytes of this run
(`step_statements_faithful`). No hypothesis about the translation is left other than that
`step` delivered it.

**検証の終了コード 0 が、その実行の SQL について述べること。** 入力の変換が、今回の実行の受け渡し `si` に
対して `Translate.step` が渡したものであり、検証が終了コード 0 で終わり、受理された事実が正しい
（`hproof`: 事実の表が証明の定理を認められた公理だけで受理しているときは、比べた相手の具体的な目標が
成り立つ。`L` は名前で挙げた定数の実際の定義のライブラリで、形はプログラムが読んだものと同じ）と
する。このとき、要件体系のどの命題についても、その命題に明示された前提の中の前提 `user`（`L` での
定義は `as`）と、命題の文の定義 `rd` があって、どの実行時の文脈でも、宣言されたすべての列を持ち、
宣言に合っていて、宣言された入力テーブルがどれも存在し、値のモデルが `as` を満たすデータベースに
ついて、(事後条件の命題なら) 今回の実行の解決済みの文を実行して成功したときの対象のテーブルは `rd` の
条件を満たし、(成功の保証の命題なら) その実行は成功する結果を持ち、ほかの結果を持たない。

解決済みの文は、今回の実行の答えのバイト列から読んだものである（`step_statements_faithful`）。変換に
ついての前提は、`step` がそれを渡したことだけである。

述べていないこと（信頼境界）: 事実の表が正しいこと（Lean のカーネルと、検査のプログラムによる
その使い方）。解析器の答えが BigQuery の解決と同じであること。解決済みの文の意味論と実行が、
GoogleSQL・枠組み・BigQuery の実際であること。シェルが `step` に、モジュールの答えのバイト列を
そのまま渡したこと。実際の環境が、宣言と前提を満たすこと。要件の文が正しい要件であること。

変数:
* `sha`、`si`、`format`、`toFile` — `step_statements_faithful` と同じ
* `i` — 検証の入力。例: `mart.valid_orders` の検証の入力
* `L` — プロジェクトの実際の定義のライブラリ。例: `Shop.amountsPositive` の定義を持つライブラリ
* `p` — 要件体系の命題（検証での識別）。例: `R-01.positive` の事後条件
* `user` — 証明が使う、名前で挙げた前提の参照。例: なし
* `rd` — 命題の文の定義。例: 「金額はすべて正」
* `as` — `user` の定義。例: なし
* `ctx` — 実行時の文脈。例: 現在時刻 2026-12-14 09:00 (UTC)
* `db` — 宣言されたすべての列を持つ入力データベース。例: `raw.orders` に 6 列の行が 3 つ -/
theorem verified_run (sha : ByteArray → String) (si : StepInput) (format : Cli.Format)
    (toFile : Bool) (i : Input) (L : ReqLib)
    (hstep : step sha si = .done format toFile i.translation)
    (hshape : L.shape = (libOf i.consts).shape)
    (hproof : ∀ en ∈ entries i, en.proofAccepted = true → en.proofClean = true →
      en.ProofHolds i L)
    (h : Cli.exitCode (outcome i) = 0) :
    ∀ p ∈ i.spec.propositions, ∃ (user : AssumptionSet) (rd : ReqDef) (as : List AssumptionDef),
      (∀ a ∈ user, a ∈ i.spec.statedFor p) ∧
      L.req p.statement = some rd ∧ user.map L.assume = as.map some ∧
      ∀ (ctx : Ctx) (db : FullDb U), FullConforms i.translation.sources db →
        (∀ t ∈ i.translation.sources, (db t.table).isSome = true) →
        (∀ a ∈ as, a.holds (erase (layout i.translation) db)) →
        match p.kind with
        | .post => ∀ t, closureStmtsSem (coreEnv ctx) (layout i.translation) i.translation.stmts
              i.translation.target db (.success t) → rd.post (erase (layout i.translation) db) t
        | .success =>
            (∃ t, closureStmtsSem (coreEnv ctx) (layout i.translation) i.translation.stmts
              i.translation.target db (.success t)) ∧
            ∀ o, closureStmtsSem (coreEnv ctx) (layout i.translation) i.translation.stmts
              i.translation.target db o → ∃ t, o = .success t := by
  intro p hp
  have h' : Cli.exitCode (outcomeWith i L) = 0 := by
    rw [outcome_lib_irrelevant i L (libOf i.consts) hshape]
    exact h
  obtain ⟨user, rd, as, hsub, hreq, hasm, hgoal⟩ := established_goals i L hproof h' p hp
  refine ⟨user, rd, as, hsub, hreq, hasm, fun ctx db hdb hex has => ?_⟩
  cases hk : p.kind with
  | post =>
    rw [hk] at hgoal
    exact fun t hrun => postGoal_run sha si format toFile i.translation hstep rd as hgoal ctx db
      hdb hex has t hrun
  | success =>
    rw [hk] at hgoal
    exact successGoal_run sha si format toFile i.translation hstep rd as hgoal ctx db hdb hex has

end Flowtract.Verify
