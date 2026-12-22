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
   back. `GoogleSql.Resolved.read_written`: an accepted message is exactly what the rules write
   back from what they read; `GoogleSql.Resolved.read_determines`: two messages read as the same
   statement differ only in the listed ignorable information (`GoogleSql.Resolved.Ignorable`; the
   list and its reasons are in the head of `Flowtract.GoogleSql.Resolved.Read`);
   `GoogleSql.Resolved.read_refuses_unwritten`: a message with anything else is refused.
   `step_statements_faithful` (below) states 1 and 2 for the statements of a delivered
   translation.
3. **Statement to query, node by node, and the closure.** `Translate.step_translated`:
   a delivered translation satisfies every premise of the closure theorem, and each of
   its statements is `GoogleSql.Resolved.read` of `Proto.decode` of the answer this call was
   handed for the request `analyze:<node>`. `Translate.step_sound`: on every database
   that conforms to the declared schemas, running those statements (a table statement
   stores its result, a view statement stores nothing and is evaluated by its reader)
   permits exactly the outcomes of the delivered model under `Pipeline.closureSem`.
4. **Model to goal.** The goal of a proposition is `Verify.postGoal` or
   `Verify.successGoal` of `Verify.modelOf T`, whose nodes are `T.model` itself and whose
   meaning is `Pipeline.closureSem` (`modelSem`). `postGoal_run`, `successGoal_run`: a
   goal that holds is a statement about every run of the resolved statements.
5. **Verification to goals.** `Verify.established_goals`: exit code 0 means that every
   goal holds, if the facts the kernel established are true. The kernel is asked about
   the goal written over the tree of the model (`Verify.GoalTerm.Certified`); that this
   is the goal of the model of the run is a theorem (`Verify.certPost_iff`).
   `verified_run` composes 3, 4 and 5: exit code 0 of a run whose translation `step`
   delivered, and true facts, give for every proposition the statement about the
   resolved statements of this run. `verified_normal_run` is the statement for the run
   as a whole: under all stated assumptions the resolved statements run to a successful
   result, to nothing else, and every successful result satisfies every postcondition
   statement — the proposition of normal execution, which every verification has to
   prove, joined with the postcondition propositions.

## What the chain does not contain (trust boundaries, stated in `Flowtract.TrustBoundary`)

* That the analyzer's answer is the resolution BigQuery makes of the SQL of the node
  against the catalog of the request, and that an answer belongs to its request (matched
  by identifier).
* That `GoogleSql.Resolved.QueryStmt.sem` and the run of the statements (`closureStmtsSem`) are
  what GoogleSQL, the framework and BigQuery do; the reasons why the ignorable
  information of step 2 is ignorable are part of this.
* That the fact table is true: the Lean kernel and the verifier's use of it (which
  question it asks, about which tree literal, and that it records the answer).
* That the shell handed `step` the bytes the module answered, the WebAssembly runtime,
  the operating system, and that the real environment satisfies the declared premises.
-/

namespace Flowtract.Verify

open Flowtract.GoogleSql Flowtract.Pipeline Flowtract.Translate Flowtract.GoogleSql.Resolved

variable {U : Type}

/-- The layout of the databases a delivered translation speaks about: for every declared
input table and every node, the positions of the columns the value model keeps.

意味: 変換が対象にするデータベースのレイアウト。宣言された入力テーブルと各ノードのテーブルに
ついて、値のモデルに残す列の位置。 -/
def layout (T : Translation) : Layout := layoutOf (schemasAfter T.sources T.items)

/-! ## The statements of a delivered translation are faithful readings of the answers -/

/-- 題名: 変換が渡されたなら、各ノードの文は今回の解析器の答えのバイト列を復号して読んだもので、無視してよい情報のほかは落としていない

**Every statement of a delivered translation is read, without loss, from the bytes of
the answer of this call.** If `step` delivered `T`, the descriptor set of the hand-over
is readable as `ds`, and for every node `n` of `T` there are the answer `payload` the
call was handed for the request `analyze:<node>` and its decoded message `m` such that

* `payload` is an encoding of `m`, and every other input that decodes to `m` carries the
  same content (`Proto.WireEquiv`);
* the statement of the node is `GoogleSql.Resolved.read m`, and every message that is read as the
  same statement differs from `m` only in the ignorable information
  (`GoogleSql.Resolved.Ignorable`).

So the statements the meaning-preservation theorems speak of are functions of the answer
bytes that lose only what the list of ignorable information names.

**`step` が渡した変換のどの文も、今回の呼び出しに渡された答えのバイト列から、情報を落とさずに読んだ
ものである。** `step` が `T` を渡したなら、渡された記述子集合は表 `ds` として読め、`T` のどのノード
`n` についても、要求 `analyze:<ノード>` への答えのバイト列 `payload` と、それを復号したメッセージ `m` が
あって、(1) `payload` は `m` の符号化であり、`m` に復号される入力はどれも同じ内容を運ぶ
（`Proto.WireEquiv`）。(2) ノードの文は `GoogleSql.Resolved.read m` であり、同じ文に読まれるメッセージは、`m` と、
無視してよい情報（`GoogleSql.Resolved.Ignorable`）だけで違う。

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
        Proto.decode ds GoogleSql.Analyzer.Entry.analyze.responseType payload = .ok m ∧
        GoogleSql.Resolved.read m = .ok n.stmt ∧
        Proto.Encodes ds GoogleSql.Analyzer.Entry.analyze.responseType m payload ∧
        (∀ b', Proto.decode ds GoogleSql.Analyzer.Entry.analyze.responseType b' = .ok m →
          Proto.WireEquiv ds GoogleSql.Analyzer.Entry.analyze.responseType payload b') ∧
        ∀ m', GoogleSql.Resolved.read m' = .ok n.stmt → GoogleSql.Resolved.Ignorable m m' := by
  obtain ⟨ds, hds, hall⟩ := (step_translated sha si format toFile T h).analysed
  refine ⟨ds, hds, fun n hn => ?_⟩
  obtain ⟨-, resp, payload, m, hf, hr, hd, hread⟩ := hall n hn
  exact ⟨resp, payload, m, hf, hr, hd, hread, (Proto.decode_faithful hds hd hd).1,
    fun b' hb' => (Proto.decode_faithful hds hd hb').2,
    fun m' hm' => GoogleSql.Resolved.read_determines hread hm'⟩

/-! ## The schema premise of a goal, from the full database -/

theorem eraseRow_get : ∀ {is : List Nat} {full : FullRow U} {r : Row}, eraseRow is full = some r →
    ∀ {p i : Nat}, is[p]? = some i → ∃ x : Value, full[i]? = some (Cell.v x) ∧ r[p]? = some x
  | [], _, _, _, p, i, hp => by simp at hp
  | j :: is, full, r, h, p, i, hp => by
    simp only [eraseRow] at h
    split at h
    · rename_i x rest hx hrest
      cases h
      cases p with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
        subst hp
        exact ⟨x, hx, rfl⟩
      | succ q =>
        simp only [List.getElem?_cons_succ] at hp ⊢
        exact eraseRow_get hrest hp
    · cases h

theorem eraseRow_length : ∀ {is : List Nat} {full : FullRow U} {r : Row},
    eraseRow is full = some r → r.length = is.length
  | [], _, _, h => by
    simp only [eraseRow, Option.some.injEq] at h
    subst h
    rfl
  | j :: is, full, r, h => by
    simp only [eraseRow] at h
    split at h
    · rename_i x rest hx hrest
      cases h
      simp [eraseRow_length hrest]
    · cases h

theorem eraseRows_mem : ∀ {kept : List Nat} {full : List (FullRow U)} {rows : Table},
    eraseRows kept full = some rows → ∀ r ∈ rows, ∃ rF ∈ full, eraseRow kept rF = some r
  | _, [], _, h, r, hr => by
    simp only [eraseRows, Option.some.injEq] at h
    subst h
    cases hr
  | kept, f :: fs, rows, h, r, hr => by
    simp only [eraseRows] at h
    split at h
    · rename_i a b ha hb
      cases h
      rcases List.mem_cons.1 hr with rfl | hr
      · exact ⟨f, List.mem_cons_self, ha⟩
      · obtain ⟨rF, hrF, he⟩ := eraseRows_mem hb r hr
        exact ⟨rF, List.mem_cons_of_mem _ hrF, he⟩
    · cases h

/-- **The cells of the columns declared REQUIRED that the value model keeps hold a value
that is not NULL.** For every declared table of the list that the database has, every row
and every declared column with the mode REQUIRED whose position is one the value model keeps
(`Schema.Table.kept`): the cell of the row at that position holds a value of the value model
that is not NULL.

This is the part about modes of the outside premise "the real table has the declared schema"
(`GoogleSql.Resolved.FullConforms` is the part about columns and types). It is a hypothesis of every
theorem below that turns a goal into a statement about the run (`postGoal_run`,
`verified_run`, …), because the goals are stated for inputs without NULL in those columns
(`InputRow`); the theorems about the conversion (`Translate.step_sound`,
`GoogleSql.Resolved.convert_preserves`) do not need it and hold with NULL there as well.

Nothing is said about a REQUIRED column outside the value model: its cell holds a content of
the abstract type `U`, and the model has no notion of NULL for such a content. Nothing is
needed either: no converted statement reads such a column (`GoogleSql.Resolved.unread_irrelevant`),
and a requirement statement or an assumption cannot refer to it.

意味: 宣言のモードが REQUIRED で、値のモデルに残る列のマスに、NULL でない値が入っていること。一覧の、
データベースが持つどのテーブルのどの行についても、モードが REQUIRED で、位置が値のモデルに残る位置
（`Schema.Table.kept`）である宣言の列のマスは、NULL でない値を持つ。「実際のテーブルが宣言どおりのスキーマを
持つ」という外部の前提のうち、列のモードについての部分である（列と型についての部分が `FullConforms`）。
値のモデルに残らない REQUIRED の列に
ついては何も述べない: そのマスの中身は抽象的な型 `U` の値で、モデルは、その中身について NULL という概念を
持たない。

例: `amount_cents` が INT64 REQUIRED なら、どの行もそのマスに NULL でない整数を持つ。TIMESTAMP REQUIRED の
列のマスの中身については、何も述べない。 -/
def FullRequired (schemas : List Schema.Table) (db : FullDb U) : Prop :=
  ∀ t ∈ schemas, ∀ rows, db t.table = some rows → ∀ r ∈ rows,
    ∀ (i : Nat) (c : Schema.Column), i ∈ t.kept → t.columns[i]? = some c → c.mode = .required →
      ∃ d, r[i]? = some (Cell.v (some d))

/-- 題名: 変換が渡され、全列を持つデータベースが宣言（列・型・REQUIRED）に合い入力テーブルがすべて在るなら、その値のモデルはスキーマの前提を満たす

**A full database that conforms to the declarations — columns, types and the mode
REQUIRED of the columns the value model keeps — and has every declared input table gives a
value model that satisfies the schema premises of the goals.**

**宣言に合っていて（列と型について `FullConforms`、値のモデルに残る REQUIRED の列に NULL が無いことについて
`FullRequired`）、宣言された入力テーブルがどれも存在するデータベースの値のモデルは、証明目標の
スキーマの前提を満たす。** 行が余分な値を持たないこと（`InputRow.width`）は、見え方の作り方から出る。

変数:
* `T` — `step` が渡した変換。例: `mart.valid_orders` の変換
* `db` — 宣言されたすべての列を持つ入力データベース。例: `raw.orders` に 6 列の行が 3 つ -/
theorem inputsConform_erase (sha : ByteArray → String) (si : StepInput) (format : Cli.Format)
    (toFile : Bool) (T : Translation) (h : step sha si = .done format toFile T)
    (db : FullDb U) (hdb : FullConforms T.sources db) (hreq : FullRequired T.sources db)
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
    refine ⟨rows, hsame.trans herase, fun r hr => ?_⟩
    obtain ⟨rF, hrF, he⟩ := eraseRows_mem hrows0 r hr
    refine ⟨erase_hasSchema hfind hdb' herase r hr, ?_, fun p hp hnull => ?_⟩
    · simpa [Schema.Table.kept, Schema.Table.modelSchema] using eraseRow_length he
    · obtain ⟨i, c, hk, hc, hm⟩ := Schema.Table.mem_modelRequired.1 hp
      obtain ⟨d, hd⟩ := hreq t ht' rowsF hrows rF hrF i c (List.mem_of_getElem? hk) hc hm
      obtain ⟨x, hx, hrp⟩ := eraseRow_get he hk
      rw [hd] at hx
      cases hx
      rw [hnull] at hrp
      cases hrp

/-! ## A goal that holds speaks about the resolved statements of the run -/

/-- 題名: 事後条件の証明目標が成り立てば、宣言に合い（REQUIRED の列に NULL が無いことを含む）、宣言された入力テーブルがすべて在り、並べた前提を満たす入力では、今回の SQL の成功した実行の結果は要件の文を満たす

**A postcondition goal of a run speaks about the resolved statements of that run.**
Let `step` have delivered the translation `T`, and let the postcondition goal for the
model of `T` hold. Then, in every execution context, on every database with all declared
columns that conforms to the declared schemas (columns, types and no NULL in a column
declared REQUIRED that the value model keeps), has every declared input table, and whose
value model satisfies the listed assumptions: every successful outcome of running the
resolved statements of this run for the target — the statements read from the answers of
this call (`step_statements_faithful`) — gives a table that satisfies the statement.

The only hypothesis about the translation is that `step` delivered it.

**実行の事後条件の証明目標は、その実行の解決済みの文について述べている。** `step` が変換 `T` を渡し、
`T` のモデルについて事後条件の証明目標が成り立つとする。このとき、どの実行時の文脈でも、宣言された
すべての列を持ち、宣言に合っていて（列と型、値のモデルに残る REQUIRED の列に NULL が無いこと）、宣言された
入力テーブルがどれも存在し、値のモデルが並べた前提を満たすデータベースについて、今回の実行の解決済みの文（今回の呼び出しに渡された答えから読んだ文）を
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
    (ctx : Ctx) (db : FullDb U) (hdb : FullConforms T.sources db) (hreq : FullRequired T.sources db)
    (hex : ∀ t ∈ T.sources, (db t.table).isSome = true)
    (has : ∀ a ∈ as, a.holds (erase (layout T) db)) (t : Table)
    (hrun : closureStmtsSem (coreEnv ctx) (layout T) T.stmts T.target db (.success t)) :
    rd.post (erase (layout T) db) t :=
  hgoal ctx _ t ⟨inputsConform_erase sha si format toFile T h db hdb hreq hex, has⟩
    ((step_sound sha si format toFile T h ctx db hdb (.success t)).1 hrun)

/-- 題名: 成功の保証の証明目標が成り立てば、宣言に合い（REQUIRED の列に NULL が無いことを含む）、宣言された入力テーブルがすべて在り、並べた前提を満たす入力では、今回の SQL の実行には成功する結果があり、失敗する結果も終わらない結果も無い

**A success goal of a run speaks about the resolved statements of that run.** Under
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
    (ctx : Ctx) (db : FullDb U) (hdb : FullConforms T.sources db) (hreq : FullRequired T.sources db)
    (hex : ∀ t ∈ T.sources, (db t.table).isSome = true)
    (has : ∀ a ∈ as, a.holds (erase (layout T) db)) :
    (∃ t, closureStmtsSem (coreEnv ctx) (layout T) T.stmts T.target db (.success t)) ∧
      ∀ o, closureStmtsSem (coreEnv ctx) (layout T) T.stmts T.target db o → ∃ t, o = .success t := by
  obtain ⟨⟨t, ht⟩, hall⟩ := hgoal ctx _
    ⟨inputsConform_erase sha si format toFile T h db hdb hreq hex, has⟩
  exact ⟨⟨t, (step_sound sha si format toFile T h ctx db hdb (.success t)).2 ht⟩,
    fun o ho => hall o ((step_sound sha si format toFile T h ctx db hdb o).1 ho)⟩

/-- 題名: 確認された反例が示す結果は、ある実行文脈で、宣言に合い値のモデルでの見え方が反例の入力であるどの入力データベースでも、解析器の答えから読んだ解決済みの文の実行としても許される

**A counterexample of the model of a run is a run of the resolved statements of that
run.** Let `step` have delivered `T`, and let `cx` be a confirmed candidate for the model
of `T` (`Counterexample.Presents`). Then there is an execution context in which, on every
database with all declared columns that conforms to the declared schemas and whose view
through the value model is the input of `cx`, running the resolved statements read from
the analyzer's answers of this run for the target permits the presented outcome of `cx`.

So the violating run of a counterexample is not an artefact of the conversion into the
formal model: the resolved statements permit it too. That a database with all declared
columns exists whose view is the input of `cx` is `counterexample_realizable` below.
Nothing is said about BigQuery — that the semantics of the resolved statements is what
BigQuery does is a trust statement.

**実行のモデルでの反例は、その実行の解決済みの文の実行である。** `step` が `T` を渡し、`cx` が `T` の
モデルについて確かめられた候補（`Counterexample.Presents`）なら、ある実行時の文脈で、宣言された列を
すべて持ち、宣言されたスキーマに合い、値のモデルを通した見え方が `cx` の入力であるどのデータベースの
上でも、今回の実行の解析器の答えから読んだ解決済みの文を対象について実行すると、`cx` の提示した結果が
許される。反例の実行は、形式モデルへの変換が作り出したものではない。見え方が `cx` の入力になる、宣言
された列をすべて持つデータベースが存在することは、下の `counterexample_realizable` が示す。BigQuery に
ついては何も述べない。

変数:
* `sha` — SHA-256 の関数。例: 製品が使う実装
* `si` — 変換の 1 段の入力。例: 今回の実行の引き渡し
* `format`、`toFile` — 出力の形式と、ファイルに書くか。例: JSON、書かない
* `T` — 渡された変換。例: WHERE の条件を外した `mart.valid_orders` の変換
* `as` — 前提の並び。例: 前提なし
* `cx` — 反例のデータ。例: 金額が `0` の注文 1 件と、その注文を含む出力
* `db` — 宣言された列をすべて持つデータベース。例: `raw.orders` に、TIMESTAMP の列も持つ 1 行 -/
theorem counterexample_run (sha : ByteArray → String) (si : StepInput) (format : Cli.Format)
    (toFile : Bool) (T : Translation) (h : step sha si = .done format toFile T)
    (as : List AssumptionDef) (cx : Counterexample) (hp : cx.Presents (modelOf T) as) :
    ∃ ctx : Ctx, ∀ db : FullDb U, FullConforms T.sources db → erase (layout T) db = cx.db →
      closureStmtsSem (coreEnv ctx) (layout T) T.stmts T.target db cx.outcome := by
  obtain ⟨-, -, ⟨ctx, hrun⟩, -⟩ := hp
  refine ⟨ctx, fun db hdb he => ?_⟩
  rw [← he] at hrun
  exact (step_sound sha si format toFile T h ctx db hdb cx.outcome).2 hrun

/-! ## The input of a counterexample is the view of a database with all declared columns -/

/-- 意味: 値のモデルの行から、宣言されたすべての列を持つ行を作る。値の意味論が扱える列のマスには、値の
モデルの行の値を順に入れ、扱わない型の列のマスには、中身 `u` を入れる。

例: 列が（INT64、TIMESTAMP、BOOL）で、値のモデルの行が（`7`、FALSE）なら、（値 `7`、`u`、値 FALSE）。 -/
def fillRow (u : U) : List Schema.Column → Row → FullRow U
  | [], _ => []
  | c :: cs, r =>
    match c.sem?, r with
    | some _, x :: xs => .v x :: fillRow u cs xs
    | some _, [] => .v none :: fillRow u cs []
    | none, _ => .o u :: fillRow u cs r

theorem fillRow_length (u : U) : ∀ (cs : List Schema.Column) (r : Row),
    (fillRow u cs r).length = cs.length
  | [], _ => rfl
  | c :: cs, r => by
    unfold fillRow
    split <;> simp [fillRow_length u cs]

theorem hasSchema_cons {v : Value} {xs : Row} {s : SqlType} {S : GoogleSql.Schema}
    (h : Row.HasSchema (v :: xs) (s :: S)) : Value.HasType v s ∧ Row.HasSchema xs S := by
  refine ⟨?_, fun i t hi => ?_⟩
  · obtain ⟨x, hx, hty⟩ := h 0 s rfl
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
    exact hx ▸ hty
  · simpa using h (i + 1) t (by simpa using hi)

theorem hasSchema_head {r : Row} {s : SqlType} {S : GoogleSql.Schema} (h : Row.HasSchema r (s :: S)) :
    ∃ v xs, r = v :: xs := by
  obtain ⟨x, hx, -⟩ := h 0 s rfl
  cases r with
  | nil => simp at hx
  | cons v xs => exact ⟨v, xs, rfl⟩

/-- The filled row has, at every position whose column the value semantics covers, a value
of the declared type. -/
theorem fillRow_typed (u : U) : ∀ (cs : List Schema.Column) (n : Nat) (r : Row),
    Row.HasSchema r ((Schema.keptFrom n cs).map (·.2)) →
    ∀ (i : Nat) (c : Schema.Column) (s : SqlType), cs[i]? = some c → c.sem? = some s →
      ∃ x : Value, (fillRow u cs r)[i]? = some (Cell.v x) ∧ Value.HasType x s
  | [], _, _, _, i, c, s, hc, _ => by simp at hc
  | c₀ :: cs, n, r, h, i, c, s, hc, hs => by
    cases h₀ : c₀.sem? with
    | none =>
      simp only [Schema.keptFrom, h₀] at h
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
        subst hc
        rw [h₀] at hs
        cases hs
      | succ j =>
        simp only [List.getElem?_cons_succ] at hc
        obtain ⟨x, hx, hty⟩ := fillRow_typed u cs (n + 1) r h j c s hc hs
        exact ⟨x, by simp [fillRow, h₀, hx], hty⟩
    | some s₀ =>
      simp only [Schema.keptFrom, h₀, List.map_cons] at h
      obtain ⟨v, xs, rfl⟩ := hasSchema_head h
      obtain ⟨hv, hxs⟩ := hasSchema_cons h
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
        subst hc
        rw [h₀] at hs
        cases hs
        exact ⟨v, by simp [fillRow, h₀], hv⟩
      | succ j =>
        simp only [List.getElem?_cons_succ] at hc
        obtain ⟨x, hx, hty⟩ := fillRow_typed u cs (n + 1) xs hxs j c s hc hs
        exact ⟨x, by simp [fillRow, h₀, hx], hty⟩

/-- Erasing the filled row gives the row of the value model back. -/
theorem eraseRow_fillRow (u : U) : ∀ (cs : List Schema.Column) (n : Nat) (pre : FullRow U) (r : Row),
    pre.length = n → Row.HasSchema r ((Schema.keptFrom n cs).map (·.2)) →
    r.length = (Schema.keptFrom n cs).length →
    eraseRow ((Schema.keptFrom n cs).map (·.1)) (pre ++ fillRow u cs r) = some r
  | [], n, pre, r, _, _, hlen => by
    simp only [Schema.keptFrom, List.length_nil, List.length_eq_zero_iff] at hlen
    subst hlen
    rfl
  | c₀ :: cs, n, pre, r, hpre, h, hlen => by
    cases h₀ : c₀.sem? with
    | none =>
      simp only [Schema.keptFrom, h₀] at h hlen ⊢
      have := eraseRow_fillRow u cs (n + 1) (pre ++ [Cell.o u]) r (by simp [hpre]) h hlen
      simpa [fillRow, h₀] using this
    | some s₀ =>
      simp only [Schema.keptFrom, h₀, List.map_cons, List.length_cons] at h hlen ⊢
      obtain ⟨v, xs, rfl⟩ := hasSchema_head h
      obtain ⟨-, hxs⟩ := hasSchema_cons h
      have ih := eraseRow_fillRow u cs (n + 1) (pre ++ [Cell.v v]) xs (by simp [hpre]) hxs
        (by simpa using hlen)
      have hrow : pre ++ fillRow u (c₀ :: cs) (v :: xs) = (pre ++ [Cell.v v]) ++ fillRow u cs xs := by
        simp [fillRow, h₀]
      have hget : ((pre ++ [Cell.v v]) ++ fillRow u cs xs)[n]? = some (Cell.v v) := by
        subst hpre
        simp
      rw [hrow]
      simp only [eraseRow, hget, ih]

/-- **A row of the value model with exactly the kept columns is the view of a row with all
declared columns that conforms to the declaration.** -/
theorem fillRow_spec (u : U) (t : Schema.Table) (r : Row) (h : Row.HasSchema r t.modelSchema)
    (hlen : r.length = t.modelSchema.length) :
    RowConforms t (fillRow u t.columns r) ∧ eraseRow t.kept (fillRow u t.columns r) = some r := by
  refine ⟨⟨fillRow_length u _ _, fillRow_typed u t.columns 0 r h⟩, ?_⟩
  have := eraseRow_fillRow u t.columns 0 [] r rfl h
    (by simpa [Schema.Table.modelSchema, Schema.Table.keptTyped] using hlen)
  simpa [Schema.Table.kept, Schema.Table.keptTyped] using this

theorem eraseRows_fillRow (u : U) (t : Schema.Table) : ∀ (rows : Table),
    (∀ r ∈ rows, Row.HasSchema r t.modelSchema ∧ r.length = t.modelSchema.length) →
    eraseRows t.kept (rows.map (fillRow u t.columns)) = some rows
  | [], _ => rfl
  | r :: rows, h => by
    have hr := h r List.mem_cons_self
    simp only [List.map_cons, eraseRows, (fillRow_spec u t r hr.1 hr.2).2,
      eraseRows_fillRow u t rows fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- 意味: 反例のデータの入力から作る、宣言されたすべての列を持つデータベース。宣言された入力テーブルで、
データが内容を挙げているものは、その各行を `fillRow` で埋めた行を持つ。ほかのテーブルは存在しない。 -/
def fullDbOf (u : U) (sources : List Schema.Table) (cx : Counterexample) : FullDb U := fun n =>
  match sources.find? (·.table == n) with
  | some t => (cx.db n).map (·.map (fillRow u t.columns))
  | none => none

/-- 題名: 確認された反例の入力には、宣言されたすべての列を持ち前提を満たす完全な入力データベースが、形式モデルの上に存在する

**The input of a confirmed counterexample is realizable in the model of full tables.**
Let `step` have delivered `T`, let `cx` be a confirmed candidate for the model of `T` under
the assumptions `as` (`Counterexample.Presents`), and let the type `U` of the contents of
the columns outside the value model have an element `u`. Then there are an execution context
and a database `db` with **all declared columns** of every declared input table such that

* `db` conforms to the declared schemas (`FullConforms`) and has every declared input table;
* every cell of a column declared REQUIRED that the value model keeps holds a value that is
  not NULL (`FullRequired`);
* its view through the value model is exactly the input of `cx`;
* that view satisfies every assumption of `as`;
* running the resolved statements of this run for the target on `db` permits the presented
  outcome of `cx`.

So the input of a counterexample is not an artefact of leaving columns out: a complete input
database of the model exists for it. The cells of the columns outside the value model all
hold `u`: the model says nothing about the values of those types, so that such a value
exists in BigQuery for every declared type and mode is not expressed here. In particular,
for a column declared REQUIRED that is outside the value model the theorem says only that
its cells hold `u`, a content of the abstract type that is not the NULL of the value model;
the model has no notion of NULL for such a content, so that the content stands for a
non-NULL value of the declared type is not expressed. For the REQUIRED columns of the value
model the completed database has no NULL, because the data of a confirmed candidate have
none (`InputRow.required`). Nothing is said about a real environment.

**確認された反例の入力は、宣言されたすべての列を持つテーブルのモデルの上で実現できる。** `step` が `T` を
渡し、`cx` が `T` のモデルについて前提 `as` のもとで確かめられた候補（`Counterexample.Presents`）で、値の
モデルに残らない列の中身の型 `U` に要素 `u` があるとする。このとき、ある実行時の文脈と、宣言されたどの入力
テーブルについても**宣言されたすべての列**を持つデータベース `db` があって、(1) `db` は宣言されたスキーマに
合い、宣言された入力テーブルをすべて持つ。(2) 宣言のモードが REQUIRED で値のモデルに残る列のマスは、どれも
NULL でない値を持つ（`FullRequired`）。(3) 値のモデルを通した `db` の見え方は、`cx` の入力そのものである。
(4) その見え方は、`as` のどの前提も満たす。(5) 今回の実行の解決済みの文を、対象について `db` の上で実行
すると、`cx` の提示した結果が許される。

述べていないこと: 値のモデルに残らない列のマスの中身は、すべて `u` である。モデルはそれらの型の値に
ついて何も述べないので、宣言されたどの型・モードにも BigQuery の値が在ることは、ここには現れない。とくに、
値のモデルに残らない REQUIRED の列については、そのマスの中身が `u`（抽象的な型の値であり、値のモデルの
NULL ではない）であることしか述べない: モデルはその中身について NULL という概念を持たないので、その中身が
宣言された型の NULL でない値を表すことは、ここには現れない。値のモデルに残る REQUIRED の列については、
確かめられた候補のデータが NULL を持たないので（`InputRow.required`）、できあがるデータベースにも
NULL は無い。実際の環境にそのようなデータが在ること、在りうることは述べない。

変数:
* `sha`、`si`、`format`、`toFile`、`T`、`as`、`cx` — `counterexample_run` と同じ
* `u` — 値のモデルに残らない列のマスに入れる中身。例: TIMESTAMP の中身を表す何らかの値 -/
theorem counterexample_realizable (sha : ByteArray → String) (si : StepInput) (format : Cli.Format)
    (toFile : Bool) (T : Translation) (h : step sha si = .done format toFile T)
    (as : List AssumptionDef) (cx : Counterexample) (hp : cx.Presents (modelOf T) as) (u : U) :
    ∃ (ctx : Ctx) (db : FullDb U),
      FullConforms T.sources db ∧ (∀ t ∈ T.sources, (db t.table).isSome = true) ∧
      FullRequired T.sources db ∧
      erase (layout T) db = cx.db ∧ (∀ a ∈ as, a.holds (erase (layout T) db)) ∧
      closureStmtsSem (coreEnv ctx) (layout T) T.stmts T.target db cx.outcome := by
  obtain ⟨ctx, hrun⟩ := counterexample_run (U := U) sha si format toFile T h as cx hp
  obtain ⟨⟨-, hdecl⟩, ⟨hconf, has⟩, -, -⟩ := hp
  have e := step_translated sha si format toFile T h
  have hG : ((schemasAfter T.sources T.items).map (·.table)).Nodup := by
    have : (T.items.map Item.table).map (·.table) = T.items.map (·.name) := by
      simp [Item.table, internalTable]
    simpa [schemasAfter, this] using e.nodup
  have hS : (T.sources.map (·.table)).Nodup := by
    have : (schemasAfter T.sources T.items).map (·.table) =
        T.sources.map (·.table) ++ (T.items.map Item.table).map (·.table) := by
      simp [schemasAfter]
    rw [this] at hG
    exact (List.nodup_append.1 hG).1
  have hrows := (inputsConform_iff (modelOf T) cx.db).1 hconf
  let db : FullDb U := fullDbOf u T.sources cx
  have hsrc : ∀ t ∈ T.sources, db t.table = (cx.db t.table).map (·.map (fillRow u t.columns)) :=
    fun t ht => by simp only [db, fullDbOf, find_of_mem hS ht]
  have hview : erase (layout T) db = cx.db := by
    funext n
    cases hf : T.sources.find? (·.table == n) with
    | none =>
      have hdbn : db n = none := by simp only [db, fullDbOf, hf]
      have hcx : cx.db n = none := by
        simp only [Counterexample.db, Option.map_eq_none_iff]
        cases hx : cx.inputs.find? (·.1 == n) with
        | none => rfl
        | some x =>
          exfalso
          have hxn : x.1 = n := by simpa using List.find?_some hx
          obtain ⟨t, ht, htn⟩ := List.mem_map.1 (hdecl x (List.mem_of_find?_eq_some hx))
          have := find_of_mem hS ht
          rw [htn, hxn, hf] at this
          cases this
      rw [hcx]
      simp only [erase, hdbn]
      split
      · rename_i heq
        cases heq
      · rfl
    | some t =>
      have ht : t ∈ T.sources := List.mem_of_find?_eq_some hf
      have htn : t.table = n := by simpa using List.find?_some hf
      subst htn
      have hfind : (schemasAfter T.sources T.items).find? (·.table == t.table) = some t :=
        find_of_mem hG (List.mem_append_left _ ht)
      unfold layout
      rw [erase_eq hfind, hsrc t ht]
      cases hc : cx.db t.table with
      | none => rfl
      | some rows =>
        obtain ⟨rows', hrows', hty⟩ := hrows t ht
        rw [hc] at hrows'
        cases hrows'
        simp only [Option.map_some, Option.bind_some]
        exact eraseRows_fillRow u t rows fun r hr => ⟨(hty r hr).typed, (hty r hr).width⟩
  refine ⟨ctx, db, ?_, ?_, ?_, hview, by rw [hview]; exact has, hrun db ?_ hview⟩
  · intro t ht rowsF hdb rF hrF
    rw [hsrc t ht] at hdb
    obtain ⟨rows, hc, rfl⟩ := Option.map_eq_some_iff.1 hdb
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hrF
    obtain ⟨rows', hrows', hty⟩ := hrows t ht
    rw [hc] at hrows'
    cases hrows'
    exact (fillRow_spec u t r (hty r hr).typed (hty r hr).width).1
  · intro t ht
    obtain ⟨rows, hc, -⟩ := hrows t ht
    rw [hsrc t ht, hc]
    rfl
  · intro t ht rowsF hdb rF hrF i c hi hcol hmode
    rw [hsrc t ht] at hdb
    obtain ⟨rows, hc, rfl⟩ := Option.map_eq_some_iff.1 hdb
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hrF
    obtain ⟨rows', hrows', hty⟩ := hrows t ht
    rw [hc] at hrows'
    cases hrows'
    obtain ⟨p, hp⟩ := List.getElem?_of_mem hi
    obtain ⟨x, hx, hrp⟩ :=
      eraseRow_get (fillRow_spec u t r (hty r hr).typed (hty r hr).width).2 hp
    cases x with
    | none => exact absurd hrp ((hty r hr).required p (Schema.Table.mem_modelRequired.2 ⟨i, c, hp, hcol, hmode⟩))
    | some d => exact ⟨d, hx⟩
  · intro t ht rowsF hdb rF hrF
    rw [hsrc t ht] at hdb
    obtain ⟨rows, hc, rfl⟩ := Option.map_eq_some_iff.1 hdb
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hrF
    obtain ⟨rows', hrows', hty⟩ := hrows t ht
    rw [hc] at hrows'
    cases hrows'
    exact (fillRow_spec u t r (hty r hr).typed (hty r hr).width).1

/-- 題名: （カーネルの答えが正しいという仮定のもとで）確認された反例について、完全な入力データベースの上で要件に反する実行が許される

**A confirmed counterexample, as one statement about the run.** Let the translation of
the input be the one `Translate.step` delivered for the hand-over of this run, let an evidence
item be a confirmed counterexample (`Entry.refutes`), let the kernel's answer about it be
true (`Entry.RefutationHolds`), and let the type `U` have an element `u`. Then the item
points to a proposition `sp` of the requirement system, the program read the data `cx`, the
assumptions stated for `sp` (the common ones and its own) are defined by `L` as `ds`, and
there are an execution context and a database `db` with all declared columns of every
declared input table such that

* `db` conforms to the declared schemas, has every declared input table, and holds no NULL
  in a column declared REQUIRED that the value model keeps;
* the view of `db` through the value model is the input of `cx`, and it satisfies every
  assumption of `ds`;
* running the resolved statements of this run for the target on `db` permits the presented
  outcome of `cx`;
* for a postcondition proposition that outcome is a success with a table that does not
  satisfy the statement of `sp` on that view; for a success proposition (normal execution
  among them) that outcome is not a success.

This is the composition of `confirmed_counterexample` and `counterexample_realizable`; it
adds no content to them. The hypothesis `hh` — the truth of the kernel's answer — and what
`counterexample_realizable` does not say (the contents of the columns outside the value
model, a real environment, BigQuery) are unchanged.

**確認された反例について、実行の全体を 1 つの文で述べたもの。** 入力の変換が、今回の実行の引き渡しに対して
`Translate.step` が渡したもので、ある証拠が確認された反例であり、カーネルの答えが正しく、型 `U` に要素 `u` が
あるとする。このとき、その証拠は要件体系の命題 `sp` を指し、プログラムはデータ `cx` を読み取っており、`sp` に
明示された前提（共通の前提と個別の前提）の `L` での定義を `ds` として、ある実行時の文脈と、宣言されたどの
入力テーブルについても宣言されたすべての列を持つデータベース `db` があって、(1) `db` は宣言されたスキーマに
合い、宣言された入力テーブルをすべて持ち、宣言のモードが REQUIRED で値のモデルに残る列に NULL を持たない。
(2) 値のモデルを通した `db` の見え方は `cx` の入力で、`ds` のどの前提も満たす。(3) 今回の実行の解決済みの
文を、対象について `db` の上で実行すると、`cx` の提示した結果が許される。(4) 事後条件の命題なら、その結果は
成功で、そのテーブルは、その見え方の上で `sp` の文の条件を満たさない。成功の保証の命題（正常実行を含む）
なら、その結果は成功でない。

これは `confirmed_counterexample` と `counterexample_realizable` の合成であり、新しい内容は加えない。
カーネルの答えが正しいという仮定と、`counterexample_realizable` が述べないこと（値のモデルに残らない列の
中身、実際の環境、BigQuery）は、そのままである。

変数:
* `sha`、`si`、`format`、`toFile` — `counterexample_run` と同じ
* `i`、`L`、`en` — `confirmed_counterexample` と同じ
* `u` — 値のモデルに残らない列のマスに入れる中身 -/
theorem confirmed_counterexample_realizable (sha : ByteArray → String) (si : StepInput)
    (format : Cli.Format) (toFile : Bool) (i : Input) (L : ReqLib)
    (hstep : step sha si = .done format toFile i.translation)
    (en : Entry) (hen : en ∈ entries i) (hr : en.refutes = true) (hh : en.RefutationHolds i L)
    (u : U) :
    ∃ (sp : Spec.Proposition) (cx : Counterexample) (ds : List AssumptionDef),
      propositionOf i.system en.evidence = some sp ∧
      en.fact.bind (·.counterexample) = some cx ∧
      ((i.system.commonAssumptions ++ sp.assumptions).map (Spec.refOf i.consts)).map L.assume =
        ds.map some ∧
      ∃ (ctx : Ctx) (db : FullDb U),
        FullConforms i.translation.sources db ∧
        (∀ t ∈ i.translation.sources, (db t.table).isSome = true) ∧
        FullRequired i.translation.sources db ∧
        erase (layout i.translation) db = cx.db ∧
        (∀ a ∈ ds, a.holds (erase (layout i.translation) db)) ∧
        closureStmtsSem (coreEnv ctx) (layout i.translation) i.translation.stmts
          i.translation.target db cx.outcome ∧
        match sp.kind with
        | .post => ∃ rd, L.req (Spec.refOf i.consts sp.statement).2 = some rd ∧
            ∃ t, cx.outcome = .success t ∧ ¬ rd.post (erase (layout i.translation) db) t
        | .success => ∀ t, cx.outcome ≠ .success t := by
  obtain ⟨sp, cx, ds, hsp, hfact, hds, hp, hk⟩ := confirmed_counterexample i L en hen hr hh
  obtain ⟨ctx, db, h1, h2, h3, h4, h5, h6⟩ :=
    counterexample_realizable (U := U) sha si format toFile i.translation hstep ds cx hp u
  refine ⟨sp, cx, ds, hsp, hfact, hds, ctx, db, h1, h2, h3, h4, h5, h6, ?_⟩
  cases hkind : sp.kind with
  | post =>
    rw [hkind] at hk
    obtain ⟨rd, hrd, ⟨t, ht, hnp⟩, -⟩ := hk
    exact ⟨rd, hrd, t, ht, by rw [h4]; exact hnp⟩
  | success =>
    rw [hkind] at hk
    exact hk.1

/-! ## One verification, end to end -/

theorem translated_columns : ∀ (S : List Schema.Table) (items : List Item), Translated S items →
    ∀ it ∈ items, GoogleSql.Resolved.derivedColumns it.stmt = .ok it.columns
  | _, [], _, _, h => by cases h
  | S, x :: rest, ⟨_, _, hd, hr⟩, it, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact hd
    · exact translated_columns _ rest hr it h

/-- 題名: 変換が渡したノードについて読み取る出力の列は、今回の答えから読んだそのノードの文から導出した、名前・型・順序のとおりの列である

**The output columns the verification compares with are those of the resolved statement of the
run**: the names, types and order `GoogleSql.Resolved.derivedColumns` gives for the statement that
`Translate.step` read from the answer of this call.

変数:
* `sha`、`si`、`format`、`toFile`、`T` — `step_statements_faithful` と同じ
* `node` — ノードの名前。例: `mart.valid_orders`
* `cs` — 読み取った出力の列。例: `order_id`、`customer_id`、`amount_cents`（どれも INT64） -/
theorem outputColumns_of_run (sha : ByteArray → String) (si : StepInput) (format : Cli.Format)
    (toFile : Bool) (T : Translation) (h : step sha si = .done format toFile T)
    (node : String) (cs : List OutputColumn) (hcs : outputColumnsOf T node = some cs) :
    ∃ n ∈ T.nodes, n.name = node ∧
      GoogleSql.Resolved.derivedColumns n.stmt = .ok (cs.map fun c => ⟨c.name, c.type⟩) := by
  unfold outputColumnsOf at hcs
  cases hf : T.nodes.find? (·.name == node) with
  | none => simp [hf] at hcs
  | some n =>
    simp only [hf, Option.map_some, Option.some.injEq] at hcs
    have hn : n ∈ T.nodes := List.mem_of_find?_eq_some hf
    refine ⟨n, hn, by simpa using List.find?_some hf, ?_⟩
    have := translated_columns _ _ (step_translated sha si format toFile T h).translated
      n.item (List.mem_map_of_mem hn)
    subst hcs
    simpa [NodeOut.item, Function.comp_def] using this

/-- 題名: 終了コード 0 のとき、今回の SQL の最終テーブルの出力の列は、名前・型・順序のすべてで、どの命題の文が述べる列とも一致する

**Exit code 0 says that the SQL of the run has the stated columns.** For every proposition the
verification decides on (the proposition of normal execution included), the columns its
statement states are the output columns of the resolved statement of the target: the same
number, in the same order, with the same names — letter case included — and the same types. No
fact of the kernel is used.

述べていないこと: 実際のテーブルの列、下流のビュー、列の説明、STRUCT の中の列、枠組みや BigQuery による
名前の変更。

変数:
* `sha`、`si`、`format`、`toFile` — `step_statements_faithful` と同じ
* `i` — 検証の入力。例: `mart.valid_orders` の検証の入力
* `L` — プロジェクトの実際の定義のライブラリ
* `p` — 検証の対象の命題。例: `R-01.positive` -/
theorem verified_output_columns (sha : ByteArray → String) (si : StepInput) (format : Cli.Format)
    (toFile : Bool) (i : Input) (L : ReqLib)
    (hstep : step sha si = .done format toFile i.translation)
    (hshape : L.shape = (libOf i.consts).shape) (h : Cli.exitCode (outcome i) = 0) :
    ∀ p ∈ i.spec.propositions, ∃ rd, L.req p.statement = some rd ∧
      ∃ n ∈ i.translation.nodes, n.name = i.translation.target ∧
        GoogleSql.Resolved.derivedColumns n.stmt = .ok (rd.columns.map fun c => ⟨c.name, c.type⟩) := by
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
  exact ⟨rd, hrd, outputColumns_of_run sha si format toFile i.translation hstep _ _ hc⟩

/-- 題名: 終了コード 0 のとき、同じ最終テーブルについてのどの 2 つの命題の文も、同じ列（名前・型・順序）を述べている

変数:
* `i` — 検証の入力。例: `mart.valid_orders` の検証の入力
* `L` — プロジェクトの実際の定義のライブラリ
* `p` — 検証の対象の命題の 1 つ。例: `R-01.positive`
* `q` — 検証の対象の命題のもう 1 つ
* `rd` — `p` の文の定義
* `rd'` — `q` の文の定義 -/
theorem verified_columns_agree (i : Input) (L : ReqLib)
    (hshape : L.shape = (libOf i.consts).shape) (h : Cli.exitCode (outcome i) = 0)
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

/-- 題名: （カーネルの答えが正しいという仮定のもとで）終了コード 0 のとき、どの命題についても、宣言に合い（REQUIRED の列に NULL が無いことを含む）、宣言された入力テーブルがすべて在り、その命題に明示された前提のある部分集合を満たす入力では（したがって明示された前提をすべて満たす入力では）、事後条件の命題なら今回の SQL の成功した実行の結果は要件の文を満たし、成功の命題なら実行には成功する結果があり、成功以外の結果は無い。SQL の出力の列は、どの命題の文が述べる列とも、名前・型・順序が一致する

**What exit code 0 of a verification says about the SQL of the run.**

**検証の終了コード 0 が、その実行の SQL について述べること。**

技術的な説明: 仮定 `hproof` は、事実の表が証明の定理を認められた公理だけで受理しているなら、カーネルに
問うた目標（今回の実行のモデルの木で述べた目標）が成り立つことである。解決済みの文は、今回の実行の
答えのバイト列から読んだものである（`step_statements_faithful`）。変換についての前提は、`step` が
それを渡したことだけである。

信頼境界:
* 事実の表が正しいこと。Lean のカーネルと、検査のプログラムによるその使い方に依る。
* 解析器の答えが、BigQuery の解決と同じであること。
* 解決済みの文の意味論と実行が、GoogleSQL・枠組み・BigQuery の実際であること。
* シェルが `step` に、モジュールの答えのバイト列をそのまま渡したこと。

外部で確認すること: 実際の環境が、宣言と前提を満たすこと。

対象外: 要件の文が正しい要件であること。

変数:
* `sha`、`si`、`format`、`toFile` — `step_statements_faithful` と同じ
* `i` — 検証の入力。例: `mart.valid_orders` の検証の入力
* `L` — 名前で挙げた定数の実際の定義のライブラリ（形は、プログラムが読んだものと同じ）。例: `Shop.amountsPositive` の定義を持つライブラリ
* `p` — 検証の対象の命題（要件体系の命題と、正常実行の命題）。例: `R-01.positive` の事後条件
* `user` — 証明が使う、名前で挙げた前提の参照。例: なし
* `rd` — 命題の文の定義。述べる列は SQL の出力の列と一致する。例: 「金額はすべて正」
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
      (∃ n ∈ i.translation.nodes, n.name = i.translation.target ∧
        GoogleSql.Resolved.derivedColumns n.stmt = .ok (rd.columns.map fun c => ⟨c.name, c.type⟩)) ∧
      ∀ (ctx : Ctx) (db : FullDb U), FullConforms i.translation.sources db →
        FullRequired i.translation.sources db →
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
  obtain ⟨rd', hreq', hcols⟩ := verified_output_columns sha si format toFile i L hstep hshape h p hp
  rw [hreq] at hreq'
  cases hreq'
  refine ⟨user, rd, as, hsub, hreq, hasm, hcols, fun ctx db hdb hnn hex has => ?_⟩
  cases hk : p.kind with
  | post =>
    rw [hk] at hgoal
    exact fun t hrun => postGoal_run sha si format toFile i.translation hstep rd as hgoal ctx db
      hdb hnn hex has t hrun
  | success =>
    rw [hk] at hgoal
    exact successGoal_run sha si format toFile i.translation hstep rd as hgoal ctx db hdb hnn hex has

/-! ## Normal execution and every postcondition, for the run as a whole -/

/-- 意味: 要件体系が名前で挙げた前提すべて（共通の前提と、すべての命題の前提）の、検証での参照。 -/
def Input.stated (i : Input) : AssumptionSet := i.system.assumptions.map (Spec.refOf i.consts)

/-- An assumption stated for a proposition the verification decides on, other than a schema
premise of the run, is one of the assumptions the requirement system names. -/
theorem Input.statedFor_sub (i : Input) (p : PropSpec) (hp : p ∈ i.spec.propositions)
    (a : String × Digest) (ha : a ∈ i.spec.statedFor p) (hn : a ∉ i.premises) : a ∈ i.stated := by
  simp only [Input.spec, Spec.System.identity, List.mem_map] at hp
  obtain ⟨sp, hsp, rfl⟩ := hp
  simp only [SpecIdentity.statedFor, Input.spec, Spec.System.identity, List.mem_append,
    List.mem_map] at ha
  simp only [Input.stated, List.mem_map]
  rcases ha with (ha | ⟨n, hn', rfl⟩) | ⟨n, hn', rfl⟩
  · exact absurd ha hn
  · exact ⟨n, List.mem_append_left _ hn', rfl⟩
  · refine ⟨n, ?_, rfl⟩
    rcases List.mem_append.1 hsp with h | h
    · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨sp, h, hn'⟩)
    · simp only [Spec.System.runProposition, Option.toList_map, List.mem_map] at h
      obtain ⟨q, -, rfl⟩ := h
      exact (Spec.System.mem_runAssumptions _ _).1 (List.mem_append_right _ hn')

/-- The definitions of assumptions among the stated ones hold when every stated assumption
holds. -/
theorem holds_of_stated {L : ReqLib} {stated user : AssumptionSet} {as : List AssumptionDef}
    {db : Database} (hsub : ∀ a ∈ user, a ∈ stated) (hasm : user.map L.assume = as.map some)
    (has : ∀ a ∈ stated, ∀ d, L.assume a = some d → d.holds db) : ∀ d ∈ as, d.holds db := by
  intro d hd
  have : some d ∈ user.map L.assume := by
    rw [hasm]
    exact List.mem_map_of_mem hd
  obtain ⟨a, ha, hda⟩ := List.mem_map.1 this
  exact has a (hsub a ha) d hda

/-- 題名: 終了コード 0 のとき、宣言に合い（REQUIRED の列に NULL が無いことを含む）、宣言された入力テーブルがすべて在り、要件体系の前提をすべて満たす入力で、今回の SQL の実行は必ず成功し、成功の結果はどの事後条件も満たし、SQL の出力の列は文が述べる列と一致する（受理された事実が正しいという仮定のもとで）

**What exit code 0 of a verification says about the run of the SQL as a whole.** Let
the translation of the input be the one `Translate.step` delivered for the hand-over `si`
of this run, let the verification end with exit code 0, and let the accepted facts be
true (`hproof`, as in `verified_run`). Then, in every execution context, on every
database with all declared columns that conforms to the declared schemas (`FullConforms`,
and `FullRequired` for the columns declared REQUIRED that the value model keeps), has every
declared input table and whose value model satisfies **every assumption the requirement
system states** (as `L` defines them):

* running the resolved statements of this run for the target has a successful outcome;
* it has no other outcome — no run-time error of the formal SQL semantics and no run
  without a result;
* for every postcondition proposition of the requirement system, every successful
  outcome gives a table that satisfies the statement of the proposition, and the output columns
  of the SQL are the columns the statement states (names, types and order).

The first two parts are the proposition of normal execution, which Flowtract adds to
every requirement system and without whose proof no verification ends with exit code 0;
so a postcondition is never established for an implementation that may fail under the
stated assumptions.

**検証の終了コード 0 が、その実行の SQL の実行の全体について述べること。** 入力の変換が、今回の実行の
受け渡し `si` に対して `Translate.step` が渡したものであり、検証が終了コード 0 で終わり、受理された
事実が正しい（`hproof`。`verified_run` と同じ）とする。このとき、どの実行時の文脈でも、宣言された
すべての列を持ち、宣言に合っていて（`FullConforms`。値のモデルに残る REQUIRED の列に NULL が無いことは
`FullRequired`）、宣言された入力テーブルがどれも存在し、値のモデルが **要件体系が
明示した前提のすべて**（`L` での定義）を満たすデータベースについて、(1) 今回の実行の解決済みの文の
実行は、対象について成功する結果を持つ。(2) ほかの結果を持たない（形式意味論の実行時エラーも、結果の
得られない実行も無い）。(3) 要件体系のどの事後条件の命題についても、成功したときの対象のテーブルは、
その命題の文の条件を満たし、その SQL の出力の列は、文が述べる列（名前・型・順序）である。

(1) と (2) は、Flowtract がどの要件体系にも加える正常実行の命題であり、その証明が無ければ検証は終了
コード 0 で終わらない。したがって、明示された前提のもとで失敗しうる実装について、事後条件だけが成立
することは無い。

述べていないこと（信頼境界）: `verified_run` と同じ。加えて、形式意味論が持たない失敗（資源の上限、
権限、枠組みやジョブの異常など）が起こらないこと。前提が実際のデータで成り立つこと。

変数:
* `sha`、`si`、`format`、`toFile` — `step_statements_faithful` と同じ
* `i` — 検証の入力。例: `mart.valid_orders` の検証の入力
* `L` — プロジェクトの実際の定義のライブラリ。例: `Shop.amountsPositive` の定義を持つライブラリ
* `ctx` — 実行時の文脈。例: 現在時刻 2026-12-14 09:00 (UTC)
* `db` — 宣言されたすべての列を持つ入力データベース。例: `raw.orders` に 6 列の行が 3 つ
* `a`、`d` — 要件体系が明示した前提の参照と、その定義。例: `Shop.ordersUnique`
* `t` — 成功した結果のテーブル。例: 2 行
* `o` — 対象についての任意の結果。例: 2 行のテーブルを返す成功
* `p`、`rd` — 事後条件の命題（検証での識別）と、その文の定義。例: `R-01.positive`、「金額はすべて正」 -/
theorem verified_normal_run (sha : ByteArray → String) (si : StepInput) (format : Cli.Format)
    (toFile : Bool) (i : Input) (L : ReqLib)
    (hstep : step sha si = .done format toFile i.translation)
    (hshape : L.shape = (libOf i.consts).shape)
    (hproof : ∀ en ∈ entries i, en.proofAccepted = true → en.proofClean = true →
      en.ProofHolds i L)
    (h : Cli.exitCode (outcome i) = 0) :
    ∀ (ctx : Ctx) (db : FullDb U), FullConforms i.translation.sources db →
      FullRequired i.translation.sources db →
      (∀ t ∈ i.translation.sources, (db t.table).isSome = true) →
      (∀ a ∈ i.stated, ∀ d, L.assume a = some d → d.holds (erase (layout i.translation) db)) →
      (∃ t, closureStmtsSem (coreEnv ctx) (layout i.translation) i.translation.stmts
        i.translation.target db (.success t)) ∧
      (∀ o, closureStmtsSem (coreEnv ctx) (layout i.translation) i.translation.stmts
        i.translation.target db o → ∃ t, o = .success t) ∧
      ∀ p ∈ i.spec.propositions, p.kind = .post → ∃ rd, L.req p.statement = some rd ∧
        (∃ n ∈ i.translation.nodes, n.name = i.translation.target ∧
          GoogleSql.Resolved.derivedColumns n.stmt = .ok (rd.columns.map fun c => ⟨c.name, c.type⟩)) ∧
        ∀ t, closureStmtsSem (coreEnv ctx) (layout i.translation) i.translation.stmts
          i.translation.target db (.success t) → rd.post (erase (layout i.translation) db) t := by
  intro ctx db hdb hnn hex has
  have h' : Cli.exitCode (outcomeWith i L) = 0 := by
    rw [outcome_lib_irrelevant i L (libOf i.consts) hshape]
    exact h
  have hne : i.system.propositions ≠ [] := fun hnil =>
    no_proposition_not_established i L hnil h'
  obtain ⟨pr, hpr, -, hprk, -⟩ := (Spec.System.mem_allPropositions i.system).2 hne
  have hpr' : (⟨pr.id, pr.kind, (Spec.refOf i.consts pr.statement).2,
      pr.assumptions.map (Spec.refOf i.consts)⟩ : PropSpec) ∈ i.spec.propositions := by
    simp only [Input.spec, Spec.System.identity]
    exact List.mem_map_of_mem hpr
  obtain ⟨user, rd, as, hsub, hnp, -, hasm, hgoal⟩ := established_goals_named i L hproof h' _ hpr'
  simp only [hprk] at hgoal
  have hrun := successGoal_run sha si format toFile i.translation hstep rd as hgoal ctx db hdb hnn hex
    (holds_of_stated (fun a ha => Input.statedFor_sub i _ hpr' a (hsub a ha) (hnp a ha)) hasm has)
  refine ⟨hrun.1, hrun.2, fun p hp hk => ?_⟩
  obtain ⟨user, rd, as, hsub, hnp, hreq, hasm, hgoal⟩ := established_goals_named i L hproof h' p hp
  rw [hk] at hgoal
  obtain ⟨rd', hreq', hcols⟩ := verified_output_columns sha si format toFile i L hstep hshape h p hp
  rw [hreq] at hreq'
  cases hreq'
  exact ⟨rd, hreq, hcols, fun t ht => postGoal_run sha si format toFile i.translation hstep rd as hgoal
    ctx db hdb hnn hex
    (holds_of_stated (fun a ha => Input.statedFor_sub i p hp a (hsub a ha) (hnp a ha)) hasm has)
    t ht⟩

end Flowtract.Verify
