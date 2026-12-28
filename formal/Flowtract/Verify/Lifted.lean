import Flowtract.Verify.RunMoments
import Flowtract.Translate.Histories

/-!
# Flowtract.Verify.Lifted — what the theorems about single functions say of a run of the product

`EndToEnd` speaks of a run that ends with exit code 0 and of a database of the goals that is given. Here:

* `row_proved_holds`, `row_refuted_holds` — one row of the report, whatever the others are;
* `history_database`, `verified_history` — the database is there for every way the inputs can change during a run, and a plain name may mean any reading;
* `counterexample_whole_input` — the input of a counterexample as one database, with the tables only a requirement names;
* `names_reported` — a name that stands for nothing ends `verify` and `check` with exit code 3, and is in the reason;
* `verified_schemas_all` — every input of the goals has a declaration of the project, also a table no statement reads;
* `InputRow.inside_notNull` — the mode REQUIRED inside a STRUCT, at any depth.
-/

namespace Flowtract.Schema

/-- **A place declared REQUIRED that is NULL although everything around it is there.**

意味: 項目の並び `fs` の、存在する STRUCT の値 `vs` の中で、名前の並びが指す REQUIRED の項目が NULL であること。外側の STRUCT も、配列の要素の STRUCT も、どれも存在する。

例: `address STRUCT<geo STRUCT<lat FLOAT64 REQUIRED>>` で、`address` も `geo` も在り、`lat` が NULL の値。`geo` が NULL なら、そうではない。 -/
inductive NullAt : List Field → List Shape → List String → Prop
  /-- 意味: 並びの、REQUIRED の項目そのものが NULL。 -/
  | here {fs : List Field} {vs : List Shape} {i : Nat} {n : String} {t : ColType} (hf : fs[i]? = some (.mk n t .required)) (hv : vs[i]? = some .null) : NullAt fs vs [n]
  /-- 意味: 並びの項目が、存在する STRUCT で、その中にそうした項目がある。 -/
  | inside {fs gs : List Field} {vs ws : List Shape} {i : Nat} {n : String} {m : Mode} {p : List String} (hf : fs[i]? = some (.mk n (.struct gs) m))
      (hv : vs[i]? = some (.struct ws)) (hp : NullAt gs ws p) : NullAt fs vs (n :: p)
  /-- 意味: 並びの項目が配列で、その要素の STRUCT の中にそうした項目がある。 -/
  | element {fs gs : List Field} {vs ws es : List Shape} {i : Nat} {n : String} {m : Mode} {p : List String} (hf : fs[i]? = some (.mk n (.struct gs) m))
      (hv : vs[i]? = some (.array es)) (he : .struct ws ∈ es) (hp : NullAt gs ws p) : NullAt fs vs (n :: p)

theorem fields_get : ∀ {fs : List Field} {vs : List Shape}, admitsFields fs vs = true → ∀ {i : Nat} {n : String} {t : ColType} {m : Mode} {v : Shape},
    fs[i]? = some (.mk n t m) → vs[i]? = some v → admits m t v = true
  | [], _, _, i, _, _, _, _, hf, _ => by simp at hf
  | .mk _ _ _ :: _, [], h, _, _, _, _, _, _, _ => by simp [admitsFields] at h
  | .mk n' t' m' :: fs, v' :: vs, h, i, n, t, m, v, hf, hv => by
    simp only [admitsFields, Bool.and_eq_true] at h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Field.mk.injEq] at hf hv
      obtain ⟨-, rfl, rfl⟩ := hf
      exact hv ▸ h.1
    | succ i => exact fields_get h.2 (by simpa using hf) (by simpa using hv)

theorem elems_mem {t : ColType} : ∀ {es : List Shape}, admitsElems t es = true → ∀ e ∈ es, admits .required t e = true
  | x :: es, h, e, he => by
    simp only [admitsElems, Bool.and_eq_true] at h
    rcases List.mem_cons.1 he with rfl | he
    · exact h.1
    · exact elems_mem h.2 e he

/-- 題名: 値の中で、NULL を許さないのに NULL である場所は、NULL を許さないと宣言された場所である

変数:
* `fs` — STRUCT のフィールド。例: REQUIRED の `sku` と、NULL を許す `note`
* `vs` — 同じ並びの値の、NULL の有無
* `p` — 場所。例: `sku` -/
theorem NullAt.requiredAt {fs : List Field} {vs : List Shape} {p : List String} (h : NullAt fs vs p) : RequiredAt fs p := by
  induction h with
  | here hf => exact .here (List.mem_of_getElem? hf)
  | inside hf _ _ ih => exact .inside (List.mem_of_getElem? hf) ih
  | element hf _ _ _ ih => exact .inside (List.mem_of_getElem? hf) ih

/-- 題名: REQUIRED の項目が、どの深さにあっても、存在する STRUCT の中で NULL なら、その値は宣言に合わない

**At any depth**: inside a STRUCT inside a STRUCT, and in the elements of an array. `required_field_null_not_admitted` is the case of one level.

変数:
* `fs` — STRUCT の項目の宣言。例: `geo STRUCT<lat FLOAT64 REQUIRED>` を含む項目
* `vs` — その値の形
* `p` — 外側からの名前の並び。例: `geo`、`lat`
* `m` — 列のモード
* `es` — 配列の要素の形 -/
theorem NullAt.not_admitted {fs : List Field} {vs : List Shape} {p : List String} (h : NullAt fs vs p) :
    (∀ m, m ≠ .repeated → admits m (.struct fs) (.struct vs) = false) ∧ ∀ es, Shape.struct vs ∈ es → admits .repeated (.struct fs) (.array es) = false := by
  have lift : ∀ {fs : List Field} {vs : List Shape}, admitsFields fs vs = false → (∀ m, m ≠ .repeated → admits m (.struct fs) (.struct vs) = false) ∧
      ∀ es, Shape.struct vs ∈ es → admits .repeated (.struct fs) (.array es) = false := by
    intro fs vs hfs
    refine ⟨fun m hm => by cases m <;> simp_all [admits], fun es hes => ?_⟩
    cases h : admits .repeated (.struct fs) (.array es) with
    | false => rfl
    | true =>
      have := elems_mem (by simpa [admits] using h) _ hes
      simp [admits, hfs] at this
  have bad : ∀ {fs : List Field} {vs : List Shape} {i : Nat} {n : String} {t : ColType} {m : Mode} {v : Shape}, fs[i]? = some (.mk n t m) → vs[i]? = some v → admits m t v = false → admitsFields fs vs = false := by
    intro fs vs i n t m v hf hv ha
    cases h : admitsFields fs vs with
    | false => rfl
    | true => rw [fields_get h hf hv] at ha; cases ha
  induction h with
  | here hf hv => exact lift (bad hf hv rfl)
  | @inside fs gs vs ws i n m p hf hv _ ih =>
    refine lift (bad hf hv ?_)
    by_cases hm : m = .repeated
    · subst hm; rfl
    · exact ih.1 m hm
  | @element fs gs vs ws es i n m p hf hv he _ ih =>
    refine lift (bad hf hv ?_)
    cases m with
    | repeated => exact ih.2 es he
    | nullable | required => rfl

end Flowtract.Schema

namespace Flowtract.Verify

open Flowtract.GoogleSql.Core Flowtract.Pipeline Flowtract.Translate

variable {U : Type} {sha : ByteArray → String} {si : StepInput} {format : Cli.Format} {toFile : Bool}

/-- 題名: 証明目標の入力の行では、存在する STRUCT の中の、REQUIRED と宣言された項目は、どの深さにあっても NULL でない

報告が外部で確認する前提に挙げる REQUIRED の場所（`requiredNames`）の、STRUCT の中のものについて、証明目標の入力がそのとおりであることを述べる。列そのものについては `InputRow.notNull` が述べる。

変数:
* `t` — 宣言されたテーブル。例: `raw.customers`
* `r` — その行
* `i` — モデルの行での列の位置
* `x` — その位置の列と、値の型。例: `address`
* `fs` — 列の STRUCT の項目の宣言
* `d` — その列の値
* `ws` — 値である STRUCT か、値である配列の要素の STRUCT の、項目の値の形
* `es` — 配列の要素の形
* `p` — 項目までの名前の並び。例: `geo`、`lat` -/
theorem InputRow.inside_notNull {t : Schema.Table} {r : Row} (h : InputRow t r) {i : Nat} {x : Schema.Column × SqlType} (hx : (modelColumns t)[i]? = some x) {fs : List Schema.Field}
    (ht : x.1.type = .struct fs) {d : Datum} (hd : r[i]? = some (some d)) {ws : List Schema.Shape}
    (hw : shapeOf d = .struct ws ∨ ∃ es, shapeOf d = .array es ∧ Schema.Shape.struct ws ∈ es) {p : List String}
    (hf : fromFiles t.table = false := by decide) : ¬ Schema.NullAt fs ws p := by
  intro hn
  have h1 := List.all_eq_true.1 (h.modes hf) (x, some d) (List.mem_iff_getElem?.2 ⟨i, List.getElem?_zip_eq_some.2 ⟨hx, hd⟩⟩)
  simp only [columnHonoured, Option.elim, ht] at h1
  rcases hw with e | ⟨es, e, he⟩
  · rw [e] at h1
    cases hm : x.1.mode with
    | repeated => rw [hm] at h1; cases h1
    | nullable => rw [hm, hn.not_admitted.1 _ (by simp)] at h1; cases h1
    | required => rw [hm, hn.not_admitted.1 _ (by simp)] at h1; cases h1
  · rw [e] at h1
    cases hm : x.1.mode with
    | repeated => rw [hm, hn.not_admitted.2 es he] at h1; cases h1
    | nullable => rw [hm] at h1; cases h1
    | required => rw [hm] at h1; cases h1

/-! ## A name that stands for nothing ends the run with its reason -/

theorem mem_intercalate (sep : String) {x : String} : ∀ {l : List String}, x ∈ l → ∃ a b, sep.intercalate l = a ++ x ++ b
  | [_], h => by cases List.mem_singleton.1 h; exact ⟨"", "", by simp⟩
  | w :: y :: l, h => by
    rw [String.intercalate_cons_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨"", sep ++ sep.intercalate (y :: l), by simp [String.append_assoc]⟩
    · obtain ⟨a, b, e⟩ := mem_intercalate sep h
      exact ⟨w ++ sep ++ a, b, by rw [e]; simp [String.append_assoc]⟩

/-- 題名: 要件の文か前提の書く名前に誤りがあれば、検証も、証拠の検査も、終了コード 3 で終わり、誤りの 1 つ 1 つが、文か前提の名前と直し方とともに理由に書かれる

**Every such fault ends the run, and every one is named.** The hypotheses are the ends that come before: the checking itself failed, the kernel did not confirm the
data of the run, the translation is none the conversion delivers, or the requirement system alone ends the run.

変数:
* `i` — 検証の入力
* `x` — 文か前提の名前と、その誤り。例: `Shop.ordersKept` と、対象そのものを引いていること -/
theorem names_reported (i : Input) (h1 : checkFailure i = none) (h2 : certificateFailure i.certificates = none) (h3 : deliverable i = true) (h4 : systemFault? i.consts i.system = none)
    {x : Lean.Name × NameFault} (hx : x ∈ nameFaults i ++ lookedFaults i ++ momentFaults i) :
    ∃ r, outcome i = .input (.artifact r) ∧ proofOutcome i = .input (.artifact r) ∧ Cli.exitCode (outcome i) = 3 ∧ Cli.exitCode (proofOutcome i) = 3 ∧
      ∃ a b, r = a ++ (x.1.toString ++ ": " ++ x.2.text) ++ b := by
  have hne : (nameFaults i ++ lookedFaults i ++ momentFaults i).isEmpty = false := by
    cases h : nameFaults i ++ lookedFaults i ++ momentFaults i with
    | nil => rw [h] at hx; cases hx
    | cons => rfl
  have hf : fault i = some (.input (.artifact ("; ".intercalate ((nameFaults i ++ lookedFaults i ++ momentFaults i).map fun x => x.1.toString ++ ": " ++ x.2.text)))) := by
    unfold systemFault? at h4
    unfold fault
    split at h4
    · cases h4
    · rename_i a
      split at h4
      · cases h4
      · rename_i b
        split at h4
        · cases h4
        · rename_i c
          simp only [h1, h2, h3, a, b, c, hne, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  have key : ∀ o, fault i = some o → outcome i = o ∧ proofOutcome i = o := fun o h => ⟨by unfold outcome outcomeWith; rw [h], by unfold proofOutcome; rw [h]⟩
  obtain ⟨e1, e2⟩ := key _ hf
  exact ⟨_, e1, e2, by rw [e1]; rfl, by rw [e2]; rfl, mem_intercalate _ (List.mem_map.2 ⟨x, hx, rfl⟩)⟩

/-! ## The schemas of all inputs of the goals -/

/-- 題名: （カーネルの答えが正しいという仮定のもとで）終了コード 0 のとき、証明目標の入力のどのテーブルの列も、プロジェクトの定数の宣言のものである。SQL の読まないテーブルも、名前を分けた読み取りも、そうである。名前を分けた読み取りの列は、その読み取りが指すテーブルのものである

`verified_schemas` は、閉包が読む入力について、宣言が 1 つであることも述べる。ここでは、要件の文だけが名前を挙げるテーブルに、その名前の宣言の全部がそのまま入ることと、
証明目標の入力が、このどちらかのものか、その読み取りであることを述べる。

変数:
* `i` — 検証の入力
* `L` — プロジェクトの実際の定義
* `t` — 証明目標の入力テーブル。例: `raw.orders@mart.sales`、SQL の読まない `raw.refunds`
* `u` — もとの入力。例: `raw.orders` -/
theorem verified_schemas_all (i : Input) (L : Project) (hstep : step sha si = .done format toFile i.translation) (hf : FactsHold i L) (h : Cli.exitCode (outcomeWith i L) = 0) :
    (∀ t ∈ i.unread, (L.schemas.filter (·.table = t.table)).map (Translate.aged (Translate.agesOf L.schemas)) = i.unread.filter (·.table = t.table)) ∧
    ∀ t ∈ i.model.inputs, ∃ u ∈ i.translation.inputs ++ i.unread, t = { u with table := t.table } ∧ (t = u ∨ (u.table, t.table) ∈ i.translation.readers.added) := by
  constructor
  · intro t ht
    have hd : deliverable i = true := by
      cases hf : fault i with
      | none => exact (fault_none i hf).1
      | some o => unfold outcomeWith at h; rw [hf] at h; exact absurd h (fault_exit i o hf)
    rw [schemasTree_injective (hf.schemas (by rw [established_certified i L h]))]
    have hu : i.unread = unreadOf i.translation i.declared (lookedNames i.system i.consts) := of_decide_eq_true (Bool.and_eq_true_iff.1 hd).2
    have keep : ∀ d : Schema.Table, (Translate.aged (Translate.agesOf i.declared) d).table = d.table := fun d => by unfold Translate.aged; split <;> rfl
    rw [hu] at ht ⊢
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ht
    have hp := (List.mem_filter.1 hd).2
    unfold unreadOf
    rw [List.filter_map, List.filter_filter, keep]
    congr 1
    refine List.filter_congr fun e _ => ?_
    simp only [Function.comp_apply, keep]
    by_cases he : e.table = d.table
    · simp only [he, decide_true, Bool.true_and]; exact hp.symm
    · simp only [he, decide_false, Bool.false_and]
  · intro t ht
    rcases List.mem_append.1 (show t ∈ i.translation.goal.inputs ++ i.unread from ht) with ht | ht
    · obtain ⟨cs, hcs, -⟩ := step_contracts hstep
      rcases (step_separate hstep hcs).goal with ⟨-, e⟩ | ⟨-, -, e, -⟩
      · rw [e] at ht; exact ⟨t, List.mem_append_left _ ht, rfl, .inl rfl⟩
      · rw [e] at ht
        obtain ⟨u, hu, ht⟩ := List.mem_flatMap.1 ht
        refine ⟨u, List.mem_append_left _ hu, ?_⟩
        rcases List.mem_cons.1 ht with rfl | ht
        · exact ⟨rfl, .inl rfl⟩
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht
          obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 hy)
          obtain ⟨hz, he⟩ := List.mem_filter.1 hz
          exact ⟨rfl, .inr (by rw [← beq_iff_eq.1 he]; exact hz)⟩
    · exact ⟨t, List.mem_append_right _ ht, rfl, .inl rfl⟩

/-! ## One row of the report -/

/-- 題名: （カーネルの答えが正しいという仮定のもとで）報告が「証明済み」と示す命題の目標は、検証全体が成立していなくても、明示された前提のもとで成り立つ

**A row "proved" of the report by itself.** Another proposition may be unproved, so that the exit code is 1. The conclusion is the goal of the model of this run, for closures
with views and tables that keep their content, too; and some run satisfies everything stated for the proposition.

変数:
* `i` — 検証の入力
* `L` — プロジェクトの実際の定義
* `p` — 要件体系の命題。例: `R-01.positive`
* `user`、`as` — 証明が使う前提の参照と、その定義
* `rd` — 命題の文の定義
* `all`、`ds` — 命題に明示された前提の参照と、その定義 -/
theorem row_proved_holds (i : Input) (L : Project) (hf : FactsHold i L) (hn : fault i = none) {p : PropSpec} (h : rowResult (checkers i L) (request i) p = .proved) :
    (∃ (user : AssumptionSet) (rd : ReqDef) (as : List AssumptionDef), (∀ a ∈ user, a ∈ i.spec.statedFor p) ∧ (∀ a ∈ user, a ∉ i.premises) ∧
      L.req p.statement = some rd ∧ user.map L.assume = as.map (some ·.toPremise) ∧
      match p.kind with
      | .post => i.model.postGoal L.contracts rd as
      | .success => i.model.successGoal L.contracts rd as) ∧
    ∃ (all : AssumptionSet) (ds : List AssumptionDef), i.spec.statedFor p = i.premises ++ all ∧ all.map L.assume = ds.map (some ·.toPremise) ∧ i.model.satGoal L.contracts ds := by
  obtain ⟨-, -, ⟨rd, hrd, -⟩, -, ⟨⟨e, -, -, hv⟩, -⟩, -⟩ := (rowResult_proved_iff _ _ _).1 h
  obtain ⟨prf, used, -, -, hk, hau, hw, d, -, hsat⟩ := observeWith_proved hv
  obtain ⟨en, hen, hg, hacc, hclean⟩ := kernel_accepted i L _ prf hk hau
  refine ⟨accepted_goal i L hf.proofs hn hrd (withinStated_sub hw) hen hg hacc hclean, ?_⟩
  obtain ⟨en', hen', hw'⟩ : ∃ en ∈ entries i, en.witnesses (i.spec.statedFor p) d = true := by simpa [checkers, List.any_eq_true, request] using hsat
  exact witness_sat i L hf.witnesses hen' hw'

/-- 題名: （カーネルの答えが正しいという仮定のもとで）報告が「反例あり」と示す命題には、今回の実行のモデルで確認された反例がある

**A row "counterexample" of the report by itself**: an item of evidence with the goal of this row was confirmed, and what `confirmed_counterexample` says of it holds.

変数:
* `i` — 検証の入力
* `L` — プロジェクトの実際の定義
* `p` — 要件体系の命題
* `en` — 確認された反例の証拠
* `sp`、`cx`、`ds`、`rd`、`t`、`e` — `confirmed_counterexample` と同じ -/
theorem row_refuted_holds (i : Input) (L : Project) (hr : ∀ en ∈ entries i, en.refutes = true → en.RefutationHolds i L) {p : PropSpec}
    (h : rowResult (checkers i L) (request i) p = .refuted) :
    ∃ en ∈ entries i, en.goal = some (genGoal i.spec i.impl.version p (i.spec.statedFor p)) ∧ en.refutes = true ∧
      ∃ (sp : Spec.Proposition) (cx : Counterexample) (ds : List AssumptionDef),
        propositionOf i.system en.evidence = some sp ∧ en.fact.bind (·.counterexample) = some cx ∧
        ((i.system.commonAssumptions ++ sp.assumptions).map (Spec.refOf i.consts)).map L.assume = ds.map (some ·.toPremise) ∧
        cx.RefreshOk i.model ∧ (∃ base st, cx.Presents (cx.model i.model) L.contracts ds base st) ∧
        match sp.kind with
        | .post => ∃ rd, L.req (Spec.refOf i.consts sp.statement).2 = some rd ∧
            (∃ t, cx.shown = .success t ∧ ∀ base, ¬ @rd.post (i.model.moment (cx.world base)) cx.db t) ∧ ¬ i.model.postGoal L.contracts rd ds
        | .success => (∃ e, cx.shown = .failure e) ∧ ¬ i.model.runGoal L.contracts ds := by
  obtain ⟨-, -, -, ⟨e, -, -, hv⟩, -⟩ := (rowResult_refuted_iff _ _ _).1 h
  obtain ⟨w, -, hw⟩ := observeWith_refuted hv
  obtain ⟨en, hen, hg, href⟩ := counterexample_accepted i L _ w hw
  exact ⟨en, hen, hg, href, confirmed_counterexample i L en hen href (hr en hen href)⟩

/-! ## Every way the inputs can change during a run -/

/-- A reading under a longer name keeps to the declaration. The rows of files stay rows of files. -/
theorem schemaHolds_longer {u : Schema.Table} {n s : String} {db db' : Database} (hn : n = u.table ++ s) (h : db n = db' u.table) (hu : schemaHolds u db') :
    schemaHolds { u with table := n } db := by
  obtain ⟨rows, h1, h2⟩ := hu
  have hf : fromFiles n = false → fromFiles u.table = false := fun e => Bool.eq_false_iff.2 fun e' => by
    rw [hn, fromFiles_longer s e'] at e; cases e
  exact ⟨rows, h.trans h1, fun r hr => ⟨⟨(h2 r hr).stored.typed, fun e => (h2 r hr).stored.lasting (hf e)⟩, fun e => (h2 r hr).modes (hf e)⟩⟩

theorem same_name_same_table : ∀ {l : List Schema.Table}, (l.map (·.table)).Nodup → ∀ {t u}, t ∈ l → u ∈ l → t.table = u.table → t = u
  | x :: l, hn, t, u, ht, hu, e => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 ht with h1 | h1 <;> rcases List.mem_cons.1 hu with h2 | h2
    · rw [h1, h2]
    · exact absurd (h1 ▸ e ▸ List.mem_map_of_mem h2) hn.1
    · exact absurd (h2 ▸ e ▸ List.mem_map_of_mem h1) hn.1
    · exact same_name_same_table hn.2 h1 h2 e

/-- 題名: 文ごとに内容の変わりうる入力の、どの変わり方にも、証明目標の語る 1 つのデータベースがあり、要件の文がテーブル名だけで書く名前が、どの読み取りを指すかも自由に選べる

**What `verified_run` supposes of its database is there for every history.** `H k` is what the statement `k` finds; what each finds keeps to the declarations. The tables no
statement reads have the content the history gives them.

変数:
* `T` — 渡された変換
* `ts` — 要件の文だけが名前を挙げる、宣言されたテーブル
* `all` — プロジェクトの契約の定数
* `c` — 場合
* `H` — 文ごとに、その見つけるテーブルの内容
* `chosen` — 入力ごとに選んだ読み取り。例: `raw.orders` に `raw.orders@mart.sales`
* `F` — 証明目標の語るデータベース
* `k` — 実行する文の名前。例: `raw.orders` の内容は、文 `mart.sales` が見つけたもの -/
theorem history_database {T : Delivered} {ts : List Schema.Table} (h : step sha si = .done format toFile T) {all : List GoogleSql.Core.Contract} (hw : (modelOf T ts).WellTyped all)
    (hts : ∀ t ∈ ts, t.table ∉ (T.goal.inputs ++ T.goal.states).map (·.table)) {c : Case} {H : String → FullTables U} (hH : T.History c H)
    (hin : ∀ k, ∀ t ∈ T.inputs ++ ts ++ T.present c, schemaHolds t (H k).kept) (chosen : String → String) (hc : ∀ x ∈ (modelOf T ts).amongAt c, chosen x.1 ∈ x.2) :
    ∃ F : FullTables U, T.Holds c H F ∧
      (∀ E, E.Conforms (((modelOf T ts).at c).contractsOf all) → (∀ E', E.Varies E' → ∀ st, ((modelOf T ts).at c).Fits E' F.kept st) → ((modelOf T ts).at c).ClockFits E →
        Setting T ts all c E F) ∧
      (∀ x ∈ (modelOf T ts).amongAt c, F.kept x.1 = F.kept (chosen x.1)) ∧ (∀ t ∈ ts, ∀ k, F t.table = H k t.table) ∧
      (∀ t ∈ T.inputs ++ T.present c, ∃ k, T.Finds c k ∧ F t.table = H k t.table) ∧ ∀ a ∈ T.readers.added, a.1 ∈ T.inputs.map (·.table) → ∃ k, T.Finds c k ∧ F a.2 = H k a.1 := by
  obtain ⟨cs, hcs, -⟩ := step_contracts h
  have hs := step_separate h hcs
  have hnd := hs.tables (step_tables h)
  have states : T.goal.states = T.states := by
    rcases hs.goal with ⟨-, e⟩ | ⟨-, -, -, -, -, e, -⟩
    · rw [e]
    · exact e
  -- what is a reading of an input
  have inputs : ∀ t ∈ T.goal.inputs, (t ∈ T.inputs) ∨ ∃ u ∈ T.inputs, ∃ a ∈ T.readers.added, a.1 = u.table ∧ t = { u with table := a.2 } := by
    intro t ht
    rcases hs.goal with ⟨-, e⟩ | ⟨-, -, e, -⟩
    · rw [e] at ht; exact .inl ht
    · rw [e] at ht
      obtain ⟨u, hu, ht⟩ := List.mem_flatMap.1 ht
      rcases List.mem_cons.1 ht with rfl | ht
      · exact .inl hu
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 hy)
        obtain ⟨ha, e⟩ := List.mem_filter.1 ha
        exact .inr ⟨u, hu, a, ha, by simpa using e, rfl⟩
  have given : ∀ t ∈ T.inputs, t.table ∈ T.goal.inputs.map (·.table) := by
    intro t ht
    rcases hs.goal with ⟨-, e⟩ | ⟨-, -, e, -⟩
    · rw [e]; exact List.mem_map_of_mem ht
    · rw [e]; exact List.mem_map_of_mem (List.mem_flatMap.2 ⟨t, ht, .head _⟩)
  have among : ∀ x ∈ T.among, chosen x.1 ∈ x.2 := by
    intro x hx
    suffices ∃ y ∈ (modelOf T ts).amongAt c, y.1 = x.1 ∧ ∀ r ∈ y.2, r ∈ x.2 by
      obtain ⟨y, hy, e, h1⟩ := this; exact h1 _ (e ▸ hc y hy)
    unfold Program.amongAt
    split
    · exact ⟨x, List.mem_append_left _ hx, rfl, fun _ h => h⟩
    · refine ⟨_, List.mem_map_of_mem (f := fun x : String × List String => (x.1, readingsIn _ x.2)) (List.mem_append_left _ hx), rfl, fun r hr => ?_⟩
      dsimp only [readingsIn] at hr
      split at hr
      · exact hr
      · exact (List.mem_filter.1 hr).1
  obtain ⟨G, g1, g2, g3, g4, g5⟩ := hs.covers hH (step_finds h hs c).choose_spec
  -- the content of a table no statement reads
  let F : FullTables U := fun n => if n ∈ ts.map (·.table) then H "" n else G n
  have off : ∀ n ∈ (T.goal.inputs ++ T.goal.states).map (·.table), F n = G n := fun n hn => ite_eq_right fun hm => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hm; exact hts t ht hn
  have steadyOf : ∀ t ∈ ts, ∀ k, H k t.table = H "" t.table := fun t ht k => hH.same _ _ _ (by
    refine Bool.eq_false_iff.2 fun hv => ?_
    simp only [varies, Bool.and_eq_true, List.contains_iff_mem] at hv
    obtain ⟨u, hu, e⟩ := List.mem_map.1 hv.1.2
    exact hts t ht (by rw [List.map_append]; exact List.mem_append_left _ (e ▸ given u hu)))
  have f1 : T.Holds c H F := by
    intro k m hr
    rw [g1 k m hr]
    refine (ite_eq_right_iff.2 fun hm => ?_).symm
    obtain ⟨t, ht, e⟩ := List.mem_map.1 hm
    rcases hs.reading_kind hr with e' | h' | h'
    · rw [← g1 k m hr, e', ← e', ← e, steadyOf t ht]
      rw [e, e'] ; exact (hH.same _ _ _ (by
        refine Bool.eq_false_iff.2 fun hv => ?_
        simp only [varies, Bool.and_eq_true, List.contains_iff_mem] at hv
        obtain ⟨u, hu, e2⟩ := List.mem_map.1 hv.1.2
        exact hts t ht (by rw [List.map_append]; exact List.mem_append_left _ (e.trans (e'.trans e2.symm) ▸ given u hu)))).symm
    · exact absurd (by rw [List.map_append]; exact List.mem_append_left _ (e ▸ h')) (hts t ht)
    · have := hw.nodes.inputs _ h'
      simp only [Program.decls, Model.decls, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq] at this
      exact absurd e (this t (List.mem_append_right _ ht))
  have rowsOf : ∀ {F' : FullTables U}, (∀ n ∈ (T.goal.inputs ++ T.goal.states).map (·.table), F' n = G n) → F'.Fits (T.goal.inputs ++ T.goal.present c) := by
    intro F' e t ht
    rw [e t.table (List.mem_map_of_mem (by
      rcases List.mem_append.1 ht with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_filter.1 h).1))]
    exact g2 t ht
  obtain ⟨F', k1, k2, k3, k4, k5⟩ := hs.named_any (step_tables h) f1 (rowsOf off) (fun t ht => by
    rw [off _ (List.mem_map_of_mem (List.mem_append_right _ ht))]; exact g3 t ht) chosen among
  have plainIn : ∀ x ∈ T.among, x.1 ∈ T.goal.inputs.map (·.table) := fun x hx => (hs.among_goal x hx).1
  have same : ∀ n, n ∉ T.among.map (·.1) → n ∈ (T.goal.inputs ++ T.goal.states).map (·.table) → F' n = G n := fun n h1 h2 => (k5 n h1).trans (off n h2)
  have rest : ∀ t ∈ ts ++ T.goal.states, t.table ∉ T.among.map (·.1) := by
    intro t ht hm
    obtain ⟨x, hx, e⟩ := List.mem_map.1 hm
    have := plainIn x hx
    rcases List.mem_append.1 ht with ht | ht
    · exact hts t ht (by rw [List.map_append]; exact List.mem_append_left _ (e ▸ this))
    · rw [List.map_append] at hnd
      exact (List.nodup_append.1 hnd).2.2 _ this _ (List.mem_map_of_mem ht) e
  have unread : ∀ t ∈ ts, ∀ k, F' t.table = H k t.table := fun t ht k => by
    rw [k5 _ (rest t (List.mem_append_left _ ht)), steadyOf t ht k]
    exact ite_eq_left (List.mem_map_of_mem ht)
  -- every reading keeps to the declaration
  have reading : ∀ u ∈ T.inputs, ∀ a ∈ T.readers.added, a.1 = u.table → schemaHolds { u with table := a.2 } G.kept := by
    intro u hu a ha e
    obtain ⟨k, -, e'⟩ := g5 a ha
    obtain ⟨s, hs'⟩ := T.added_longer a ha
    refine schemaHolds_longer (s := s) (e ▸ hs') ?_ (hin k u (List.mem_append_left _ (List.mem_append_left _ hu)))
    simp only [FullTables.kept, e', e]
  have base : ∀ t ∈ T.goal.inputs, schemaHolds t G.kept := by
    intro t ht
    rcases inputs t ht with hu | ⟨u, hu, a, ha, e, rfl⟩
    · obtain ⟨k, -, e⟩ := g4 t (List.mem_append_left _ hu)
      have := hin k t (List.mem_append_left _ (List.mem_append_left _ hu))
      unfold schemaHolds at this ⊢; simpa only [FullTables.kept, e] using this
    · exact reading u hu a ha e
  have conform : ∀ t ∈ T.goal.inputs, schemaHolds t F'.kept := by
    intro t ht
    by_cases hm : t.table ∈ T.among.map (·.1)
    · obtain ⟨x, hx, e⟩ := List.mem_map.1 hm
      have h1 := k4 x hx
      obtain ⟨b1, -, b3⟩ := hs.among_added x hx
      obtain ⟨u, hu, eu⟩ := List.mem_map.1 b1
      have hr := b3 _ (among x hx)
      have ht' : t = u := by
        have hu' : u ∈ T.goal.inputs := by
          rcases hs.goal with ⟨-, e⟩ | ⟨-, -, e, -⟩
          · rw [e]; exact hu
          · rw [e]; exact List.mem_flatMap.2 ⟨u, hu, .head _⟩
        rw [List.map_append] at hnd
        exact same_name_same_table (List.nodup_append.1 hnd).1 ht hu' (e.symm.trans eu.symm)
      subst ht'
      have h2 : F (chosen x.1) = G (chosen x.1) := by
        obtain ⟨a, b, c'⟩ := hs.among_goal x hx
        exact off _ (by rw [List.map_append]; exact List.mem_append_left _ (c' _ (among x hx)))
      obtain ⟨k, e'⟩ := g5 _ hr
      have := hin k t (List.mem_append_left _ (List.mem_append_left _ hu))
      unfold schemaHolds at this ⊢
      simpa only [FullTables.kept, ← e, h1, h2, e'] using this
    · have e := same _ hm (by rw [List.map_append]; exact List.mem_append_left _ (List.mem_map_of_mem ht))
      have := base t ht
      unfold schemaHolds at this ⊢; simpa only [FullTables.kept, e] using this
  have stateOf : ∀ n ∈ T.states.map (·.table), ∀ k, F' n = H k n := by
    intro n hn k
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hn
    obtain ⟨k', -, e⟩ := g4 t (List.mem_append_right _ ht)
    rw [same _ (rest t (List.mem_append_right _ (states ▸ ht))) (by rw [List.map_append, states]; exact List.mem_append_right _ hn), e]
    refine hH.same _ _ _ (Bool.eq_false_iff.2 fun hv => ?_)
    simp only [varies, Bool.and_eq_true, List.contains_iff_mem] at hv
    have hd := step_tables h
    rw [List.map_append] at hd
    exact (List.nodup_append.1 hd).2.2 _ hv.1.2 _ hn rfl
  have named : ∀ x ∈ (modelOf T ts).amongAt c, F'.kept x.1 = F'.kept (chosen x.1) := by
    intro y hy
    obtain ⟨x, hx, e, h1, -⟩ := Program.mem_amongAt hy
    rcases List.mem_append.1 hx with hx | hx
    case inr =>
      rw [show T.goal.tied = T.tied by unfold Delivered.tied; rw [states]] at hx
      have hm : chosen x.1 ∈ x.2 := by rw [e]; exact h1 _ (hc y hy)
      obtain ⟨a, -, b⟩ := T.tied_states x hx
      have := hH.tied "" x hx _ hm
      simp only [FullTables.kept, ← e, stateOf _ a "", stateOf _ (b _ hm) ""] at this ⊢
      exact this
    refine congrArg (Option.map (List.map FullRow.kept)) ?_
    rw [← e, k4 x hx]
    refine (k5 _ fun hm => ?_).symm
    obtain ⟨z, hz, e2⟩ := List.mem_map.1 hm
    have hr := (hs.among_added x hx).2.2 _ (among x hx)
    have hz' := (hs.among_added z hz).1
    rcases hs.goal with ⟨e3, -⟩ | ⟨-, -, -, -, -, -, e3⟩
    · rw [e3] at hr; cases hr
    · exact (e3 _ hr).1 (by rw [List.map_append]; exact List.mem_append_left _ (e2 ▸ hz'))
  -- every table has a content some statement finds
  have found : ∀ t ∈ T.inputs ++ T.present c, ∃ k, T.Finds c k ∧ F' t.table = H k t.table := by
    intro t ht
    have ht' : t ∈ T.inputs ++ T.states := (List.mem_append.1 ht).elim (List.mem_append_left _) fun h => List.mem_append_right _ (List.mem_filter.1 h).1
    by_cases hm : t.table ∈ T.among.map (·.1)
    · obtain ⟨x, hx, e⟩ := List.mem_map.1 hm
      have hr := (hs.among_added x hx).2.2 _ (among x hx)
      obtain ⟨k, e1, e2⟩ := g5 _ hr
      refine ⟨k, e1, ?_⟩
      rw [← e, k4 x hx, off _ (by rw [List.map_append]; exact List.mem_append_left _ ((hs.among_goal x hx).2.2 _ (among x hx)))]
      exact e2
    · obtain ⟨k, e1, e⟩ := g4 t ht'
      refine ⟨k, e1, (same _ hm ?_).trans e⟩
      rw [List.map_append]
      rcases List.mem_append.1 ht' with h | h
      · exact List.mem_append_left _ (given t h)
      · exact List.mem_append_right _ (states ▸ List.mem_map_of_mem h)
  refine ⟨F', k1, fun E e1 e2 e3 => ⟨fun t ht => ?_, k2, fun t ht => ?_, e1, e2, e3, fun x hx => ⟨_, hc x hx, ?_⟩⟩, named, unread, found, fun a ha hi => ?_⟩
  · simp only [FullTables.kept, Option.isSome_map]; exact k3 t ht
  · simp only [Program.at, modelOf, List.mem_append] at ht
    rcases ht with (ht | ht) | ht
    · exact conform t ht
    · have := hin "" t (List.mem_append_left _ (List.mem_append_right _ ht))
      unfold schemaHolds at this ⊢; simpa only [FullTables.kept, unread t ht ""] using this
    · obtain ⟨ht, hp⟩ := List.mem_filter.1 ht
      obtain ⟨k, -, e⟩ := g4 t (List.mem_append_right _ (states ▸ ht))
      have := hin k t (List.mem_append_right _ (List.mem_filter.2 ⟨states ▸ ht, hp⟩))
      have e' := same _ (rest t (List.mem_append_right _ ht)) (by rw [List.map_append]; exact List.mem_append_right _ (List.mem_map_of_mem ht))
      unfold schemaHolds at this ⊢; simpa only [FullTables.kept, e', e] using this
  · exact named x hx
  · obtain ⟨k, e1, e⟩ := g5 a ha
    refine ⟨k, e1, ?_⟩
    rw [k5 _ fun hm => ?_, off, e]
    · rcases hs.goal with ⟨e3, -⟩ | ⟨-, -, e3, -⟩
      · rw [e3] at ha; cases ha
      · obtain ⟨u, hu, eu⟩ := List.mem_map.1 hi
        rw [e3, List.map_append]
        refine List.mem_append_left _ (List.mem_map.2 ⟨{ u with table := a.2 }, List.mem_flatMap.2 ⟨u, hu, .tail _ ?_⟩, rfl⟩)
        exact List.mem_map.2 ⟨a.2, List.mem_eraseDups.2 (List.mem_map.2 ⟨a, List.mem_filter.2 ⟨ha, by simp [eu]⟩, rfl⟩), rfl⟩
    · obtain ⟨z, hz, e2⟩ := List.mem_map.1 hm
      have hz' := (hs.among_added z hz).1
      rcases hs.goal with ⟨e3, -⟩ | ⟨-, -, -, -, -, -, e3⟩
      · rw [e3] at ha; cases ha
      · exact (e3 _ ha).1 (by rw [List.map_append]; exact List.mem_append_left _ (e2 ▸ hz'))

/-- 題名: （カーネルの答えが正しいという仮定のもとで）終了コード 0 のとき、入力が実行の途中でどう変わっても、今回の SQL のどの実行も成功し、どの事後条件も、テーブル名だけの名前がどの読み取りを指すとしても満たす

**`verified_run` for every history.** Nothing is supposed of a database of the goals: it is there for every way the inputs can change between the statements (`Delivered.History`), if what every
statement finds keeps to the declarations. What stays a hypothesis is what is confirmed outside: the contracts, the capacity of the environment, the moment of the run, and the assumptions the
requirement system states; they are said of the readings, each of which is what some statement found. The moments are asked for only of the statements the run executes
(`Model.RunClockFits`). A requirement may name a moment of a statement that does not run, and `E` need not say anything sensible of it: so the conclusion is given for every world
`E'` that is `E` for the statements of the run and meets the premises of the goals, and one is there that gives each other statement the moment of one that runs. Where `E` itself meets them,
the conclusion holds of `E`.

述べていないこと: `verified_run` と同じ。

変数:
* `sha`、`si`、`format`、`toFile` — 変換の段の引数と、出力の指定
* `i` — 検証の入力
* `L` — プロジェクトの実際の定義
* `c` — 場合
* `H` — 文ごとに、その見つけるテーブルの内容
* `chosen` — 入力ごとに選んだ読み取り。例: `raw.orders` に、対象を作る文の読み取り
* `F` — 読み取りの名前ごとに、その内容を持つデータベース
* `k` — 実行する文の名前
* `E` — 実行日と、外部の処理の答え
* `E'` — この実行の文については `E` と同じで、実行しない文の時点も前提を満たす世界。`E` が満たすなら、`E` でもよい
* `n`、`m` — 文の名前と、その時点を与える、この実行の文の名前
* `res` — 許される結果
* `p`、`rd` — 事後条件の命題と、その文の定義
* `a`、`d` — 明示された前提の参照と、その定義 -/
theorem verified_history (i : Input) (L : Project) (hstep : step sha si = .done format toFile i.translation) (hshape : L.toReqLib.shape = (libOf i.consts).toReqLib.shape)
    (hf : FactsHold i L) (h : Cli.exitCode (outcome i) = 0) (c : Case) {H : String → FullTables U} (hH : i.translation.History c H)
    (hin : ∀ k, ∀ t ∈ i.translation.inputs ++ i.unread ++ i.translation.present c, schemaHolds t (H k).kept)
    (chosen : String → String) (hc : ∀ x ∈ i.model.amongAt c, chosen x.1 ∈ x.2) :
    ∃ F : FullTables U, i.translation.Holds c H F ∧ (∀ x ∈ i.model.amongAt c, F.kept x.1 = F.kept (chosen x.1)) ∧ (∀ t ∈ i.unread, ∀ k, F t.table = H k t.table) ∧
      (∀ t ∈ i.translation.inputs ++ i.translation.present c, ∃ k, i.translation.Finds c k ∧ F t.table = H k t.table) ∧
      (∀ a ∈ i.translation.readers.added, a.1 ∈ i.translation.inputs.map (·.table) → ∃ k, i.translation.Finds c k ∧ F a.2 = H k a.1) ∧
      ∀ E, (∀ E', E.Varies E' → ∀ st, (i.model.at c).Fits E' F.kept st) →
        (E.Conforms ((i.model.at c).contractsOf L.contracts) → i.model.RunClockFits c E → ∃ E', E.SameAt E' (i.model.ran c) ∧ (∀ n, ∃ m ∈ i.model.ran c, E'.env n = E.env m) ∧
          E'.Conforms ((i.model.at c).contractsOf L.contracts) ∧ (i.model.at c).ClockFits E') ∧
        ∀ E', E.SameAt E' (i.model.ran c) → E'.Conforms ((i.model.at c).contractsOf L.contracts) → (i.model.at c).ClockFits E' →
        (∀ a ∈ i.stated, ∀ d : AssumptionDef, L.assume a = some d.toPremise → @d.holds (i.model.moment E') F.kept) →
        (∀ res, SqlRun sha si i.translation c E H res → ∃ t, res = .ok t) ∧
        ∀ p ∈ i.spec.propositions, p.kind = .post → ∃ rd, L.req p.statement = some rd ∧ SqlColumns i.translation i.translation.target rd.columns ∧
          ∀ res, SqlRun sha si i.translation c E H res → ∃ t, res = .ok t ∧ @rd.post (i.model.moment E') F.kept t := by
  have h' : Cli.exitCode (outcomeWith i L) = 0 := by
    rw [outcome_lib_irrelevant i L (libOf i.consts) hshape]; exact h
  have hd : deliverable i = true := by
    cases hf : fault i with
    | none => exact (fault_none i hf).1
    | some o => unfold outcomeWith at h'; rw [hf] at h'; exact absurd h' (fault_exit i o hf)
  have hu : i.unread = unreadOf i.translation i.declared (lookedNames i.system i.consts) := of_decide_eq_true (Bool.and_eq_true_iff.1 hd).2
  have hts : ∀ t ∈ i.unread, t.table ∉ (i.translation.goal.inputs ++ i.translation.goal.states).map (·.table) := by
    intro t ht hm
    rw [hu] at ht
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ht
    have keep : (Translate.aged (Translate.agesOf i.declared) d).table = d.table := by unfold Translate.aged; split <;> rfl
    rw [keep] at hm
    obtain ⟨u, hu, e⟩ := List.mem_map.1 hm
    have := (List.mem_filter.1 hd).2
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at this
    exact this.1.2 u hu e
  obtain ⟨F, f1, f2, f3, f4, f6, f5⟩ := history_database hstep (hf.model h').typed hts hH hin chosen hc
  refine ⟨F, f1, f3, f4, f6, f5, fun E e2 => ⟨fun e1 e3 => i.model.world_of_run e1 e3, fun E' g1 g3 g5 ha => ?_⟩⟩
  obtain ⟨-, r1, r2⟩ := verified_run i L hstep hshape hf h c E' F (f2 E' g3 (i.model.fits_at g1 e2) g5) f1 ha
  have moved : ∀ {res}, SqlRun sha si i.translation c E H res → SqlRun sha si i.translation c E' H res := fun hv => sqlRun_at (ts := i.unread) hstep g1 f1 hv
  refine ⟨fun res hv => r1 res (moved hv), fun p hp hk => ?_⟩
  obtain ⟨rd, h1, h2, h3⟩ := r2 p hp hk
  exact ⟨rd, h1, h2, fun res hv => h3 res (moved hv)⟩

/-! ## The whole input of a counterexample -/

/-- 題名: （カーネルの答えが正しいという仮定のもとで）確認された反例の入力の全部について、宣言されたすべての列を持つテーブルから成る 1 つのデータベースがあり、要件の文だけが引くテーブルも、そこに在る

**One database for the whole input of a counterexample**: the inputs the SQL reads, the tables there before the run, and the declared tables only a statement of a requirement names.
What the model sees of it is, table by table, the input of the data, on which the stated premises were confirmed and the violation shown. `confirmed_counterexample_realizable`
says of the last kind only that each has full rows. That the SQL gives the shown result is about this database, too.

述べていないこと: `confirmed_counterexample_realizable` と同じ。要件の文だけが引くテーブルに、同じ名前の宣言が 2 つある場合。

変数:
* `sha`、`si`、`format`、`toFile` — 変換の段の引数と、出力の指定
* `i`、`L`、`en` — `confirmed_counterexample` と同じ
* `sp`、`cx`、`ds`、`base`、`st` — 命題、反例のデータ、明示された前提の定義、反例の実行の状況と選択
* `F` — 完全な入力。例: `raw.orders` と、SQL の読まない `raw.refunds` の、すべての列を持つ行
* `H` — 文ごとに、その見つけるテーブルの内容
* `u` — 値の意味を持たない列に入れる中身 -/
theorem counterexample_whole_input (i : Input) (L : Project) (hstep : step sha si = .done format toFile i.translation) (hdel : deliverable i = true)
    (hd : certDeclared L.contracts i.model.toTree) (en : Entry) (hen : en ∈ entries i) (hr : en.refutes = true) (hh : en.RefutationHolds i L)
    (hone : (i.unread.map (·.table)).Nodup) (u : U) :
    ∃ (sp : Spec.Proposition) (cx : Counterexample) (ds : List AssumptionDef), propositionOf i.system en.evidence = some sp ∧
      en.fact.bind (·.counterexample) = some cx ∧ ((i.system.commonAssumptions ++ sp.assumptions).map (Spec.refOf i.consts)).map L.assume = ds.map (some ·.toPremise) ∧
      (∃ base st, cx.Presents (cx.model i.model) L.contracts ds base st) ∧
      ∃ (F : FullTables U) (H : String → FullTables U), i.translation.Holds cx.case H F ∧ i.translation.History cx.case H ∧ i.model.Matches cx.case F.kept ∧
        F.Fits (i.translation.goal.inputs ++ i.unread ++ i.translation.goal.present cx.case) ∧ inputsConform (cx.model i.model) F.kept ∧
        (∀ t ∈ i.translation.goal.inputs ++ i.unread ++ i.translation.goal.present cx.case, F.kept t.table = cx.db t.table) ∧
        (∀ t ∈ i.unread, ∀ k, H k t.table = F t.table) ∧
        (∀ t, cx.reference = .written → cx.shown = .success t → ∃ E : RunWorld, E.Conforms ((cx.model i.model).contractsOf L.contracts) ∧ SqlRun sha si i.translation cx.case E H (.ok t)) ∧
        ∀ e, cx.reference = .written → cx.shown = .failure e → ∃ E : RunWorld, E.Conforms ((cx.model i.model).contractsOf L.contracts) ∧ ∃ e', SqlRun sha si i.translation cx.case E H (.error e') := by
  obtain ⟨sp, cx, ds, hsp, hfact, hds, -, ⟨base, st, hp⟩, -⟩ := confirmed_counterexample i L en hen hr hh
  obtain ⟨G, h0, h1, h2, h3, h4⟩ := input_realizable hstep (fun _ _ => rfl) (inputsConform_read hp.runs.input.1) u
  obtain ⟨_, hcs, -⟩ := step_contracts hstep
  have hs := step_separate hstep hcs
  have states : i.translation.goal.states = i.translation.states := by
    rcases hs.goal with ⟨-, e⟩ | ⟨-, -, -, -, -, e, -⟩
    · rw [e]
    · exact e
  obtain ⟨H, hH, hh⟩ := hs.history (step_tables hstep) h1
    (fun t ht => by have := h0 t ht; rwa [show (G.kept t.table).isSome = (G t.table).isSome from Option.isSome_map] at this) h4 (tied_kept (ts := i.unread) hp.runs states h0 fun t ht => h3 t (List.mem_append_right _ ht))
  have given : ∀ t ∈ i.translation.inputs, t.table ∈ i.translation.goal.inputs.map (·.table) := by
    intro t ht
    rcases hs.goal with ⟨-, e⟩ | ⟨-, -, e, -⟩
    · rw [e]; exact List.mem_map_of_mem ht
    · rw [e]; exact List.mem_map_of_mem (List.mem_flatMap.2 ⟨t, ht, .head _⟩)
  -- what is known of a table no statement reads
  have hts : ∀ t ∈ i.unread, t.table ∉ (i.translation.goal.inputs ++ i.translation.goal.states).map (·.table) ∧ t.table ∉ i.translation.trees.map (·.1) := by
    intro t ht
    rw [show i.unread = _ from of_decide_eq_true (Bool.and_eq_true_iff.1 hdel).2] at ht
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ht
    rw [show (Translate.aged (Translate.agesOf i.declared) d).table = d.table by unfold Translate.aged; split <;> rfl]
    have := (List.mem_filter.1 hd).2
    simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at this
    refine ⟨fun hm => ?_, fun hm => this.2 ?_⟩
    · obtain ⟨u, hu, e⟩ := List.mem_map.1 hm; exact this.1.2 (List.any_eq_true.2 ⟨u, hu, by simp [e]⟩)
    · obtain ⟨x, hx, e⟩ := List.mem_map.1 hm
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx
      exact List.mem_flatMap.2 ⟨n, hn, e ▸ .head _⟩
  have rowsOf : ∀ t ∈ i.unread, ∃ rows, cx.db t.table = some rows ∧ ∀ r ∈ rows, InputRow t r := fun t ht =>
    inputsConform_iff.1 hp.runs.input.1 t (List.mem_append_left _ (List.mem_append_right _ ht))
  let X : FullTables U := fun n => match i.unread.find? (·.table = n) with
    | some t => (cx.db n).map (·.map (fillRow u t.columns))
    | none => none
  let N := i.unread.map (·.table)
  let F : FullTables U := fun n => if n ∈ N then X n else G n
  let H' : String → FullTables U := fun k n => if n ∈ N then X n else H k n
  have off : ∀ {n}, n ∈ (i.translation.goal.inputs ++ i.translation.goal.states).map (·.table) → n ∉ N := fun hn hm => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hm; exact (hts t ht).1 hn
  have there : ∀ t ∈ i.translation.goal.inputs ++ i.translation.goal.present cx.case, F t.table = G t.table := fun t ht => ite_eq_right (off (by
    rcases List.mem_append.1 ht with h | h
    · exact List.mem_map_of_mem (List.mem_append_left _ h)
    · exact List.mem_map_of_mem (List.mem_append_right _ (List.mem_filter.1 h).1)))
  have raw : ∀ t ∈ i.translation.inputs ++ i.translation.states, t.table ∉ N := fun t ht => off (by
    rw [List.map_append]
    rcases List.mem_append.1 ht with h | h
    · exact List.mem_append_left _ (given t h)
    · exact List.mem_append_right _ (states ▸ List.mem_map_of_mem h))
  have at_ : ∀ t ∈ i.unread, F t.table = (cx.db t.table).map (·.map (fillRow u t.columns)) := by
    intro t ht
    show (if t.table ∈ N then X t.table else _) = _
    rw [ite_eq_left (List.mem_map_of_mem ht)]
    cases hf : i.unread.find? (·.table = t.table) with
    | none => exact absurd (List.find?_eq_none.1 hf t ht) (by simp)
    | some t' =>
      obtain rfl := same_table hone (List.mem_of_find?_eq_some hf) ht (by simpa using List.find?_some hf)
      simp only [X, hf]
  have fitsU : ∀ t ∈ i.unread, ∃ rows, F t.table = some rows ∧ ∀ r ∈ rows, r.Fits t.columns := by
    intro t ht
    obtain ⟨rows, e, -⟩ := rowsOf t ht
    refine ⟨rows.map (fillRow u t.columns), by rw [at_ t ht, e]; rfl, fun r hr => ?_⟩
    obtain ⟨r', -, rfl⟩ := List.mem_map.1 hr; exact fillRow_fits u t.columns r'
  have keptU : ∀ t ∈ i.unread, F.kept t.table = cx.db t.table := by
    intro t ht
    obtain ⟨rows, e, h2⟩ := rowsOf t ht
    rw [FullTables.kept, at_ t ht, e, Option.map_some, Option.map_some, List.map_map]
    refine congrArg some ((List.map_congr_left fun r hr => ?_).trans (List.map_id _))
    exact fillRow_kept u t.columns r (by simpa [modelColumns] using (h2 r hr).stored.typed.length)
  have fits : F.Fits (i.translation.goal.inputs ++ i.translation.goal.present cx.case) := fun t ht => by rw [there t ht]; exact h1 t ht
  have kept : ∀ t ∈ i.translation.goal.inputs ++ i.translation.goal.present cx.case, F.kept t.table = cx.db t.table := fun t ht => by
    rw [← h3 t ht]; simp only [FullTables.kept, there t ht]
  have all : ∀ t ∈ i.translation.goal.inputs ++ i.unread ++ i.translation.goal.present cx.case, F.kept t.table = cx.db t.table := by
    intro t ht
    rcases List.mem_append.1 ht with h | h
    · rcases List.mem_append.1 h with h | h
      · exact kept t (List.mem_append_left _ h)
      · exact keptU t h
    · exact kept t (List.mem_append_right _ h)
  have holds : i.translation.Holds cx.case H' F := by
    intro k m hr
    have hold := hH k m hr
    have hname : i.translation.read.nameIn i.translation.readers cx.case k m = m ∨ m ∉ N ∧ i.translation.read.nameIn i.translation.readers cx.case k m ∉ N := by
      rcases hs.reading_from hr with e | hm
      · exact .inl e
      · rcases hs.reading_kind hr with e | hx
        · exact .inl e
        · refine .inr ⟨fun hn => ?_, fun hn => ?_⟩
          · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hn
            rcases hm with hm | hm
            · obtain ⟨v, hv, e⟩ := List.mem_map.1 hm
              exact raw v (List.mem_append_left _ hv) (e ▸ hn)
            · exact (hts t ht).2 hm
          · rcases hx with hx | hx
            · exact off (by rw [List.map_append]; exact List.mem_append_left _ hx) hn
            · obtain ⟨t, ht, e⟩ := List.mem_map.1 hn
              have := ((certDeclared_iff _ _).1 hd).typed.nodes.inputs _ hx
              simp only [Program.decls, Model.decls, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq] at this
              exact this t (List.mem_append_right _ ht) e
    rcases hname with e | ⟨h1, h2⟩
    · rw [e] at hold ⊢
      show (if m ∈ N then X m else _) = if m ∈ N then X m else _
      rw [hold]
    · show (if m ∈ N then X m else _) = if _ ∈ N then _ else _
      rw [ite_eq_right h1, ite_eq_right h2]; exact hold
  have history : i.translation.History cx.case H' := by
    refine ⟨fun k t ht => ?_, fun k t ht => ?_, fun k k' m hm => ?_, fun k k' h => ?_, fun k x hx m hm => ?_⟩
    · rw [show H' k t.table = H k t.table from ite_eq_right (raw t (by
        rcases List.mem_append.1 ht with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_filter.1 h).1))]
      exact hh.fits k t ht
    · rw [show H' k t.table = H k t.table from ite_eq_right (raw t (List.mem_append_right _ ht))]; exact hh.absent k t ht
    · show (if m ∈ N then X m else _) = if m ∈ N then X m else _
      rw [hh.same k k' m hm]
    · funext n; show (if n ∈ N then X n else _) = if n ∈ N then X n else _
      rw [hh.one k k' h]
    · have away : ∀ n ∈ i.translation.states.map (·.table), H' k n = H k n := fun n hn => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hn
        exact ite_eq_right (raw t (List.mem_append_right _ ht))
      obtain ⟨a, -, b⟩ := i.translation.tied_states x hx
      simp only [FullTables.kept, away _ a, away _ (b m hm)]
      exact hh.tied k x hx m hm
  refine ⟨sp, cx, ds, hsp, hfact, hds, ⟨base, st, hp⟩, F, H', holds, history, fun t ht => ?_, fun t ht => ?_, inputsConform_iff.2 fun t ht => ?_, all, fun t ht k => ?_, fun t hr ht =>
    ⟨_, counterexample_run hstep ((certDeclared_iff _ _).1 hd).describes hp hr ht fits kept holds⟩, fun e hr he =>
    let ⟨E, _, h4, _, h5⟩ := counterexample_run_failed hstep ((certDeclared_iff _ _).1 hd).describes hp hr he fits kept holds
    ⟨E, h4, h5⟩⟩
  · have := h0 t ht
    rwa [show F.kept t.table = G.kept t.table by simp only [FullTables.kept, show F t.table = G t.table from ite_eq_right (off (by
      rw [List.map_append]; exact List.mem_append_right _ (List.mem_map_of_mem ht)))]]
  · rcases List.mem_append.1 ht with h | h
    · rcases List.mem_append.1 h with h | h
      · exact fits t (List.mem_append_left _ h)
      · exact fitsU t h
    · exact fits t (List.mem_append_right _ h)
  · rw [all t ht]; exact inputsConform_iff.1 hp.runs.input.1 t ht
  · show (if t.table ∈ N then X t.table else _) = if t.table ∈ N then X t.table else _
    rw [ite_eq_left (List.mem_map_of_mem ht), ite_eq_left (List.mem_map_of_mem ht)]

end Flowtract.Verify
