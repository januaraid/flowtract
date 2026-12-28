import Flowtract.Verify.Cases

/-!
# Flowtract.Verify.Bridge — the concrete goal and the goal of the verification model

The verification model (`Flowtract.Verification`) decides on **identifications**: a goal is a record of
digests (`Goal`), and what it means is `Goal.denote E g` for a trusted elaboration `E`. The
proposition a proof is checked against is the **concrete** one of `Flowtract.Verify` (`postGoal`, `runGoal`,
`satGoal`). This file defines the elaboration of a run and proves that the two are the same statement, for every
program: with tables, logical views, tables that keep their content between the runs, and external calls under contracts.

* `Program.premises` — **every premise a run states itself**, each with a reference and an origin: the schema of
  every declared input table, the expected schema of every table with a state (if it is there), the contract of every external
  call of the closure, the capacity of the execution environment where a query measures a size, and the moment of the run where a
  statement reads the clock. A premise that is not
  in this list and not named by the author is in no goal (`premises_iff`).
* `Program.outcomes` — the semantics of the program in a world: the outcomes of all runs its code permits on
  the input — a creation if a table is not there, otherwise an update or a permitted full refresh — in which the measured sizes fit.
* `goal_post_iff`, `goal_success_iff`, `sat_iff` — the bridges.
-/

namespace Flowtract.Verify

open Flowtract.GoogleSql.Core
open Flowtract.Translate (ContractDecl)

/-! ## The premises a run states itself -/

/-- 意味: `among` が、名前 `t` の指すものを定めているかどうか。複数の文が読む入力の、テーブル名だけの名前と、行を持ち越すテーブルに前までの実行が残した内容の名前が、そうである。 -/
def Program.severally (P : Program) (t : String) : Bool := P.among.any (·.1 == t)

/-- 意味: 外部入力テーブルのスキーマの前提。テーブルが在り、どの行も、宣言された列の型と REQUIRED に合う。複数の文が読む入力については、テーブル名だけの
名前が、どれかの場合に起こる読み取りの内容を指すことも述べる（`Program.InCase`）。これは名前の定義で、実際のテーブルについて確認することではない。 -/
def schemaPremise (P : Program) (t : Schema.Table) : Premise :=
  ⟨.inputSchema, t.table :: if P.severally t.table then (P.inputs ++ P.states).map (·.table) else [], .either,
    fun _ db => schemaHolds t db ∧ (P.severally t.table = true → ∃ p, P.InCase p db)⟩

/-- 意味: 実行の前の状態（増分更新のテーブルと、前の内容を持ち越す操作のテーブル）についての、スキーマの前提。テーブルが在るなら、どの行も、期待する列の型に合う。どの行があるか、重複が無いか、
値がどの範囲にあるかは、何も述べない。 -/
def statePremise (t : Schema.Table) : Premise := ⟨.stateSchema, [t.table], .ifThere, fun _ => schemaHolds t⟩

/-- 意味: 実行の前の状態を持つテーブルの前提。スキーマについては `statePremise` と同じ。名前の指すものが定められているとき（前までの実行が残した内容の名前）は、その名前が、もとのテーブルの
実行の前の状態と同じものを指すことも述べる（`Program.InCase`）。これは名前の定義で、実際のテーブルについて確認することではない。 -/
def heldPremise (P : Program) (t : Schema.Table) : Premise :=
  if P.severally t.table then
    ⟨.stateSchema, t.table :: (P.inputs ++ P.states).map (·.table), .either, fun _ db => ((db t.table).isSome → schemaHolds t db) ∧ ∃ p, P.InCase p db⟩
  else statePremise t

/-- The premise that external processing behaves as one contract says.

意味: 外部の処理が、契約の定数 `all` の中の、`c` が指す契約に従うこと。実際の処理が従うことは、外部で確認する。 -/
def contractPremise (all : List GoogleSql.Core.Contract) (c : ContractDecl) : Premise where
  origin := .contract
  tables := []
  presence := .either
  pred E _ := ∀ x, c.of? all = some x → E.Conforms [c.seen x]

/-- **The premise on the capacity of the execution environment.** The goals speak about the runs in which every
measured size fits into INT64; as a premise on world and input it says that there is such a run.

意味: 実行環境の容量についての前提。閉包の問い合わせが測る大きさ（行数、行番号、長さ）が、どれも INT64 に収まる実行があること。
証明の対象になるのは、そのような実行である。エンジンの選び方によらずどの実行についても言えるには、
どの実行でも収まることが要り（`Closure.established` と `verified_run` の仮定）、外部で確かめるのはそのことである。報告の文（`Translate.sizeAsk`）も、
許されたどの順で計算しても、条件や結合が落とす行の上でも、許されたどの結果を選んでも、外部の処理のどの答えについても、と述べる（`fits_iff_listed`、`size_named`、`size_everywhere`）。桁あふれや 0 除算が起こらないことは、ここに含まれない。 -/
def Program.environmentPremise (P : Program) : Premise where
  origin := .environment
  tables := (P.inputs ++ P.states).map (·.table)
  presence := .either
  pred E db := ∃ p st, P.InCase p db ∧ (P.at p).Fits E db st

/-- **The premise on the moment of the run**, one for the whole product and only where the SQL uses the current time. It is about the clock
of the listed statements and says nothing about dates and times in the input.

意味: 実行の時点についての前提。現在の日付か時刻を求める文と、対象を作る文を始める時点が、どれも、UTC で 2000-01-01 以後、2100-01-01 より前であり、
実行の順に並ぶこと（`MomentsFit`）。順は、1 つのノードの文の順と、ノードの依存による。
入力データの中の日付や時刻については、何も述べない。 -/
def Program.clockPremise (P : Program) : Premise where
  origin := .clock
  tables := []
  presence := .either
  pred E _ := MomentsFit P.clocks P.order E

/-- 意味: 大きさの種類の名前。前提の参照と報告に使う。 -/
def sizeName : SizeKind → String
  | .count => "row count"
  | .rowNumber => "row number"
  | .length => "length"

/-- 意味: 契約の相手の名前。モデルを使う関数なら、モデルの名前も含む。1 つの関数に契約が 2 つ以上あるときの目印も含む。 -/
def calleeName (f : Callee) : String :=
  f.fn ++ ((f.model.map (" with model " ++ ·)).getD "") ++ if f.variant = "" then "" else " (" ++ f.variant ++ ")"

/-- 意味: 契約の前提を指す参照。名前は `contract:` に相手の名前を続けたもの、識別値は、条項を含む契約の全体の識別値。 -/
def contractRef (c : ContractDecl) : String × Digest := ("contract:" ++ calleeName c.callee, c.digest)

/-- 意味: 実行の前の状態についての前提を指す参照。名前は `state:` に、そのテーブルのスキーマの参照の名前を続けたもの。 -/
def stateRef (ref : Schema.Table → String × Digest) (t : Schema.Table) : String × Digest := ("state:" ++ (ref t).1, (ref t).2)

/-- 意味: どれかの場合に測りうる、大きさの種類。 -/
def Program.sizes (P : Program) : List SizeKind := P.nodes.sizes P.target

/-- 意味: 実行環境の前提を指す参照。測られる大きさの種類を並べる。 -/
def Program.environmentRef (P : Program) : String × Digest := ("environment:INT64", "sizes:" ++ ", ".intercalate (P.sizes.map sizeName))

/-- 意味: 実行の時点についての前提を指す参照。前提の範囲と、それが当てはまる文を並べる。 -/
def Program.clockRef (P : Program) : String × Digest :=
  ("environment:current time", "from 2000-01-01 before 2100-01-01 UTC, in the order of the run: " ++ ", ".intercalate P.clocks)

/-- 意味: 実行が自分で置く前提の参照の並び。入力テーブル、実行の前の状態、契約、実行環境の容量、実行の時点の順。 -/
def Program.premiseRefs (P : Program) (ref : Schema.Table → String × Digest) : AssumptionSet :=
  P.inputs.map ref ++ P.states.map (stateRef ref) ++ P.contracts.map contractRef ++ (if P.sizes = [] then [] else [P.environmentRef]) ++
    if P.clocks = [] then [] else [P.clockRef]

/-- **Every premise the run states itself**, under its reference. `ref` gives the reference of an input table.

意味: 実行が自分で置く前提のすべて。入力テーブルのスキーマ、実行の前の状態を持つテーブルの期待するスキーマ、閉包が呼ぶ相手の契約、
大きさを測る処理があれば実行環境の容量、現在の日付や時刻を使う文があれば実行の時点。作成者の前提は含まない。 -/
def Program.premises (P : Program) (ref : Schema.Table → String × Digest) (all : List GoogleSql.Core.Contract) :
    List ((String × Digest) × Premise) :=
  P.inputs.map (fun t => (ref t, schemaPremise P t)) ++ P.states.map (fun t => (stateRef ref t, heldPremise P t)) ++
    P.contracts.map (fun c => (contractRef c, contractPremise all c)) ++
    (if P.sizes = [] then [] else [(P.environmentRef, P.environmentPremise)]) ++
    if P.clocks = [] then [] else [(P.clockRef, P.clockPremise)]

theorem Program.premises_refs (P : Program) (ref : Schema.Table → String × Digest) (all : List GoogleSql.Core.Contract) :
    (P.premises ref all).map (·.1) = P.premiseRefs ref := by
  unfold Program.premises Program.premiseRefs
  split <;> split <;> simp [Function.comp_def]

/-- **The definitions of the project a verification speaks about**: its statements and assumptions, its constant of contracts and
its constant of the declared schemas.

意味: 検証が参照する、プロジェクトの定義の全体。要件の文と前提のライブラリに、契約の定数と、外部入力テーブルの宣言の定数を加えたもの。契約が無ければ、契約は空。 -/
structure Project extends ReqLib where
  contracts : List GoogleSql.Core.Contract
  schemas : List Schema.Table

/-- A library extended by premises the run states itself: a reference among the premises
means that premise; every other reference means what the library says.

意味: 要件ライブラリに、実行が自分で置く前提を加えたもの。前提の一覧にある参照はその前提を、それ以外の参照はライブラリの定義を
指す。 -/
def withPremises (L : ReqLib) (ps : List ((String × Digest) × Premise)) : ReqLib :=
  { req := L.req
    assume := fun a =>
      match ps.find? (·.1 == a) with
      | some p => some p.2
      | none => L.assume a }

/-! ## The elaboration of a run -/

/-- The node definitions of a closure under the digests of a closure.

意味: 依存閉包の識別のもとで、識別値からノードの定義を引く対応。 -/
def resolveOf (closure : List (String × Digest)) (nodes : Stages) : Digest → Option Stage :=
  fun d => ((closure.zip nodes).find? (·.1.2 == d)).map (·.2.2)

/-- 意味: 世界 `E` での、パイプラインの意味。入力のとおりに在るテーブルと無いテーブルについて、コードが許すどの実行も含む。測られる大きさが
収まる実行について、成功しうるなら結果の行、起こりうるエラーがあるなら失敗。 -/
def Program.outcomes (P : Program) (E : RunWorld) : Semantics Database Table := fun db o =>
  ∃ p st, P.InCase p db ∧ (P.at p).Fits E db st ∧
    match o with
    | .success t => ((P.at p).run E db st).ok = true ∧ ((P.at p).run E db st).rows = t
    | .failure => ((P.at p).run E db st).errs ≠ []
    | .divergence => False

/-- **The elaboration of a run**: what the digests of the verification model mean in this run.

意味: 1 回の実行の「信頼される翻訳」。実装の版はパイプラインを、ノードの識別値は `resolve` の指すノードを、要件の文と作成者の前提の
参照はプロジェクトのライブラリ `L` の定義を、実行が自分で置く前提の参照はその前提を意味する。前提の両立は、実行の前の状態を持つテーブルが
どれも在る入力で示す。 -/
def Program.elab (P : Program) (resolve : Digest → Option Stage) (ref : Schema.Table → String × Digest) (L : Project) : Elab where
  sem E _ _ := some (P.outcomes E)
  resolve := resolve
  lib := withPremises L.toReqLib (P.premises ref L.contracts)
  moment := P.moment
  full db := ∀ t ∈ P.states, (db t.table).isSome

/-! ## The premises are exactly the hypotheses of the goals -/

section
variable {P : Program} {p : Case} {ref : Schema.Table → String × Digest} {L : Project} {db : Database} {E : RunWorld}

theorem schemaHolds_restrict {t : Schema.Table} : schemaHolds t (restrictTo db [t.table]) ↔ schemaHolds t db := by
  simp [schemaHolds, restrictTo]

theorem statePremise_holds [RunMoment] (t : Schema.Table) : (statePremise t).holds E db ↔ ((db t.table).isSome → schemaHolds t db) := by
  simp only [Premise.holds, statePremise, schemaHolds_restrict, List.mem_singleton, forall_eq]

/-- 題名: 既にあるテーブルについてのスキーマの前提は、テーブルの形だけを述べ、証明すべき出力の性質を持ち込まない

**The premise about an existing table is about the shape of its rows alone**: whether it holds is decided row by row. -/
theorem statePremise_shape_only [RunMoment] (t : Schema.Table) : (statePremise t).holds E db ↔ ∀ rows, db t.table = some rows → ∀ r ∈ rows, InputRow t r := by
  rw [statePremise_holds]
  cases h : db t.table <;> simp [schemaHolds, h]

theorem conforms_iff [RunMoment] {cs : List ContractDecl} : E.Conforms (Model.contractsOf ⟨"", [], cs, [], [], [], [], []⟩ L.contracts) ↔
    ∀ c ∈ cs, (contractPremise L.contracts c).holds E db := by
  simp only [Premise.holds, contractPremise]
  constructor
  · intro h c hc x hx n
    exact fun y hy => h n y (List.mem_singleton.1 hy ▸ List.mem_filterMap.2 ⟨c, hc, by simp [hx]⟩)
  · intro h n x hx
    obtain ⟨c, hc, hx⟩ := List.mem_filterMap.1 hx
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact h c hc y hy n _ (List.mem_singleton.2 rfl)

/-- 意味: パイプラインの入力が満たす前提。入力テーブルの行、実行の前の状態がある場合のその行、作成者の前提。 -/
def Program.Admissible [RunMoment] (P : Program) (as : List AssumptionDef) (db : Database) : Prop :=
  (∀ t ∈ P.inputs, schemaHolds t db) ∧ (∀ t ∈ P.states, (db t.table).isSome → schemaHolds t db) ∧ ∀ a ∈ as, a.holds db

theorem Program.admissible_at [RunMoment] {as : List AssumptionDef} (h : P.Matches p db) :
    Verify.Admissible (P.at p) as db ∧ (∀ n ∈ (P.at p).absent, db n = none) ↔ P.Admissible as db := by
  simp only [Verify.Admissible, inputsConform, Program.at, List.mem_append, or_imp, forall_and, List.mem_filter, List.forall_mem_map, and_imp,
    Program.Admissible, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, -⟩
    exact ⟨h1, fun t ht hs => h2 t ht ((h t ht).trans hs), h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨⟨h1, fun t ht hp => h2 t ht ((h t ht).symm.trans hp)⟩, h3⟩, fun t ht hp => by simpa [hp] using (h t ht).symm⟩

theorem Program.matches_of_runs {all : List GoogleSql.Core.Contract} {as : List AssumptionDef} {st : Nat → Step}
    (h : Runs (P.at p) all as E db st) : P.Matches p db := by
  intro t ht
  cases hp : (p t.table).present with
  | true =>
    obtain ⟨rows, e, -⟩ := h.input.1 t (List.mem_append_right _ (List.mem_filter.2 ⟨ht, hp⟩))
    simp [e]
  | false => simp [h.absent t.table (List.mem_map_of_mem (List.mem_filter.2 ⟨ht, by simp [hp]⟩))]

/-- 意味: 入力のとおりの、全件更新でない場合。 -/
def caseOf (db : Database) : Case := fun n => ⟨(db n).isSome, false⟩

theorem Program.matches_caseOf : P.Matches (caseOf db) db := fun _ _ => rfl

theorem inCase_restrict (hw : P.WellTyped L.contracts) {ns : List String} (hn : ∀ n ∈ (P.inputs ++ P.states).map (·.table), n ∈ ns) :
    P.InCase p (restrictTo db ns) ↔ P.InCase p db := by
  have hs : ∀ n ∈ (P.inputs ++ P.states).map (·.table), restrictTo db ns n = db n := fun n h => by simp [restrictTo, hn n h]
  refine and_congr (forall_congr' fun t => forall_congr' fun ht => ?_) (forall_congr' fun x => forall_congr' fun hx => exists_congr fun r => and_congr_right fun hr => ?_)
  · rw [hs _ (List.mem_map_of_mem (List.mem_append_right _ ht))]
  · obtain ⟨a, -, b⟩ := hw.amongAt p x hx
    rw [hs _ a, hs _ (b r hr)]

/-- The premises about the tables that are there, together: every table keeps to its schema, and the names stand for what one case says. -/
theorem schemaPremises_hold [RunMoment] (hw : P.WellTyped L.contracts) :
    ((∀ t ∈ P.inputs, (schemaPremise P t).holds E db) ∧ ∀ t ∈ P.states, (heldPremise P t).holds E db) ↔
      ((∀ t ∈ P.inputs, schemaHolds t db) ∧ (P.among ≠ [] → ∃ p, P.InCase p db) ∧ ∀ t ∈ P.states, (db t.table).isSome → schemaHolds t db) := by
  have one : ∀ t ∈ P.inputs, ((schemaPremise P t).holds E db ↔ schemaHolds t db ∧ (P.severally t.table = true → ∃ p, P.InCase p db)) := fun t _ => by
    simp only [Premise.holds, schemaPremise]
    refine and_congr (by simp [schemaHolds, restrictTo]) (forall_congr' fun hs => exists_congr fun p => ?_)
    exact inCase_restrict hw fun n hn => List.mem_cons_of_mem _ (by simpa only [hs, ↓reduceIte] using hn)
  have two : ∀ t ∈ P.states, ((heldPremise P t).holds E db ↔ ((db t.table).isSome → schemaHolds t db) ∧ (P.severally t.table = true → ∃ p, P.InCase p db)) := fun t _ => by
    unfold heldPremise
    split
    · rename_i hs
      simp only [Premise.holds, hs, true_imp_iff]
      refine and_congr (by simp [schemaHolds, restrictTo]) (exists_congr fun p => ?_)
      exact inCase_restrict hw fun n hn => List.mem_cons_of_mem _ hn
    · rename_i hs
      rw [statePremise_holds]
      exact ⟨fun h => ⟨h, fun e => absurd e hs⟩, And.left⟩
  rw [forall_congr' fun t => forall_congr' (one t), forall_congr' fun t => forall_congr' (two t)]
  constructor
  · refine fun k => ⟨fun t ht => (k.1 t ht).1, fun hne => ?_, fun t ht => (k.2 t ht).1⟩
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨t, ht, e⟩ := List.mem_map.1 (hw.among x hx).1
    have hs : P.severally t.table = true := List.any_eq_true.2 ⟨x, hx, by simp [e]⟩
    exact (List.mem_append.1 ht).elim (fun ht => (k.1 t ht).2 hs) fun ht => (k.2 t ht).2 hs
  · have free : ∀ {t : Schema.Table}, P.severally t.table = true → P.among ≠ [] := fun hs e => by simp [Program.severally, e] at hs
    exact fun k => ⟨fun t ht => ⟨k.1 t ht, fun hs => k.2.1 (free hs)⟩, fun t ht => ⟨k.2.2 t ht, fun hs => k.2.1 (free hs)⟩⟩

theorem environment_holds [RunMoment] (hw : P.WellTyped L.contracts) : P.environmentPremise.holds E db ↔ ∃ p st, P.InCase p db ∧ (P.at p).Fits E db st := by
  simp only [Premise.holds, Program.environmentPremise]
  have hs : ∀ t ∈ P.inputs ++ P.states, restrictTo db ((P.inputs ++ P.states).map (·.table)) t.table = db t.table := fun t ht => by
    simp only [restrictTo, List.mem_map_of_mem ht, ↓reduceIte]
  refine exists_congr fun p => exists_congr fun st => and_congr (inCase_restrict hw fun _ h => h) ?_
  · have he : ∀ n, (((P.at p).decls L.contracts).tables n).isSome → restrictTo db ((P.inputs ++ P.states).map (·.table)) n = db n := by
      intro n hn
      simp only [Model.decls, Option.isSome_map, List.find?_isSome, decide_eq_true_eq, Program.at, List.mem_append, List.mem_filter] at hn
      obtain ⟨t, ht, rfl⟩ := hn
      exact hs t (List.mem_append.2 (ht.imp_right (·.1)))
    exact forall_congr' fun k => forall_congr' fun _ =>
      ⟨Closure.sizeFits_congr (hw.at p).reads fun n hn => (he n hn).symm, Closure.sizeFits_congr (hw.at p).reads he⟩

/-- No size is measured in any case if none is listed. -/
theorem Program.fits_of_nil (hw : P.WellTyped L.contracts) (h : P.sizes = []) (p : Case) (st : Nat → Step) : (P.at p).Fits E db st := by
  intro k hk
  have := Stages.sizes_all hw.nodes (p := p) (P.nodes.final P.target) P.target (fun e => by simp [Stages.final, e]) k hk
  rw [show Stages.sizes P.nodes P.target = P.sizes from rfl, h] at this
  cases this

/-- References that a library resolves to the author's definitions of a list, position by position. -/
theorem resolved_holds [RunMoment] (assume : String × Digest → Option Premise) (E : RunWorld) (db : Database) :
    ∀ (user : AssumptionSet) (as : List AssumptionDef), user.map assume = as.map (some ·.toPremise) →
      ((∀ a ∈ user, ∃ d, assume a = some d ∧ d.holds E db) ↔ ∀ d ∈ as, d.holds db)
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: user, d :: as, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have ih := resolved_holds assume E db user as h.2
    simp only [List.mem_cons, forall_eq_or_imp, h.1, Option.some.injEq, exists_eq_left', ih, AssumptionDef.toPremise_holds]

/-- What a run establishes about the references of a goal before it asks the kernel.

意味: 実行が、カーネルに問う前に、参照について確かめていること。どの場合の閉包にも型が付くこと、実行が自分で置く前提の参照が互いに異なること、
作成者の前提の参照がそれらと重ならず、定義に解決されること。 -/
structure Resolves (P : Program) (ref : Schema.Table → String × Digest) (L : Project)
    (user : AssumptionSet) (as : List AssumptionDef) : Prop where
  typed : P.WellTyped L.contracts
  distinct : (P.premiseRefs ref).Nodup
  disjoint : ∀ a ∈ user, a ∉ P.premiseRefs ref
  assumptions : user.map L.assume = as.map (some ·.toPremise)

/-- 意味: 実行が自分で置く前提の参照に、作成者の前提の参照 `user` を続けた、目標の前提の並び。 -/
def Program.allRefs (P : Program) (ref : Schema.Table → String × Digest) (user : AssumptionSet) :
    AssumptionSet := P.premiseRefs ref ++ user

theorem find_ref {α β : Type} [BEq α] [LawfulBEq α] : ∀ {l : List (α × β)}, (l.map (·.1)).Nodup → ∀ p ∈ l, l.find? (·.1 == p.1) = some p
  | [], _, _, h => nomatch h
  | q :: l, hn, p, hp => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 hp with rfl | hp
    · simp
    · have : (q.1 == p.1) = false := by
        simpa using fun he : q.1 = p.1 => hn.1 (he ▸ List.mem_map_of_mem hp)
      rw [List.find?_cons, this]
      exact find_ref hn.2 p hp

/-- 題名: 目標の前提の一覧が成り立つことは、契約、入力の宣言、実行の前の状態のスキーマ、作成者の前提、実行環境の容量と時点の前提がすべて成り立つことと同じである

**The listed premises are the hypotheses of the goals, no more and no less.** Nothing that a goal takes
as a premise is missing from the list, whatever its origin.

変数:
* `user` — 作成者の前提の参照。例: （`Shop.ordersUnique`、`sha256:5c…`）
* `as` — その定義。例: 「`order_id` は重複しない」 -/
theorem premises_iff {resolve : Digest → Option Stage} {user : AssumptionSet} {as : List AssumptionDef} (h : Resolves P ref L user as) :
    asDenote (P.elab resolve ref L) (P.allRefs ref user) E db ↔
      E.Conforms (Model.contractsOf ⟨"", [], P.contracts, [], [], [], [], []⟩ L.contracts) ∧ @Program.Admissible (P.moment E) P as db ∧
        (∃ p st, P.InCase p db ∧ (P.at p).Fits E db st) ∧ MomentsFit P.clocks P.order E := by
  letI : RunMoment := P.moment E
  have h1 : ∀ p ∈ P.premises ref L.contracts, (P.elab resolve ref L).lib.assume p.1 = some p.2 := fun p hp => by
    simp only [Program.elab, withPremises, find_ref (P.premises_refs ref L.contracts ▸ h.distinct) p hp]
  have h2 : ∀ a ∈ user, (P.elab resolve ref L).lib.assume a = L.assume a := fun a ha => by
    simp only [Program.elab, withPremises]
    cases hf : (P.premises ref L.contracts).find? (·.1 == a) with
    | none => rfl
    | some p =>
      have : p.1 = a := by simpa using List.find?_some hf
      exact absurd (P.premises_refs ref L.contracts ▸ this ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some hf)) (h.disjoint a ha)
  have hp : (∀ p ∈ P.premises ref L.contracts, p.2.holds E db) ↔ ((∀ t ∈ P.inputs, schemaHolds t db) ∧
      (P.among ≠ [] → ∃ p, P.InCase p db) ∧ (∀ t ∈ P.states, (db t.table).isSome → schemaHolds t db)) ∧ E.Conforms (Model.contractsOf ⟨"", [], P.contracts, [], [], [], [], []⟩ L.contracts) ∧
      (∃ p st, P.InCase p db ∧ (P.at p).Fits E db st) ∧ MomentsFit P.clocks P.order E := by
    rw [← schemaPremises_hold (E := E) h.typed]
    simp only [Program.premises, List.mem_append, or_imp, forall_and, List.forall_mem_map, conforms_iff (db := db), and_assoc]
    refine and_congr_right fun h1 => and_congr_right fun h2 => and_congr Iff.rfl (and_congr ?_ ?_)
    have hc := ((schemaPremises_hold (E := E) h.typed).1 ⟨h1, h2⟩).2.1
    · split
      · rename_i hs
        simp only [List.not_mem_nil, false_imp_iff, implies_true, true_iff]
        have ⟨p, hp⟩ : ∃ p, P.InCase p db := by
          by_cases e : P.among = []
          · refine ⟨caseOf db, P.matches_caseOf, fun x hx => ?_⟩
            obtain ⟨y, hy, -⟩ := Program.mem_amongAt hx
            rw [e] at hy; cases hy
          · exact hc e
        exact ⟨p, fun _ => {}, hp, P.fits_of_nil h.typed hs _ _⟩
      · simp [environment_holds h.typed]
    · split
      · rename_i hs; simp [hs, Program.order, momentsFit_nil]
      · simp [Premise.holds, Program.clockPremise]
  have hu : (∀ a ∈ user, ∃ d, (P.elab resolve ref L).lib.assume a = some d ∧ d.holds E db) ↔ ∀ d ∈ as, d.holds db := by
    rw [← resolved_holds L.assume E db user as h.assumptions]
    exact forall_congr' fun a => forall_congr' fun ha => by rw [h2 a ha]
  have hm : (∀ a ∈ P.premiseRefs ref, ∃ d, (P.elab resolve ref L).lib.assume a = some d ∧ d.holds E db) ↔
      ∀ p ∈ P.premises ref L.contracts, p.2.holds E db := by
    rw [← P.premises_refs ref L.contracts, List.forall_mem_map]
    exact forall_congr' fun p => forall_congr' fun hp => by rw [h1 p hp]; simp
  unfold asDenote Program.allRefs Program.Admissible
  simp only [List.mem_append, or_imp, forall_and]
  refine (and_congr (hm.trans hp) hu).trans ?_
  constructor
  · rintro ⟨⟨⟨a, -, a'⟩, b, c⟩, d⟩; exact ⟨b, ⟨a, a', d⟩, c⟩
  · rintro ⟨b, ⟨a, a', d⟩, ⟨p, st, e, f⟩, c⟩; exact ⟨⟨⟨a, fun _ => ⟨p, e⟩, a'⟩, b, ⟨p, st, e, f⟩, c⟩, d⟩

/-- 題名: どの場合の実行も、一覧の前提をすべて満たす。逆に、それらを満たす入力には、対応する場合の実行がある -/
theorem runs_iff {resolve : Digest → Option Stage} {user : AssumptionSet} {as : List AssumptionDef} (h : Resolves P ref L user as) {st : Nat → Step} :
    Runs (P.at p) L.contracts as E db st ↔
      asDenote (P.elab resolve ref L) (P.allRefs ref user) E db ∧ P.InCase p db ∧ (P.at p).Fits E db st := by
  rw [premises_iff h]
  letI : RunMoment := P.moment E
  constructor
  · intro hr
    have hm := Program.matches_of_runs hr
    exact ⟨⟨hr.world, (P.admissible_at hm).1 ⟨hr.input, hr.absent⟩, ⟨p, st, ⟨hm, hr.named⟩, hr.sizes⟩, hr.clock⟩, ⟨hm, hr.named⟩, hr.sizes⟩
  · rintro ⟨⟨hw, ha, -, hc⟩, hm, hs⟩
    obtain ⟨h1, h2⟩ := (P.admissible_at hm.1).2 ha
    exact ⟨hw, h1, h2, hs, hc, hm.2⟩

/-! ## The bridges -/

variable {resolve : Digest → Option Stage} {user : AssumptionSet} {as : List AssumptionDef} {g : Goal} {rd : ReqDef}

/-- 題名: 実行が生成した事後条件の目標が成り立つことは、パイプラインの事後条件の目標が成り立つことと同じである

**The postcondition goal of a run is `Program.postGoal`**: creation, update and permitted full refresh, with logical views and external calls.

**実行の事後条件の証明目標は、`Program.postGoal` と同じ命題である。** したがって、型がこの命題である定理をカーネルが受理する
ことは、検証のモデルの証明目標を確かめることそのものである。

変数:
* `P` — パイプラインの形式モデル。例: `mart.valid_orders` のもの
* `L` — プロジェクトの定義。例: 契約の無いプロジェクト
* `g` — 検証のモデルの証明目標。例: 文 `d1` の事後条件の目標
* `rd` — 文の定義。例: 「金額はすべて正」
* `as` — 作成者の前提の定義。例: なし -/
theorem goal_post_iff (h : Resolves P ref L user as) (hs : L.req g.statement = some rd) (ht : rd.target = g.target)
    (hk : g.kind = .post) (ha : g.assumptions = P.allRefs ref user) :
    g.denote (P.elab resolve ref L) ↔ P.postGoal L.contracts rd as := by
  have he : g.denote (P.elab resolve ref L) ↔ ∀ E, PartialCorrect (P.outcomes E)
      ⟨asDenote (P.elab resolve ref L) (P.allRefs ref user) E, @rd.post (P.moment E), false⟩ := by
    unfold Goal.denote
    rw [hk, ha]
    constructor
    · rintro ⟨rd', h1, -, h2⟩ E
      obtain ⟨sem, h3, h4⟩ := h2 E
      cases hs.symm.trans h1; cases h3; exact h4
    · exact fun h => ⟨rd, hs, ht, fun E => ⟨_, rfl, h E⟩⟩
  rw [he]
  constructor
  · intro hg p E db st hr hok
    obtain ⟨h1, h2, h3⟩ := (runs_iff h).1 hr
    exact hg E db _ h1 ⟨p, st, h2, h3, hok, rfl⟩
  · rintro hg E db t hadm ⟨p, st, hm, hst, hok, rfl⟩
    exact hg p E db st ((runs_iff h).2 ⟨hadm, hm, hst⟩) hok

/-- 題名: 実行が生成した成功の保証の目標が成り立つことは、パイプラインの正常実行の目標が成り立つことと同じである

**The success goal of a run is `Program.runGoal`.** That a successful run exists is part of the goal of the verification model; it follows,
because the premise on the environment gives a run whose sizes fit.

変数は `goal_post_iff` と同じ。 -/
theorem goal_success_iff (h : Resolves P ref L user as) (hs : L.req g.statement = some rd) (ht : rd.target = g.target)
    (hk : g.kind = .success) (ha : g.assumptions = P.allRefs ref user) :
    g.denote (P.elab resolve ref L) ↔ P.runGoal L.contracts as := by
  have he : g.denote (P.elab resolve ref L) ↔ ∀ E, TotalSuccess (P.outcomes E)
      ⟨asDenote (P.elab resolve ref L) (P.allRefs ref user) E, @rd.post (P.moment E), true⟩ := by
    unfold Goal.denote
    rw [hk, ha]
    constructor
    · rintro ⟨rd', h1, -, h2⟩ E
      obtain ⟨sem, h3, h4⟩ := h2 E
      cases hs.symm.trans h1; cases h3; exact h4
    · exact fun h => ⟨rd, hs, ht, fun E => ⟨_, rfl, h E⟩⟩
  rw [he]
  constructor
  · intro hg p E db st hr
    false_or_by_contra
    rename_i hne
    obtain ⟨h1, h2, h3⟩ := (runs_iff h).1 hr
    obtain ⟨t, ht⟩ := (hg E db h1).2 .failure ⟨p, st, h2, h3, hne⟩
    cases ht
  · intro hg E db hadm
    obtain ⟨-, -, ⟨p, st, hm, hst⟩, -⟩ := (premises_iff h).1 hadm
    refine ⟨⟨_, p, st, hm, hst, (hg p).ok ((runs_iff h).2 ⟨hadm, hm, hst⟩), rfl⟩, fun o ho => ?_⟩
    obtain ⟨p, st, hm, hst, ho⟩ := ho
    cases o with
    | success t => exact ⟨t, rfl⟩
    | failure => exact absurd (hg p E db st ((runs_iff h).2 ⟨hadm, hm, hst⟩)) ho
    | divergence => exact ho.elim

/-- 題名: 検証のモデルでの前提の充足可能性は、パイプラインの充足可能性の目標と同じである

**Satisfiability in the verification model is `Program.satGoal`**: one run, in which every table with a state is there, meets every premise, whatever its origin.

変数は `goal_post_iff` と同じ。 -/
theorem sat_iff (h : Resolves P ref L user as) :
    satDenote (P.elab resolve ref L) (P.allRefs ref user) ↔ P.satGoal L.contracts as := by
  constructor
  · rintro ⟨E, db, hf, ha⟩
    obtain ⟨-, -, ⟨p, st, hm, hs⟩, -⟩ := (premises_iff h).1 ha
    exact ⟨p, fun t ht => (hm.1 t ht).trans (hf t ht), E, db, st, (runs_iff h).2 ⟨ha, hm, hs⟩⟩
  · rintro ⟨p, hf, E, db, st, hr⟩
    obtain ⟨ha, hm, -⟩ := (runs_iff (resolve := resolve) h).1 hr
    exact ⟨E, db, fun t ht => (hm.1 t ht).symm.trans (hf t ht), ha⟩

end

end Flowtract.Verify
