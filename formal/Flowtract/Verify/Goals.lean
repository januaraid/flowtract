import Flowtract.Translate.Delivered
import Flowtract.GoogleSql.Core.Established

/-!
# Flowtract.Verify.Goals — the proof goals over the core

The propositions an author proves and the kernel checks, stated over the relational core
(`Flowtract.GoogleSql.Core`). They are to replace the goals of `Flowtract.Verify`, which speak
about the one-table model; until then the names live in `Flowtract.OnCore`.

* `Verify.Model` — what the conversion of this run gives: the target, the declared input tables,
  the data of the contracts the closure calls, and the closure. A contract contains propositions,
  so the goals take the project's constant itself (`all`); `Model.Describes all` says that the
  model was read from it.
* `Verify.InputRow` — a row an input table can hold, **derived from the declaration alone**: the
  types, no NULL array and no NULL element, no NULL in a REQUIRED column, nor in a REQUIRED field
  of a STRUCT that is there.
* `Verify.Runs m all as` — the runs a goal speaks about: every conforming world, every input that
  conforms to the declarations and meets the assumptions, every choice of the engine, every run in
  which no size exceeds INT64.
* `postGoal`, `runGoal`, `satGoal`, `contractsGoal` — a requirement statement, normal execution,
  one run that meets all premises, and contracts that can be kept.

`established`: together they give `Core.Closure.Established` for every proposition, under the
assumptions normal execution was proved under. The statement of a proposition may be proved under
fewer assumptions than normal execution needs; it is then about every run that succeeds.

What a statement cannot say: `ReqDef.post` sees the input tables and the final table, not the day
of the run. A requirement about CURRENT_DATE cannot be stated yet.
-/

namespace Flowtract.OnCore

open Flowtract.GoogleSql.Core

/-- 意味: 最終テーブルの列 1 つ。列の名前と型。列の位置は、一覧の中の順序で決まる。 -/
structure OutputColumn where
  name : String
  type : SqlType
  deriving DecidableEq

/-- 意味: 要件の文 1 つの定義。対象のテーブル、その列の名前と型、対象が満たすべき条件。条件は、入力のデータベースと、
できあがった対象の内容について述べる。 -/
structure ReqDef where
  target : String
  columns : List OutputColumn
  post : Database → Table → Prop

/-- 意味: 名前の一覧にあるテーブルだけを残した見え方。一覧に無い名前は「テーブルが無い」になる。 -/
def restrictTo (db : Database) (ts : List String) : Database := fun n => if n ∈ ts then db n else none

/-- 意味: 作成者が明示した前提 1 つの定義。対象にするテーブルの宣言と、そのテーブルについての条件。条件に見えるのは、
宣言したテーブルだけである（`AssumptionDef.holds`）。 -/
structure AssumptionDef where
  tables : List String
  absent : List String := []
  pred : Database → Prop

def AssumptionDef.declared (d : AssumptionDef) : List String := d.tables ++ d.absent

/-- 意味: 前提が、入力のデータベースで成り立つこと。 -/
def AssumptionDef.holds (d : AssumptionDef) (db : Database) : Prop :=
  (∀ n ∈ d.absent, db n = none) ∧ d.pred (restrictTo db d.tables)

/-- **前提の成否は、その前提が宣言したテーブルの内容だけで決まる。** -/
theorem AssumptionDef.holds_congr (d : AssumptionDef) (db db' : Database) (h : ∀ n ∈ d.declared, db n = db' n) :
    d.holds db ↔ d.holds db' := by
  have ht : restrictTo db d.tables = restrictTo db' d.tables := by
    funext n
    by_cases hn : n ∈ d.tables
    · simp [restrictTo, hn, h n (List.mem_append_left _ hn)]
    · simp [restrictTo, hn]
  have ha : (∀ n ∈ d.absent, db n = none) ↔ ∀ n ∈ d.absent, db' n = none :=
    forall_congr' fun n => forall_congr' fun hn => by rw [h n (List.mem_append_right _ hn)]
  unfold AssumptionDef.holds
  rw [ht, ha]

end Flowtract.OnCore

namespace Flowtract.OnCore.Verify

open Flowtract.GoogleSql.Core
open Flowtract.Translate (ContractDecl modelColumns requiredColumns)

/-! ## The model of a run -/

/-- 意味: 1 回の実行の形式モデル。対象の名前、宣言された外部の入力テーブル、閉包が呼ぶ相手の契約（値として読み取れる
部分と、プロジェクトの定数の中での位置）、依存の順に並べた閉包。変換の結果から作られ、人は書かない。 -/
structure Model where
  target : String
  inputs : List Schema.Table
  contracts : List ContractDecl := []
  nodes : Closure

/-- 意味: プロジェクトの契約の定数 `all` のうち、閉包が呼ぶ相手の契約。 -/
def Model.contractsOf (m : Model) (all : List GoogleSql.Core.Contract) : List GoogleSql.Core.Contract := m.contracts.filterMap (all[·.index]?)

/-- 意味: 証明の対象に使う宣言。入力テーブルの列の型と、契約。 -/
def Model.decls (m : Model) (all : List GoogleSql.Core.Contract) : Decls where
  tables n := (m.inputs.find? (·.table = n)).map fun t => (modelColumns t).map (·.2)
  contracts := m.contractsOf all

def Model.required (m : Model) (n : String) : List Nat := ((m.inputs.find? (·.table = n)).map requiredColumns).getD []

/-- 意味: モデルが読み取った契約が、プロジェクトの定数にある契約と同じであること。 -/
def Model.Describes (m : Model) (all : List GoogleSql.Core.Contract) : Prop :=
  ∀ c ∈ m.contracts, ∃ x, all[c.index]? = some x ∧ c.Describes x

/-! ## The rows of an input table -/

mutual
/-- 意味: 値の中の、REQUIRED と宣言された STRUCT の欄に NULL が無いこと。値が STRUCT でなければ、何も求めない。 -/
def honours : Schema.ColType → Datum → Bool
  | .struct fs, .struct vs => fieldsHonour fs vs
  | _, _ => true
def fieldsHonour : List Schema.Field → List (Option Datum) → Bool
  | .mk _ t m :: fs, v :: vs => modeHonoured m v && (match m, v with
      | .repeated, some (.arr xs) => xs.all fun x => x.elim true (honours t)
      | _, some d => honours t d
      | _, none => true) && fieldsHonour fs vs
  | _, _ => true
/-- 意味: REQUIRED と宣言された場所の値が NULL でないこと。NULL の配列が無いことは、入力の行の定義（`Row.Stored`）が
別に述べる。 -/
def modeHonoured : Schema.Mode → Option Datum → Bool
  | .required, v => v.isSome
  | _, _ => true
end

/-- 意味: 入力の行の、1 つの列の値が、宣言されたモードに合うこと。STRUCT の中の欄のモードも含む。 -/
def columnHonoured (c : Schema.Column) (v : Option Datum) : Bool :=
  fieldsHonour [.mk c.name c.type c.mode] [v]

/-- **A row an input table can hold**, as the model shows it.

意味: 宣言されたテーブルの行として、BigQuery が持ちうる行。モデルに入る列（値の意味を持つ列。宣言の順）について述べる。
* `stored` — 列の数と型が合い、NULL の配列も、NULL の要素を持つ配列も無い。
* `modes` — REQUIRED と宣言された列に NULL が無い。NULL でない STRUCT の中の、REQUIRED と宣言された欄にも無い。
どちらもスキーマの宣言から機械的に導くので、作成者は同じことを前提として書かない。

例: `amount` が INT64 REQUIRED なら、その列が NULL の行は含まれない。`address` が NULLABLE の STRUCT で、その欄 `city` が
REQUIRED なら、`address` が NULL の行は含まれ、`address` があって `city` が NULL の行は含まれない。 -/
structure InputRow (t : Schema.Table) (r : Row) : Prop where
  stored : r.Stored ((modelColumns t).map (·.2))
  modes : (((modelColumns t).zip r).all fun x => columnHonoured x.1.1 x.2) = true

instance {t : Schema.Table} {r : Row} : Decidable (InputRow t r) :=
  decidable_of_iff (r.Stored ((modelColumns t).map (·.2)) ∧ (((modelColumns t).zip r).all fun x => columnHonoured x.1.1 x.2) = true)
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- 意味: 宣言された入力テーブル 1 つについての前提。テーブルが在り、どの行も、そのテーブルが持ちうる行（`InputRow`）である。
実際の環境のテーブルがこのスキーマであることは、外部で確認する。 -/
def schemaAssumption (t : Schema.Table) : AssumptionDef where
  tables := [t.table]
  pred db := ∃ rows, db t.table = some rows ∧ ∀ r ∈ rows, InputRow t r

def inputsConform (m : Model) (db : Database) : Prop := ∀ t ∈ m.inputs, (schemaAssumption t).holds db

/-- 意味: 証明の対象になる入力。どの入力テーブルも宣言に合い、作成者の前提 `as` がどれも成り立つ。 -/
def Admissible (m : Model) (as : List AssumptionDef) (db : Database) : Prop :=
  inputsConform m db ∧ ∀ a ∈ as, a.holds db

section
variable {m : Model} {as bs : List AssumptionDef} {db : Database} {all : List GoogleSql.Core.Contract}

theorem inputsConform_iff : inputsConform m db ↔ ∀ t ∈ m.inputs, ∃ rows, db t.table = some rows ∧ ∀ r ∈ rows, InputRow t r := by
  simp [inputsConform, schemaAssumption, AssumptionDef.holds, restrictTo]

theorem Admissible.mono (h : ∀ a ∈ as, a ∈ bs) (hb : Admissible m bs db) : Admissible m as db :=
  ⟨hb.1, fun a ha => hb.2 a (h a ha)⟩

theorem inputsConform.fits (h : inputsConform m db) : (m.decls all).Fits db := by
  intro n ts hn
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hn
  obtain ⟨rows, h1, h2⟩ := inputsConform_iff.1 h t (List.mem_of_find?_eq_some ht)
  obtain rfl : t.table = n := by simpa using List.find?_some ht
  exact ⟨rows, h1, fun r hr => (h2 r hr).stored⟩

/-- **A REQUIRED or REPEATED column of an input row is not NULL.** -/
theorem InputRow.notNull {t : Schema.Table} {r : Row} (h : InputRow t r) {i : Nat} (hi : i ∈ requiredColumns t) :
    r[i]? ≠ some none := by
  intro hn
  obtain ⟨⟨⟨c, ty⟩, j⟩, hj, he⟩ := List.mem_filterMap.1 hi
  have hc : (modelColumns t)[j]? = some (c, ty) := List.mem_zipIdx_iff_getElem?.1 hj
  simp only at he
  split at he
  · cases he
  · rename_i hm
    cases he
    cases hmode : c.mode with
    | nullable => exact hm hmode
    | required =>
      have := List.all_eq_true.1 h.modes ((c, ty), none)
        (List.mem_iff_getElem?.2 ⟨i, List.getElem?_zip_eq_some.2 ⟨hc, hn⟩⟩)
      simp [columnHonoured, fieldsHonour, modeHonoured, hmode] at this
    | repeated =>
      have hty : ∃ e, ty = .array e := by
        obtain ⟨c', -, hc'⟩ := List.mem_filterMap.1 (List.mem_of_getElem? hc)
        obtain ⟨ty', h1, h2⟩ := Option.map_eq_some_iff.1 hc'
        cases h2
        unfold Translate.columnType? at h1
        split at h1
        · cases h1
        · obtain ⟨e, -, he⟩ := Option.map_eq_some_iff.1 h1
          exact ⟨e, by simpa [hmode] using he.symm⟩
      obtain ⟨e, rfl⟩ := hty
      obtain ⟨xs, hx, -⟩ := h.stored.array (i := i) (t := e) (by simp [hc])
      rw [hx] at hn; cases hn

theorem inputsConform.required (h : inputsConform m db) : Closure.Required m.required db := by
  intro n u hu i hi r hr
  unfold Model.required at hi
  cases hf : m.inputs.find? (·.table = n) with
  | none => simp [hf] at hi
  | some t =>
    obtain rfl : t.table = n := by simpa using List.find?_some hf
    obtain ⟨rows, h1, h2⟩ := inputsConform_iff.1 h t (List.mem_of_find?_eq_some hf)
    rw [h1] at hu; cases hu
    exact (h2 r hr).notNull (by simpa [hf] using hi)

end

/-! ## The goals -/

/-- **A run a goal speaks about.** `E`: the world, with the answers of external calls; `st`: what
the engine chooses at every node.

意味: 証明の対象になる実行。外部の処理の答えは、宣言された契約に従う。入力は宣言に合い、作成者の前提を満たす。Flowtract が
生成する前提（この実行で、INT64 に収まらない大きさが測られない）が成り立つ。 -/
structure Runs (m : Model) (all : List GoogleSql.Core.Contract) (as : List AssumptionDef) (E : RunWorld) (db : Database) (st : Nat → Step) : Prop where
  world : E.Conforms (m.contractsOf all)
  input : Admissible m as db
  sizes : ∀ k ∈ Closure.sizes m.nodes m.target, Closure.SizeFits E m.nodes m.target db st k

/-- 意味: モデルの 1 回の実行。結果の行、成功したかどうか、起こりうるエラー。 -/
def Model.run (m : Model) (E : RunWorld) (db : Database) (st : Nat → Step) : GoogleSql.Core.Run := Closure.run E m.nodes m.target st db

/-- 意味: 事後条件の証明目標。対象になるどの実行についても、成功したなら、できあがった対象は要件の文の条件を満たす。 -/
def postGoal (m : Model) (all : List GoogleSql.Core.Contract) (rd : ReqDef) (as : List AssumptionDef) : Prop :=
  ∀ E db st, Runs m all as E db st → (m.run E db st).ok = true → rd.post db (m.run E db st).rows

/-- 題名: 対象になるどの実行でも、エラーは起こりえず、実行は成功する

意味: 正常実行の証明目標。対象になるどの実行にも、起こりうるエラーが無い。このとき実行は成功する（`runGoal.ok`）。
外部の処理の失敗も、契約が許すかぎり、ここに含まれる。 -/
def runGoal (m : Model) (all : List GoogleSql.Core.Contract) (as : List AssumptionDef) : Prop :=
  ∀ E db st, Runs m all as E db st → (m.run E db st).errs = []

/-- 意味: 充足可能性の証明目標。すべての前提を**同時に**満たす実行が、少なくとも 1 つ在る。契約、入力の宣言、作成者の前提、
生成された前提のすべてを、1 つの実行が満たす。 -/
def satGoal (m : Model) (all : List GoogleSql.Core.Contract) (as : List AssumptionDef) : Prop := ∃ E db st, Runs m all as E db st

/-- 意味: 契約が満たせることの証明目標。プロジェクトの定数の `i` 番目（先頭が 0）の契約は、型の合うどの引数に対しても、
許される答えを持つ。 -/
def contractGoal (all : List GoogleSql.Core.Contract) (i : Nat) : Prop := ∀ c, all[i]? = some c → c.Realizable

/-- 意味: 閉包が呼ぶどの相手の契約も、満たせること。 -/
def contractsGoal (m : Model) (all : List GoogleSql.Core.Contract) : Prop := ∀ d ∈ m.contracts, contractGoal all d.index

section
variable {m : Model} {all : List GoogleSql.Core.Contract} {rd : ReqDef} {as bs : List AssumptionDef} {E : RunWorld} {db : Database} {st : Nat → Step}

theorem Runs.mono (h : ∀ a ∈ as, a ∈ bs) (hr : Runs m all bs E db st) : Runs m all as E db st :=
  ⟨hr.world, hr.input.mono h, hr.sizes⟩

/-- **一部の前提のもとで証明した目標は、前提を増やしても成り立つ。** -/
theorem postGoal_mono (h : ∀ a ∈ as, a ∈ bs) (hg : postGoal m all rd as) : postGoal m all rd bs :=
  fun E db st hr => hg E db st (hr.mono h)

theorem runGoal_mono (h : ∀ a ∈ as, a ∈ bs) (hg : runGoal m all as) : runGoal m all bs :=
  fun E db st hr => hg E db st (hr.mono h)

/-- All premises that hold together hold together in part. -/
theorem satGoal_mono (h : ∀ a ∈ as, a ∈ bs) (hg : satGoal m all bs) : satGoal m all as :=
  let ⟨E, db, st, hr⟩ := hg
  ⟨E, db, st, hr.mono h⟩

theorem runGoal.ok (hg : runGoal m all as) (hr : Runs m all as E db st) : (m.run E db st).ok = true :=
  Closure.run_good st (hg E db st hr)

/-- The assumptions as the core states them. -/
abbrev assumeOf (m : Model) (as : List AssumptionDef) (_ : RunWorld) (db : Database) : Prop := Admissible m as db

abbrev postOf (rd : ReqDef) (_ : RunWorld) (db : Database) (t : Table) : Prop := rd.post db t

/-- 題名: 正常実行と事後条件の証明目標がともに成り立つことは、中核の証明の対象が成り立つことと同じである

**Both goals under the same assumptions are the goal of the core.** -/
theorem goals_iff : runGoal m all as ∧ postGoal m all rd as ↔
    Closure.Goal (m.decls all) m.required m.nodes m.target (assumeOf m as) (postOf rd) := by
  constructor
  · rintro ⟨h1, h2⟩ E db hE - - ha st hs
    have hr : Runs m all as E db st := ⟨hE, ha, hs⟩
    exact ⟨h1 E db st hr, h2 E db st hr (h1.ok hr)⟩
  · intro h
    exact ⟨fun E db st hr => (h E db hr.world hr.input.1.fits hr.input.1.required hr.input st hr.sizes).1,
      fun E db st hr _ => (h E db hr.world hr.input.1.fits hr.input.1.required hr.input st hr.sizes).2⟩

theorem satGoal_iff : satGoal m all as ↔ Closure.Witness (m.decls all) m.required m.nodes m.target (assumeOf m as) :=
  ⟨fun ⟨E, db, st, h⟩ => ⟨E, db, st, h.world, h.input.1.fits, h.input.1.required, h.input, h.sizes⟩,
   fun ⟨E, db, st, h1, _, _, h4, h5⟩ => ⟨E, db, st, h1, h4, h5⟩⟩

theorem contractsGoal.realizable (h : contractsGoal m all) : ∀ c ∈ (m.decls all).contracts, c.Realizable := by
  intro c hc
  obtain ⟨d, hd, hx⟩ := List.mem_filterMap.1 hc
  exact h d hd c hx

/-- 題名: 型付け、契約、前提の両立、正常実行、事後条件がそろえば、中核の意味で検証が成立する

**What an established verification proves of every proposition.** `as` are the assumptions of the
proposition, `bs` those normal execution was proved under.

変数: `ht` — どのノードの問い合わせにも型が付く。 `hd` — 契約の相手が互いに異なる。 `hc` — どの契約も満たせる。
`hs` — すべての前提を同時に満たす実行がある -/
theorem established (ht : Closure.WellTyped (m.decls all) m.nodes) (hd : ((m.contractsOf all).map (·.callee)).Nodup)
    (hc : contractsGoal m all) (hs : satGoal m all bs) (hr : runGoal m all bs) (hsub : ∀ a ∈ as, a ∈ bs)
    (hp : postGoal m all rd as) :
    Closure.Established (m.decls all) m.required m.nodes m.target (assumeOf m bs) (postOf rd) where
  typed := ht
  declared := ⟨hd, hc.realizable⟩
  witness := satGoal_iff.1 hs
  goal := goals_iff.1 ⟨hr, postGoal_mono hsub hp⟩

/-! ## What an author uses -/

/-- 題名: 作成者の前提が無く、契約が満たせるなら、すべての前提は、空の入力テーブルで同時に成り立つ

**Without assumptions of the author empty tables are the witness.** `calm` is computed: it fails
only for a query that measures the size of something that is there without any input. -/
theorem satGoal_nil (hd : ((m.contractsOf all).map (·.callee)).Nodup) (hc : contractsGoal m all)
    (h : m.nodes.calm (fun n => ((m.decls all).tables n).isSome) m.target = true) : satGoal m all [] := by
  obtain ⟨E, -, hE, -, -, hs⟩ := Closure.premises_together (D := m.decls all) ⟨0, by decide⟩ hd hc.realizable h
  refine ⟨E, Closure.emptyInputs (m.decls all), fun _ => {}, hE, ⟨inputsConform_iff.2 fun t ht => ⟨[], ?_, nofun⟩, nofun⟩, hs _⟩
  have : ((m.inputs.find? (·.table = t.table))).isSome := List.find?_isSome.2 ⟨t, ht, by simp⟩
  simp [Closure.emptyInputs, Model.decls, this]

/-- **A witness from one input database**, where the queries measure no size.

**入力のデータベースを 1 つ示せば、充足可能性の証明になる。** 外部の処理の答えは、契約が満たせることから決まる。 -/
theorem satGoal_of_input (hd : ((m.contractsOf all).map (·.callee)).Nodup) (hc : contractsGoal m all)
    (hs : Closure.sizes m.nodes m.target = []) (db : Database) (ha : Admissible m as db) : satGoal m all as :=
  let ⟨E, _, hE⟩ := Decls.Sound.exists_world (D := m.decls all) ⟨hd, hc.realizable⟩ fun _ => ⟨0, by decide⟩
  ⟨E, db, fun _ => {}, hE, ha, by simp [hs]⟩

end

end Flowtract.OnCore.Verify
