import Flowtract.Schema.Nested
import Flowtract.Obligation
import Flowtract.Translate.Interface
import Flowtract.GoogleSql.Core.Established
import Flowtract.GoogleSql.Core.WrittenRun
import Flowtract.GoogleSql.Core.ViewReads
import Flowtract.GoogleSql.Core.SeveralTables

/-!
# Flowtract.Verify — the proof goals of a run

The propositions an author proves and the kernel checks, stated over the relational core
(`Flowtract.GoogleSql.Core`).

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
* `postGoal`, `runGoal`, `satGoal` — a requirement statement, normal execution, and one run that
  meets all premises. Its world conforms to the contracts, so a contract that cannot be kept
  has no proof of it, and the verification of no proposition is established.

`established`: together they give `Core.Closure.Established` for every proposition, under the
assumptions normal execution was proved under. The statement of a proposition may be proved under
fewer assumptions than normal execution needs; it is then about every run that succeeds.

What a statement can name: the input tables, the final table, and the moments at which the statements begin (`RunMoment`, `Model.moment`): that of the
one that makes the final table, and, by their names, those of the others that use the current time. The premise about the moments of a run (`Model.ClockFits`)
gives their range and their order.
-/

namespace Flowtract.Verify

open Flowtract.GoogleSql.Core
open Flowtract.Translate (ContractDecl modelColumns requiredColumns)

/-! ## The model of a run -/

/-- 意味: 1 回の実行の形式モデル。対象の名前、宣言された外部の入力テーブル、閉包が呼ぶ相手の契約（値として読み取れる
部分と、プロジェクトの定数の中での位置）、依存の順に並べた閉包。変換の結果から作られ、人は書かない。`absent` は、この実行の前には
まだ無いテーブルの名前。増分更新のテーブルを初めて作る場合に現れる（`Program.at`）。`clocks` は、時点が問題になる文の名前で、`order` は、
そのうちのどれがどれより先に始まるか。`among` は、複数の文が読む入力ごとの、テーブル名だけの名前と、その読み取りの名前の一覧。 -/
structure Model where
  target : String
  inputs : List Schema.Table
  contracts : List ContractDecl := []
  nodes : Closure
  absent : List String := []
  clocks : List String := []
  order : List (String × String) := []
  among : List (String × List String) := []

/-- **What the plain name of an input read several times stands for**: one of the readings, any of them. This defines the name; it says nothing about the
real table (`Translate.Delivered.Separate.named_any`).

意味: 複数の文が読む入力の、テーブル名だけの名前が、その読み取りのどれか 1 つの内容を指すこと。どれであるかは決めない。

例: `among` が `raw.orders` と、`raw.orders@mart.sales`、`raw.orders@mart.customers` なら、`raw.orders` の内容は、この 2 つのどちらかと同じ。 -/
def NamedBy (among : List (String × List String)) (db : Database) : Prop := ∀ x ∈ among, ∃ r ∈ x.2, db x.1 = db r

instance {among : List (String × List String)} {db : Database} : Decidable (NamedBy among db) := inferInstanceAs (Decidable (∀ x ∈ among, _))

theorem named_nil {among : List (String × List String)} {db : Database} (h : among = []) : NamedBy among db := by subst h; exact nofun

/-- 意味: 複数の文が読む入力も、その読み取りも、モデルの入力であること。読み取りは 1 つ以上ある。 -/
def Model.amongDeclared (m : Model) : Bool :=
  m.among.all fun x => m.inputs.any (·.table == x.1) && x.2.any fun r => m.inputs.any (·.table == r)

/-- 意味: プロジェクトの契約の定数 `all` のうち、閉包が呼ぶ相手の契約。対象が、テーブルを読むビューであるとき、1 回の実行の全体についての約束は、
実行の後の読み取りには及ばない（`Translate.ContractDecl.seen`）。 -/
def Model.contractsOf (m : Model) (all : List GoogleSql.Core.Contract) : List GoogleSql.Core.Contract := m.contracts.filterMap fun c => (all[c.index]?).map c.seen

/-- 意味: 証明の対象に使う宣言。入力テーブルの列の型と、契約。 -/
def Model.decls (m : Model) (all : List GoogleSql.Core.Contract) : Decls where
  tables n := (m.inputs.find? fun t => @decide (t.table = n) (nameEq _ _)).map fun t => (modelColumns t).map (·.2)
  contracts := m.contractsOf all

def Model.required (m : Model) (n : String) : List Nat := if fromFiles n then [] else ((m.inputs.find? (·.table = n)).map requiredColumns).getD []

/-- 意味: モデルが読み取った契約が、プロジェクトの定数にある契約と同じであること。 -/
def Model.Describes (m : Model) (all : List GoogleSql.Core.Contract) : Prop :=
  ∀ c ∈ m.contracts, ∃ x, all[c.index]? = some x ∧ c.Describes x

/-! ## The rows of an input table -/

mutual
/-- 意味: 値の形（NULL、STRUCT、配列、それ以外）。モードの規則 `Schema.admits` が読むのは、形だけである。 -/
def shapeOf : Datum → Schema.Shape
  | .struct vs => .struct (shapesOf vs)
  | .arr vs => .array (shapesOf vs)
  | .bool _ | .int _ | .float _ | .str _ | .date _ | .timestamp _ | .json _ | .numeric _ | .bignumeric _ | .bytes _ | .time _
  | .datetime _ | .interval .. | .geography _ | .range .. => .leaf
def shapesOf : List (Option Datum) → List Schema.Shape
  | [] => []
  | none :: vs => .null :: shapesOf vs
  | some d :: vs => shapeOf d :: shapesOf vs
end

/-- 意味: 入力の行の、1 つの列の値が、宣言されたモードに合うこと。STRUCT の中の欄のモードも含む。 -/
def columnHonoured (c : Schema.Column) (v : Option Datum) : Bool :=
  Schema.admits c.mode c.type (v.elim .null shapeOf)

/-- **A row an input table can hold**, as the model shows it.

意味: 宣言されたテーブルの行として、BigQuery が持ちうる行。モデルに入る列（値の意味を持つ列。宣言の順）について述べる。
* `stored` — 列の数と型が合い、NULL の配列も、NULL の要素を持つ配列も、FLOAT64 の `-0` も無い。
* `modes` — REQUIRED と宣言された列に NULL が無い。NULL でない STRUCT の中の、REQUIRED と宣言された欄にも無い。
どちらもスキーマの宣言から機械的に導くので、作成者は同じことを前提として書かない。

例: `amount` が INT64 REQUIRED なら、その列が NULL の行は含まれない。`address` が NULLABLE の STRUCT で、その欄 `city` が
REQUIRED なら、`address` が NULL の行は含まれ、`address` があって `city` が NULL の行は含まれない。 -/
structure InputRow (t : Schema.Table) (r : Row) : Prop where
  stored : r.Held t.table ((modelColumns t).map (·.2))
  modes : fromFiles t.table = false → (((modelColumns t).zip r).all fun x => columnHonoured x.1.1 x.2) = true

instance {t : Schema.Table} {r : Row} : Decidable (InputRow t r) :=
  decidable_of_iff (r.Held t.table ((modelColumns t).map (·.2)) ∧ (fromFiles t.table = false → (((modelColumns t).zip r).all fun x => columnHonoured x.1.1 x.2) = true))
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- 意味: 宣言された入力テーブル 1 つについての前提。テーブルが在り、どの行も、そのテーブルが持ちうる行（`InputRow`）である。
実際の環境のテーブルがこのスキーマであることは、外部で確認する。 -/
def schemaHolds (t : Schema.Table) (db : Database) : Prop := ∃ rows, db t.table = some rows ∧ ∀ r ∈ rows, InputRow t r

def inputsConform (m : Model) (db : Database) : Prop := ∀ t ∈ m.inputs, schemaHolds t db

/-- 意味: 要件の文と前提が名指しする時点。実行の世界 `E` で、対象を作る文を始める時点である。 -/
@[reducible] def Model.moment (m : Model) (E : RunWorld) : RunMoment := ⟨E.day m.target, E.day⟩

/-- 意味: 証明の対象になる入力。どの入力テーブルも宣言に合い、作成者の前提 `as` がどれも成り立つ。 -/
def Admissible [RunMoment] (m : Model) (as : List AssumptionDef) (db : Database) : Prop :=
  inputsConform m db ∧ ∀ a ∈ as, a.holds db

section
variable {m : Model} {as bs : List AssumptionDef} {db : Database} {all : List GoogleSql.Core.Contract}

/-- 題名: 入力が宣言に合うのは、どの入力テーブルも存在し、その行がどれも宣言どおりの行であるときに限る -/
theorem inputsConform_iff : inputsConform m db ↔ ∀ t ∈ m.inputs, ∃ rows, db t.table = some rows ∧ ∀ r ∈ rows, InputRow t r := Iff.rfl

theorem Admissible.mono {_ : RunMoment} (h : ∀ a ∈ as, a ∈ bs) (hb : Admissible m bs db) : Admissible m as db :=
  ⟨hb.1, fun a ha => hb.2 a (h a ha)⟩

theorem inputsConform.fits (h : inputsConform m db) : (m.decls all).Fits db := by
  intro n ts hn
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hn
  obtain ⟨rows, h1, h2⟩ := inputsConform_iff.1 h t (List.mem_of_find?_eq_some ht)
  obtain rfl : t.table = n := by simpa using List.find?_some ht
  exact ⟨rows, h1, fun r hr => (h2 r hr).stored⟩

/-- 題名: 宣言どおりの行では、NULL にならないと宣言された列は NULL でない

**A REQUIRED or REPEATED column of an input row is not NULL.** -/
theorem InputRow.notNull {t : Schema.Table} {r : Row} (h : InputRow t r) {i : Nat} (hi : i ∈ requiredColumns t)
    (hf : fromFiles t.table = false := by decide) : r[i]? ≠ some none := by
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
      have := List.all_eq_true.1 (h.modes hf) ((c, ty), none)
        (List.mem_iff_getElem?.2 ⟨i, List.getElem?_zip_eq_some.2 ⟨hc, hn⟩⟩)
      simp [columnHonoured, Schema.admits, hmode] at this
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
      obtain ⟨xs, hx, -⟩ := (h.stored.lasting hf).array (i := i) (t := e) (by simp [hc])
      rw [hx] at hn; cases hn

/-- 題名: 外部テーブルのファイルから読む行には、列の型を持つことだけを前提にする

**Of a row of files only the types are assumed**: BigQuery wrote no such row, so what it ensures of stored rows is not taken for granted.

変数:
* `n` — 外部テーブルの名前。例: `p.raw.rates`
* `t` — そのファイルの行を表す入力テーブル
* `r` — 行 -/
theorem InputRow.of_files {n : String} {t : Schema.Table} (ht : t.table = Translate.filesName n) {r : Row} : InputRow t r ↔ r.Typed ((modelColumns t).map (·.2)) := by
  have hf : fromFiles t.table = true := by rw [ht]; exact fromFiles_append n
  exact ⟨fun h => h.stored.typed, fun h => ⟨⟨h, fun e => by simp [hf] at e⟩, fun e => by simp [hf] at e⟩⟩

theorem inputsConform.required (h : inputsConform m db) : Closure.Required m.required db := by
  intro n u hu i hi r hr
  unfold Model.required at hi
  split at hi
  · cases hi
  rename_i hff
  cases hf : m.inputs.find? (·.table = n) with
  | none => simp [hf] at hi
  | some t =>
    obtain rfl : t.table = n := by simpa using List.find?_some hf
    obtain ⟨rows, h1, h2⟩ := inputsConform_iff.1 h t (List.mem_of_find?_eq_some hf)
    rw [h1] at hu; cases hu
    exact (h2 r hr).notNull (by simpa [hf] using hi) (Bool.eq_false_iff.2 hff)

end

/-! ## The goals -/

/-- 意味: この実行で、INT64 に収まらない大きさが測られないこと。 -/
def Model.Fits (m : Model) (E : RunWorld) (db : Database) (st : Nat → Step) : Prop :=
  ∀ k ∈ Closure.sizes m.nodes m.target, Closure.SizeFits E m.nodes m.target db st k

/-- **The premise about the moments of the run.** It is about the listed statements and nothing else.

意味: 現在の日付か時刻を求める文と、対象を作る文を始める時点が、どれも、UTC で 2000-01-01 以後、2100-01-01 より前であり（`Clock.InService`）、
実行の順に並ぶこと。求める文が無ければ、何も述べない。入力データの中の日付や時刻については、何も述べない。 -/
def Model.ClockFits (m : Model) (E : RunWorld) : Prop := MomentsFit m.clocks m.order E

/-- **A run a goal speaks about.** `E`: the world, with the answers of external calls; `st`: what
the engine chooses at every node.

意味: 証明の対象になる実行。外部の処理の答えは、宣言された契約に従う。入力は宣言に合い、作成者の前提を満たす。Flowtract が
生成する前提（この実行で、INT64 に収まらない大きさが測られないことと、現在の日付や時刻を使うなら、その時点が 2000 年から 2099 年までにあり、実行の順に並ぶこと）が成り立つ。まだ無いテーブルは、入力にも無い。複数の文が読む入力の、テーブル名だけの名前は、読み取りのどれか 1 つの内容を持つ。 -/
structure Runs (m : Model) (all : List GoogleSql.Core.Contract) (as : List AssumptionDef) (E : RunWorld) (db : Database) (st : Nat → Step) : Prop where
  world : E.Conforms (m.contractsOf all)
  input : @Admissible (m.moment E) m as db
  absent : ∀ n ∈ m.absent, db n = none
  sizes : m.Fits E db st
  clock : m.ClockFits E
  named : NamedBy m.among db

/-- 意味: モデルの 1 回の実行。結果の行、成功したかどうか、起こりうるエラー。 -/
def Model.run (m : Model) (E : RunWorld) (db : Database) (st : Nat → Step) : GoogleSql.Core.Run := Closure.run E m.nodes m.target st db

/-- 意味: モデルの 1 回の実行を、どの条件も問い合わせに書かれた位置で評価したもの。エンジンが条件を早く評価しない実行である。 -/
def Model.written (m : Model) (E : RunWorld) (db : Database) (st : Nat → Step) : GoogleSql.Core.Run := Closure.written E m.nodes m.target st db

/-- 意味: 事後条件の証明目標。対象になるどの実行についても、成功したなら、できあがった対象は要件の文の条件を満たす。 -/
def postGoal (m : Model) (all : List GoogleSql.Core.Contract) (rd : ReqDef) (as : List AssumptionDef) : Prop :=
  ∀ E db st, Runs m all as E db st → (m.run E db st).ok = true → @rd.post (m.moment E) db (m.run E db st).rows

/-- 意味: 成功の保証の命題の証明目標。対象になるどの実行にも、起こりうるエラーが無い。要件の文の条件については何も述べない。それは
事後条件の命題が述べる。 -/
def successGoal (m : Model) (all : List GoogleSql.Core.Contract) (_rd : ReqDef) (as : List AssumptionDef) : Prop :=
  ∀ E db st, Runs m all as E db st → (m.run E db st).errs = []

/-- 題名: 対象になるどの実行でも、エラーは起こりえず、実行は成功する

意味: 正常実行の証明目標。対象になるどの実行にも、起こりうるエラーが無い。このとき実行は成功する（`runGoal.ok`）。
外部の処理の失敗も、契約が許すかぎり、ここに含まれる。 -/
def runGoal (m : Model) (all : List GoogleSql.Core.Contract) (as : List AssumptionDef) : Prop :=
  ∀ E db st, Runs m all as E db st → (m.run E db st).errs = []

/-- 意味: 充足可能性の証明目標。すべての前提を**同時に**満たす実行が、少なくとも 1 つ在る。契約、入力の宣言、作成者の前提、
生成された前提のすべてを、1 つの実行が満たす。 -/
def satGoal (m : Model) (all : List GoogleSql.Core.Contract) (as : List AssumptionDef) : Prop := ∃ E db st, Runs m all as E db st

/-- Display only: stands for the formal model of the pipeline a catalog page is about. A catalog is made
from the specification, without the compiled artifacts the model is generated from, so the goal of
normal execution of a requirement system is read with this constant in the place of the model. No
definition, goal or proof uses it; its value is a placeholder that is never shown and says nothing about
any pipeline.

意味: カタログの 1 つの要件体系が扱うパイプラインの形式モデル。表示のためだけの定数で、どの証明目標にも現れない。 -/
def pipelineModel : Model := ⟨"", [], [], [], [], [], [], []⟩

/-- Display only, like `pipelineModel`: stands for the constant of contracts the project names.

意味: カタログの 1 つのプロジェクトが宣言する契約の一覧。表示のためだけの定数で、どの証明目標にも現れない。 -/
def pipelineContracts : List GoogleSql.Core.Contract := []

/-- 意味: 宣言されたどの入力テーブルにも、行が無い。 -/
def NoRows (m : Model) (db : Database) : Prop := ∀ t ∈ m.inputs, db t.table = some []

/-- 意味: 宣言されたどの入力テーブルも、空ではない。 -/
def AllFilled (m : Model) (db : Database) : Prop := ∀ t ∈ m.inputs, db t.table ≠ some []

instance {m : Model} {db : Database} : Decidable (NoRows m db) := inferInstanceAs (Decidable (∀ t ∈ m.inputs, _))
instance {m : Model} {db : Database} : Decidable (AllFilled m db) := inferInstanceAs (Decidable (∀ t ∈ m.inputs, _))

/-- 意味: 前提が両立することの証明が、入力テーブルの行について述べていること。
* `unstated` — 何も述べていない。
* `empty` — すべての入力テーブルが空のときに両立する。空でないときのことは述べていない。
* `onlyEmpty` — すべての入力テーブルが空のときにしか両立しない。
* `filled` — すべての入力テーブルに行があるときに両立する。 -/
inductive WitnessRows where
  | unstated
  | empty
  | onlyEmpty
  | filled
  deriving DecidableEq, Repr

/-- **What a satisfiability theorem may say beyond `satGoal`**: whether the input tables of its run have rows.
A verification needs `satGoal` only. A theorem of one of the other forms is accepted for it
(`satGoal_of_shown`), and the report then says what it shows, and nothing more.

意味: 前提の両立について、入力テーブルの行の有無まで述べる命題。検証の成立に要るのは `satGoal` だけで、この命題のどれも、それを
含む。報告は、証明がこのどれを示したかだけを述べる。 -/
def satShown (m : Model) (all : List GoogleSql.Core.Contract) (as : List AssumptionDef) : WitnessRows → Prop
  | .unstated => satGoal m all as
  | .empty => ∃ E db st, Runs m all as E db st ∧ NoRows m db
  | .onlyEmpty => satGoal m all as ∧ ∀ E db st, Runs m all as E db st → NoRows m db
  | .filled => ∃ E db st, Runs m all as E db st ∧ AllFilled m db

section
variable {m : Model} {all : List GoogleSql.Core.Contract} {rd : ReqDef} {as bs : List AssumptionDef} {E : RunWorld} {db : Database} {st : Nat → Step}

theorem Runs.mono (h : ∀ a ∈ as, a ∈ bs) (hr : Runs m all bs E db st) : Runs m all as E db st :=
  letI := m.moment E
  ⟨hr.world, Admissible.mono h hr.input, hr.absent, hr.sizes, hr.clock, hr.named⟩

/-- **一部の前提のもとで証明した目標は、前提を増やしても成り立つ。** -/
theorem postGoal_mono (h : ∀ a ∈ as, a ∈ bs) (hg : postGoal m all rd as) : postGoal m all rd bs :=
  fun E db st hr => hg E db st (hr.mono h)

theorem runGoal_mono (h : ∀ a ∈ as, a ∈ bs) (hg : runGoal m all as) : runGoal m all bs :=
  fun E db st hr => hg E db st (hr.mono h)

/-- All premises that hold together hold together in part. -/
theorem satGoal_mono (h : ∀ a ∈ as, a ∈ bs) (hg : satGoal m all bs) : satGoal m all as :=
  let ⟨E, db, st, hr⟩ := hg
  ⟨E, db, st, hr.mono h⟩

/-- 題名: 入力テーブルの行の有無まで述べる両立の証明は、どれも、充足可能性の証明でもある -/
theorem satGoal_of_shown : ∀ {k : WitnessRows}, satShown m all as k → satGoal m all as
  | .unstated, h => h
  | .empty, ⟨E, db, st, h, _⟩ | .filled, ⟨E, db, st, h, _⟩ => ⟨E, db, st, h⟩
  | .onlyEmpty, h => h.1

/-- 題名: 宣言された入力テーブルがあるなら、空のテーブルでしか両立しないことと、行のあるテーブルで両立することは、同時には示せない

**The two strongest forms exclude each other**, so a report never has to choose between them. -/
theorem onlyEmpty_not_filled (hm : m.inputs ≠ []) (h : satShown m all as .onlyEmpty) : ¬ satShown m all as .filled := by
  rintro ⟨E, db, st, hr, hf⟩
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hm
  exact hf t ht (h.2 E db st hr t ht)

theorem runGoal.ok (hg : runGoal m all as) (hr : Runs m all as E db st) : (m.run E db st).ok = true :=
  Closure.run_good st (hg E db st hr)

/-- The assumptions as the core states them. -/
abbrev assumeOf (m : Model) (as : List AssumptionDef) (E : RunWorld) (db : Database) : Prop :=
  @Admissible (m.moment E) m as db ∧ ((∀ n ∈ m.absent, db n = none) ∧ NamedBy m.among db) ∧ m.ClockFits E

/-- The statement as the core states it. `node` is the node whose moment the statement may name (`RunMoment`); where the statement names none,
it does not matter. -/
abbrev postOf (rd : ReqDef) (node : String := rd.target) (E : RunWorld) (db : Database) (t : Table) : Prop := @rd.post ⟨E.day node, E.day⟩ db t

/-- 題名: 正常実行と事後条件の証明目標がともに成り立つことは、中核の証明の対象が成り立つことと同じである

**Both goals under the same assumptions are the goal of the core.** -/
theorem goals_iff : runGoal m all as ∧ postGoal m all rd as ↔
    Closure.Goal (m.decls all) m.required m.nodes m.target (assumeOf m as) (postOf rd m.target) := by
  constructor
  · rintro ⟨h1, h2⟩ E db hE - - ha st hs
    have hr : Runs m all as E db st := ⟨hE, ha.1, ha.2.1.1, hs, ha.2.2, ha.2.1.2⟩
    exact ⟨h1 E db st hr, h2 E db st hr (h1.ok hr)⟩
  · intro h
    exact ⟨fun E db st hr => (h E db hr.world hr.input.1.fits hr.input.1.required ⟨hr.input, ⟨hr.absent, hr.named⟩, hr.clock⟩ st hr.sizes).1,
      fun E db st hr _ => (h E db hr.world hr.input.1.fits hr.input.1.required ⟨hr.input, ⟨hr.absent, hr.named⟩, hr.clock⟩ st hr.sizes).2⟩

/-- 題名: 成功の保証の証明目標は、文が何であっても、同じ前提のもとでの正常実行の証明目標と同じである -/
theorem successGoal_iff_runGoal : successGoal m all rd as ↔ runGoal m all as := Iff.rfl

theorem satGoal_iff : satGoal m all as ↔ Closure.Witness (m.decls all) m.required m.nodes m.target (assumeOf m as) :=
  ⟨fun ⟨E, db, st, h⟩ => ⟨E, db, st, h.world, h.input.1.fits, h.input.1.required, ⟨h.input, ⟨h.absent, h.named⟩, h.clock⟩, h.sizes⟩,
   fun ⟨E, db, st, h1, _, _, h4, h5⟩ => ⟨E, db, st, h1, h4.1, h4.2.1.1, h5, h4.2.2, h4.2.1.2⟩⟩

/-- 題名: 型付け、契約、前提の両立、正常実行、事後条件がそろえば、中核の意味で検証が成立する

**What an established verification proves of every proposition.** `as` are the assumptions of the
proposition, `bs` those normal execution was proved under.

仮定は、型が付くこと（`ht`）、契約の相手が互いに異なること（`hd`）、契約を含むすべての前提を同時に満たす実行があること
（`hs`。どの契約も満たせることは、ここに含まれる）、正常実行の証明目標（`hr`）、事後条件の証明目標（`hp`）である。

変数:
* `as` — この要件の文に適用される前提。例: 注文 ID は重複しない
* `bs` — 正常実行を証明した前提の全体。例: 注文 ID は重複しない、金額は 10 億以下である -/
theorem established (ht : Closure.WellTyped (m.decls all) m.nodes) (hd : ((m.contractsOf all).map (·.callee)).Nodup)
    (hs : satGoal m all bs) (hr : runGoal m all bs) (hsub : ∀ a ∈ as, a ∈ bs)
    (hp : postGoal m all rd as) :
    Closure.Established (m.decls all) m.required m.nodes m.target (assumeOf m bs) (postOf rd m.target) where
  typed := ht
  distinct := hd
  witness := satGoal_iff.1 hs
  goal := goals_iff.1 ⟨hr, postGoal_mono hsub hp⟩

theorem sample_day (h : E.day = fun _ => .sample) : m.ClockFits E := .of_const Clock.sample_inService fun _ => by rw [h]

theorem day_fits {c : Clock} (hc : c.InService) (h : E.day = fun _ => c) : m.ClockFits E := .of_const hc fun _ => by rw [h]

theorem sample_env {F : Fns} (h : ∀ n, E.env n = ⟨.sample, F⟩) : m.ClockFits E :=
  .of_const Clock.sample_inService fun n => congrArg Env.toClock (h n)

/-! ## What an author uses -/

/-- Where every declared input is an empty table, the plain names stand for a reading. -/
theorem named_empty {db : Database} (hm : m.amongDeclared = true) (h : NoRows m db) : NamedBy m.among db := by
  intro x hx
  have := List.all_eq_true.1 hm x hx
  simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at this
  obtain ⟨⟨t, ht, e⟩, r, hr, u, hu, e'⟩ := this
  exact ⟨r, hr, by rw [← e, ← e', h t ht, h u hu]⟩

/-- 題名: 作成者の前提が無く、契約が満たせるなら、すべての前提は、空の入力テーブルで同時に成り立つ

**Without assumptions of the author empty tables are a witness.** `calm` is computed: it fails
only for a query that measures the size of something that is there without any input. -/
theorem satShown_nil (hd : ((m.contractsOf all).map (·.callee)).Nodup) (hc : ∀ c ∈ m.contractsOf all, c.Realizable)
    (h : m.nodes.calm (fun n => ((m.decls all).tables n).isSome) m.target = true) (hn : m.absent = [] := by rfl) (hm : m.amongDeclared = true := by rfl) : satShown m all [] .empty := by
  obtain ⟨E, hv, hE, -, -, hs⟩ := Closure.premises_together (D := m.decls all) ⟨.sample, .plain⟩ hd hc h
  have he : NoRows m (Closure.emptyInputs (m.decls all)) := by
    intro t ht
    have : ((m.inputs.find? (·.table = t.table))).isSome := List.find?_isSome.2 ⟨t, ht, by simp⟩
    simp [Closure.emptyInputs, Model.decls, decide_nameEq, this]
  refine ⟨E, Closure.emptyInputs (m.decls all), fun _ => {}, ⟨hE, ⟨inputsConform_iff.2 fun t ht => ⟨[], he t ht, nofun⟩, nofun⟩, by simp [hn], hs _, sample_env hv, named_empty hm he⟩, he⟩

/-- 題名: 述べる前提が無く、契約が満たせて、大きさが上限を超えないなら、前提をすべて満たす実行がある -/
theorem satGoal_nil (hd : ((m.contractsOf all).map (·.callee)).Nodup) (hc : ∀ c ∈ m.contractsOf all, c.Realizable)
    (h : m.nodes.calm (fun n => ((m.decls all).tables n).isSome) m.target = true) (hn : m.absent = [] := by rfl) (hm : m.amongDeclared = true := by rfl) : satGoal m all [] :=
  satGoal_of_shown (satShown_nil hd hc h hn hm)

/-- **A witness from one input database and one moment**, where the queries measure no size. For assumptions that name the moment of the run.

**入力のデータベースと、実行の時点 `c` を 1 つずつ示せば、充足可能性の証明になる。** 実行の時点を名指しする前提のためのもの。どの文も `c` に
始まる実行を示す。 -/
theorem satShown_at (c : Clock) (hv : c.InService) (hd : ((m.contractsOf all).map (·.callee)).Nodup) (hc : ∀ c ∈ m.contractsOf all, c.Realizable)
    (hs : Closure.sizes m.nodes m.target = []) (db : Database) (ha : @Admissible (.all c) m as db) (hf : AllFilled m db) (hn : m.absent = [] := by rfl)
    (hm : NamedBy m.among db := by first | exact named_nil rfl | decide +kernel) :
    satShown m all as .filled :=
  let ⟨E, he, _, hE⟩ := Decls.Sound.exists_world (D := m.decls all) ⟨hd, hc⟩ (fun _ => c) .plain
  ⟨E, db, fun _ => {}, ⟨hE, by rw [Model.moment, he]; exact ha, by simp [hn], by simp [Model.Fits, hs], day_fits hv he, hm⟩, hf⟩

/-- **A witness from one input database**, where the queries measure no size.

**入力のデータベースを 1 つ示せば、充足可能性の証明になる。** 外部の処理の答えは、契約が満たせることから決まる。どの入力テーブルにも
行があるデータベースなら、前提が、行のあるテーブルでも両立することの証明になる。 -/
theorem satShown_of_input (hd : ((m.contractsOf all).map (·.callee)).Nodup) (hc : ∀ c ∈ m.contractsOf all, c.Realizable)
    (hs : Closure.sizes m.nodes m.target = []) (db : Database) (ha : @Admissible (.all .sample) m as db) (hf : AllFilled m db) (hn : m.absent = [] := by rfl)
    (hm : NamedBy m.among db := by first | exact named_nil rfl | decide +kernel) :
    satShown m all as .filled :=
  satShown_at .sample Clock.sample_inService hd hc hs db ha hf hn hm

theorem satGoal_of_input (hd : ((m.contractsOf all).map (·.callee)).Nodup) (hc : ∀ c ∈ m.contractsOf all, c.Realizable)
    (hs : Closure.sizes m.nodes m.target = []) (db : Database) (ha : @Admissible (.all .sample) m as db) (hn : m.absent = [] := by rfl)
    (hm : NamedBy m.among db := by first | exact named_nil rfl | decide +kernel) : satGoal m all as :=
  let ⟨E, hv, _, hE⟩ := Decls.Sound.exists_world (D := m.decls all) ⟨hd, hc⟩ (fun _ => .sample) .plain
  ⟨E, db, fun _ => {}, hE, by rw [Model.moment, hv]; exact ha, by simp [hn], by simp [Model.Fits, hs], sample_day hv, hm⟩

/-- 題名: 失敗しない形のパイプラインでは、正常実行の証明目標は、作成者の前提が無くても成り立つ

**For a plan that cannot fail normal execution is a theorem of the form**, whatever the assumptions `as` are; `as := []` is the
strongest case. Both hypotheses are computed: `by decide +kernel` proves them for a concrete model.

述べていないこと: この形でない SQL が失敗すること。

変数:
* `ht` — 形式モデルの型が合うこと
* `h` — 計画が失敗しない処理だけからなり、大きさを測らず、配列の列も FLOAT64 の列も書き込まないこと -/
theorem runGoal_total (ht : Closure.WellTyped (m.decls all) m.nodes) (h : Closure.total m.nodes m.target = true) : runGoal m all as :=
  fun _ _ st hr => (Closure.total_run ht h hr.world hr.input.1.fits st).1

/-- 題名: 結果がエンジンの選択によらない形のパイプラインで、正常実行が証明されていれば、実行が始まる時刻と、値を定めきっていない組み込み関数の値が同じで、行の順序を除いて同じ入力テーブルに対する 2 回の実行の結果は、行の順序を除いて同じである

**The result of the pipeline is fixed up to the order of its rows.** The premises are only those of normal execution.

述べていないこと: この形でない SQL の結果が、1 つに決まらないこと。ノードの実行が始まる時刻が違う実行の結果が同じであること。それは、時刻の関数を使わない SQL について `run_unique_anytime` が、同じ日の実行について `run_unique_sameDay` が述べる。

変数:
* `h` — 計画に、エンジンの選択によって結果の行が変わる処理が無いこと
* `hg` — 正常実行の証明目標の証明
* `hr`、`hr'` — 2 回の実行が、証明の対象になる実行であること
* `hE` — 2 回の実行で、どのノードの実行の環境（始まる時刻と、組み込み関数の値）も同じであること
* `hd` — 2 回の実行の入力テーブルが、行の順序を除いて同じであること -/
theorem run_unique {E' : RunWorld} {db' : Database} {st' : Nat → Step} (h : Closure.fixed m.nodes m.target = true) (hg : runGoal m all as)
    (hr : Runs m all as E db st) (hr' : Runs m all as E' db' st') (hE : E.env = E'.env) (hd : db.BagEq db') :
    (m.run E db st).rows.Perm (m.run E' db' st').rows :=
  Closure.fixed_run h hE hd (hg _ _ _ hr) (hg _ _ _ hr')

/-- 題名: 結果がエンジンの選択によらない形のパイプラインで、2 回の実行の環境で値の違いうる関数を呼び出さないなら、正常実行が証明されていれば、行の順序を除いて同じ入力テーブルに対する 2 回の実行の結果は、行の順序を除いて同じである

**The same result whatever the environment is, as far as the SQL does not look at it.** `run_unique_anytime` and
`run_unique_sameDay` are the two uses.

変数:
* `p` — 2 回の実行で値の違いうる関数
* `h` — 計画に、エンジンの選択によって結果の行が変わる処理が無いこと
* `hu` — どの計画も、`p` の成り立つ関数を呼び出さないこと
* `H` — ほかの関数の値は、どのノードでも 2 回の実行で同じであること
* `hg` — 正常実行の証明目標の証明
* `hr`、`hr'` — 2 回の実行が、証明の対象になる実行であること
* `hd` — 2 回の実行の入力テーブルが、行の順序を除いて同じであること -/
theorem run_unique_same {p : Fn → Bool} {E' : RunWorld} {db' : Database} {st' : Nat → Step} (h : Closure.fixed m.nodes m.target = true)
    (hu : Closure.plans (fun q => !q.uses p) m.nodes m.target = true)
    (H : ∀ (n : String) (f : Fn), p f = false → f.app (E.env n) = f.app (E'.env n)) (hg : runGoal m all as)
    (hr : Runs m all as E db st) (hr' : Runs m all as E' db' st') (hd : db.BagEq db') :
    (m.run E db st).rows.Perm (m.run E' db' st').rows := by
  have e : m.run E db st = m.run { E' with ext := E.ext } db st :=
    Closure.run_uses (E' := { E' with ext := E.ext }) hu H rfl st db
  have h1 := hg _ _ _ hr
  rw [e] at h1 ⊢
  exact Closure.fixed_run (E := { E' with ext := E.ext }) (E' := E') h rfl hd h1 (hg _ _ _ hr')

/-- 題名: 結果がエンジンの選択によらない形で、時刻の関数も、値を定めきっていない組み込み関数も使わないパイプラインでは、正常実行が証明されていれば、いつ実行しても、行の順序を除いて同じ入力テーブルに対する結果は、行の順序を除いて同じである

**Nothing is asked of the environments of the two runs.** `h` and `hu` are computed from the form of the plans.

述べていないこと: 時刻の関数を使う SQL の結果が、別の時刻に変わらないこと。増分更新のノードがあるときの、場合の違う実行の結果が同じであること。

変数:
* `h` — 計画に、エンジンの選択によって結果の行が変わる処理が無いこと
* `hu` — どの計画も、時刻の関数と、値を定めきっていない組み込み関数を呼び出さないこと
* `hg` — 正常実行の証明目標の証明
* `hr`、`hr'` — 2 回の実行が、証明の対象になる実行であること
* `hd` — 2 回の実行の入力テーブルが、行の順序を除いて同じであること -/
theorem run_unique_anytime {E' : RunWorld} {db' : Database} {st' : Nat → Step} (h : Closure.fixed m.nodes m.target = true)
    (hu : Closure.plans (fun q => !q.uses fun f => f.readsClock || f.isOpen) m.nodes m.target = true) (hg : runGoal m all as)
    (hr : Runs m all as E db st) (hr' : Runs m all as E' db' st') (hd : db.BagEq db') :
    (m.run E db st).rows.Perm (m.run E' db' st').rows :=
  run_unique_same h hu (fun _ _ hf => Fn.app_env (.inl (Bool.or_eq_false_iff.1 hf).1) (.inl (Bool.or_eq_false_iff.1 hf).2)) hg hr hr' hd

/-- 意味: 関数の値が、同じ日の中でも変わりうること。現在の時刻と、値を定めきっていない組み込み関数。 -/
def variesInDay : Fn → Bool
  | .now | .builtin _ => true
  | _ => false

theorem app_sameDay {f : Fn} {env env' : Env} (h : env.today = env'.today) (hf : variesInDay f = false) : f.app env = f.app env' := by
  cases f <;> first
    | rfl
    | (cases hf; done)
    | (funext vs; cases vs <;> simp only [Fn.app, h])

/-- 題名: 結果がエンジンの選択によらない形で、日付の関数のほかに時刻の関数も、値を定めきっていない組み込み関数も使わないパイプラインでは、正常実行が証明されていれば、どのノードも同じ日に実行した 2 回の結果は、行の順序を除いて同じ入力テーブルについて、行の順序を除いて同じである

**The same day is enough for CURRENT_DATE.** The days are those of UTC.

変数:
* `h` — 計画に、エンジンの選択によって結果の行が変わる処理が無いこと
* `hu` — どの計画も、現在の時刻と、値を定めきっていない組み込み関数を呼び出さないこと
* `hday` — どのノードの実行が始まる日も、2 回の実行で同じであること
* `hg` — 正常実行の証明目標の証明
* `hr`、`hr'` — 2 回の実行が、証明の対象になる実行であること
* `hd` — 2 回の実行の入力テーブルが、行の順序を除いて同じであること -/
theorem run_unique_sameDay {E' : RunWorld} {db' : Database} {st' : Nat → Step} (h : Closure.fixed m.nodes m.target = true)
    (hu : Closure.plans (fun q => !q.uses variesInDay) m.nodes m.target = true) (hday : ∀ n, (E.day n).today = (E'.day n).today)
    (hg : runGoal m all as) (hr : Runs m all as E db st) (hr' : Runs m all as E' db' st') (hd : db.BagEq db') :
    (m.run E db st).rows.Perm (m.run E' db' st').rows :=
  run_unique_same h hu (fun n _ hf => app_sameDay (hday n) hf) hg hr hr' hd

/-- 題名: 失敗しない形で、外部の処理を呼ばないパイプラインでは、前提の両立も、証明を書かなくても成り立つ

**Nothing is left of the premises**: without contracts and assumptions, empty tables satisfy all of them. -/
theorem satShown_total (h : Closure.total m.nodes m.target = true) (hc : m.contractsOf all = []) (hn : m.absent = [] := by rfl) (hm : m.amongDeclared = true := by rfl) : satShown m all [] .empty := by
  have hs : Closure.sizes m.nodes m.target = [] := by
    simp only [Closure.total, Bool.and_eq_true, List.isEmpty_iff] at h; exact h.1.1.2
  obtain ⟨E, hv, -, hE⟩ := Decls.Sound.exists_world (D := m.decls all) ⟨by simp [Model.decls, hc], by simp [Model.decls, hc]⟩ (fun _ => .sample) .plain
  exact ⟨E, fun _ => some [], fun _ => {}, ⟨hE, ⟨inputsConform_iff.2 fun t _ => ⟨[], rfl, nofun⟩, nofun⟩, by simp [hn], by simp [Model.Fits, hs], sample_day hv, named_empty hm fun _ _ => rfl⟩, fun _ _ => rfl⟩

end

end Flowtract.Verify
