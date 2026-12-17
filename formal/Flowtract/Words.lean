import Flowtract.Words.Sql
import Flowtract.Assist
import Flowtract.Verify.EndToEnd

/-!
# Flowtract.Words — what the definitions of Flowtract are called in a reading

Entries are written for definitions, never for a theorem, and each is used wherever its
definition occurs. An entry says what the definition means as far as a reader needs it to
follow a sentence; the definition itself is one step away in the list of terms, where the
`note` stands. Names of variables of single declarations are at the end.
-/

namespace Flowtract.Words

open Flowtract Flowtract.Sql Flowtract.Pipeline Flowtract.Resolved Flowtract.Translate

/-! ## Translation of the compiled SQL -/

reading_noun translation : "変換結果" note "コンパイル済み SQL から変換した形式モデル。対象テーブル、入力テーブルの宣言、依存するすべての SQL を含む。" := Translation
reading_noun stepInput : "変換の入力" note "コンパイル済みの成果物、入力テーブルの宣言、SQL 解析器の答えなど、変換に渡すもの全体。" := StepInput
reading_phrase translationTarget (t : Translation) : "{t}の対象テーブル名" := t.target
reading_phrase translationSources (t : Translation) : "{t}の入力テーブル宣言一覧" := t.sources
reading_phrase stepDone (sha : ByteArray → String) (si : StepInput) (f : Cli.Format) (b : Bool) (t : Translation) :
    "{sha}を使って{si}を処理すると変換に成功し、その答えは{t}、{f}、{b}からなる" := step sha si = StepOutput.done f b t
reading_noun format : "出力形式" := Cli.Format
reading_phrase fullDb (U : Type) : "宣言された全列を持つデータベース（対象外の列の値の型は{U}）"
  note "テーブル名から、そのテーブルの行を引く。値の意味を扱わない型の列も、中身を問わずに持つ。" := FullDb U
reading_phrase hasTable {U : Type} (db : FullDb U) (n : String) : "{db}には{n}という名前のテーブルがある" := (db n).isSome = true
reading_phrase fullConforms {U : Type} (s : List Schema.Table) (db : FullDb U) : "{db}にあるテーブルの内容は、{s}に適合する"
  note "宣言されたテーブルが存在するなら、そのどの行も宣言どおりの数の列を持ち、INT64 と BOOL の列の値は宣言された型を持つ（NULL も許す）。テーブルが存在することまでは述べない。" := FullConforms s db
reading_phrase keptInput {U : Type} (t : Translation) (db : FullDb U) : "{db}から、{t}が値を扱う列だけを残した入力"
  note "各テーブルの各行から、値の意味を扱う型（いまは INT64 と BOOL）の列の値だけを、順に取り出したもの。行の数は変わらない。" := erase (Verify.layout t) db
reading_alias keptInputName {U : Type} (t : Translation) (db : FullDb U) : "絞り込み後の入力" := erase (Verify.layout t) db
reading_phrase canSucceed {U : Type} (c : Ctx) (t : Translation) (db : FullDb U) (o : Table) :
    "{c}のもとで{t}の SQL を{db}に対して実行すると、成功して{o}が得られることがある"
  note "形式モデルが、この結果になる実行を許すこと。許される実行は 1 通りとは限らない。" := closureStmtsSem (Verify.coreEnv c) (Verify.layout t) t.stmts t.target db (.success o)
reading_phrase canEnd {U : Type} (c : Ctx) (t : Translation) (db : FullDb U) (o : Outcome Table) :
    "{o}は、{c}のもとで{t}の SQL を{db}に対して実行したときに許される結果の1つである"
  note "形式モデルが、この結果になる実行を許すこと。許される実行は 1 通りとは限らない。" := closureStmtsSem (Verify.coreEnv c) (Verify.layout t) t.stmts t.target db o

/-! ## A verification -/

reading_phrase sameShape (l m : ReqLib) : "{l}は{m}と、条件の中身を除いて同じである"
  note "どの識別値についても、定義の有無、対象テーブル名、列の型、前提が挙げるテーブル名が一致する。" := l.shape = m.shape
reading_phrase libShape (l : ReqLib) : "{l}の形" note "要件の文の対象テーブル名と列の型、前提が挙げるテーブル名だけを残し、条件の中身を取り除いたもの。" := l.shape
reading_noun verifyInput : "検証" note "1 回の検証。検証に渡すもの全体で表す。変換結果、要件体系、証拠、Lean が証拠の定理について答えた事実の表など。" := Verify.Input
reading_phrase inputTranslation (i : Verify.Input) : "{i}の変換結果" := i.translation
reading_phrase inputConsts (i : Verify.Input) : "{i}の定数一覧" := i.consts
reading_phrase inputSpec (i : Verify.Input) : "{i}の仕様" := i.spec
reading_phrase libOf (c : List Spec.ConstInfo) : "{c}から作る計算用定義集" := Verify.libOf c
reading_noun evidenceEntry : "証拠の項目" note "証拠 1 件に、Lean がその定理について答えた事実と、今回の実行が求める証明目標を添えたもの。" := Verify.Entry
reading_phrase inputEntries (i : Verify.Input) : "{i}の証拠の全項目" := Verify.entries i
reading_phrase accepted (e : Verify.Entry) : "{e}の証明は、今回の証明目標の証明として受理されたと記録されている"
  note "記録とは、検証プログラムが Lean のカーネルに問うて作った事実の表のこと。" := e.proofAccepted = true
reading_phrase clean (e : Verify.Entry) : "{e}の証明は、認められた公理だけを使うと記録されている"
  note "認められた公理は propext、Classical.choice、Quot.sound の 3 つ。" := e.proofClean = true
reading_phrase proofHolds (i : Verify.Input) (l : ReqLib) (e : Verify.Entry) : "{i}が{e}に求めた証明目標は、{l}のもとで実際に成り立つ" := e.ProofHolds i l
reading_phrase outcomeOf (i : Verify.Input) : "{i}の終わり方" := Verify.outcome i
reading_phrase exitCode (o : Cli.Outcome) : "{o}の終了コード" := Cli.exitCode o
reading_phrase exitsZero (i : Verify.Input) : "{i}は、終了コード 0（検証の成立）で終わる" := Cli.exitCode (Verify.outcome i) = 0

/-! ## Work packages for external AI -/

open Assist in
reading_noun checkers : "検査プログラムの一式" := Checkers
open Assist in
reading_noun toolContext : "ツールの実行環境" note "実行中のツールが知っている情報。版、意味論の識別値、使ってよい定義の一覧、定義の本文など。" := Context
open Assist in
reading_phrase contextLibrary (c : Context) : "{c}の利用可能な定義一覧" := c.library
open Assist in
reading_noun work : "作業" := Work
open Assist in
reading_phrase workFormalize (t : String) : "{t}の要件を新しく作成する作業" := Work.formalize t
open Assist in
reading_noun workPackage : "作業パッケージ" note "外部の AI に 1 つの作業を渡すための情報のまとまり。" := Package
open Assist in
reading_phrase makePackage (c : Checkers) (x : Context) (w : Work) : "{c}と{x}を使い、{w}のために生成する作業パッケージ" := package c x w
open Assist in
reading_alias generatedPackage (c : Checkers) (x : Context) (w : Work) : "生成された作業パッケージ" := package c x w
open Assist in
reading_phrase packageTarget (p : Package) : "{p}の対象テーブル名" := p.target
open Assist in
reading_phrase packageCurrent (p : Package) : "{p}の既存要件" := p.current
open Assist in
reading_phrase packageDefinitions (p : Package) : "{p}の参照用定義一覧" := p.definitions
open Assist in
reading_phrase packageStatements (p : Package) : "{p}の命題・前提一覧" := p.statements
open Assist in
reading_phrase packageGoals (p : Package) : "{p}の証明目標一覧" := p.goals
open Assist in
reading_phrase packageUndetermined (p : Package) : "{p}の依存関係未確定の項目一覧"
  note "依存する定義を突き止められなかった命題と前提の一覧。「依存なし」ではなく「未確定」として報告するためのもの。" := p.undetermined
open Assist in
reading_phrase packageTargetSet (p : Package) (t : String) : "{p}の対象テーブル名には、{t}が設定されている" := p.target = some t
open Assist in
reading_phrase packageNoCurrent (p : Package) : "{p}には、既存の要件が設定されていない" := p.current = none
open Assist in
reading_phrase materialsOf (c : Context) (ds : List Digest) : "{ds}のそれぞれに、{c}から引いた本文を添えた一覧"
  note "本文が手に入らない定義も一覧から落とさず、本文なしとして残す。一覧が空のこともある。" := materials c ds

/-! ## Names of variables -/

reading_names Flowtract.Assist.formalize_package : target => "指定された対象テーブル名"
reading_names Flowtract.Verify.verified_run : U => "型U", sha => "ハッシュ関数", toFile => "ファイル出力の指定",
  user => "使用する前提", as => "使用する前提の定義一覧", a => "前提の参照", "a#2" => "個々の前提", db => "入力データベース",
  "t#2" => "出力テーブル", "t#3" => "出力テーブル", "t#4" => "出力テーブル"

end Flowtract.Words
