import Flowtract.Words.Viewer
import Flowtract.Words.Parts.ViewDiff

/-!
# Words for the places of the page the theorems name

The part of the page about one target or one condition, and the line or row in which things stand beside each other. Each entry is
written after reading its definition in `formal/Flowtract/Viewer`.
-/

namespace Flowtract.Words
open _root_.Flowtract _root_.Flowtract.Viewer

/-! ## The overview -/

reading_phrase plTargetBlock (c : Ctx) (n t : String) (ps : List PremiseRow) : "{c}で作った、検証対象{n}の部分（題名：{t}、外部で確認する前提：{ps}）" := c.targetBlock n t ps
reading_phrase plHeadlineLine (n : String) (ts : Adapter.Json) : "検証対象{n}の、状況の記録{ts}が述べる結論の行" note "結論の印と、結論の文が並ぶ。" := headlineLine n ts
reading_phrase plUnconfirmedLine (r : Adapter.Json) (t : String) (ids : List String) : "検証結果{r}の文{t}と、それが当たる命題{ids}の行" := unconfirmedLine r t ids
reading_phrase plRowsUnconfirmed (r : Adapter.Json) : "検証結果{r}で、前提の両立の証明が行を持つ入力テーブルの上でないことを述べる文と、命題の識別子の一覧の組の並び" := rowsUnconfirmed r
reading_phrase plPremiseLines (r : PremiseRow) : "{r}を示す、表の続いた行" note "関わるテーブルやノードごとに 1 行。確認内容と出どころは初めの行にあり、すべての行にまたがる。" := premiseLines r
reading_phrase plTable (c : String) (hs : List String) (rs : H) (as : List Attr) : "見出し{hs}の下に行{rs}が並ぶ表（見た目：{c}、属性：{as}）" := table' c hs rs as
reading_phrase plDeclaredLine (c : Ctx) (x : Adapter.Json) : "{c}で作った、宣言した契約{x}の行" note "処理の名前と、契約の名前が並ぶ。" := declaredLine c x
reading_phrase plDeclaredContracts (c : Ctx) : "{c}の、宣言した外部の処理の契約の部分" := c.declaredContracts
reading_phrase plColumnsTable (cs : List (String × String × String)) (n : String) (h : Bool) : "出力の列{cs}の表（見出し：{n}、隠すか：{h}）" := columnsTable cs n h
reading_phrase plColumnLine (cs : List (String × String × String)) (x : String × String × String) (i : Nat) : "列の一覧{cs}の表の、位置{i}（先頭が位置 0）の列{x}の行" note "順、名前、型が並び、NULL の扱いを持つ列があれば、その扱いも並ぶ。" := columnLine cs x i

/-! ## The page of a requirement -/

reading_phrase plConditionAt (c : Ctx) (r : Req) (o : Option Nat) (i : Nat) (x : Adapter.Json) : "{c}で作った、要件{r}のページの、位置{i}（先頭が位置 0）の条件{x}の部分（指した条件：{o}）" := c.conditionAt r o i x
reading_phrase plContractNote (P : Project) (t : String) : "{P}の要件のページの、検証対象{t}の結果が契約に頼ることを述べる文" := contractNote P t
reading_phrase plNormalNote (P : Project) (t : String) : "{P}の要件のページの、検証対象{t}の正常実行の状況を述べる文" := normalNote P t
reading_phrase plPassedLine (r p : Adapter.Json) : "検証結果{r}が挙げる、読み飛ばした文{p}の行" note "ノードの名前と、その文について述べることが並ぶ。" := passedLine r p

/-! ## A counterexample -/

reading_phrase plInputHead (x t : Adapter.Json) : "反例の内容{x}の、入力テーブル{t}の表のすぐ上の行" note "テーブルの名前と、実行の前の内容であればそのことが並ぶ。" := inputHead x t
reading_phrase plCaseLine (s : Adapter.Json) : "場合の記録{s}の行" note "テーブルの名前と、作成、更新、全件更新のどれかが並ぶ。" := caseLine s
reading_phrase plValueRow (m : Option String) (r : Adapter.Json) (i : Nat) : "位置{i}（先頭が位置 0）の行{r}を示す表の行（印を付ける行：{m}）" note "行の番号と、行の値が並ぶ。" := valueRow m r i
reading_phrase plOperandText (o : Adapter.Json) : "オペランド{o}の、書かれた式と値の並び" := operandText o
reading_phrase plAnswerParts (a : Adapter.Json) : "仮定した答え{a}の表示の並び" note "呼んだ処理とノードの名前、渡した行、答えが、この順に並ぶ。" := answerParts a

/-! ## The differences -/

reading_phrase plReqList (c : Ctx) (t m : String) (xs : List Listed) : "{c}で作った、見出しが{t}である要件の一覧（変更の種類：{m}、要件：{xs}）" := reqList c t m xs
reading_phrase plReqDiff (c : Ctx) (D : Delta) (r : Req) : "{c}と{D}で作った、要件{r}の差分の内容の並び" := reqDiff c D r
reading_phrase plPassedFold (c : Ctx) (k : String) (r : Adapter.Json) (ps : List Adapter.Json) : "検証結果{r}の読み飛ばした文{ps}を並べた、この結果が成功を保証しない文の塊（場所：{k}、{c}）" := c.passedFold k r ps
reading_phrase plEnvironmentFold (c : Ctx) (n : String) (ts : Adapter.Json) : "検証対象{n}の状況{ts}から作った、実行環境について確認することの塊（{c}）" := c.environmentFold n ts
reading_phrase plModelView (c : Ctx) (k : String) (ts r : Adapter.Json) : "状況{ts}と検証結果{r}から作った、実行環境について確認することの項目と、検証の報告の文の塊の並び（場所：{k}、{c}）" := c.modelView k ts r
reading_phrase plInputMark (x t : Adapter.Json) : "反例の内容{x}の、入力テーブル{t}の行のうち、確認された原因の行の印（無ければ値なし）" := inputMark x t
reading_phrase plKindsOf (x : Adapter.Json) : "要件の変更の記録{x}が挙げる、違いの種類の並び" := Viewer.kindsOf x
reading_phrase plConfirmPart (c : Ctx) (n : String) (ts : Adapter.Json) : "検証対象{n}の状況{ts}から作った、別途確認することの内容（{c}）" := c.confirmPart n ts
reading_phrase plOneSidedPart (c : Ctx) (D : Delta) (r : Req) : "{c}と{D}で作った、要件{r}の、読み下しを比べていないという文と、そのような命題の一覧の並び" := oneSidedPart c D r
reading_phrase plRereadPart (c : Ctx) (D : Delta) (r : Req) : "{c}と{D}で作った、要件{r}の、言い回しだけの違いとは言えない命題の見出しと、その下の塊の並び" := rereadPart c D r
reading_phrase plOneSidedLine (c : Ctx) (D : Delta) (r : Req) (n : String) : "{c}と{D}で作った、要件{r}の、片方の版にしか読み下しの無い命題{n}の行" note "命題の題名と、どちらの版に読み下しが無いかが並ぶ。" := oneSidedLine c D r n
reading_phrase plFoldRow (k : String) (s n : Nat) : "表{k}の、位置{s}（先頭が位置 0）から{n}行の変更のない行をまとめた行" := foldRow k s n

reading_names Flowtract.Viewer.reread_said : pl => "見出しの場所", d => "宣言", nt => "注意", rd => "現在の読み下し", o => "前の読み下しの行", n => "後の読み下しの行", s => "命題項目", B => "命題の塊"
reading_names Flowtract.Viewer.reworded_said : pl => "見出しの場所", d => "宣言", nt => "注意", rd => "現在の読み下し", o => "前の読み下しの行", n => "後の読み下しの行", s => "命題項目", B => "命題の塊", t => "変わったものの種類", f => "塊の中身"
reading_names Flowtract.Viewer.oneSided_said : s => "命題項目", n => "表示の部分"

end Flowtract.Words
