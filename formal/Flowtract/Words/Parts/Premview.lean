import Flowtract.Words.Viewer
import Flowtract.Words.Status

/-!
# Words for the premises a page lists (`Viewer.premise_there`, `Viewer.reading_there`, `Viewer.environment_there`)

Each entry was written after reading its definition.
-/

open Flowtract Flowtract.Viewer
namespace Flowtract.Words

reading_phrase pvGeneral (p : Adapter.Json) : "外部の前提{p}が、形式モデル全体の条件としてまとめる種類かどうかの印"
  note "閉包の外からの干渉が無いこと、標準の更新、SQL の有効性、文の成功など。画面が知らない種類は、これに入らない。" := Verify.ModelConditions.general p
reading_phrase pvTablesIn (p : Adapter.Json) : "外部の前提{p}に記録された、関わるテーブル" := Verify.ModelConditions.tablesIn p
reading_phrase pvConditions (r : Adapter.Json) : "検証結果の内容{r}の、形式モデル全体の条件を事実ごとにまとめたデータ" := Verify.ModelConditions.json r
reading_phrase pvOutsideRow (c : Ctx) (r x : Adapter.Json) : "{c}で作った、検証結果{r}の外部の前提{x}の行" := c.outsideRow r x
reading_phrase pvSaidOf (x : Adapter.Json) : "検証結果が、前提{x}について添えた文" note "実行の前の行についての前提であること、実行の時点を名指しする前提であること。" := saidOf x
reading_phrase pvDrawn (r : PremiseRow) : "{r}の、画面に示すテーブルとカラム" note "記録が無ければ「特定できない」の 1 件。" := r.drawn
reading_phrase pvOrigin (r : PremiseRow) : "{r}の、出どころの名前" := r.origin

reading_phrase pvSaidByKind (r : Report) : "{r}が、種類を付けて挙げる前提の文の一覧" := Verify.saidByKind r

reading_phrase pvPremiseTopic (p : Verify.PrintedPremise) : "前提{p}が述べる事実" := p.topic
reading_phrase pvItemSaid (i : Verify.ModelConditions.Item) : "項目{i}について確認することの、日本語の一覧" := i.said
reading_phrase pvItemText (i : Verify.ModelConditions.Item) : "項目{i}について確認することの、日本語の文" := i.textJa
reading_phrase pvAsksJa (t : String) : "前提の文{t}が確認するよう求めることの日本語（無ければ、もとの文）" := Verify.ModelConditions.asksJa t
reading_phrase pvOwnMacros (r : Adapter.Reading) : "{r}に、組み込みのマクロに取って代わりうるマクロがあるかどうか" := r.ownMacros
reading_phrase pvPremiseAsks (p : Verify.PrintedPremise) : "前提{p}が確認するよう求めること" := p.asks
reading_phrase pvPremiseLead (p : Verify.PrintedPremise) : "前提{p}の文の書き出し" := p.lead
reading_phrase pvPremiseOwn (p : Verify.PrintedPremise) : "前提{p}の、確認することより前に書く行" := p.own
reading_phrase pvPremiseLinesOf (p : Verify.PrintedPremise) : "前提{p}の、文の報告での行" := p.lines
reading_phrase pvAskLine (p : Verify.PrintedPremise) (a : Ask) : "前提{p}が確認するよう求めること{a}の、文の報告での行" := p.askLine a
reading_phrase pvPremiseNames (p : Verify.PrintedPremise) : "前提{p}が、パイプラインの何かを名指しているかどうか" := p.names
reading_phrase pvGroupHead (g : Verify.ModelConditions.Topic × List Verify.PrintedPremise) : "事実と前提の組{g}の、文の報告での見出し" := Verify.groupHead g
reading_phrase pvGroupPlace (g : Verify.ModelConditions.Topic × List Verify.PrintedPremise) : "事実と前提の組{g}を文の報告で挙げる場所" := Verify.groupPlace g
reading_noun pvTrustOfProject : "信頼していることのうち、プロジェクトの人が確かめたり決めたりできることの題名" := Verify.trustOfProject
reading_phrase pvTrustPart (s : String) (b : Bool) : "信頼していることの、文の報告での 1 つの部分（見出しは{s}、プロジェクトの人が確かめることかどうかは{b}）" := Verify.trustPart s b
reading_phrase pvPremiseTables (p : Verify.PrintedPremise) : "前提{p}が名前を挙げるテーブル" := p.tables
reading_phrase pvPremiseGroups (ps : List Verify.PrintedPremise) : "前提の一覧{ps}を事実ごとにまとめたもの" := Verify.premiseGroups ps
reading_phrase pvGroupLines (g : Verify.ModelConditions.Topic × List Verify.PrintedPremise) : "事実と前提の組{g}の、文の報告での行" := Verify.groupLines g
reading_phrase pvPremiseLines (ps : List Verify.PrintedPremise) : "前提の一覧{ps}の、文の報告での行" := Verify.premiseLines ps
reading_noun pvPremiseHeads : "文の報告で外部の前提を分ける見出し" := Verify.premiseHeads
reading_noun pvTrustTitled : "検証が信頼していることの、題名と全文の組の一覧" := Verify.trustTitled
reading_noun pvTranslateTrustTitled : "変換が信頼していることの、題名と全文の組の一覧" := Translate.trustTitled
reading_noun pvTrustHead : "信頼していることの題名の前に書く行" := Verify.trustHead
reading_noun pvTrustLines : "信頼していることの、文の報告での行" := Verify.trustLines
reading_names Flowtract.Verify.trust_titles_printed : g => "出どころの記録", o => "検証の結果", n => "番号", t => "題名つき全文", before => "前の行"
reading_names Flowtract.Verify.reports_same_premises : g => "出どころの記録", p => "報告の前提", a => "確認事項", x => "文の報告の項目", t => "テーブル", l => "行", u => "項目の行", pre => "行の前の部分", post => "行の後の部分", before => "前の行", after => "後の行"
reading_names Flowtract.Verify.reading_listed : t => "前提の文", ns => "当たるノード", x => "報告の前提"
reading_names Flowtract.Verify.ModelConditions.closure_known : r => "読み取りの結果", nodes => "閉包のノード", declared => "期限の宣言の有無", p => "前提の文"
reading_names Flowtract.Viewer.row_drawn : r => "前提の行", n => "表の行", x => "対象", pre => "前の行", post => "後の行"
reading_names Flowtract.Viewer.stated_there : sr => "検証結果", p => "前提のデータ", r => "前提の行", t => "添えた文"
reading_names Flowtract.Viewer.unknown_kind_said : sr => "検証結果", p => "前提のデータ", n => "確認内容の部分", t => "関わるものの名前"
reading_names Flowtract.Viewer.reading_there : sr => "検証結果", w => "読み取りの警告", r => "前提の行"
reading_names Flowtract.Viewer.environment_there : F => "確認事項の塊", content => "塊の中身", n => "中身の部分", name => "検証対象の名前", title => "検証対象の題名", ts => "検証対象の状況", p => "前提のデータ", s => "前提の文", t => "関わるテーブル", B => "検証対象の部分", m => "条件の項目", l => "項目の行"
reading_names Flowtract.Viewer.moment_said : k => "塊の名前", condition => "条件の文", sr => "検証結果", q => "命題の結果"
reading_names Flowtract.Viewer.passed_said : F => "保証外の文の塊", k => "塊の名前", condition => "条件の文", sr => "検証結果", p => "読み飛ばした文"
reading_names Flowtract.Viewer.cases_differ : t => "テーブルの名前", u => "別のテーブルの名前", p => "実行前の有無", q => "別の場合の実行前の有無", a => "全件更新の指定", b => "別の場合の全件更新の指定"

end Flowtract.Words
