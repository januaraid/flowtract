import Flowtract.Verify.EndToEnd
import Flowtract.Verify.Reads
import Flowtract.Verify.Unheld
import Flowtract.Words.Parts.Cases

/-! # Flowtract.Words.Parts.Reads — words for the readings of an input that several statements read -/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core

namespace Flowtract.Words

reading_phrase rdAdded (a b : Table) : "{b}は、{a}のどの行も失わず、変えずに持つ（ほかの行を持ってもよい）" := Verify.Added a b
reading_phrase rdEveryRead (rs : List String) (P : Table → Prop) : "入力の読み取り{rs}のどの内容も、条件{P}を満たすという前提" := Verify.everyRead rs P
reading_phrase rdFixedRows (rs : List String) (f : Row → Bool) : "条件{f}に当たる行は、入力の読み取り{rs}のどれでも同じであるという前提"
  note "ほかの行については、何も述べない。" := Verify.fixedRows rs f
reading_phrase rdRowsOnlyAdded (rs : List String) : "入力の読み取り{rs}の、先のものから後のものへは、行が加わることだけがあるという前提"
  note "一覧の順を、読まれる順とする。先に読まれた行は、後で消えも変わりもしない。" := Verify.rowsOnlyAdded rs
reading_phrase rdUnchanged (t : String) (rs : List String) : "入力の読み取り{rs}は、どれも同じ行の集まりで、名前{t}はその内容を指すという前提" := Verify.unchanged t rs
reading_phrase rdMeaning (t r : String) (db : Database) : "{db}の、名前{t}の内容だけを、名前{r}の内容に替えたもの" := Verify.meaning t r db

/-! ## What the statements find (`Flowtract.Translate.Faithful`) -/

reading_phrase rdGoal (d : Translate.Delivered) : "{d}の、読み取りの名前を分けた形"
  note "証明目標の語る形。文ごとに内容の違いうる入力は、読み取りの名前ごとに 1 つの入力になる。そのような入力が無ければ、変換そのもの。" := d.goal
reading_phrase rdEvAt {U : Type} (d : Translate.Delivered) (cs : List Translate.ContractDecl) (p : String → Core.Branch) (E : RunWorld)
    (H : String → Translate.FullTables U) (r : Except Core.Err Table) :
    "場合{p}と{E}のもとで、どの文も{H}の定める内容のテーブルを見つけるとき、{d}の SQL の対象について、{r}が許される（契約は{cs}）" := d.EvAt cs p E H r
reading_phrase rdHolds {U : Type} (d : Translate.Delivered) (p : String → Core.Branch) (H : String → Translate.FullTables U) (F : Translate.FullTables U) :
    "場合{p}に、{d}のどの文の読み取りの、{H}での内容も、{F}がその読み取りの名前で持つ" := d.Holds p H F
reading_phrase rdHistory {U : Type} (d : Translate.Delivered) (p : String → Core.Branch) (H : String → Translate.FullTables U) :
    "{H}は、場合{p}に、{d}の文ごとの見つける内容として起こりうる"
  note "どの文も宣言のとおりのテーブルを見つける。文ごとに違ってよいのは、外部の入力の内容だけである。" := Translate.Delivered.History d p H
reading_phrase rdSeparate (d : Translate.Delivered) (cs : List Translate.ContractDecl) : "{d}の読み取りの名前は、確かめたとおりに分けてある（契約は{cs}）" := Translate.Delivered.Separate d cs
reading_phrase rdReads (d : Translate.Delivered) (p : String → Core.Branch) (k m : String) : "場合{p}に、{d}の文{k}が、テーブル{m}を読む"
  note "ビューを通して読むものも含む。" := d.Reads p k m
reading_phrase rdStatementOf (k : String) : "ノードの名前{k}のうち、1 つの SQL の文に共通の部分" note "番号記号の前の部分。" := Tree.statementOf k
reading_phrase rdSameStatement (es : Tree.Stages) (p : String → Core.Branch) (k k' : String) : "場合{p}に、{es}の問い合わせ{k}と問い合わせ{k'}は、1 つの SQL の文のもの"
  note "1 つの文が、落とす行の上の計算を含め、いくつかの問い合わせになることがある。" := es.sameStatement p k k'
reading_phrase rdTogether (cs : List Tree.Command) (ms : List String) : "スクリプトの文{cs}の計算をするノードの名前{ms}のうち、1 つの文に共通の部分が同じものは、書かれた同じ文のものであり、同じ名前は 2 度現れない" := Tree.Script.together cs ms = true
reading_phrase rdClosed (cs : List Tree.Command) : "スクリプトの文の並び{cs}は、次の文の一部である計算では終わらない" := Tree.Script.closed cs = true
reading_phrase rdNumbers (i : Nat) (cs : List Tree.Command) : "スクリプトの文{cs}の、{i}から数えた、書かれた文としての番号の並び" note "次の文の一部である計算には、次の文と同じ番号が付く。" := Tree.Script.numbers i cs
reading_phrase rdIsBeside (c : Tree.Command) : "{c}が、次の文の一部である計算かどうか" := c.isBeside
reading_phrase rdGivenNames (i : Verify.Input) : "{i}のパイプラインに与えられるテーブルの名前の一覧" note "どれかの文が読む入力とその読み取り、実行の前の状態。" := Verify.givenNames i
reading_phrase rdUnreadFault (hs ns : List String) : "前提の宣言{ns}のうち、与えられる名前{hs}に無いものの誤り（無ければ値なし）" := Verify.unreadFault? hs ns
reading_phrase rdWrittenFault (is : List Translate.InputNames) (ks : List (String × Translate.WrittenInRun)) (ns : List String) : "前提の宣言{ns}のうち、同じ実行の文が読むより先に書くか、書いたかもしれないテーブルを指しうるものの誤り（無ければ値なし）（入力とその読み取り：{is}、内容を持ち越すテーブル：{ks}）" := Verify.writtenFault? is ks ns
reading_phrase rdRowsBefore (is : List Translate.InputNames) (ks : List (String × Translate.WrittenInRun)) (n : String) : "名前{n}の指しうるテーブルに、文が読む前に、同じ実行の文が書いていることの一覧（入力とその読み取り：{is}、内容を持ち越すテーブル：{ks}）" := Translate.rowsBefore is ks n
reading_phrase rdKeptWritten (d : Translate.Delivered) : "{d}の、内容を持ち越すノード自身のテーブルに、依存閉包の外の要素が先に書くか、書いたかもしれないことの一覧" := d.keptWritten
reading_phrase rdUntouched (w : Translate.WrittenInRun) : "{w}では、読む前に、この実行の文が書くとも、書いたかもしれないとも、文からは見えない" := w.untouched = true
reading_phrase rdWrittenBefore (is : List Translate.InputNames) (n : String) : "名前{n}の指しうる読み取りの、文の場所と、同じ実行の文がその前に書いていることの組の一覧（入力とその読み取り：{is}）" := Translate.writtenBefore is n
reading_phrase rdRefreshReads (rs : List String) (n : String) (ms : Core.ViewBases) (es : Core.Stages) :
    "{es}のノード{n}の全件更新の文は、名前{rs}のうち、作成の文と同じものを読む（先のビューのもとのテーブルは{ms}）" := es.refreshReads rs n ms = true
reading_phrase rdReaders (d : Translate.Delivered) : "{d}の文ごとの、読むものと、その名前" := d.readers
reading_phrase rdRead (d : Translate.Delivered) : "{d}のパイプラインに、対象のビューを実行の後に読む文を加えたもの" note "対象がビューでなければ、パイプラインそのもの。" := d.read
reading_phrase rdNameIn (es : Tree.Stages) (rs : Tree.Readers) (p : String → Core.Branch) (k m : String) : "場合{p}に、{es}の文{k}がテーブル{m}を読む名前（{rs}で決まる）" := es.nameIn rs p k m
reading_phrase rdAddedNames (rs : Tree.Readers) : "{rs}で新しく付けた名前と、もとの名前の組" := rs.added

reading_phrase rdInputOf (c : Checkers) (o : PremiseOrigin) (ts : List String) (n : String) : "{c}が読む、出どころ{o}の前提の宣言{ts}の中の名前{n}が指す入力テーブル（決まらなければ値なし）"
  note "読み取りの名前は、その入力テーブルを指す。作成者の前提の宣言の中に、どの読み取りかが決まらない名前があれば、値は無い。" := c.inputOf o ts n
reading_phrase rdInputNamed (xs : List Translate.InputNames) (n : String) : "読み取りの名前{xs}のもとで、名前{n}が指す入力テーブル" := Translate.inputNamed xs n
reading_phrase rdNamed (d : Translate.Delivered) : "{d}の証明目標の入力テーブルの名前が、どれも、渡された入力テーブルを指すかどうか" := d.named
reading_phrase rdIsVariable (n : String) : "{n}が、スクリプトの変数の値を持つテーブルの名前かどうか"
  note "最後の / の後ろが、@、ジョブの番号、: で始まり、その後に # が無い名前。" := Core.isVariable n
reading_names Flowtract.Verify.inputs_not_variables : "T" => "変換", "cs" => "契約の一覧", "t" => "入力テーブル", "n" => "名前", "sha" => "SHA256の関数", "si" => "渡されたもの"
reading_phrase rdLeaves (es : Tree.Stages) : "{es}の操作が、自分の名前のほかに後のノードへ残すテーブルの名前の一覧" := es.leaves
reading_names Flowtract.GoogleSql.Tree.Scope.createOf_not_variable : "s" => "スコープ", "c" => "作成の文", "r" => "読んだ結果", "node" => "文の場所"
reading_names Flowtract.GoogleSql.Tree.Scope.varTable_isVariable : "s" => "スコープ", "n" => "変数の名前", "node" => "文の場所"
reading_names Flowtract.Verify.readings_legitimate : "T" => "変換", "cs" => "契約の一覧", "t" => "入力テーブル", "sha" => "SHA256の関数", "si" => "渡されたもの"
reading_phrase rdNamedInput (xs : List Translate.InputNames) (ts : List String) (o : PremiseOrigin) (n : String) : "読み取りの名前{xs}のもとで、出どころ{o}の前提の宣言{ts}の中の名前{n}が指す入力テーブル（作成者の前提で、名前に誤りがあれば値なし）" := Verify.inputOf xs o ts n
reading_phrase rdNameFaults (i : Verify.Input) : "{i}の要件体系の前提のうち、宣言する名前に誤りのあるものと、その誤りの一覧" := Verify.nameFaults i
reading_phrase rdLookedFaults (i : Verify.Input) : "{i}の要件体系の文のうち、内容を引くテーブルの名前に誤りのあるものと、その誤りの一覧" := Verify.lookedFaults i
reading_phrase rdHeldNames (i : Verify.Input) : "{i}の証明目標のデータベースが内容を定める名前（入力とその読み取り、実行の前の状態）の一覧" := Verify.heldNames i
reading_phrase rdConstTables (c : Spec.ConstInfo) : "{c}の条件が内容を引く名前のうち、定義から読めたものの一覧" := c.tables
reading_phrase rdLookedFault (xs : List Translate.InputNames) (hs ms : List String) (o n : String) :
    "要件の文が名前{n}の内容を引くことの誤り（内容の定まる名前は{hs}、作られるテーブルは{ms}、対象は{o}、読み取りの名前は{xs}、誤りが無ければ値なし）" := Verify.lookedFault? xs hs ms o n
reading_phrase rdLookedNames (s : Spec.System) (cs : List Spec.ConstInfo) : "{s}の文が内容を引くテーブルの名前のうち、{cs}の定義から読めたもの" := Verify.lookedNames s cs
reading_phrase rdMadeNames (t : Translate.Delivered) : "{t}の閉包が作るテーブルの名前" := Verify.madeNames t
reading_phrase rdUnreadOf (t : Translate.Delivered) (ds : List Schema.Table) (ns : List String) : "宣言{ds}のうち、名前{ns}にあって、{t}のどの文も読まず、作りもしないもの" := Verify.unreadOf t ds ns
reading_phrase rdUnread (i : Verify.Input) : "{i}の、要件の文だけが引く、SQL の読まない宣言されたテーブル" := i.unread
reading_phrase rdUnreadNames (c : Checkers) : "{c}で、要件の文だけが引く、SQL の読まないテーブルの名前" := c.unread
reading_names Flowtract.Verify.declared_held : "d" => "テーブルの宣言"
reading_phrase rdHolding (db : Database) (x : String) (c : Option Table) : "{db}の、名前{x}の内容だけを{c}に替えたもの" := Verify.holding db x c
reading_phrase rdRepeated (d : Translate.Delivered) : "{d}の 1 つの文が 2 度以上参照する入力の一覧" := d.repeated

reading_names Flowtract.Verify.unchanged_realized : "t" => "テーブル名", "rs" => "読み取りの一覧", "r" => "選んだ読み取り", "s" => "読み取り"
reading_names Flowtract.Verify.unchanged_same : "t" => "テーブル名", "rs" => "読み取りの一覧"
reading_names Flowtract.Verify.unchanged_added : "t" => "テーブル名", "rs" => "読み取りの一覧"
reading_names Flowtract.Verify.unchanged_fixed : "t" => "テーブル名", "rs" => "読み取りの一覧", "f" => "固定された行の条件"

end Flowtract.Words
