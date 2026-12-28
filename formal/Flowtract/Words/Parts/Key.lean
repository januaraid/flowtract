import Flowtract.Words.Parts.Followed
import Flowtract.Words.Parts.ScriptRead
import Flowtract.Translate.KeysTold
import Flowtract.Translate.KeysMeanwhile
import Flowtract.Translate.Through
import Flowtract.Translate.KeysAsked
import Flowtract.Words.Parts.Meanwhile

/-!
# Flowtract.Words.Parts.Key — words for the keys that a table is declared to have

Each entry was written after reading its definition.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

/-! ## What a key says of rows, and the check -/

reading_phrase kyKeyStands (ks : List Nat) (rows : List Tree.Stored) : "行{rows}の、番号が{ks}の列が、主キーである" note "どの行でも値があって NULL でなく、どの列も `=` で等しい 2 行が無い。" := Tree.KeyStands ks rows
reading_phrase kyRefStands (ks ps : List Nat) (rows prows : List Tree.Stored) : "行{rows}の、番号が{ks}の列が、行{prows}の、番号が{ps}の列を指す外部キーである"
  note "外部キーの列のどれかが NULL の行は、指す行が無くてもよい。" := Tree.RefStands ks ps rows prows
reading_phrase kyCheckMeant (M : Tree.Meaning) : "{M}で、確認の文が使う `=`、NOT、IS NULL が、GoogleSQL の意味だけを持つ" := Tree.CheckMeant M
reading_phrase kyKeyKept (k : TableKey) (cols : List (String × Option Tree.Ty)) (rows : List Tree.Stored) (other : String → List (String × Option Tree.Ty) → List Tree.Stored → Prop) :
    "列が{cols}のテーブルの行{rows}が、宣言されたキー{k}を守る（指すテーブルの列と行は{other}）" note "行が無ければ、守っている。" := Tree.KeyKept k cols rows other
reading_phrase kyKeyCheck (s : Tree.Scope) (t : Tree.ScopeTable) (k : TableKey) : "{s}で、テーブル{t}の行がキー{k}を守ることを確かめる文（指すテーブルが見えなければ値なし）" := s.keyCheck t k
reading_phrase kyCheckOf (s : Tree.Scope) (n : String) (cols : List (String × Option Tree.Ty)) (k : TableKey) : "{s}で、列が{cols}のテーブル{n}の行がキー{k}を守ることを確かめる文（指すテーブルが見えなければ値なし）" := s.checkOf n cols k
reading_phrase kyFirstChecks (s : Tree.Scope) (others : List String) (read : List (String × TableKey)) : "{s}で、在りうるどの外部キーと、{others}のテーブルの主キーと、読むだけのテーブルの外部キー{read}を、最初の文の前に確かめる文の一覧" := s.firstChecks others read
reading_phrase kyLeavesUnread (n : String) (c : Tree.Command) : "文{c}が、テーブル{n}の行を読まないかどうか" note "INSERT と TRUNCATE は、書くだけである。Flowtract が置いたキーの確認は数えない。" := c.leavesUnread n
reading_phrase kyPending (s : Tree.Scope) (t : Tree.ScopeTable) (k : TableKey) : "{s}が、契約の述べる 1 つの処理の途中で、テーブル{t}のキー{k}をまだ確かめていないかどうか" := s.pending t k

/-! ## Between two statements -/

reading_phrase kyContent (T0 : String → List Tree.Stored) (st : Tree.State) (n : String) : "状態{st}での、テーブル{n}の行（書いていなければ、スクリプトの前の行{T0}）" := st.content T0 n
reading_phrase kySteady (S : Tree.Meaning → Tree.Tables) (T0 : String → List Tree.Stored) (n : String) : "スクリプトの前の内容{S}で、どの文がテーブル{n}を読んでも、行が{T0}のとおりである" := Tree.Lasting S T0 n
reading_phrase kyKeepsKey (T0 : String → List Tree.Stored) (s : Tree.Scope) (t : Tree.ScopeTable) (k : TableKey) (st : Tree.State) :
    "状態{st}で、{s}に見えるテーブル{t}の行が、キー{k}を守る（スクリプトの前の行は{T0}）" := Tree.KeepsKey T0 s t k st
reading_phrase kyNear (S : Tree.Meaning → Tree.Tables) (gone still : List String) (st : Tree.State) (xs : List (Tree.Meaning × Tree.Command)) (st' : Tree.State) :
    "状態{st}から文{xs}を順に行い、エラーなく{st'}に来る（文の後に行が消えてよいテーブルは{gone}、スクリプトの前の内容は{S}、どの文も書かないテーブルは{still}）"
  note "走査は、行のいくつかを欠いてよい。キーの確認は、行を在るとおりに読んでも通る。" := Tree.Script.Near S gone still st xs st'
reading_phrase kyFirm (S : Tree.Meaning → Tree.Tables) (T0 : String → List Tree.Stored) (gone still : List String) (k : TableKey) :
    "キー{k}の指すテーブルの行は、どの文が読んでも同じか、書かないテーブルの消える前の行であり、書いた後に期限で消えない（スクリプトの前の内容は{S}、行は{T0}、行が消えうるテーブルは{gone}、書かないテーブルは{still}）" := Tree.SteadyParent S T0 gone still k
reading_phrase kyKeysStand (S : Tree.Meaning → Tree.Tables) (T0 : String → List Tree.Stored) (gone still : List String) (s : Tree.Scope) (st : Tree.State) :
    "状態{st}で、{s}に見えるどのテーブルに在るかもしれないどのキーも、いまの行が守る（スクリプトの前の内容は{S}、行は{T0}、行が消えうるテーブルは{gone}、書かないテーブルは{still}）"
  note "確認を作れないキー、契約の述べる処理の途中にあるキー、指すテーブルの行が期限で消えうるキー、前の行が読む時によって違いうるテーブルのキーは除く。" := Tree.KeysStand S T0 gone still s st
reading_phrase kyKeepsKeys (before : Tree.Scope) (cs : List Tree.Command) (after : Tree.Scope) :
    "{before}で在りうるキーを行が守っていて、文{cs}が、行が途中で消える実行も含めて、エラーなく終われば、{after}で在りうるキーを行が守る" := Translate.KeepsKeys before cs after
reading_phrase kyKeysBetween (t : Translate.Desk) (before : Tree.Scope) (texts : List String) :
    "ジョブの文字列{texts}の、どの文の前でも後でも、そこで在りうるどのキーも行が守る（{t}で読み、最初に見えるものは{before}）"
  note "最初の文の前に在ったキーは、そのとき守られていたとする。最後の文の後には、確認を作れないキーは無い。" := Translate.KeysBetween t before texts

/-! ## Across the nodes -/

reading_phrase kyOnlyOutside (ds : List Translate.Done) (t : String) : "ノード{ds}のうちテーブル{t}を作るものは、どれも、契約の述べるプログラムである" note "作るノードが無いときも含む。" := Translate.OnlyOutside ds t
reading_phrase kyMakes (d : Translate.Done) (t : String) : "ノード{d}がテーブル{t}を作るかどうか" := d.makes t
reading_phrase kyAsks (d : Translate.Done) (t : String) (k : TableKey) : "ノード{d}が、どの実行でも、残すテーブル{t}の行がキー{k}を守ることを確かめるかどうか" := d.asks t k
reading_phrase kyBarsKey (d : Translate.Done) (t : String) (k : TableKey) : "ノード{d}の作るテーブル{t}に、キー{k}が在りえないかどうか" note "ビューか、キーの列がそろっていないテーブル。" := d.barsKey t k
reading_phrase kyOutsideKeys (ds : List Translate.Done) : "依存閉包の外の要素が、ノード{ds}の読むか作るテーブルに宣言するキーの一覧" note "要素、テーブル、キーの組。" := Translate.outsideKeys ds
reading_phrase kyStrayKeys (c : Bool) (ds : List Translate.Done) : "依存閉包の外の要素が宣言するキーの一覧（テーブルを作るノードが確かめるものかどうかは{c}、ノードは{ds}）"
  note "前提を挙げるノード、要素、テーブル、キーの組。" := Translate.strayKeys c ds
reading_phrase kyRefersTo (d : Translate.Done) : "ノード{d}の文と強制される契約の外部キーの、宣言するもの、指すテーブル、参照先の列の一覧" := d.refersTo
reading_phrase kyKeyKeptBy (ds : List Translate.Done) (t : String) : "ノード{ds}のどれかが、どの実行でもテーブル{t}に主キーを残すと分かるかどうか" := Translate.keyKept ds t
reading_phrase kyPrimaryAsked (ds : List Translate.Done) (t : String) (cs : List String) : "ノード{ds}のうちテーブル{t}を作るどれもが、列{cs}の主キーを行が守ることを確かめるかどうか" := Translate.primaryAsked ds t cs
reading_phrase kyThere (d : Translate.Done) : "ノード{d}の文が書くテーブルのうち、最初の文の前から在りうるものの一覧" := d.there
reading_phrase kyTouchable (ds : List Translate.Done) (d : Translate.Done) : "ノード{d}の文が、ビューを通すものも含めて、読むか書くテーブルとビューの一覧（ノードは{ds}）" := d.touchable ds
reading_phrase kyUnread (ds : List Translate.Done) (d : Translate.Done) (t : String) : "ノード{d}のどの文も、ビューを通しても、テーブル{t}の行を読まないかどうか（ノードは{ds}）" := d.leavesUnread ds t
reading_phrase kyCovered (ds : List Translate.Done) (t : String) (k : TableKey) : "ノード{ds}のうちテーブル{t}を作るどれもが、キー{k}を確かめるか、そのキーが在りえないかどうか" note "作るノードが無ければ、偽。" := Translate.keyCovered ds t k
reading_phrase kyKeysLeft (ds : List Translate.Done) (t : String) : "ノード{ds}のどれかの文が、テーブル{t}に残すと分かるキーの一覧" := Translate.keysLeft ds t
reading_phrase kyTookKeys (sure : Bool) (ks : List (String × Tree.KeyFact)) : "{ks}のうち、LIKE、COPY、CLONE の元のキーを知る必要があるテーブルと、元のテーブルの一覧（主キーも確かかどうかは{sure}）" := Tree.tookKeys sure ks

reading_phrase kyKeptAtEnd (desk : String → Translate.Desk) (there : Tree.Surroundings) (n : Adapter.RawNode) (t : String) (k : TableKey) :
    "ノード{n}のどのスクリプトの終わりにも、テーブル{t}に残る行が、キー{k}を守る（読み取りの材料：{desk}、最初の文から見えるもの：{there}）"
  note "文と最後の確認が、どれもエラーなく終わったときのこと。最初の文の前に在ったキーは、そのとき守られていたとする。" := Translate.KeptAtEnd desk there n t k

/-! ## Before the first statement -/

reading_phrase kyKeptIn (s : Tree.Scope) (c : String → List Tree.Stored) (t : Tree.ScopeTable) (k : TableKey) : "行が{c}のとき、{s}に見えるテーブル{t}の行が、キー{k}を守る" := Translate.KeptIn s c t k
reading_phrase kyPasses (c : String → List Tree.Stored) (ask : Tree.Command) : "テーブルの行が{c}のとき、確認{ask}が通る" := Translate.PassesOn c ask
reading_phrase kyBetween (n : Adapter.RawNode) (a b : String → List Tree.Stored) : "ノード{n}の前の実行の後に、テーブルの行が{a}から{b}に変わりうる"
  note "ノードの書く、キーのあるテーブルで、プロジェクトのほかの要素が書かないものでは、行が消えるだけである。ほかのどのテーブルも、どう変わってもよい。" := Translate.Between n a b
reading_phrase kyRestores (ts : List Schema.Table) (ws : List String) (ks : List (String × TableKey)) (s : Tree.Scope) (asks : List Tree.Command) (a b : String → List Tree.Stored) :
    "確認{asks}がすべて通れば、行が{b}のとき、{s}に見えるテーブルのどのキーも、読むだけのテーブルの外部キー{ks}も守られている（依存先は{ts}、ほかの要素も書くテーブルは{ws}、前の行は{a}）"
  note "ほかの要素が書かないテーブルの主キーは、前の行が守っていたとする。確認を作れない外部キーは除く。" := Translate.Restores ts ws ks s asks a b
reading_phrase kyEndsBefore (ns : List Adapter.RawNode) (ws : List Adapter.Writer) (order : List (String × String)) (n : Adapter.RawNode) :
    "{n}の始まりにもう無いと扱うどの外部キーも、参照先を{ns}のどれかがどの実行でも作り直し、それからそのノードまでの間に、ほかのどの要素も宣言し直さないことが、要素{ws}と、待ち合わせの順序{order}から分かる" := n.EndsBefore ns ws order
reading_phrase kyGone (n : Adapter.RawNode) : "{n}の始まりに、もう無いと扱う外部キー" := n.gone
reading_phrase kyOrder (r : Adapter.Reading) : "{r}の述べる、先に終わる要素とそれを待つ要素の組" := r.order
reading_phrase kyCalled (w : Adapter.Writer) : "{w}の作る手続きを、だれかが呼んで行う文" := w.called
reading_phrase kyOtherTexts (ws : List Adapter.Writer) (a : String) : "{ws}のうち{a}でない要素の送る文と、どれかの要素の作る手続きを、だれかが呼んで行う文" := Adapter.OtherTexts ws a
reading_phrase kyWatched (ws : List Adapter.Writer) (n : Adapter.RawNode) : "{n}が書く、キーのあるテーブルを、プロジェクトのほかの要素か、どれかの要素の作る手続きも書くかどうかが、すべての要素の送る SQL {ws}のとおりに書かれている" := n.Watched ws
reading_phrase kyLeading (ws ns : List String) (age : String → Schema.Expiry) (es : List Tree.Fading) (k : Tree.Known) (asks : List Tree.Command) :
    "確認{asks}を、行が欠けていてもよい形にして並べたもの（スクリプトの書くテーブルは{ns}、その期限は{age}、読むだけのテーブルの消えうる行は{es}、ほかの要素も書くテーブルは{ws}、前に分かっていることは{k}）" := Translate.leading ws ns age es k asks
reading_phrase kyBegins (asks all : List Tree.Command) : "並び{all}の初めに、確認{asks}のどれもが在り、それより前には、ほかの確認と、期限で行が消えることを書いた DELETE しか無い"
  note "確認は、行が欠けていてもよい形で置いてある。" := Translate.Begins asks all
reading_phrase kyUntouched (cs : List Tree.Command) (ks : List (String × TableKey)) : "{ks}のうち、文{cs}が、テーブルも、キーの指すテーブルも、書かず、消さないもの" := Translate.untouched cs ks
reading_phrase kyLeads (desk : String → Translate.Desk) (ages ts : List Schema.Table) (n : Adapter.RawNode) (w : Translate.Script) (all : List Tree.Command) :
    "ノード{n}のスクリプト{w}について送る並び{all}が、期限で行が消えることを書いた DELETE のほかには、スクリプトの最初の確認で始まる（読み取りの材料は{desk}、依存先は{ts}、期限つきの宣言は{ages}）" := Translate.Leads desk ages ts n w all
reading_phrase kyAskedFirst (desk : String → Translate.Desk) (ages ts : List Schema.Table) (n : Adapter.RawNode) (w : Translate.Script) (all : List Tree.Command) :
    "ノード{n}のスクリプト{w}と、それについて送る並び{all}は、在りうるどの外部キーと、ほかの要素も書くテーブルの主キーも、ほかのどの文よりも先に確かめる（読み取りの材料は{desk}、依存先は{ts}、期限つきの宣言は{ages}）"
  note "確認がすべて通れば、最初の文の前に在りうるどのキーも守られている。操作が自分で書くか消すテーブルにかかわる、読むだけのテーブルのキーは除く。" := Translate.AskedFirst desk ages ts n w all
reading_phrase kyAsksKey (w : Translate.Script) (t : String) (k : TableKey) : "スクリプト{w}の最初の確認に、テーブル{t}のキー{k}を確かめるものが在る" := Translate.AsksKey w t k
reading_phrase kyDoneAsksFirst (d : Translate.Done) (t : String) (k : TableKey) : "ノード{d}が、自分の書かないテーブル{t}のキー{k}を、最初の文の前に確かめると数えたかどうか" := d.asksFirst t k

/-! ## From the first statement to the last -/

reading_phrase kyItemWrites (env : Tree.Env) (s : Tree.Scope) (it : Tree.Script.Item) (m : Proto.Msg) (r : Tree.RawStmt) : "文{it}への答え{m}を読むと、文{r}である（見えるものは{s}、木の外に尋ねることは{env}）" := it.Writes env s m r
reading_phrase kyReadWrites (env : Tree.Env) (z : Translate.ReadItem) (r : Tree.RawStmt) : "読んだ文{z}が、文{r}である（木の外に尋ねることは{env}）" := z.Writes env r
reading_phrase kyMayEnd (st : Tree.RawStmt) (t : String) (k : TableKey) : "文{st}が、テーブル{t}のキー{k}を無くしうる" note "テーブルか、キーの指すテーブルを作り直すか消す文と、キーを消す ALTER TABLE。" := st.MayEnd t k
reading_phrase kyAdds (seen : String → Option (List (String × Option Core.SqlType))) (q : Bool) (st : Tree.RawStmt) (t : String) (k : TableKey) :
    "文{st}が、テーブル{t}にキー{k}を加える（IF NOT EXISTS と書かれているかどうかは{q}、テーブルの列は{seen}）" := st.Adds seen q t k
reading_phrase kyTakes (st : Tree.RawStmt) (t u : String) : "文{st}が、テーブル{u}を元に、LIKE、COPY、CLONE で、テーブル{t}を作る" := st.Takes t u
reading_phrase kyNames (st : Tree.RawStmt) (n : Option String) : "文{st}が、名前が{n}のキーを加えうる" := st.Names n
reading_phrase kyStands (s : Tree.Scope) (t : String) (k : TableKey) : "{s}で、テーブル{t}とキー{k}の指すテーブルのどちらも、無いと分かっているものでない" := s.Stands t k
reading_phrase kyStanding (env : Tree.Env) (f : String → TableKey → Prop) (zs : List Translate.ReadItem) (t : String) (k : TableKey) :
    "新しい順の文{zs}を読んだ所で、テーブル{t}に、宣言されたキー{k}が在る（最初から在りうるキーは{f}、木の外に尋ねることは{env}）"
  note "最初から在りえたか、どれかの文が宣言するか引き継ぐかして、その後の文が無くしえないもの。" := Translate.KeyStanding env f zs t k
reading_phrase kyMeanwhile (ws : List Adapter.Writer) (order : List (String × String)) (n : Adapter.RawNode) :
    "{n}の知るどのキーについても、宣言する要素は、ノード自身か、先か後に動くと分かるもので、そうでないキーは、ノードの文のどの間にも現れうるものに数えられている（要素は{ws}、待ち合わせの順序は{order}）"
  note "手続きの本体の宣言は、手続きを呼ぶものの宣言としても数え、その順序は分からないものとする。" := n.Meanwhile ws order
reading_phrase kyMayStand (env : Tree.Env) (n : Adapter.RawNode) (zs : List Translate.ReadItem) (t : Tree.ScopeTable) (k : TableKey) :
    "ノード{n}の、新しい順の文{zs}を読んだ所で、テーブル{t}に、宣言されたキー{k}が在りうる（木の外に尋ねることは{env}）"
  note "文から在ると分かるキーのほかに、順序の分からない要素が宣言するキーも、列がそろっていれば、どこでも在りうるとする。" := Translate.MayStand env n zs t k
reading_phrase kyStartsWith (n : Adapter.RawNode) (t : String) (k : TableKey) : "成果物の宣言から、ノード{n}の最初の文の前に、テーブル{t}にキー{k}が在りうる" := Translate.StartsWith n t k
reading_phrase kyHoldsAlong (desk : String → Translate.Desk) (n : Adapter.RawNode) (w : Translate.Script) :
    "ノード{n}のスクリプト{w}の、最初の文から最後の文まで、どの文の前でも、そこに在りうる宣言されたどのキーも、行が守っているか、実行はそこまで進まない（読み取りの材料は{desk}）"
  note "ほかの要素が書かないテーブルの主キーは、実行の前の行が守っていたとする。確認の後に期限で行が消えることは除く。" := Translate.HoldsAlong desk n w

/-! ## While rows expire -/

reading_phrase kyValued (T : Tree.Tables) (n : String) (cols : List (String × Option Tree.Ty)) : "{T}で、テーブル{n}に内容があり、どの行にも、列{cols}の値がある" := Tree.Valued T n cols
reading_phrase kyAnswerable (T : Tree.Tables) (c : Tree.Command) : "文{c}がキーの確認で、その読むどのテーブルの行にも、{T}で、確認が知る列の値がある" := Tree.Command.Answerable T c
reading_phrase kySafe (D : Tree.Decls) (W : String → World) (E : String → Option Bool) (S : String → Tree.Tables) (A : Tree.Wear) (st : Tree.State) (C : Tree.Shapes) (xs : List Tree.Timed) :
    "行がどこで消えても、状態{st}から文{xs}を行う、どの実行にもエラーが許されない（宣言は{D}、文ごとの環境は{W}、前からあるかは{E}、文ごとの内容は{S}、消えうる行は{A}、テーブルの列は{C}）" := Tree.Script.Safe D W E S A st C xs
reading_phrase kyShown (D : Tree.Decls) (W : String → World) (E : String → Option Bool) (S : String → Tree.Tables) (A : Tree.Wear) (st : Tree.State) (C : Tree.Shapes) (xs : List Tree.Timed) :
    "状態{st}から文{xs}を行って、キーの確認に着くとき、確認の読むテーブルのどの行にも、確認が知る列の値がある（宣言は{D}、文ごとの環境は{W}、前からあるかは{E}、文ごとの内容は{S}、消えうる行は{A}、テーブルの列は{C}）" := Tree.Script.Shown D W E S A st C xs
reading_phrase kyEverSeen (S : String → Tree.Tables) (ks : List String) : "文{ks}のどれかのときに、スクリプトの外に在る内容（文ごとの内容は{S}）" := Tree.everSeen S ks
reading_phrase kyExpiring (D : Tree.Decls) (W : String → World) (E : String → Option Bool) (S : String → Tree.Tables) (A : Tree.Wear) (T0 : String → List Tree.Stored) (gone still : List String) (st : Tree.State) (C : Tree.Shapes)
    (xs : List Tree.Timed) (st' : Tree.State) :
    "行が期限でどこで消えてもよいものとして、状態{st}から文{xs}を順に行い、エラーなく{st'}に終わった（宣言は{D}、文ごとの環境は{W}、前からあるかは{E}、文ごとの内容は{S}、消えうる行は{A}、消える前の行は{T0}、行が消えうるテーブルは{gone}、どの文も書かないテーブルは{still}、テーブルの列は{C}）"
  note "この文の並びの、どの実行にもエラーが許されないとする。" := Translate.Expiring D W E S A T0 gone still st C xs st'
reading_phrase kyHoldsMeanwhile (D : Tree.Decls) (desk : String → Translate.Desk) (n : Adapter.RawNode) (w : Translate.Script) :
    "行が期限でどこで消えても、ノード{n}のスクリプト{w}のどの文の前でも、そこに在りうる宣言されたどのキーも、消える前の行について守られているか、実行はそこまで進まない（宣言は{D}、読み取りの材料は{desk}）"
  note "スクリプトが自分で書くテーブルのうち、行が期限で消えうるものを指す外部キーは除く。" := Translate.HoldsMeanwhile D desk n w
reading_phrase kyEndsMeanwhile (D : Tree.Decls) (desk : String → Translate.Desk) (n : Adapter.RawNode) (path : String) (before : Tree.Scope) (texts : List String) (t : String) (k : TableKey) :
    "行が期限でどこで消えても、ノード{n}の、道筋{path}の文{texts}の終わりに、テーブル{t}に残る行が、指すテーブルの消える前の行について、キー{k}を守る（宣言は{D}、読み取りの材料は{desk}、最初の文から見えるものは{before}）" := Translate.EndsMeanwhile D desk n path before texts t k
reading_phrase kyKeyEnded (desk : String → Translate.Desk) (n : Adapter.RawNode) (path : String) (before : Tree.Scope) (texts : List String) (t : String) (k : TableKey) :
    "ノード{n}の、道筋{path}の文{texts}の終わりに、テーブル{t}のキー{k}を、在りうるものに数えない（読み取りの材料は{desk}、最初の文から見えるものは{before}）"
  note "キーが無いことそのものではなく、数えていないことを述べる。始まりにも在りえないか、文が無くし、どの文もほかの要素も宣言しない。始まりに、もう無いと扱った外部キーについては、参照先を作り直すとキーが無くなることが、外部で確認する前提である。" := Translate.KeyEnded desk n path before texts t k
reading_phrase kyKeysMet (done : List Translate.Done) : "読み終えたノード{done}の読むか作るテーブルに在りうるキーの、テーブルの名前との一覧" := Translate.keysMet done
reading_phrase kyAgesIn (done : List Translate.Done) (t : String) : "読み終えたノード{done}のどれかから見て、テーブル{t}の行が期限で消えうるかどうか" := Translate.agesIn done t
reading_phrase kyWritesTo (e : Translate.Done) (t : String) : "{e}の文が、テーブル{t}を作るか、行を書きうるかどうか" := e.writesTo t
reading_phrase kyNears (done : List Translate.Done) (d : Translate.Done) : "{done}の 1 つである{d}が、ビューを通すものも含めて、読むか書くテーブル" := d.nears done
reading_phrase kyOlds (done : List Translate.Done) (d : Translate.Done) : "{done}の 1 つである{d}が、ビューを通すものも含めて、この実行の書く前の内容を読みうるテーブル"
  note "作者の宣言した、前までの実行の内容か、順序の決まっていない読み取りの見る内容を読むもの。" := d.olds done
reading_phrase kyLeansOnOld (olds : List String) (t : String) (k : TableKey) : "この実行の書く前の内容を読むテーブル{olds}の中に、テーブル{t}か、キー{k}の指すテーブルがあるかどうか" := Translate.leansOnOld olds t k
reading_phrase kyLeansOn (near : List String) (t : String) (k : TableKey) : "テーブル{near}を読むか書くノードの文が、テーブル{t}のキー{k}に頼りうるかどうか" := Translate.leansOn near t k
reading_phrase kyInReach (done : List Translate.Done) (a : Translate.Done) (t : String) (k : TableKey) :
    "ノード{a}の書くテーブル{t}のキー{k}に、スクリプトについて証明したことが及ぶ（読み終えたノードは{done}）" note "ほかの要素も書く、前後の文のテーブルと、行が期限で消えうる参照先を自分で書く場合は除く。" := Translate.InReach done a t k
reading_phrase kyPipelined (done : List Translate.Done) (t : String) (k : TableKey) : "テーブル{t}を{done}のどれかの SQL が書くか、キー{k}の指すテーブルをどれかが作るかどうか" := Translate.pipelined done t k
reading_phrase kyReadsMeanwhile (D : Tree.Decls) (w : Translate.Script) (t : String) (k : TableKey) :
    "スクリプト{w}が最初の確認を越えて進むなら、行が期限でどこで消えても、書かないテーブル{t}の行が、消える前の行について、キー{k}を守る（宣言は{D}）" := Translate.ReadsMeanwhile D w t k
reading_phrase kyAgedText (t : String) (k : TableKey) (p : String) : "テーブル{t}のキー{k}の指すテーブル{p}の行が、期限で消えうるときの前提の文" := GoogleSql.agedText t k p

/-! ## Names -/

reading_names Flowtract.GoogleSql.Tree.declared_key_asked : "M" => "関数の意味", "T" => "読むテーブルの内容", "s" => "確認の所の範囲", "t" => "キーのあるテーブル", "k" => "宣言されたキー", "c" => "置く確認", "content" => "テーブルの行", "rs" => "文の結果"
reading_names Flowtract.GoogleSql.Tree.first_keys : "S" => "スクリプト前の内容", "T0" => "スクリプト前の行", "E" => "テーブルの有無", "st" => "確認前の状態", "st'" => "確認後の状態", "s" => "最初の範囲", "gone" => "期限つきテーブル",
  "others" => "ほかの要素も書くテーブル", "read" => "読むだけのテーブルのキー", "xs" => "最初の確認の並び"
reading_names Flowtract.GoogleSql.Tree.last_keys : "S" => "スクリプト前の内容", "T0" => "スクリプト前の行", "E" => "テーブルの有無", "st" => "確認前の状態", "st'" => "確認後の状態", "s" => "最後の範囲", "gone" => "期限つきテーブル",
  "late" => "ほかの要素のキー", "xs" => "最後の確認の並び"
reading_names Flowtract.GoogleSql.Tree.keys_lost : "S" => "スクリプト前の内容", "T0" => "スクリプト前の行", "st" => "消える前の状態", "st'" => "消えた後の状態", "s" => "見える範囲", "gone" => "期限つきテーブル"
reading_names Flowtract.Translate.step_keys : "sha" => "SHA-256の計算", "i" => "シェルの入力", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "d" => "渡された変換"
reading_names Flowtract.Translate.step_keys_told : "sha" => "SHA-256の計算", "i" => "シェルの入力", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "d" => "渡された変換", "f" => "固定したもの", "ds" => "記述子", "done" => "読み終えたノード"
reading_names Flowtract.Translate.asked_kept : "desk" => "読み取りの材料", "e" => "読み終えたノード", "tables" => "依存先のテーブル", "t" => "テーブル", "k" => "キー"
reading_names Flowtract.Translate.step_keys_first : "sha" => "SHA-256の計算", "i" => "シェルの入力", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "d" => "渡された変換",
  "rep" => "読み取りの報告", "ds" => "記述子", "cs" => "契約の並び", "raw" => "読み取ったノード", "ages" => "期限つきのテーブル", "tables" => "依存先のテーブル", "moved" => "更新後のノードの名前", "b" => "実行の場合", "w" => "スクリプト", "all" => "送る文の並び"
reading_names Flowtract.Translate.step_keys_hold : "sha" => "SHA-256の計算", "i" => "シェルの入力", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "d" => "渡された変換",
  "rep" => "読み取りの報告", "ds" => "記述子", "cs" => "契約の並び", "n" => "渡されたノード", "raw" => "読み取ったノード", "snap" => "写し取るかどうか", "sql" => "解析したSQL", "tables" => "依存先のテーブル", "b" => "実行の場合", "start" => "始まりの名前", "outs" => "残すテーブル", "ms" => "作り直すテーブル", "w" => "スクリプト", "all" => "送る文の並び"
reading_names Flowtract.Translate.step_keys_meanwhile : "sha" => "SHA-256の計算", "i" => "シェルの入力", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "d" => "渡された変換",
  "rep" => "読み取りの報告", "ds" => "記述子", "cs" => "契約の並び", "n" => "渡されたノード", "raw" => "読み取ったノード", "snap" => "写し取るかどうか", "sql" => "解析したSQL", "tables" => "依存先のテーブル", "b" => "実行の場合", "start" => "始まりの名前", "outs" => "残すテーブル", "ms" => "作り直すテーブル", "w" => "スクリプト", "all" => "送る文の並び", "p" => "前からあるかの場合"
reading_names Flowtract.Translate.step_keys_read : "sha" => "SHA-256の計算", "i" => "シェルの入力", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "d" => "渡された変換", "f" => "固定したもの", "ds" => "記述子", "done" => "読み終えたノード",
  "t" => "テーブル", "k" => "キー", "r" => "参照先の列", "before" => "前のノード", "e" => "見ているノード", "after" => "後のノード", "earlier" => "確認より前のノード", "a" => "最後の確認のノード", "later" => "確認より後のノード",
  "x" => "ノード", "p" => "前からあるかの場合", "w" => "スクリプト"
reading_names Flowtract.Translate.step_keys_asked : "sha" => "SHA-256の計算", "i" => "シェルの入力", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "d" => "渡された変換", "f" => "固定したもの", "ds" => "記述子", "done" => "読み終えたノード",
  "e" => "見ているノード", "t" => "テーブル", "k" => "キー", "n" => "渡されたノード", "b" => "実行の場合", "w" => "実行するもの", "start" => "始まりの名前", "outs" => "残すテーブル", "all" => "送る文の並び", "ms" => "作り直すテーブル", "v" => "スクリプト", "p" => "前からあるかの場合"
reading_names Flowtract.Translate.assert_lossy : "p" => "読むテーブルの名前", "D" => "解析木の宣言", "w" => "外部の答え", "node" => "ノードの名前", "es" => "行の消えるテーブル",
  "T" => "消える前の内容", "T'" => "消えた後の内容", "q" => "確認の問い合わせ", "res" => "確認の結果"

/-! ## What the readers of a node find under its name -/

reading_phrase kyFirstKeys (d : Translate.Done) : "ノード{d}が、最初の文の前に確かめるキーの一覧" note "ビューと外部テーブルには無い。" := d.firstKeys
reading_phrase kyViewLike (d : Translate.Done) : "ノード{d}が、ビューかマテリアライズドビューかどうか" note "操作の作るビューも入る。外部テーブルは入らない。" := d.shown
reading_phrase kyComputes (d : Translate.Done) : "ノード{d}の行が、読むたびに計算する問い合わせの結果で、ファイルの行ではない" := d.Computes
reading_phrase kyPassing (vs : List Translate.Done) (n t : String) : "ノード{vs}のうちのビューを 0 個以上通して、名前{n}から{t}に至る" := Translate.Passing vs n t
reading_phrase kyShowsOpen (d : Translate.Done) (ds : List Translate.Done) (v : Translate.Done) (ks : List String) : "ノード{ds}のうちのビュー{v}を通すと、ノード{d}のテーブルが、分割の列を絞らずに見え、その値を渡す出力の列は{ks}である" := Translate.ShowsOpen d ds v ks
reading_names Flowtract.Translate.step_through : "sha" => "SHA-256の計算", "i" => "シェルの入力", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "d" => "渡された変換", "f" => "固定したもの", "ds" => "記述子", "done" => "読み終えたノード",
  "views" => "通るビュー", "v" => "ビュー", "e" => "読むノード", "u" => "読むテーブル", "t" => "至るテーブル"
reading_names Flowtract.Translate.step_view_filtered : "sha" => "SHA-256の計算", "i" => "シェルの入力", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "d" => "渡された変換", "f" => "固定したもの", "ds" => "記述子", "done" => "読み終えたノード",
  "e" => "要求のあるノード", "v" => "ビュー", "ks" => "分割の列の出力", "x" => "読むノード", "a" => "読む文"

end Flowtract.Words
