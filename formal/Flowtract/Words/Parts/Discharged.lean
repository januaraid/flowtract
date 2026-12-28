import Flowtract.Words.Parts.Branches
import Flowtract.Words.Parts.Added
import Flowtract.Translate.StepBranches
import Flowtract.Translate.ReferenceNodes
import Flowtract.Verify.BranchesEstablished
import Flowtract.Translate.ProgramTables
import Flowtract.Translate.Replaces
import Flowtract.Translate.Spans
import Flowtract.Translate.Aside
import Flowtract.Translate.Added
import Flowtract.Translate.ColumnsRead
import Flowtract.Translate.NamesColumns

/-!
# Flowtract.Words.Parts.Discharged — words for what is proved of a delivered translation as a whole

Branches (`step_branches_run`), tables that a program makes (`step_hands`), replaced partitions (`step_replaces`, `step_renews`), the time span of a batch (`step_spans`) and tables written beside
the pipeline (`step_aside`). Written after reading each definition.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

reading_phrase diKeepsOut (W : List String) (s : Stage) : "処理{s}のどの文も、{W}の名前を読まないか、その名前のテーブルを作るかどうか" := s.keepsOut W
reading_phrase diBesideNames (d : Translate.Delivered) (w : String) : "{d}の証明目標で、テーブル{w}を指す名前の並び" note "写しと、読み取りごとの名前、文が作る版の名前も含む。" := d.besideNames w
reading_phrase diSpanNodes (p : TimePart) (H B N : String) : "大きさ{p}のバッチの、任意の時間{H}、始まり{B}、終わり{N}を作る 3 つの文" := Translate.spanNodes p H B N
reading_phrase diSpanned (s : List String) (B N : String) : "{s}の中で、バッチの始まりの変数を持つのは{B}だけで、終わりの変数を持つのは{N}だけである" := Translate.Spanned s B N
reading_phrase diIsStart (p : TimePart) (t : Int) : "{t}は、UTC での{p}の区切りの時刻である" note "0001 年から 9998 年の終わりまで。" := Batch.IsStart p t
reading_noun diSwapping : "分割の置き換えに使うもの" note "対象、新しい行のテーブル、分割の配列の変数、分割の列の位置と分け方、消す条件に利用者の条件が加わったか。" := Tree.Swapping
reading_phrase diReplaces (s : Tree.Swapping) (X : Env) (E : String → Option Bool) (S : Tree.Meaning → Tree.Tables) (st : Tree.State) (cs : List (Tree.Meaning × Tree.Command)) (fin : Tree.State) :
    "状態{st}から{cs}を実行した後の{fin}では、{s}の対象の行のうち、新しい行のどれかと分割の同じ行だけが消え、新しい行がすべて入っている（環境：{X}、前からあるか：{E}、前の内容：{S}）"
    note "消す条件に利用者の条件が加わっていなければ、そのような行はすべて消える。" := s.Replaces X E S st cs fin
reading_noun diReplacing : "分割を置き換える更新の宣言" note "分割の列、分け方、消す条件に利用者の条件が加わったか、分割が利用者の挙げたものか。" := Translate.Replacing
reading_phrase diReplacingField (q : Translate.Replacing) : "{q}の分割の列の名前" := q.field
reading_phrase diReplacingSlicing (q : Translate.Replacing) : "{q}の分け方（読めなければ値なし）" := q.slicing
reading_phrase diReplacingNarrowed (q : Translate.Replacing) : "{q}では、消す条件に利用者の条件が加わっているかどうか" := q.narrowed
reading_phrase diReplacingListed (q : Translate.Replacing) : "{q}では、置き換える分割が、利用者の挙げたものかどうか" := q.listed
reading_phrase diSwapped (n : Adapter.RawNode) : "{n}の宣言する、分割を置き換える更新（ほかの更新では値なし）" := n.swapped
reading_phrase diSwapOf (t : String) (ns : List String) (q : Translate.Replacing) (cs : List Tree.Command) :
    "{cs}から見つけた、対象{t}（列の名前：{ns}）の、{q}のとおりの置き換えに使うもの（見つからなければ値なし）" := Translate.swapOf t ns q cs
reading_noun diSlicing : "列の値から分割を決める仕方" := Tree.Slicing
reading_phrase diPlaceOf (ns : List String) (c : String) : "{ns}の中での、列{c}の位置（無ければ値なし）" note "大文字と小文字は区別しない。" := Translate.placeOf ns c
reading_phrase diRelisted (t : String) (k : Nat) (g : Tree.Slicing) (X : Env) (E : String → Option Bool) (S : Tree.Meaning → Tree.Tables) (st : Tree.State) (cs : List (Tree.Meaning × Tree.Command)) (fin : Tree.State) :
    "状態{st}から{cs}を実行して{fin}で終わるまでに、対象{t}を変える MERGE があり、それは、位置{k}の列から{g}で決まる分割が一覧にある行だけを消し、ソースの行をすべて加える（環境：{X}、前からあるか：{E}、前の内容：{S}）"
    note "一覧が問い合わせであるときなど、一覧の値を読めない書き方では、どの行が消えるかを述べない。" := Tree.Relisted t k g X E S st cs fin
reading_phrase diHanded (T : Tree.Tables) (ps : List (String × List Tree.Fed)) (rows : List (List Value)) :
    "{rows}は、{ps}の挙げるテーブルごとに、{T}でのそのすべての行から 1 行ずつ作ったものを、つなげたものである" := Tree.HandedRows T ps rows
reading_noun diInputColumn : "契約の入力の列" note "名前、型、値を取るテーブル、その列。" := Translate.InputColumn
reading_noun diFed : "渡る値の出どころ" note "テーブルの列の値か、定数。" := Tree.Fed
reading_phrase diFedAt (i : Nat) : "位置{i}の列の値そのもの" := Tree.Fed.at i
reading_phrase diTakenFrom (t : Schema.Table) (c : Translate.InputColumn) : "契約の入力の列{c}が、テーブル{t}から受け取る値の出どころ（無ければ値なし）" := Translate.takenFrom t c
reading_phrase diColumnPlace (t : Schema.Table) (c : String) : "テーブル{t}の宣言での、列{c}の位置（ちょうど 1 つに決まらなければ値なし）" := Translate.columnPlace t c
reading_phrase diAlong (E : String → Option Bool) (S : Tree.Meaning → Tree.Tables) (G : Tree.Meaning → Tree.Perish) (last : Tree.Perish) (rs : List (Tree.Control.Flow (Tree.Reading Tree.Part))) (o : Tree.Control.Out Tree.State) :
    "スクリプトの並び{rs}を分岐に沿って、読んだとおりに実行した結果は、{o}でありうる（前からあるか：{E}、前の内容：{S}、文と条件の始まる前に消えていてよい行：{G}、最後の文の後に消えていてよい行：{last}）" := Translate.AlongBranches E S G last rs o
reading_phrase diOneQuery (snap : Bool) (desk : String → Translate.Desk) (ts : List Schema.Table) (moved : List String) (n : Adapter.RawNode) (sql : String) (s : Tree.Stage) :
    "処理{s}は、{n}の送る 1 つの問い合わせだけから来る（SQL：{sql}、見えるテーブル：{ts}、後の内容へ替えた名前：{moved}、読み方：{desk}、写し取ったビューか：{snap}）" := Translate.OneQuery snap desk ts moved n sql s
reading_phrase diScriptVar (n : String) : "{n}がスクリプトの変数を指す名前かどうか" := Translate.isScriptVar n
reading_phrase diAddedWarning (n : String) : "ノード{n}に、行を変える文を書き加えうるという警告" := Translate.addedWarning n
reading_phrase diCopyWarning (n : String) : "ノード{n}のスクリプトが、テーブルの写しで働きうるという警告" := Translate.copyWarning n
reading_phrase diSplitWarning (n : String) : "ノード{n}の書かれた 1 つの文を、いくつもの問い合わせとして読んだという警告" := Translate.splitWarning n
reading_phrase diAloneWarning (n w : String) : "ノード{n}の文が、ほかの誰も同時に書かないと仮定したテーブル{w}を書くという警告" := Translate.aloneWarning n w
reading_phrase diBesideOf (n : Adapter.RawNode) (ts : List Schema.Table) : "ノード{n}の文が書くほかのテーブルのうち、前からあるものの名前（見えるテーブル：{ts}）" := Translate.besideOf n ts
reading_names Flowtract.Translate.step_alone_named : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか"
reading_phrase diHeldWarning (n w : String) : "ノード{n}が、テーブル{w}の実行の前の内容を読むという警告" := Translate.heldWarning n w
reading_phrase diJobsWarning (n : String) : "ノード{n}が、文をいくつものジョブに分けて送りうるという警告" := Translate.jobsWarning n
reading_phrase diViewsFault (done : List Translate.Done) : "前のノードのビューが読むテーブルを書くノードが{done}にあるために、変換を断る理由" := Translate.viewsFault? done
reading_phrase diLoses (n : Adapter.RawNode) (ts : List Schema.Table) : "{n}の作るテーブルか、{ts}のどれかの行が、期限で消えるかどうか" := Translate.loses n ts

reading_phrase diDueOf (ages : List Schema.Table) (n : Adapter.RawNode) (ts : List Schema.Table) (fs : List String) :
    "{n}と、期限つきの宣言{ages}と、見えるテーブル{ts}と、文が分割の期限を設定したテーブル{fs}とから決まる、文を加える理由" note "期限で消える行と、ほかの者も書くテーブルと、宣言されたキー。" := Translate.dueOf ages n ts fs
reading_phrase diExtended (D : Tree.Due) (cs all : List Tree.Command) : "{all}は、{cs}のどの文も、その順に 1 回ずつ含み、そのほかには、{D}によって加える、決まった種類の文だけを含む"
    note "加える文は、期限で消えうる行の削除、ほかの要素も書くテーブルの写し、キーの確認の 3 種類。文が読むか変えるテーブルを、写しか、行の欠けうるものに替えたものも、その文に数える。" := Tree.Extended D cs all
reading_phrase diAsserted (k : Nat) (cs all : List Tree.Command) : "{all}は、{cs}の前に{k}個、後にいくつかの、確認の文（ASSERT）だけを加えたものである" := Tree.Asserted k cs all
reading_phrase diColumnNames (s : Tree.Scope) (n : String) : "{s}で見えるテーブル{n}の、列の名前の並び" note "見えなければ「なし」。" := s.columnNames n
reading_phrase diColumnsAfter (n : String) (now : Option (List String)) (cs : List Tree.Command) : "列の名前が{now}であるテーブル{n}の、{cs}の後の、列の名前の並び" note "無ければ「なし」。" := Tree.columnsAfter n now cs
reading_phrase diNoSaved (n : String) : "{n}は、ROLLBACK のために行を控えるテーブルの名前でない" := Tree.NoSaved n
reading_phrase diNamesColumns (w : Translate.Script) (ns : List Tree.Node) (s : Tree.Scope) : "{ns}のうち{w}の対象の最後の版を作るものの列の名前が、{s}で見える対象の列の名前と、順序まで同じかどうか"
    note "対象が見えなければ、そのとおりとする。" := w.namesColumns ns s

reading_names Flowtract.Translate.script_names_columns : "x" => "変換の結果"
reading_names Flowtract.Translate.step_aside : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか"
reading_names Flowtract.Translate.step_aside_told : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか"
reading_names Flowtract.Translate.step_scope_columns : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか"
reading_names Flowtract.Translate.step_spans : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか"
reading_names Flowtract.Translate.step_hands : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか"
reading_names Flowtract.Translate.step_renews : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか"
reading_names Flowtract.Translate.step_replaces : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか"
reading_phrase dcMoments (d : Translate.Delivered) (con : List GoogleSql.Core.Contract) (p : String → GoogleSql.Core.Branch) (raw : Adapter.RawNode) (tables : List Schema.Table) {U : Type} (H : String → Translate.FullTables U) (T : Nat → Translate.FullTables U) :
    "時点ごとのテーブルの内容{T}が、契約{con}の下で、変換{d}の{raw}の文の見つけうるものであり、文から見えるテーブルが{tables}、パイプラインの文ごとの内容が{H}、テーブルの有無が{p}であること"
  note "どの時点の内容も宣言のとおりで、前後の文が書くほかのテーブルは、そのノードの文の間、ほかの者に変えられない。読むだけの入力は、時点ごとに違ってよい。" := Translate.Delivered.Moments d con p raw tables H T
reading_phrase dcOnePerStatement {β : Type} (cs : List GoogleSql.Tree.Command) (T : Nat → β) : "{cs}のどれもが、書かれた文の 1 つであるか、{T}がどの時点でも同じであること" := Translate.OnePerStatement cs T
reading_phrase dcLossPlaces (ages : List Schema.Table) (raw : Adapter.RawNode) (fades : List String) (update : Bool) (cmds all : List Tree.Command) (known : Prop) (L : String → Prop) (ks : List Nat) :
    "{ks}が、読んだ文{cmds}の、並び{all}の中の番号であり、{L}が、行が期限で消えうるテーブルであること（ノード：{raw}、期限つきの宣言：{ages}、文が期限を与えるテーブル：{fades}、前の内容を持ち越すか：{update}、写しで働かないこと：{known}）"
  note "番号は、文ごとに 1 つあり、順に増える。写しで働かないなら、文が書き、設定か文か宣言が期限を与えるテーブルは、どれも消えうるものに入る。ただし、前の内容を持ち越すノードと、操作でないノードでは、自分のテーブルだけを言う。" := Translate.LossPlaces ages raw fades update cmds all known L ks
reading_phrase dcLapsing (L : String → Prop) (ks : List Nat) (names : List String) (all cmds : List Tree.Command) (W : String → GoogleSql.Core.World) (M : String → Tree.Meaning) (G : Tree.Meaning → Tree.Perish) (last : Tree.Perish) :
    "{G}が{cmds}の文の始まる前に許す行と、{last}が最後の文の後に許す行は、期限を過ぎて消えうるものである（消えうるテーブル：{L}、文の番号：{ks}、名前：{names}、並び：{all}、世界：{W}、意味：{M}）"
  note "変数の値は、消えない。並びが 2 つの文の間にそのテーブルの行を消す所があれば、その時点で期限を過ぎたと言える行に限る。" := Translate.Lapsing L ks names all cmds W M G last
reading_names Flowtract.Translate.step_branches_run : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか"
reading_names Flowtract.Verify.verified_branches : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか"
reading_names Flowtract.GoogleSql.Tree.Parts.exactly_does : "α" => "文の名前", "R" => "書かれた内容", "E" => "前からあるか", "S" => "前の内容", "G" => "消えていてよい行"

end Flowtract.Words
