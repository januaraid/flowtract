import Flowtract.Words.Parts.ScriptVariables
import Flowtract.Words.Parts.ScriptItems
import Flowtract.Translate.Rollback
import Flowtract.GoogleSql.Tree.Script.Ended
import Flowtract.GoogleSql.Tree.Script.Aim
import Flowtract.GoogleSql.Tree.Script.Fields

/-!
# Flowtract.Words.Parts.Rewrites — words for what a script becomes when its statements are written as other ones

Each entry was written after reading its definition.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

/-! ## ROLLBACK (`GoogleSql.Tree.Script.Undone`) -/

reading_noun rwSaved : "ROLLBACK で元に戻すテーブル" note "テーブルとその列、一時テーブルかどうか、トランザクションの始まりの時の行を控えるテーブルの名前。" := Tree.Saved
reading_phrase rwSavedTarget (s : Tree.Saved) : "{s}の、元のテーブル" := s.target
reading_phrase rwSavedKept (s : Tree.Saved) : "{s}の、行を控えるテーブルの名前" := s.kept
reading_phrase rwOfVariable (n : String) : "{n}が、変数の値を持つテーブルの名前かどうか" note "`@` で始まる。条件の値も、このようなテーブルに持つ。" := Tree.ofVariable n
reading_phrase rwHolds (T : Tree.Tables) (t : Tree.Target) (K : List (List Value)) : "内容が{T}のとき、テーブル{t}を読むと、行の並び{K}になりうる" := t.Holds T K
reading_phrase rwPlain (it : Tree.Script.Item) : "{it}が、トランザクションの始まりでも終わりでもない" := Translate.Plain it
reading_phrase rwUndoing (s : Tree.Scope) : "{s}の、いまのトランザクションの ROLLBACK が元に戻すテーブル（そのようなトランザクションの中でなければ値なし）" := s.undoing
reading_phrase rwTransaction (b : Bool) (u : Option (List String)) :
    "トランザクションの始まりか終わりという種類（始まりか：{b}、ROLLBACK が元に戻すテーブル：{u}）" note "COMMIT で終わるトランザクションでは、元に戻すテーブルは値なし。" := Tree.ItemKind.transaction b u

reading_names Flowtract.Translate.WrittenItems.rollback : "t" => "読み取りの環境", "j" => "ジョブの番号", "k" => "文の番号", "s" => "見えるもの", "pre" => "ROLLBACKより前の文",
  "rest" => "ROLLBACKより後の文", "e" => "ROLLBACKの文", "u" => "名前の一覧", "ws" => "読んだ文の全部", "E" => "前からあるか", "S" => "前の内容", "st" => "最初の状態", "st'" => "最後の状態",
  "p" => "BEGINより前の文", "a" => "BEGINの文", "q" => "トランザクションの中の文", "ts" => "復元する名前", "ss" => "復元するテーブル", "before" => "BEGINより前の並び",
  "inside" => "トランザクションの並び", "after" => "ROLLBACKより後の並び", "st0" => "BEGINの時の状態", "st1" => "ROLLBACKの後の状態", "it" => "中の文", "x" => "戻すテーブル", "w" => "控えの文",
  "K" => "行の並び", "n" => "テーブル名"

/-! ## CALL of a procedure of the script (`GoogleSql.Tree.Script.Items`) -/

reading_noun rwProcCall : "スクリプトが作った手続きの呼び出し" := Tree.ProcCall
reading_phrase rwCallPieces (q : String) (st : Tree.Cutting) (c : Tree.ProcCall) :
    "スクリプト{q}の手続きの呼び出し{c}の始まりを、引数を変数として宣言する文に書き直した結果（呼び出しの前の状態：{st}）" := Tree.callPieces q st c
reading_phrase rwKnown (st : Tree.Cutting) : "{st}で宣言されている変数" := st.known
reading_phrase rwHides (st : Tree.Cutting) : "{st}で、文に見えない変数の名前" note "手続きの本体では、呼び出し側の変数。Flowtract が条件のために作った変数は入らない。" := st.hides
reading_phrase rwIsOwn (n : String) : "{n}が、Flowtract が作る変数か一時テーブルの名前（それを途中に含む名前も）かどうか" := Tree.Dynamic.isOwn n

reading_names Flowtract.GoogleSql.Tree.visible_seen : "s" => "見えるもの", "names" => "隠した名前", "n" => "テーブル名", "t" => "型", "v" => "変数"
reading_names Flowtract.GoogleSql.Tree.call_hides : "sql" => "スクリプト", "st" => "呼び出しの前の状態", "c" => "呼び出し", "r" => "書き直した結果", "n" => "変数の名前"

reading_phrase rwBackPieces (q : String) (st : Tree.Cutting) (c : Tree.ProcCall) :
    "スクリプト{q}の手続きの呼び出し{c}の終わりを、結果を変数に入れる文に書き直した結果（呼び出しの終わりの前の状態：{st}）" := Tree.backPieces q st c
reading_phrase rwFrames (st : Tree.Cutting) : "{st}で、終わっていない手続きの呼び出しごとの、呼び出しの前の状態" := st.frames
reading_phrase rwCloses (c : Tree.Cut) : "{c}で終わるブロックが宣言した変数（ブロックの終わりでなければ値なし）" := c.closes
reading_phrase rwUnseen (n : String) (its : List Tree.Script.Item) : "文の並び{its}の、変数{n}を再び宣言する文までの、何かを読むどの文でも、その変数は、見えなくする変数に入っている" := Tree.Unseen n its
reading_phrase rwGone (st : Tree.Cutting) (n : String) : "{st}で、変数{n}は終わっていて、まだ再び宣言されていない" := st.Gone n
reading_phrase rwRespelled (w : Tree.Around) (n : String) (p : Nat) :
    "{w}で、位置{p}の呼び出しの名前{n}と同じ手続きを指しうるのに、書き方の違う名前で前に作った手続きの名前（無ければ値なし）" := w.respelled? n p
reading_phrase rwSameProcedure (a b : String) : "名前{a}と{b}が、同じ手続きを指しうるかどうか"
  note "大文字と小文字は区別しない。データセットの無い名前は、最後の部分が同じ、どの名前とも同じでありうる。" := Tree.sameProcedure a b
reading_phrase rwProcedures (w : Tree.Around) : "{w}で、スクリプトが作る手続き" := w.procedures
reading_phrase rwCallStart (w : Tree.Around) : "{w}で、いま本体を読んでいる、いちばん外側の呼び出しの始まり（手続きの外なら値なし）" := w.call
reading_phrase rwProcedureStart (q : Tree.Procedure) : "{q}を作る文の始まり" := q.start
reading_phrase rwProcedureName (q : Tree.Procedure) : "{q}の名前" := q.name

reading_names Flowtract.GoogleSql.Tree.ended_hidden : "served" => "契約の宣言", "w" => "ジョブの文字列", "sql" => "スクリプト", "loops" => "繰り返しの有無", "st" => "始まりの状態",
  "pos" => "位置", "xs" => "残りの文字", "pre" => "前の部分", "post" => "後ろの部分", "c" => "ブロックの終わり", "names" => "宣言した変数", "n" => "変数の名前", "its" => "作った文",
  "its1" => "前の文", "its2" => "後ろの文", "st'" => "終わった後の状態", "pos'" => "後ろの位置", "xs'" => "後ろの文字"
reading_noun rwProcParam : "手続きの引数の宣言" := Tree.ProcParam
reading_noun rwPiece : "スクリプトから書き直した文" := Tree.Piece
reading_phrase rwQuotedName (n : String) : "名前{n}を逆引用符で囲んだ結果" note "囲めない文字があれば断る。" := Tree.quotedName n
reading_phrase rwParams (c : Tree.ProcCall) : "{c}の、手続きの引数" := c.params
reading_phrase rwCallNames (c : Tree.ProcCall) : "{c}の、手続きの引数と、本体が宣言する変数の名前" := c.names
reading_phrase rwParamName (p : Tree.ProcParam) : "引数{p}の名前" := p.name
reading_phrase rwKeptName (d i : Nat) : "深さ{d}の呼び出しで、{i}番の変数の値を取っておく変数の名前" note "Flowtract が作る名前で、スクリプトには書けない。" := Tree.keptName d i
reading_phrase rwPieceKind (p : Tree.Piece) : "{p}の種類" := p.kind
reading_phrase rwPieceSql (p : Tree.Piece) : "{p}の、解析器に渡す SQL" := p.sql
reading_names Flowtract.GoogleSql.Tree.call_restores : "sql" => "スクリプト", "st" => "呼び出しの前の状態", "st'" => "呼び出しの終わりの前の状態",
  "c" => "呼び出し", "r" => "始まりの結果", "r'" => "終わりの結果", "n" => "変数の名前", "i" => "番号", "q" => "引用した名前", "p" => "書いた文"
reading_names Flowtract.GoogleSql.Tree.call_hidden : "served" => "契約の宣言", "w" => "ジョブの文字列", "sql" => "スクリプト", "loops" => "繰り返しの有無", "st" => "呼び出しの終わりの前の状態",
  "pos" => "位置", "xs" => "残りの文字", "gate" => "条件", "c" => "呼び出し", "span" => "呼び出しの文の場所", "cs" => "後ろの部分", "its" => "作った文", "js" => "呼び出しの終わりの文",
  "rest" => "後ろの文", "st'" => "終わった後の状態", "known" => "呼び出しの前の変数", "n" => "変数の名前"
reading_names Flowtract.GoogleSql.Tree.respelled_none : "w" => "周り", "name" => "呼び出しの名前", "start" => "呼び出しの始まり", "q" => "手続き"
reading_names Flowtract.Translate.Written.job : "t" => "読み取りの環境", "j" => "最初のジョブの番号", "s" => "見えるもの", "texts" => "ジョブの文字列の並び", "ws" => "読んだ文の全部",
  "i" => "並びの中の番号", "text" => "ジョブの文字列", "r" => "解析の要求", "m" => "解析器の答え", "its" => "ジョブの文", "s0" => "ジョブの前の範囲", "vs" => "ジョブの読んだ文",
  "before" => "前のジョブの文", "after" => "後のジョブの文"
reading_names Flowtract.Translate.truths_declared : "D" => "宣言", "cs" => "契約の並び", "w" => "世界", "n" => "ノードの名前"

/-! ## The body of a function that calls others (`GoogleSql.Tree.Script.Inner`) -/

reading_noun rwCallSite : "残した呼び出しと、呼ばれる関数の本体" := Tree.CallSite
reading_phrase rwFuns (s : Tree.Scope) : "{s}から呼べる、スクリプトの関数" := s.funs
reading_phrase rwWithCalls (env : Tree.Env) (s : Tree.Scope) (m : Proto.Msg) : "解析器の答え{m}の、{s}の関数の呼び出しと変数の読み取りを、呼び出しのまま残したものと、残した呼び出しの本体（読むときに尋ねること：{env}）" :=
  s.withCalls env m
reading_phrase rwPlaced (s : Tree.Scope) (sql : String) (m : Proto.Msg) : "SQL {sql}の解析器の答え{m}の、タイムゾーンによりうる定数を、書かれた文字列に直したもの（文の前に見えるもの：{s}）" := s.placed sql m
reading_phrase rwAsking (env : Tree.Env) : "{env}に、変数と、残した呼び出しを加えたもの" := env.withVariables
reading_phrase rwItemSql (it : Tree.Script.Item) : "{it}の、解析器に渡す SQL" := it.sql
reading_phrase rwFunctionBody (m : Proto.Msg) : "関数を作る文の答え{m}の中の、本体の式（関数を作る文でなければ値なし）" := Tree.functionBody? m
reading_phrase rwHandsOver (f : Tree.ScopeFun) : "{f}の本体が、名前の付いた相手 1 つを、すべての引数で、書かれた順に呼び出すだけのものかどうか" := f.handsOver
reading_phrase rwCodeBody (c : String × Int) (ns : List String) (ts : List Tree.Ty) (r : Tree.Ty) : "名前と番号が{c}の相手を、引数{ns}（型：{ts}）で呼び出す式（結果の型：{r}）" := Tree.codeBody c ns ts r
reading_phrase rwFollows (env kenv : Tree.Env) (f : Tree.ScopeFun) (b : Proto.Msg) (cs : List Tree.CallSite) :
    "{f}の、中の呼び出し{cs}を呼ばれる関数の本体に置き換えた後の本体に、書かれた本体{b}に許される結果が、どれも許される（読むときに尋ねること：{env}、書かれた本体では：{kenv}）"
  note "呼び出しは、引数を計算してから、その値の上で、呼ばれる関数の本体を計算する。本体が読めない関数については、何も述べない。" := f.Follows env kenv b cs

reading_names Flowtract.GoogleSql.Tree.gated_holds : "env" => "読み取りの環境", "s" => "見えるもの", "it" => "文", "m" => "解析器の答え", "x" => "読んだ結果"
reading_names Flowtract.GoogleSql.Tree.item_inner : "env" => "読み取りの環境", "s" => "見えるもの", "it" => "文", "m" => "解析器の答え", "x" => "読んだ結果", "f" => "関数", "kept" => "書かれた本体", "call" => "契約の相手"

/-! ## The statements written for conditions (`GoogleSql.Tree.Script.Aim`) -/

reading_noun rwAim : "Flowtract が書いた文の役目" note "条件を確かめる ASSERT、RAISE のための失敗、条件の値か、その否定を変数に入れる文、条件の下で変数に値を入れる文のどれか。" := Tree.Aim
reading_phrase rwItemAim (it : Tree.Script.Item) : "{it}の役目（書かれた文なら値なし）" := it.aim
reading_phrase rwItemGuesses (it : Tree.Script.Item) : "{it}が、Flowtract が計算したことを確かめる ASSERT を書く所のものかどうか" := it.guesses
reading_phrase rwTold (b : Bool) (r : Tree.RawStmt) : "文{r}から、自作の文でないときの説明を除いたもの（Flowtract が書いた文か：{b}）"
  note "除くのは、ASSERT の説明だけ。文のすることは変わらない。" := r.told b
reading_phrase rwNamed (f : String → Option String) (a : Tree.Aim) : "{a}の中の変数の名前を、{f}でテーブルの名前に直したもの（直せなければ値なし）" := a.named f
reading_phrase rwAimedAt (a : Tree.Aim) (o : Tree.Original) : "{o}が{a}のとおりの形なら、その中の条件の式（違う形なら値なし）" := o.aimed a
reading_phrase rwAimNames (a : Tree.Aim) : "{a}の中の変数" := a.names
reading_phrase rwTruths (M : Tree.Meaning) : "{M}で、IS TRUE と NOT が GoogleSQL の意味を持つ" := Tree.Truths M
reading_phrase rwWants (M : Tree.Meaning) (τ : Tree.VarTypes) (T : Tree.Tables) (st : Tree.State) (f : String → Bool) (a : Tree.Aim) (c : Tree.Expr) (r : Option (Option Bool)) :
    "{st}で条件の式{c}を計算し、条件の変数の値が{f}のとき、{a}の文は、結果{r}を許さなければならない（関数の意味：{M}、変数の型：{τ}、前の内容：{T}）"
  note "結果は、値なしなら失敗、値なしの入った値なら、何も変えない成功、真偽の入った値なら、変数にそれを入れる成功。" := a.Wants M τ T st f c r
reading_phrase rwDoes (M : Tree.Meaning) (τ : Tree.VarTypes) (E : String → Option Bool) (T : Tree.Tables) (st : Tree.State) (o : Tree.Original) (r : Option (Option Bool)) :
    "{st}で{o}を実行した結果として、{r}が許される（関数の意味：{M}、変数の型：{τ}、前からあるか：{E}、前の内容：{T}）"
  note "結果は、値なしなら失敗、値なしの入った値なら、何も変えない成功、真偽の入った値なら、変数にそれを入れる成功。" := o.Does M τ E T st r
reading_phrase rwSettled (t : Tree.Ty) (v : Value) : "型{t}の変数の値{v}を、変数のテーブルに書き込んでも変わらない" := Tree.SettledValue t v
reading_phrase rwHeldAs (t : Tree.Ty) (v : Value) : "型{t}の変数の値{v}を、変数のテーブルに持つときの値" := Tree.heldAs t v

reading_names Flowtract.GoogleSql.Tree.item_aimed : "env" => "読み取りの環境", "s" => "見えるもの", "it" => "文", "m" => "解析器の答え", "x" => "読んだ結果", "a" => "役目",
  "o" => "変数の残る文", "ds" => "呼び出しの定義", "b" => "テーブル名の役目"
reading_names Flowtract.GoogleSql.Tree.Aim.permits : "M" => "関数の意味", "τ" => "変数の型", "E" => "前からあるか", "T" => "前の内容", "st" => "文の前の状態", "a" => "役目", "o" => "読んだ文",
  "c" => "条件の式", "f" => "条件の変数の値", "out" => "求める結果", "n" => "変数"
reading_names Flowtract.GoogleSql.Tree.when_open : "M" => "関数の意味", "τ" => "変数の型", "E" => "前からあるか", "T" => "前の内容", "st" => "文の前の状態", "f" => "条件の変数",
  "l" => "条件の変数の行", "w" => "条件の無い文", "res" => "結果"
reading_names Flowtract.GoogleSql.Tree.set_shut : "M" => "関数の意味", "τ" => "変数の型", "E" => "前からあるか", "T" => "前の内容", "st" => "文の前の状態", "f" => "条件の変数",
  "l" => "条件の変数の行", "a" => "条件の無い代入", "res" => "結果", "t" => "文の後の状態", "n" => "変数の名前"

/-! ## Several variables at once (`GoogleSql.Tree.Script.Fields`) -/

reading_noun rwHeld : "控えたテーブルの場所" note "問い合わせの結果を控えたテーブルの、1 つの列。" := Tree.Held
reading_phrase rwHeldTable (p : Tree.Held) : "{p}のテーブル" := p.table
reading_phrase rwHeldPlace (p : Tree.Held) : "{p}の列の番号（先頭が 0）" := p.k
reading_phrase rwHeldWidth (p : Tree.Held) : "{p}のテーブルの列の数" := p.width
reading_phrase rwInto (n : String) (p : Option Tree.Held) : "問い合わせのただ 1 つの行の値を変数{n}に入れる文という種類（読む場所：{p}、値なしなら元の問い合わせ）" := Tree.ItemKind.into n p
reading_phrase rwInside (q : Tree.Stmt) : "{q}が、かっこの中の問い合わせのただ 1 つの行の値を返すだけのものなら、かっこの中の走査（違う形なら値なし）" := q.inside?
reading_phrase rwPicks (q : Tree.Stmt) (p : Option Tree.Held) : "{q}が、かっこの中の問い合わせのただ 1 つの行の値を返すだけのもので、場所{p}があればそこだけを読むかどうか" := q.picks p

reading_names Flowtract.GoogleSql.Tree.fields_permits : "s" => "見えるもの", "q" => "元の問い合わせ", "p" => "直した問い合わせ", "M" => "関数の意味", "T" => "テーブルの中身", "vs" => "フィールドの値", "e" => "エラー"
reading_names Flowtract.GoogleSql.Tree.layered_permits : "cs" => "列の式", "g" => "元の走査の列", "M" => "関数の意味", "x" => "テーブルの中身", "o" => "外側の行", "vs" => "値の並び", "a" => "行", "e" => "エラー",
  "e'" => "分けた後のエラー", "c" => "列の組", "res" => "結果"
reading_names Flowtract.GoogleSql.Tree.item_into : "env" => "読み取りの環境", "s" => "見えるもの", "it" => "文", "m" => "解析器の答え", "r" => "読んだ結果", "n" => "変数の名前", "p" => "読む場所", "q" => "読んだ問い合わせ",
  "joined" => "結合する変数"
reading_names Flowtract.GoogleSql.Tree.picks_permits : "q" => "書いた文", "s" => "元の問い合わせの走査", "M" => "関数の意味", "T" => "テーブルの中身", "a" => "行", "b" => "後の行", "l" => "残りの行", "v" => "値", "e" => "エラー"
reading_names Flowtract.GoogleSql.Tree.held_permits : "q" => "書いた文", "p" => "読む場所", "rows" => "控えたテーブルの行", "M" => "関数の意味", "T" => "テーブルの中身", "r" => "行", "v" => "値", "j" => "列の番号"

end Flowtract.Words
