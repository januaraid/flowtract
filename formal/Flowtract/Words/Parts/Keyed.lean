import Flowtract.Words.Parts.Added
import Flowtract.Words.Parts.TreeParts
import Flowtract.Words.Parts.Before
import Flowtract.GoogleSql.Tree.KeyedSet
import Flowtract.GoogleSql.Tree.KeyedPivot
import Flowtract.GoogleSql.Tree.KeyedWindows
import Flowtract.GoogleSql.Tree.KeyedOnce
import Flowtract.GoogleSql.Tree.GroupingMean
import Flowtract.Translate.AnswerSays

/-! # Flowtract.Words.Parts.Keyed — words for groups of equal values that are not the same, and for what an answer says -/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core

namespace Flowtract.Words

/-! ## Groups of equal values -/

reading_phrase eqvKeysOwn (D : Tree.Decls) : "{D}で、組を表す文字列の関数と ANY_VALUE に、契約が無い" := Tree.Decls.KeysOwn D
reading_phrase eqvFlagsOwn (D : Tree.Decls) : "{D}で、INTERSECT と EXCEPT の書き方が足す集約関数に、契約が無い" := Tree.Decls.FlagsOwn D
reading_phrase eqvTotalsOwn (D : Tree.Decls) : "{D}で、総計の行を残すかどうかの条件が使う関数に、契約が無い" := Tree.Decls.TotalsOwn D
reading_phrase eqvKeyGroups (M : Tree.Meaning) (x : Tree.Ctx) (o : Tree.Asn) (ks : List (Tree.Col × Tree.Expr)) (as : List (Tree.Col × Tree.Agg)) (l : List Tree.Asn) (r : Except Err (List Tree.Asn)) :
    "{M}と{x}のもとで、外側の行が{o}のとき、行{l}を、キー{ks}の値の等しさでまとめ、集約{as}を計算した結果として{r}が許される"
  note "組ごとに 1 行。キーの列には、その組のどれかの行の値が入り、どの行の値も許す。" := Tree.KeyGroups.Ev M x o ks as l r
reading_phrase eqvSetGroups (M : Tree.Meaning) (x : Tree.Ctx) (o : Tree.Asn) (h : Tree.Head) (k : String) (is : List (Tree.Scan × List Tree.Col)) (r : Except Err (List Tree.Asn)) :
    "{M}と{x}のもとで、外側の行が{o}のとき、入力{is}の集合演算{k}で{h}を渡すものに、値の等しさで述べた結果として{r}が許される"
  note "等しい行の組ごとに 1 行。列ごとに、その組のどれかの行の値が入り、どの行の値も許す。" := Tree.SetGroups.Ev M x o h k is r
reading_phrase eqvPivotGroups (M : Tree.Meaning) (x : Tree.Ctx) (o : Tree.Asn) (h : Tree.Head) (i : Tree.Scan) (ks : List (Tree.Col × Tree.Expr)) (as : List Tree.Agg) (t : Tree.Expr) (vs : List Tree.Expr)
    (cs : List (Tree.Col × Int × Int)) (r : Except Err (List Tree.Asn)) :
    "{M}と{x}のもとで、外側の行が{o}のとき、{i}の行の PIVOT（キー：{ks}、集約：{as}、FOR の式：{t}、IN の値：{vs}、作る列：{cs}）で{h}を渡すものに、値の等しさで述べた結果として{r}が許される" :=
  Tree.PivotGroups.Ev M x o h i ks as t vs cs r
reading_phrase eqvWindows (M : Tree.Meaning) (x : Tree.Ctx) (o : Tree.Asn) (h : Tree.Head) (i : Tree.Scan) (gs : List Tree.WinGroup) (r : Except Err (List Tree.Asn)) :
    "{M}と{x}のもとで、外側の行が{o}のとき、{i}の行の上の窓関数{gs}で{h}を渡すものに、値の等しさで区画に分けた結果として{r}が許される"
  note "組を表す文字列に置き換える区画の列に、どの行も値を持つ場合だけを述べる。" := Tree.Windows.Ev M x o h i gs r
reading_phrase eqvGroupingSets (M : Tree.Meaning) (x : Tree.Ctx) (o : Tree.Asn) (h : Tree.Head) (i : Tree.Scan) (ks : List (Tree.Col × Tree.Expr)) (as : List (Tree.Col × Tree.Agg)) (ss : List Tree.GroupingSet)
    (cs : List (Tree.Col × Tree.Col)) (r : Except Err (List Tree.Asn)) :
    "{M}と{x}のもとで、外側の行が{o}のとき、{i}の行のキー{ks}の集計{as}を、項目{ss}が表す集合ごとに行って{h}を渡すもの（GROUPING の列：{cs}）に、結果として{r}が許される"
  note "入力は 1 度だけ計算し、同じ行を、集合ごとにまとめる。" := Tree.GroupingSets.Ev M x o h i ks as ss cs r
reading_phrase eqvPasses (M : Tree.Meaning) (x : Tree.Ctx) (o : Tree.Asn) (h : Tree.Head) (s : Tree.Scan) (r : Except Err (List Tree.Asn)) :
    "{M}と{x}のもとで、外側の行が{o}のとき、まとめた結果{r}から{h}を渡したものが、どれも{s}に許される"
  note "結果がエラーなら、そのエラーが許されること。" := Tree.Scan.Passes M x o h s r

/-! ## What an answer says -/

reading_phrase eqvAnswerSays (v : Option (Tree.Fn → Bool)) (b : String → List Nat) (sql : String) (m : Proto.Msg) (q : Tree.Stmt) :
    "解析器の答え{m}が、公式の名前で、SQL：{sql}の意味する問い合わせ{q}を言う（値の意味を持たない列：{b}、同じ引数に違う値を返しうる関数：{v}）"
  note "答えの言わない部分（組を表す文字列でまとめる走査など）は、読み取りの定義が、答えの言う部分から作るものであることを求める。" := Tree.AnswerSays v b sql m q
reading_phrase eqvAnswerFor (v : Option (Tree.Fn → Bool)) (b : String → List Nat) (ds : Proto.Descriptors) (rs : List Translate.Response) (cs : List Translate.ContractDecl) (ts : List Schema.Table) (n sql : String) (q : Tree.Stmt) :
    "{rs}の中の、ノード{n}の SQL：{sql}への答えが、公式の名前で、問い合わせ{q}を言う（型の表：{ds}、知らせた表：{ts}、契約：{cs}、値の意味を持たない列：{b}、同じ引数に違う値を返しうる関数：{v}）" :=
  Translate.AnswerFor v b ds rs cs ts n sql q
reading_phrase eqvAsked (sha : ByteArray → String) (i : Translate.StepInput) (n : String) (ts : List Schema.Table) (b : String → List Nat) :
    "{i}について、ハッシュ関数{sha}のもとで、変換がノード{n}の文を解析器に尋ねるとき、表{ts}を知らせ、答えを読むとき、列{b}を値の意味を持たないものとする" := Translate.Asked sha i n ts b
reading_phrase eqvVaries (e : Tree.Env) : "{e}のもとで、同じ引数に違う値を返しうる関数" := e.varies

end Flowtract.Words
