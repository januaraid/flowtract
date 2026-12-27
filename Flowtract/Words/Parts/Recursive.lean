import Flowtract.Words.Trees
import Flowtract.GoogleSql.Tree.Convert

/-!
# Flowtract.Words.Parts.Recursive — words for queries that read their own rows (WITH RECURSIVE)
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

reading_phrase recScan (h : Tree.Head) (b st : List (Tree.Scan × List Tree.Col)) :
    "{h}を渡す、問い合わせ{b}の行から始め、新しい行が無くなるまで問い合わせ{st}を繰り返す再帰の走査"
  note "WITH RECURSIVE。各回は、直前の回で得た行だけを、作業テーブルとして読む。結果は、すべての回の行を集めたもの（UNION ALL）。" := Tree.Scan.recursive h b st
reading_phrase recRef (h : Tree.Head) : "{h}を渡す、再帰の作業テーブルの走査" note "作業テーブルは、直前の回で得た行。" := Tree.Scan.recursiveRef h
reading_phrase recCtxBind (x : Tree.Ctx) (rows : List (List Value)) : "{x}に、行が{rows}である再帰の作業テーブルを加えた場所" := Tree.Ctx.bind x rows
reading_phrase recDeclsBind (D : Tree.Decls) (ts : List SqlType) : "{D}に、列の型が{ts}である再帰の作業テーブルを加えた宣言" := Tree.Decls.bind D ts
reading_phrase recDeclsInner (D : Tree.Decls) : "{D}が、再帰の繰り返す部分の中のものかどうか" := D.inner
reading_phrase recRounds (M : Tree.Meaning) (x : Tree.Ctx) (o : Tree.Asn) (st : List (Tree.Scan × List Tree.Col)) (f : Nat) (seen new : List (List Value))
    (r : Except Core.Err (List (List Value))) :
    "{M}と{x}のもとで、外側の行が{o}のとき、それまでの行が{seen}、直前の回の行が{new}で、残りが{f}回の再帰の繰り返し{st}の結果として{r}が許される"
  note "新しい行が無ければ終わる。残りが 2 回以下で新しい行があれば、終わらないというエラーが許される。" := Tree.Rounds.Ev M x o st f seen new r

end Flowtract.Words
