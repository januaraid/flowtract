import Flowtract.Words.Parts.Start
import Flowtract.Words.Parts.Knowable
import Flowtract.Translate.WordsRead

/-!
# Flowtract.Words.Parts.WordsRead — words for what the reading of words may not miss

Each entry was written after reading its definition.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

reading_phrase wrTypeText (t : SqlType) (ws : List Adapter.Word) : "語の並び{ws}が、型{t}を書いたものである" := Translate.TypeText t ws
reading_phrase wrWrittenText (t : Translate.WrittenType) (ws : List Adapter.Word) : "語の並び{ws}が、{t}を書いたものである" := Translate.WrittenText t ws
reading_phrase wrParamsText (ps : List (String × Translate.WrittenType)) (ws : List Adapter.Word) : "語の並び{ws}が、引数{ps}と、閉じる括弧を書いたものである" := Translate.ParamsText ps ws
reading_phrase wrReturnsText (t : Option Translate.WrittenType) (ws : List Adapter.Word) : "引数の後の語の並び{ws}が、結果の型{t}を書いたものである"
  note "結果の型が値なしなら、AS より前のどこにも RETURNS と書いていないこと。" := Translate.ReturnsText t ws
reading_phrase wrVaries (ws : List Adapter.Word) : "語の並び{ws}が、AS より前に NOT DETERMINISTIC と書いてあるかどうか" := Translate.variesIn ws
reading_phrase wrPathText (n : String) (ws : List Adapter.Word) : "語の並び{ws}が、名前{n}を書いたものである" note "部分を . でつないだもの。引用符の無い部分は - でつないでもよい。" := Translate.PathText n ws
reading_phrase wrAfterCreate (ks : List String) (ws : List Adapter.Word) : "語の並び{ws}のうち、関数を作る語（FUNCTION の前に{ks}を許す）より後（その形でなければ値なし）" := Adapter.afterCreateFunction ks ws
reading_phrase wrPathAt (ws : List Adapter.Word) : "語の並び{ws}の先頭に書かれた名前と、その後（名前で始まらなければ値なし）" := Adapter.pathAt ws
reading_phrase wrWordNames (b : Bool) (ws : List Adapter.Word) : "語の並び{ws}に書かれた、読むものと呼ぶものの一覧（直前が . であること：{b}）" := Translate.wordNames b ws
reading_phrase wrStatements (s : String) : "文字列{s}を ; で切った文の一覧" note "前後の空白と注釈は除き、空の文は除く。" := Translate.plainStatements s
reading_phrase wrPieceWords (ps : List Lex.Piece) : "部分の並び{ps}の、語の並び" := Translate.pieceWords ps
reading_phrase wrReplaced (ws : List Adapter.Word) : "語の並び{ws}が CREATE OR REPLACE FUNCTION の文なら、作る関数の名前と、その後に書かれた名前（ほかの文なら値なし）" := Translate.replacedFunction? ws
reading_noun wrChanging : "関数や手続きを変える文に現れる語" note "FUNCTION、ROUTINE、PROCEDURE、IMMEDIATE、CALL、BEGIN。" := Translate.changingWords
reading_phrase wrIs (k : String) (w : Adapter.Word) : "語{w}が、予約語{k}であるかどうか" note "引用符の付いた名前は、予約語でない。" := Adapter.Word.is k w
reading_phrase wrSolid (ps : List Lex.Piece) : "部分の並び{ps}から、空白と注釈を除いたもの" := Lex.solid ps
reading_phrase wrOpen (ps : List Lex.Piece) : "部分の並び{ps}に、閉じていない引用符か注釈があるかどうか" := Lex.isOpen ps

reading_names Flowtract.Translate.signature_written : text => "関数作成の文", s => "書かれた型", name => "関数の名前", path => "最初の括弧の後", args => "引数の語", rest => "引数の後"
reading_names Flowtract.Translate.wordNames_path : before => "名前の前の語", path => "名前の語", rest => "名前の後の語", n => "名前"
reading_names Flowtract.Translate.startFunctions_whole : w => "フック", t => "送るSQL", ps => "文", f => "作る関数", v => "語", k => "予約語"

end Flowtract.Words
