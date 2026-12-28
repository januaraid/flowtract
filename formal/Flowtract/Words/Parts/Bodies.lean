import Flowtract.Words.Parts.Followed
import Flowtract.Words.Parts.Rewrites
import Flowtract.Words.Parts.Signed
import Flowtract.Translate.Called
import Flowtract.Translate.Signs

/-!
# Flowtract.Words.Parts.Bodies — words for the bodies put in the place of calls, and for the signs of zeros in a whole pipeline

Each entry was written after reading its definition.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

/-! ## The body that stands for a call (`GoogleSql.Tree.Script.Placed`, `Translate.Called`) -/

reading_noun bdFunDef : "関数の定義" note "引数の列、結果の型、本体の式。" := Tree.FunDef
reading_phrase bdSitesMean (env : Tree.Env) (fs : List Tree.ScopeFun) (z : Option Tree.ZoneSet) (ss : List Tree.CallSite) (ds : List (String × Tree.FunDef)) :
    "残した呼び出し{ss}のどれもが、関数{fs}のどれかの呼び出しで、その名前の定義（{ds}）の本体は、呼ばれる関数と同じ意味である（既定のタイムゾーン：{z}、読むときに尋ねること：{env}）"
  note "呼び出しの定義の名前は、互いに違い、呼び出しの名前と順に同じである。その後ろに、見える関数の、書かれた定義が、関数の名前で並ぶ。タイムゾーンが決まっていなければ、呼び出しの定義は、書かれた定義の、列の番号を付け替えただけのものである。" := Tree.SitesMean env fs z ss ds
reading_phrase bdMeans (env : Tree.Env) (s : Tree.CallSite) (d : Tree.FunDef) :
    "定義{d}に許される結果が、{s}の関数を、引数の値と、スクリプトが決めた既定のタイムゾーンで計算したときに許される結果と同じである（読むときに尋ねること：{env}）"
  note "タイムゾーンを決めているとき、定義の結果がどれも関数の結果であることは、型の変換の代わりになる関数が値だけで決まる意味について言う。本体に起点を省いた TIMESTAMP_BUCKET があれば、起点の計算が失敗しないタイムゾーンについて言う。" := s.Means env d
reading_phrase bdFrom (fs : List Tree.ScopeFun) (z : Option Tree.ZoneSet) (s : Tree.CallSite) :
    "{s}が、関数{fs}のどれかの、引数の数と型の合う呼び出しを、既定のタイムゾーン{z}の下で残したものである" := s.From fs z
reading_phrase bdWritten (env : Tree.Env) (f : Tree.ScopeFun) : "{f}の本体を、引数の列の上で読んだ定義（読むときに尋ねること：{env}）" := f.written env
reading_phrase bdStated (env : Tree.Env) (f : Tree.ScopeFun) (n : Nat) (b : Proto.Msg) : "{f}の引数の上で本体{b}を読んだ定義（引数の列の最初の番号：{n}、読むときに尋ねること：{env}）" :=
  f.stated env n b
reading_phrase bdFreeAfter (a b : Proto.Msg) : "{a}と{b}のどちらにも現れない、後ろの列の番号" := Tree.freeAfter a b
reading_phrase bdOriginal (it : Tree.Script.Item) (env : Tree.Env) (s : Tree.Scope) (m : Proto.Msg) :
    "文{it}の答え{m}を、関数の呼び出しと変数を残したまま読んだ文と、残した呼び出しの定義（文の前に見えるもの：{s}、読むときに尋ねること：{env}）" := it.original env s m
reading_phrase bdPlainCasts (M : Tree.Meaning) : "{M}で、型の変換の代わりになる関数の結果が、引数の値だけで決まる"
  note "DATE、DATETIME、TIME、STRING、TIMESTAMP への変換と同じことをする関数。契約は、その名前を取らない。" := M.PlainCasts
reading_phrase bdEngineWhole (M : Tree.Meaning) : "{M}で、GoogleSQL の関数の中に、別に計算される部分が無い"
  note "別に計算される部分は、呼び出しを待たずに失敗しうる副問い合わせなどである。スクリプトの関数の本体にはありうる。" := M.EngineWhole
reading_phrase bdUnder (M : Tree.Meaning) (z : Value) : "{M}で、既定のタイムゾーンを{z}としたもの"
  note "タイムゾーンを書いていない呼び出しは、それを最後の引数に書いた呼び出しと同じ結果を許す。起点を省いた TIMESTAMP_BUCKET は、そのタイムゾーンでの 1950-01-01 00:00:00 を起点に書いた呼び出しと同じ結果を許す。" := M.under z
reading_phrase bdOriginHolds (M : Tree.Meaning) (z : Value) : "{M}で、タイムゾーン{z}での 1950-01-01 00:00:00 の計算が失敗しない"
  note "起点を省いた TIMESTAMP_BUCKET の起点である。" := M.OriginHolds z

reading_phrase bdZoneItem (e : String) : "`@@time_zone` に式{e}の値を入れる文の、種類と、解析器に渡す文字列" := Tree.zoneItem e
reading_phrase bdZoneKind (z : Option String) : "既定のタイムゾーンを決める文という種類（名前の分かるタイムゾーン：{z}）" := Tree.ItemKind.zone z
reading_phrase bdCalledName (c : Proto.Msg) : "呼び出し{c}の、関数の名前とシグネチャの番号" := Tree.calledName c
reading_phrase bdZoneUse (n : String) : "公式文書から作った表の述べる、関数{n}の既定のタイムゾーンの使い方" note "表に無い関数では「なし」。" := Tree.zoneUse? n
reading_phrase bdDepends (s : Tree.CallShape) (u : Tree.ZoneUse) : "使い方{u}の関数の、形が{s}の呼び出しが、既定のタイムゾーンによりうるかどうか" := Tree.ZoneUse.depends s u
reading_phrase bdShape (c : Proto.Msg) : "呼び出し{c}の形" note "TIMESTAMP があるか、書かれた引数の数、最後の引数が文字列か、TIMESTAMP の値 1 つだけか。" := Tree.callShape c

reading_names Flowtract.Translate.step_calls_mean : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "t" => "読み取りの材料", "z" => "読んだ文",
  "os" => "元の文", "ds" => "呼び出しの定義"
reading_names Flowtract.Translate.casts_plain : "D" => "宣言", "cs" => "契約の一覧", "w" => "実行の世界", "node" => "ノード名"
reading_names Flowtract.Translate.origin_holds : "D" => "宣言", "cs" => "契約の一覧", "w" => "実行の世界", "node" => "ノード名", "z" => "タイムゾーン"
reading_names Flowtract.Translate.named_origin_holds : "D" => "宣言", "cs" => "契約の一覧", "w" => "実行の世界", "node" => "ノード名", "e" => "右側の式", "z" => "タイムゾーン"
reading_names Flowtract.GoogleSql.Tree.callDepends_documented : "c" => "呼び出し", "n" => "関数の名前", "k" => "シグネチャの番号", "u" => "使い方"
reading_names Flowtract.GoogleSql.Tree.item_inner_called : "env" => "読み取りの環境", "s" => "見えるもの", "it" => "文", "m" => "解析器の答え", "x" => "読んだ結果", "kept" => "書かれた本体", "c" => "後の呼び出し",
  "d" => "置いた定義", "k" => "書かれた定義", "ds" => "中の呼び出しの定義", "M" => "関数の意味", "vs" => "引数の値", "res" => "実行の結果"
reading_names Flowtract.GoogleSql.Tree.item_written : "env" => "読み取りの環境", "s" => "見えるもの", "it" => "文", "m" => "解析器の答え", "x" => "読んだ結果", "f" => "関数", "kept" => "書かれた本体"

/-! ## The signs of zeros in a whole pipeline (`GoogleSql.Tree.SignedAll`, `Translate.Signs`) -/

reading_phrase bdSignsFree (D : Tree.Decls) : "{D}が、TO_JSON_STRING の引数の書き換えに使う関数の名前に、外部の処理を登録していない" := D.SignsFree
reading_phrase bdZeros (M : Tree.Meaning) : "{M}で、FLOAT64 を含む引数の TO_JSON_STRING が、引数の中の -0 を -0 と書いても 0 と書いてもよいとしたもの" := M.zeros
reading_phrase bdBothZeros (f : Tree.Fn) (as : List Tree.Expr) :
    "{f}の引数{as}での呼び出しが、FLOAT64 を含む引数の TO_JSON_STRING なら、その引数が、-0 を 0 にした値も許す式か、-0 にならない式かどうか" := Tree.bothZeros f as
reading_phrase bdBothZerosFn : "FLOAT64 を含む引数の TO_JSON_STRING の引数が、-0 を 0 にした値も許すかを調べる関数" := Tree.bothZeros
reading_phrase bdCalls (p : Tree.Fn → List Tree.Expr → Bool) (e : Tree.Expr) : "式{e}の中の、副問い合わせの中も含めたどの関数の呼び出しも、次の検査を通るかどうか：{p}" := e.calls p
reading_phrase bdCtxCalls (p : Tree.Fn → List Tree.Expr → Bool) (x : Tree.Ctx) : "{x}で名付けた、どの問い合わせの中のどの関数の呼び出しも、次の検査を通る：{p}" := x.Calls p
reading_phrase bdEvSigns {U : Type} (d : Translate.Delivered) (cs : List Translate.ContractDecl) (p : String → Core.Branch) (E : Core.RunWorld)
    (H : String → Translate.FullTables U) (r : Except Core.Err Core.Table) :
    "どの TO_JSON_STRING も -0 を -0 と書いても 0 と書いてもよいとした{d}の解析木の意味で、{E}と入力{H}のもとの結果として{r}が許される（契約：{cs}、既存のテーブルごとの場合：{p}）" :=
  Translate.Delivered.EvSigns d cs p E H r

reading_names Flowtract.Translate.step_signs : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "cs" => "契約の一覧", "p" => "場合",
  "E" => "実行の世界", "H" => "見つける入力テーブル", "res" => "実行の結果"
reading_names Flowtract.Translate.signs_free : "D" => "宣言", "cs" => "契約の一覧"
reading_names Flowtract.GoogleSql.Tree.json_written : "D" => "宣言", "w" => "実行の世界", "node" => "ノード名", "x" => "見えるテーブル", "o" => "外側の行", "r" => "行", "f" => "関数", "t" => "結果の型",
  "e" => "最初の引数", "as" => "残りの引数", "res" => "実行の結果"

end Flowtract.Words
