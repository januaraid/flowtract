import Flowtract.GoogleSql.Tree.AgainOnce
import Flowtract.Translate.EvaluationsSound
import Flowtract.Words.Core
import Flowtract.Words.Parts.Meta

/-! # Flowtract.Words.Parts.Rand — words for items of a query that may be computed again -/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core

namespace Flowtract.Words

reading_phrase raSteady (c : Callee → Bool) (a : AggFn) : "集計関数{a}の値が、計算し直しても変わらないと分かっているかどうか（契約の約束については{c}による）" := AggFn.steady c a
reading_phrase raSteadyWin (c : Callee → Bool) (f : WinFn) : "ウィンドウ関数{f}の値が、計算し直しても変わらないと分かっているかどうか（契約の約束については{c}による）" := WinFn.steady c f
reading_phrase raSameFor (D : Decls) (c : Callee → Bool) : "{c}で約束があるとされる相手のどれについても、宣言{D}の契約が、同じ引数に同じ結果を約束している" := Decls.SameFor D c
reading_phrase raLoose (m : Marks) (R : Columns) (q : Rel) : "{q}の、読まれる列{R}の値が、計算し直すと変わりうるかどうか（ビューと契約については{m}による）" := Rel.loose m R q
reading_phrase raAllColumns : "すべての列" := Columns.all
reading_phrase raSub (R S : Columns) : "列の集まり{R}の列は、どれも{S}の列でもある" := Columns.Sub R S
reading_phrase raShared (R : Columns) (q : Rel) : "演算{q}の入力のうち、その 1 つの行をいくつもの行が読みうる所の一覧（結果のうち読まれる列は{R}）" := Rel.sharedIn R q
reading_phrase raPlaces (R : Columns) (q : Rel) : "{q}の中の、1 つの行をいくつもの行が読む所のすべて（結果のうち読まれる列は{R}）" := Rel.placesIn R q
reading_phrase raMetBy (m : Marks) (q : Rel) : "{q}の中の、計算し直すと変わりうる行をいくつもの行が読む所のすべて（ビューと契約については{m}による）" := Rel.metBy m q
reading_phrase raParts (R : Columns) (q : Rel) : "計画{q}の中の演算と、それぞれの結果のうち読まれる列のすべて（計画の結果のうち読まれる列は{R}）" := Rel.partsIn R q
reading_phrase raOnce (w : World) (db : Database) (ch : Choice) (s : Site) (out : Cells) (i : Nat) (q : Rel) :
  "演算{q}の{i}番目（先頭が 0）の入力の行を、いくつもの行が別のものと並べて読むことはない（環境は{w}、内容は{db}、選択は{ch}、場所は{s}、外側の行は{out}）" := Rel.Once w db ch s out i q
reading_phrase raAlone (q : Rel) : "{q}が、外側の行の列を読まないかどうか" := Rel.closed q
reading_phrase raJoin (va vb : Bool) (h : Tree.Head) (k : String) (a b : Tree.Scan) (on : Option Tree.Expr) (u : Bool) :
  "{a}と{b}の結合を、片方の項目を相手の行ごとに計算し直す形に書き直した走査（列は{h}、種類は{k}、条件は{on}、計算し直すと違う結果になりうるかは、左が{va}、右が{vb}、USING かは{u}）" := Tree.againJoin va vb h k a b on u
reading_phrase raFits (h : Tree.Head) (a b : Tree.Scan) (on : Tree.Expr) : "条件{on}による{a}と{b}の結合（列は{h}）を、2 番目の項目を計算し直す形に書き直してよいかどうか" := Tree.againFits h a b on
reading_phrase raEv (M : Tree.Meaning) (x : Tree.Ctx) (o : Tree.Asn) (h : Tree.Head) (a b : Tree.Scan) (on : Tree.Expr) (keep : Bool) (res : Except Err (List Tree.Asn)) :
  "{a}の行ごとに{b}を計算し直す、条件{on}による結合の結果として、{res}が許される（意味は{M}、場所は{x}、外側の行は{o}、列は{h}、相手の無い行を残すかは{keep}）" := Tree.Again.Ev M x o h a b on keep res
reading_phrase raExact (M : Tree.Meaning) (x : Tree.Ctx) (o : Tree.Asn) (s : Tree.Scan) : "{s}の結果の行が、どれも、渡す列だけの値を持つ（意味は{M}、場所は{x}、外側の行は{o}）" := Tree.Exact M x o s
reading_phrase raPremise (ps : List String) : "所の一覧{ps}の行を 1 回だけ計算するという前提の文" := Translate.evaluationsPremise ps
reading_phrase raAsks (p : String) : "所{p}の行を 1 回だけ計算することについて、確認すること" := Translate.evaluationsAsks p
reading_phrase raPlace (m : Marks) (y : Core.Place) : "いくつもの行が読む所{y}を示す文（ビューと契約については{m}による）" := Translate.placeText m y
reading_phrase raMarksAfter (c : Callee → Bool) (us : ViewMarks) (es : Stages) : "処理の並び{es}の後の、ビューごとの、計算し直すと別の行になりうるかどうか（前のビューについては{us}、契約の約束については{c}による）" := Translate.marksAfter c us es
reading_phrase raMarksAt (c : Callee → Bool) (es : Stages) : "処理の並び{es}の後の文についての、ビューと契約の答え（契約の約束については{c}による）" := Translate.marksAt c es
reading_phrase raMark (us : ViewMarks) (n : String) : "ビューごとの答え{us}のうち、{n}についてのもの" := Translate.markOf us n
reading_phrase raCrossedIn (c : Callee → Bool) (us : ViewMarks) (es : Stages) : "処理の並び{es}のうち、計算し直すと変わりうる行をいくつもの行が読むノードの名前と、その所の一覧（前のビューについては{us}、契約の約束については{c}による）" := Translate.crossedIn c us es
reading_phrase raPromises (cs : List Translate.ContractDecl) (f : Callee) : "契約の並び{cs}が、相手{f}について、同じ引数に同じ結果を約束しているかどうか" := Translate.promises cs f
reading_phrase raPremises (cs : List Translate.ContractDecl) (es : Stages) : "処理の並び{es}についての、行を 1 回だけ計算するという前提と、ノードの名前の一覧（契約は{cs}）" := Translate.evaluationPremises cs es
reading_phrase raWritten (vs : Views) (y y0 : Core.Place) : "計画の所{y}は、文に書かれた所{y0}の、ビュー{vs}を開き、条件を下の場所に置いたものである" := Translate.WrittenAt vs y y0
reading_phrase raNames (d : Translate.Delivered) (pre : Stages) (n : String) (q : Rel) (y : Core.Place) :
  "変換{d}の前提が、処理の並び{pre}の後のノード{n}の{q}か、それが開くビューに書かれた、計画の所{y}のもとの所を、書かれたノードの名前とともに挙げている" := Translate.Delivered.Names d pre n q y
reading_phrase raComputes (es fs : Stages) (n m : String) (q r : Rel) :
  "処理の並び{es}の後のノード{n}の{q}を計算するとき、処理の並び{fs}の後のノード{m}の{r}も、そのものとしてか、開いたビューとして計算する" := Translate.OpensTo es n q fs m r
reading_phrase raPlaceAt (R : Columns) (i : Nat) (q : Rel) : "演算{q}の{i}番目（先頭が 0）の入力を読む所（結果のうち読まれる列は{R}）" := Rel.placeAt R i q
reading_phrase raMask (R : Columns) (r : Row) : "行{r}の、列{R}の値だけを残したもの" := mask R r
reading_phrase raMaskCells (R : Columns) (c : Cells) : "早く計算される行{c}の、列{R}の値だけを残したもの" := mask R c
reading_phrase raVaries (w v : World) : "外部の答え{v}では、どの呼び出しも、{w}での同じノードのどこかの呼び出しと同じ答えをし、実行の環境は同じ" := World.Varies w v
reading_phrase raPaired (k : JoinKind) (wr : Nat) (on : CellFn) (ls : List Row) (rs : Nat → List Row) :
  "左の行{ls}のそれぞれを、その番号に対する右の行{rs}と、条件{on}で結合{k}した行（右の列は{wr}個）" := Rel.pairedWith k wr on ls rs
reading_phrase raRereads (w : World) (db : Database) (n : String) (out : Cells) (R : Columns) (x : Rel) (a t : List Row) :
  "行の並び{t}は、項目{x}の、ノード{n}での失敗しない 1 つの評価の行を、行{a}に対応する順に並べたもので、対応する行の、列{R}の値は同じ（環境は{w}、内容は{db}、外側の行は{out}）" := Rel.Rereads w db n out R x a t
reading_phrase raJoined (k : JoinKind) (wl wr : Nat) (on : CellFn) (a b : List Row) (ls rs : Nat → Nat → List Row) :
  "左の行{a}と右の行{b}を条件{on}で結合{k}した行のうち、どの組も、左の行を{ls}、右の行を{rs}の、その組のための評価から読んだもの（列は左が{wl}個、右が{wr}個）" := Rel.joinedAgain k wl wr on a b ls rs
reading_phrase raBeside (els : Nat → Row → List Row) (a : List Row) (rd : Nat → Nat → List Row) :
  "行{a}のそれぞれの後に、{els}が作るものを 1 つずつ付けた行のうち、どの行も、{rd}の、そのもののための評価から読んだもの" := Rel.besideAgain els a rd
reading_phrase raUnnested (e : CellFn) (outer : Bool) (a : Row) : "行{a}の配列{e}の要素と番号の行（要素が無いときに NULL の行にするかは{outer}）" := Rel.unnested e outer a
reading_phrase raOther (y : Core.Place) : "{y}で並べて読むもの" := y.other
reading_phrase raHow (y : Core.Place) : "{y}での読まれ方" := y.how
reading_phrase raQuery (y : Core.Place) : "{y}で読まれる問い合わせ" := y.query
reading_phrase raReads (y : Core.Place) : "{y}で、いくつもの行に読まれる列" := y.reads

end Flowtract.Words
