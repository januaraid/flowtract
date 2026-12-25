import Flowtract.Words.Viewer

/-! # Flowtract.Words.Parts.ViewNav — words for finding one's way in the catalog

The table of contents, the navigation folded away, the environment a catalog was made with (`Flowtract.Viewer.Ways`). -/

namespace Flowtract.Words
open Flowtract _root_.Flowtract.Viewer

reading_noun vnFold : "広い画面で一覧を畳むか開く操作" := Act.fold
reading_phrase vnHeadingAct (n : Nat) : "目次の位置{n}の見出しへ移る操作" := Act.heading n
reading_phrase vnUiFolded (u : Ui) : "{u}の、広い画面で一覧を畳んでいるかの印" := u.folded
reading_phrase vnMoved (b t : Int) : "読んでいた所の高さを測ったという出来事（一覧を畳むか開く前：{b}、後：{t}）" := Msg.moved b t
reading_phrase vnReading (r : Answer) : "{r}の、読んでいた所の高さを前後で測る部分の場所" := r.reading
reading_phrase vnDropLast {α : Type} (xs : List α) : "{xs}から最後の 1 つを除いた並び" := xs.dropLast
reading_noun vnContentPath : "本文の場所" := contentPath
reading_noun vnHeading : "見出し" note "ページの中の場所と、見出しの中身の組。" := Heading
reading_phrase vnHeadings (n : Node) : "{n}の節の見出しの並び" := headings n
reading_phrase vnAppHeadings (a : App) : "{a}の本文にある節の見出しの並び" := a.headings
reading_phrase vnIsHeading (n : Node) (h : Heading) : "{h}は、{n}に見えている節の見出しである" := IsHeading n h
reading_phrase vnTocItems (n : Node) : "{n}の目次の項目の並び" := tocItems n
reading_noun vnSections : "目次を付けない見出しの数の上限" note "3。これより多ければ目次を付ける。" := SECTIONS
reading_phrase vnGoalDepth (g : Adapter.Json) : "{g}の、目的ツリーでの段の深さ" note "目的は 0、目標は 1、手段は 2。" := goalDepth g
reading_phrase vnStore (t : Bool) (k v : String) : "名前{k}の値{v}をブラウザーに残す依頼（このタブだけか：{t}）" := Cmd.store t k v

reading_names Flowtract.Viewer.fold_stays : hash => "アドレスの文字", state => "履歴の記録", parts => "部品の名前一覧", window => "窓の幅", kept => "覚えていた記録"
reading_names Flowtract.Viewer.fold_position : before => "前の高さ", top => "後の高さ"

end Flowtract.Words
