import Flowtract.Words
import Flowtract.Words.Provision
import Flowtract.Words.Review
import Flowtract.Words.Run
import Flowtract.Words.Assist
import Flowtract.Effects.Starts
import Flowtract.Provision.Checked
import Flowtract.SelfDescription.Notes
import Flowtract.Verify.End
import Flowtract.Verify.ProgramFacts
import Flowtract.Verify.OneMore
import Flowtract.Verify.ContractRuns
import Flowtract.Translate.Claimed
import Flowtract.Translate.ContractsWritten

/-!
# Flowtract.Words.Parts.Liftc — words for the programs an operation starts, the end of a run and the notes

Each entry was written after reading its definition.
-/

open Flowtract
namespace Flowtract.Words

reading_phrase lcPackages (g : Effects.Grant) : "{g}の、プロジェクトのマニフェストが挙げるパッケージのディレクトリの一覧" := g.packages
reading_phrase lcStarts (e : Effects.Effect) : "{e}が、プログラムを起動する働きかけかどうか"
  note "操作のプログラムの起動、elan か curl を起動する setup の手順、見つけたツールチェーンに版を聞くこと。" := e.starts
reading_phrase lcRemovesEffect (e : Effects.Effect) : "{e}が、前からあるものを消す働きかけかどうか" := e.removes
reading_phrase lcFetches (s : Provision.Step) : "{s}が、elan か curl にツールチェーンを取得させる手順かどうか" := s.fetches
reading_phrase lcRunChecked (handed fits : Bool) (m : Provision.Machine) (ss : List Provision.Step) : "{m}で、手順{ss}を順に行い、書庫の SHA-256 が違えばその確認で止まった後の状態（書庫を渡したかどうかは{handed}、SHA-256 が決められた値かどうかは{fits}）" := Provision.runChecked handed fits m ss
reading_noun lcUnpacked : "書庫を展開した状態" := Provision.Staging.unpacked
reading_noun lcShape : "実行の終わりの書き方" note "操作の名前、名指された対象、JSON で書くかどうか。" := Verify.Shape
reading_phrase lcEndJson (sh : Verify.Shape) (o : Cli.Outcome) (d m : String) (more : List (String × Adapter.Json)) (c p : String) (b : Bool) : "{sh}で、結果{o}で終わったときの JSON の文書（説明{d}、最初の行{m}、続けて書く項目{more}、終わらせた規則の語{c}、関係する場所{p}、反例が Flowtract の読み取りの確認の失敗だけか：{b}）" := Verify.endJson sh o d m more c p b
reading_noun lcNotes : "使うときの注記の一覧" := Cli.usageNotes
reading_phrase lcDescribeJson (d : Cli.Description) (w : Assist.WorkDescription) : "describe が出す、{d}と{w}の JSON の文書" := SelfDescription.json d w
reading_phrase lcDescribeText (d : Cli.Description) (w : Assist.WorkDescription) : "describe が出す、{d}と{w}の文" := SelfDescription.text d w

reading_names Flowtract.Effects.start_bound : "g" => "許可の根拠", "e" => "働きかけ", "p" => "プログラム", "s" => "手順"
reading_names Flowtract.Effects.limits_cover_starts : "g" => "許可の根拠", "e" => "働きかけ"
reading_names Flowtract.Provision.wrong_archive_not_unpacked : "m" => "元の計算機", handed => "書庫指定", "n" => "手順の数", "after" => "後の計算機"
reading_names Flowtract.Verify.endJson_exit : "sh" => "書き方", "o" => "結果", "detail" => "説明", "message" => "最初の行", "more" => "続きの項目", "cause" => "規則の語", "path" => "関係する場所", "mis" => "読み違いの印"
reading_names Flowtract.Verify.endJson_not_established : "target" => "対象", "json" => "JSON指定", "o" => "結果", "detail" => "説明", "message" => "最初の行", "more" => "続きの項目", "cause" => "規則の語", "path" => "関係する場所", "mis" => "読み違いの印"
reading_names Flowtract.SelfDescription.notes_told : "w" => "作業の説明"
reading_names Flowtract.SelfDescription.notes_printed : "w" => "作業の説明", "n" => "注記", "before" => "前の部分", "after" => "後の部分"

reading_phrase lcAttempt (P : Verify.Program) (E : GoogleSql.Core.RunWorld) : "{P}の、{E}での実行を、場合と入力とエンジンの選択から結果を決めるものとして見たもの" := P.attempt E
reading_phrase lcPassedAsWritten (sp : GoogleSql.Tree.Spellings) (m : Proto.Msg) : "{sp}のもとで、{m}のどの呼び出しも、契約によって型の違う位置の引数を、書かれたままの型で渡している" := GoogleSql.Tree.PassedAsWritten sp m
reading_names Flowtract.Verify.postGoal_partial : "P" => "パイプライン", "all" => "契約の全体", "rd" => "要件の文", "as" => "前提の一覧"
reading_phrase lcMore (i : Verify.Input) (cs : List Spec.ConstInfo) : "{i}の、名前で挙げられた定数の表に{cs}を足した入力" := i.more cs
reading_phrase lcNamed (i : Verify.Input) : "{i}の要件体系と証拠が名前で挙げている定数の一覧" := i.named
reading_phrase lcUnanswered (x : Option Verify.EvidenceFact) : "{x}のうちに、カーネルが答えを返さなかった問いのあること" := Verify.Unanswered x
reading_phrase lcOne (i : Verify.Input) (e : Spec.Evidence) (x : Option Verify.EvidenceFact) : "証拠{e}と、それについて確かめた事実{x}から、{i}の実行で決まること" := i.one e x
reading_phrase lcSameAnswers (n o : Verify.Entry) : "{n}と{o}が同じ定理を挙げているなら、その定理について確かめた答えも同じこと"
  note "公理の確認、同じ目標の証明としての受理、同じ前提の並びの両立の証明としての受理のそれぞれについて述べる。違う定理を挙げていれば、何も求めない。" := Verify.Entry.SameAnswers n o
reading_names Flowtract.Verify.run_one_more_unstated : "i" => "検証の入力", "cs" => "足す定数", "c" => "足した定数", "n" => "挙げる名前", "e" => "足す証拠", "f" => "確かめた事実", "q" => "足す証拠の命題", "a" => "仕様外の前提", "o" => "元の証拠", "p" => "仕様の命題"

reading_names Flowtract.Adapter.Dbt.creation_job_written : "ctx" => "文脈", "fr" => "全件更新のマニフェスト", "e" => "モデルの要素", "path" => "実行の種類", "header" => "先頭のSQL", "code" => "コンパイル済みのクエリ"
reading_names Flowtract.Assess.counts_shown : "b" => "診断の始まり", "r" => "渡された結果", "s" => "位置づけ", "more" => "続きの文", "fields" => "出力の項目", "counts" => "最終テーブルの件数", "all" => "全テーブルの件数"
reading_names Flowtract.Verify.headline_names : "cs" => "契約の名前の一覧", "c" => "契約の名前", "pre" => "前の部分", "post" => "後の部分"
reading_names Flowtract.Verify.contracts_sentence : "i" => "検証の入力", "g" => "出どころ", "r" => "報告", "c" => "契約の名前", "x" => "契約の項目", "l" => "報告の行", "pre" => "前の部分", "post" => "後の部分"
reading_names Flowtract.Translate.contracts_text_injective : "cs" => "契約の宣言の一覧", "ds" => "比べる契約の宣言の一覧"

end Flowtract.Words
