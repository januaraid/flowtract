import Flowtract.Words.Status
import Flowtract.Verify.EndToEnd

/-! # Flowtract.Words.Columns — words for the output columns a specification states -/

namespace Flowtract.Words
open Flowtract Flowtract.Verify

reading_noun ocFault : "出力の列の一覧の不備"
  note "列が 1 つも無い、名前が空、同じ名前が 2 つ以上、のどれか。" := ColumnFault
reading_phrase ocFaults (cs : List OutputColumn) : "{cs}の不備の一覧" := columnFaults cs
reading_noun ocDifference : "出力の列の食い違い"
  note "位置（先頭が 0）と、仕様が述べる列と、SQL の列。" := ColumnDifference
reading_phrase ocDifferenceMk (k : Nat) (s a : Option OutputColumn) : "位置{k}での、仕様の列（{s}）と SQL の列（{a}）の食い違い" := ColumnDifference.mk k s a
reading_phrase ocDifferencePosition (d : ColumnDifference) : "{d}の位置" := d.position
reading_phrase ocDifferenceStated (d : ColumnDifference) : "{d}の、仕様が述べる列" := d.stated
reading_phrase ocDifferenceActual (d : ColumnDifference) : "{d}の、SQL の列" := d.actual
reading_phrase ocDifferences (s a : List OutputColumn) : "仕様の列（{s}）と SQL の列（{a}）の、位置ごとの食い違いの一覧"
  note "名前は、大文字と小文字の違いも区別して比べる。" := columnDifferences s a

reading_phrase ocRead (c : Checkers) (d : Digest) (t : String) : "{c}が成果物{d}から読む、{t}の出力の列の一覧" := c.outputColumns d t
reading_phrase ocWith (c : Checkers) (f : Digest → String → Option (List OutputColumn)) :
    "SQL の出力の列の読み取りだけを{f}に替えた{c}" := c.withOutputColumns f
reading_phrase ocValid (c : Checkers) (r : Request) (p : PropSpec) :
    "{c}のもとで、{r}の SQL の出力の列は、{p}の文が述べる列と、数・順序・名前・型のすべてが一致する" := OutputColumnsValid c r p
reading_phrase ocValidB (c : Checkers) (r : Request) (p : PropSpec) :
    "{c}のもとで、{r}の SQL の出力の列が、{p}の文が述べる列と一致するかどうかの計算" := outputColumnsOk c r p
reading_phrase ocStatementDifferences (c : Checkers) (r : Request) (p : PropSpec) :
    "{c}のもとで、{p}の文が述べる列と{r}の SQL の出力の列の、食い違いの一覧" := statementColumnDifferences c r p
reading_phrase ocOk (c : Checkers) (r : Request) :
    "{c}のもとで、{r}の SQL の出力の列が、どの命題の文が述べる列とも一致するかどうかの計算" := columnsOk c r
reading_phrase ocReportStated (r : Report) : "{r}に載る、仕様が述べる出力の列" := r.statedColumns
reading_phrase ocReportSql (r : Report) : "{r}に載る、SQL の出力の列" := r.sqlColumns
reading_phrase ocReportDifferences (r : Report) : "{r}に載る、出力の列の食い違いの一覧" := r.columnDifferences
reading_phrase ocReason : "出力の列の不一致という理由"
  note "SQL の出力の列が、仕様の述べる列と違う。証明が無いことではない。" := NotProvedReason.outputColumns
reading_noun ocCondition : "SQL の出力の列が仕様の述べる列と一致することの条件" := VerifyCondition.outputColumns
reading_phrase ocOfTranslation (t : Translate.Translation) (n : String) : "{t}から読む、{n}の出力の列の一覧" := outputColumnsOf t n

reading_phrase ocStatedColumns (cs : List Spec.ConstInfo) (n : Lean.Name) : "{cs}にある要件の文{n}が述べる出力の列の一覧" := Spec.statedColumns cs n
reading_phrase ocSystemColumns (cs : List Spec.ConstInfo) (s : Spec.System) : "{s}が述べる、定数の一覧{cs}から読む出力の列の一覧" := s.outputColumns cs
reading_noun ocTargetInfo : "検証対象の説明" := Catalog.TargetInfo
reading_phrase ocSystemStatements (s : Spec.System) : "{s}の命題が指す要件の文の一覧" := s.statements
reading_phrase ocTargetColumns (t : Catalog.TargetInfo) : "{t}の、仕様が述べる出力の列の一覧" := t.columns
reading_phrase ocTargetName (t : Catalog.TargetInfo) : "{t}のテーブル名" := t.name
reading_phrase ocChanges (o n : List Catalog.TargetInfo) : "検証対象{o}から{n}への、仕様が述べる出力の列の違いの一覧" := Catalog.columnChanges o n

reading_phrase ocColumnProblems (cs : List Spec.ConstInfo) (s : Spec.System) : "{s}が述べる出力の列の問題の一覧（定数の一覧{cs}から読む）" := s.columnProblems cs
reading_phrase ocWithoutUnformalized (o : Cli.Outcome) : "{o}の、形式化されていない条件の一覧だけを空にしたもの" := withoutUnformalized o

reading_names Flowtract.Verify.verified_output_columns : "sha" => "SHA-256の計算", "toFile" => "ファイルへ書くかどうか"
reading_names Flowtract.Verify.verified_columns_agree : "rd" => "先の要件の文", "rd'" => "後の要件の文"
reading_names Flowtract.established_columns : "cs" => "一致した出力の列"
reading_names Flowtract.Spec.problems_nil_columns : "consts" => "定数の一覧", "cs" => "述べられた列", "n" => "文の名前"
reading_names Flowtract.outputColumns_hide_no_counterexample : "f" => "別の読み取り"
reading_names Flowtract.columnFaults_nil : "cs" => "述べられた列"
reading_names Flowtract.Catalog.columnChanges_listed : "old" => "比較対象の一覧", "new" => "現在の一覧", "ds" => "違いの一覧", "o" => "古い方の説明", "t" => "新しい方の説明"

reading_names Flowtract.Assist.accepted_proof_not_called_missing :
  "e" => "今回の証明目標", "d" => "宣言された証明目標", "o" => "観察結果", "v" => "報告された判定"
reading_names Flowtract.Verify.Status.headline_abnormal : "established" => "成立したかどうか", "columns" => "列の違いの記録"
reading_noun ocState : "保存した実行が記録する出力の列の違い"
  note "違いが無い、違いがある、型か数の違いが実行を終わらせた、のどれか。" := Status.ColumnsState
reading_noun ocStateAgree : "出力の列に違いが無いこと" := Status.ColumnsState.agree
reading_noun ocStateEnded : "出力の列の型か数の違いが実行を終わらせたこと" := Status.ColumnsState.endedRun
reading_phrase ocTypesDiffer (ds : List ColumnDifference) : "{ds}に型か数の違いがあるかどうかの計算" := typesDiffer ds
reading_names Flowtract.typesDiffer_false_iff : "s" => "仕様の述べる列", "a" => "実装の出力の列"
reading_names Flowtract.Assist.evidence_problem_named :
  "e" => "今回の証明目標", "d" => "宣言された証明目標", "o" => "観察結果", "v" => "報告された判定"

reading_names Flowtract.Verify.fault_none_statements : "n" => "文の定数名", "cs" => "述べられた列"

end Flowtract.Words
