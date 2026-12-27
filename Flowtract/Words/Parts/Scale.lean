import Flowtract.Words.Run
import Flowtract.Verify.ProductRun
import Flowtract.Assess.Collect
import Flowtract.Words.Assess

/-! # Flowtract.Words.Parts.Scale — words for the evidence of several targets and for the faster forms of the conversion -/

namespace Flowtract.Words
open Flowtract

reading_phrase scEvidenceFor (s : Spec.System) (ss : List Spec.System) (es : List Spec.Evidence) :
    "証拠の一覧{es}のうち、{s}の検証で使うもの（要件体系の一覧は{ss}）" := Verify.evidenceFor s ss es
reading_phrase scNames (s : Spec.System) (e : Spec.Evidence) : "{s}に{e}の挙げる命題があるかの判定" := Verify.names s e
reading_noun scStagesConv : "パイプラインの変換（定義どおりのもの）" := @GoogleSql.Tree.Stages.conv
reading_noun scStagesConvBy : "ビューの列の型を 1 回だけ求める、パイプラインの変換" := @GoogleSql.Tree.Stages.convBy
reading_noun scPremises : "生成する前提の一覧（定義どおりのもの）" := @Translate.Delivered.premises
reading_noun scPremisesBy : "どのビューも 1 回だけ調べて求める、生成する前提の一覧" := @Translate.Delivered.premisesBy
reading_noun scNameEq : "名前が同じかの、数で比べる判定" := @GoogleSql.Core.nameEq
reading_noun scStringEq : "名前が同じかの、文字列を比べる判定" := @instDecidableEqString
reading_noun scStageSizes : "測りうる大きさの種類の一覧（定義どおりのもの）" := @GoogleSql.Core.Stages.sizes
reading_noun scStageSizesBy : "どのビューも 1 回だけ調べて求める、測りうる大きさの種類の一覧" := @GoogleSql.Core.Stages.sizesBy
reading_noun scStagesTyped : "どの問い合わせにも型が付くかの判定（定義どおりのもの）" := @GoogleSql.Core.Stages.typed
reading_noun scStagesTypedOnce : "どのビューの列の型も 1 回だけ求める、どの問い合わせにも型が付くかの判定" := @GoogleSql.Core.Stages.typedOnce
reading_noun scClocked : "現在の日付か時刻を求める文の一覧（定義どおりのもの）" := @GoogleSql.Core.Stages.clocked
reading_noun scClockedBy : "どのビューも 1 回だけ調べて求める、現在の日付か時刻を求める文の一覧" := @GoogleSql.Core.Stages.clockedBy
reading_noun scOneMoment : "過去の版がただ 1 つの時点を指すかの判定（定義どおりのもの）" := @Translate.oneMoment
reading_noun scOneMomentBy : "どのビューも 1 回だけ開く、過去の版がただ 1 つの時点を指すかの判定" := @Translate.oneMomentBy
reading_phrase scCollected (sha : ByteArray → String) (i : Translate.StepInput) (asked : Std.HashMap String String) (rs : List Translate.Response) :
    "まとめて集めた答え{rs}での{i}の変換の結果（{sha}と、送った要求{asked}に照らす）" := Assess.collected sha i asked rs

reading_names Flowtract.Assess.collected_step : "sha" => "SHA-256の計算", "i" => "引き渡し", "asked" => "送った要求の識別値", "answers" => "集めた答え", "o" => "渡された結果", "format" => "出力の形式", "toFile" => "ファイル出力の有無", "T" => "変換の結果", "x" => "往復の記録"
reading_names Flowtract.Verify.evidenceFor_left_out : "s" => "検証する要件体系", "ss" => "要件体系の一覧", "es" => "証拠の一覧", "xs" => "使う証拠の一覧", "e" => "除かれた証拠", "x" => "ほかの対象の要件体系"
reading_names Flowtract.Verify.evidenceFor_kept : "s" => "検証する要件体系", "ss" => "要件体系の一覧", "es" => "証拠の一覧", "xs" => "使う証拠の一覧", "e" => "使う証拠", "t" => "挙げられた対象"

end Flowtract.Words
