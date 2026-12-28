import Flowtract.Words.Help
import Flowtract.Verify.Axioms

/-!
# Flowtract.Words.Parts.Axioms — words of the list of the axioms a theorem rests on
-/

namespace Flowtract.Words

open _root_.Flowtract.Verify

reading_phrase axAnswers (k : Known) : "既に読み取った定数の表{k}の答え" := answers k
reading_phrase axFrom (f : Lean.Name → Option Constant) (n : Nat) (r : Lean.Name) (k : Known) :
    "定理{r}が依存する公理の一覧と、読み取った定数の表（環境の答えは{f}、歩数の上限は{n}、既知の表は{k}）"
  note "環境の知らない定数に届いたときと、上限の歩数で終わらないときは、値なし。" := axiomsFrom f n r k
reading_phrase axReaches (g : Lean.Name → Option Constant) (r a : Lean.Name) : "環境{g}で、{r}から参照をたどって{a}に届く" := Reaches g r a
reading_phrase axWithin (f g : Lean.Name → Option Constant) : "{f}の答えは、どれも{g}の答えと同じである" := Within f g
reading_phrase axRecorded (g : Lean.Name → Option Constant) (f : TheoremFact) : "{f}の公理の一覧は、環境{g}の答えから、参照をたどる定義が作ったものである"
  note "定義は axiomsFrom で、検証器が、カーネルの受理した定理について、そのまま実行する。" := Recorded g f

reading_phrase axBarred (f : TheoremFact) : "{f}の公理のうち、認められていないものの一覧" := f.barred
reading_phrase axShown (f : TheoremFact) : "{f}の公理について、報告に書く文字列" := f.axiomsShown
reading_phrase axTable (cs : List (Lean.Name × Constant)) (n : Nat) : "定数の並び{cs}について、依存する公理を一度に求めた表（{n}回まで繰り返す）"
  note "並びに無い定数を参照しているときと、決めた回数で終わらないときは、値なし。" := axiomTable cs n

reading_names Flowtract.Verify.axiomTable_exact : "g" => "環境の全部", "cs" => "定数の並び", "rounds" => "回数の上限", "t" => "求めた公理の表", "x" => "並びの1つ", "l" => "公理の一覧", "a" => "定数", "c" => "その内容"
reading_names Flowtract.Verify.axiomsFrom_exact : "look" => "読み取りの答え", "g" => "環境の全部", "steps" => "歩数の上限", "root" => "定理", "known" => "既知の表", "r" => "読み取りの結果", "a" => "定数", "c" => "その内容"
reading_names Flowtract.Verify.established_reaches : "i" => "検証の入力", "L" => "ライブラリ", "g" => "環境の全部", "p" => "命題", "used" => "使う前提", "en" => "証拠", "f" => "定理の事実", "a" => "定数", "c" => "その内容"

end Flowtract.Words
