import Flowtract.Translate.Faithful

/-!
# Flowtract.Translate.Signs — the delivered translation leaves out no way of writing a FLOAT64 -0.0

BigQuery writes a FLOAT64 -0.0 in `TO_JSON_STRING` as `-0` or as `0`. `Tree.Pipeline.zeros_both` says when a pipeline allows for both in every call. Its hypotheses hold for every
translation `step` delivers: no contract has the name of a function the rewriting uses (`signs_free`), and the check of the trees is one `separated` makes.
It is about the statements after scripts were turned into queries, plain queries among them.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Core (RunWorld Table)

/-- 題名: `TO_JSON_STRING` の引数の書き換えに使う関数の名前を、プロジェクトの契約が取ることは無い

変数:
* `D` — 解析木の宣言
* `cs` — プロジェクトの契約の並び -/
theorem signs_free {D : GoogleSql.Tree.Decls} {cs : List ContractDecl} (h : D.externs = externs cs) : D.SignsFree := by
  have key : ∀ f : GoogleSql.Tree.Fn, GoogleSql.Tree.hasMeaning f.name = true → GoogleSql.Tree.scalarCallee D f = none := by
    intro f hf
    have := known_no_contract [] cs hf
    unfold GoogleSql.Tree.scalarCallee
    rw [show D.extern? f.name f.sig = none by unfold GoogleSql.Tree.Decls.extern? at this ⊢; rw [h]; exact this]
    rfl
  refine ⟨key _ (by decide +kernel), key _ (by decide +kernel), fun f hf => key f ?_⟩
  rcases hf with e | e <;> rw [e] <;> decide +kernel

variable {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered}

/-- 意味: `Delivered.EvAt` のうち、どの文のどの `TO_JSON_STRING` でも、FLOAT64 を含む引数の中の `-0` を、`-0` と書いても `0` と書いてもよいとしたもの。 -/
def Delivered.EvSigns (d : Delivered) (cs : List ContractDecl) (p : String → GoogleSql.Core.Branch) (E : RunWorld) {U : Type} (H : String → FullTables U)
    (res : Except GoogleSql.Core.Err Table) : Prop :=
  GoogleSql.Tree.Pipeline.EvAt (fun n => (H n).stored) (fun n => (GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at n) n).zeros) (d.trees.nodes p) (d.trees.final d.target) res

/-- 題名: 渡された変換では、`TO_JSON_STRING` の引数の書き換えに漏れが無い

どの呼び出しでも -0 を -0 とも 0 とも書いてよいとした意味で許される結果は、証明目標の元になる意味で許される結果と、ちょうど同じである。ふつうの SELECT の文も、スクリプトの文から作った
問い合わせも、入れ子の問い合わせの中の呼び出しも含む。前提は、変換が成功したことだけである。

変数:
* `sha` — ハッシュの計算
* `i` — 変換に渡された入力
* `format` — 出力の形式
* `toFile` — ファイルへ書くかどうか
* `d` — 渡された変換
* `cs` — プロジェクトの契約の並び
* `p` — 既存のテーブルごとの場合
* `E` — 実行の環境
* `H` — 文ごとの、見つける入力テーブルの内容
* `res` — 対象の内容か、エラー -/
theorem step_signs (h : step sha i = .done format toFile d) {cs : List ContractDecl} (hc : contractsOf sha i = .ok cs) (p : String → GoogleSql.Core.Branch) (E : RunWorld)
    {U : Type} (H : String → FullTables U) (res : Except GoogleSql.Core.Err Table) : d.EvSigns cs p E H res ↔ d.EvAt cs p E H res :=
  GoogleSql.Tree.Pipeline.zeros_both (signs_free rfl) (GoogleSql.Tree.Stages.bothZeros_nodes (step_separate h hc).signs p)

end Flowtract.Translate
