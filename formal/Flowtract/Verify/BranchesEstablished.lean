import Flowtract.Translate.StepBranches
import Flowtract.Verify.EndToEnd

/-!
# Flowtract.Verify.BranchesEstablished — what exit code 0 says about the branches of a script

`verified_branches` joins `Translate.step_branches_run`, whose premise is that the pipeline cannot fail, with `verified_run`, which shows it for an established verification.
-/

namespace Flowtract.Verify

open Flowtract.Translate
open GoogleSql.Core (RunWorld)

section
variable {sha : ByteArray → String} {si : StepInput} {format : Cli.Format} {toFile : Bool} {U : Type}

/-- **Where the verification is established, the scripts along their branches keep to what was verified.** The premise of `step_branches_run` that the pipeline cannot fail is not assumed here: it follows from exit code 0.

題名: （カーネルの答えが正しいという仮定のもとで）終了コード 0 のとき、前提をすべて満たす入力で、どのノードのスクリプトについても、分岐に沿って許される終わり方は、検証の対象にした文の並びでも許される

読むだけの入力テーブルの内容は、文と文の間に変わってよい（`H`、`T`）。文と条件のそれぞれの始まる前と、最後の文の後に、期限を過ぎた行が、スクリプトの書いたテーブルと、前から在る対象のテーブルから消えてよく（`G`、`last`、`Lapsing`、`Opened`）、読むだけのテーブルの行は、読む時点で期限を過ぎていれば、欠けていてよい（`Elapsed`）。`F` は、同じ内容を、読み取りの名前ごとに持つ、証明目標のデータベースである。

残る仮定: `verified_run` の前提と、`step_branches_run` の仮定のうち、パイプラインが失敗しえないことのほかのもの。後者は、テーブルの行が宣言に合うこと、スクリプトの変数の名前のテーブルが無いこと、ノードの前後の文が書くほかのテーブルを、その間にほかの者が変えないこと（`Delivered.Moments`）、
外部の処理が、宣言した列の数の行を返すこと、スクリプトがテーブルの写しで働かないこと（変換の警告 `copyWarning` に載らないこと。または、加わったのが前と後のキーの確認だけであること、`GoogleSql.Tree.Asserted`）、ノードの前までが成功したこと。

述べていないこと: `step_branches_run` と同じ。

変数:
* `sha`、`si`、`format`、`toFile` — 変換の段の引数と、出力の指定
* `i`、`L`、`c`、`E`、`F` — `verified_run` と同じ
* `H` — パイプラインの文ごとの、見つけるテーブルの内容
* `T`、`ρ` — 時点ごとの、テーブルの内容と、ノードの文ごとの時点
* `cs` — 渡された契約の全体
* `n` — ノード
* `l`、`r` — その前のノードと、後のノード -/
theorem verified_branches (i : Input) (L : Project) (hstep : step sha si = .done format toFile i.translation) (hshape : L.toReqLib.shape = (libOf i.consts).toReqLib.shape)
    (hf : FactsHold i L) (h : Cli.exitCode (outcome i) = 0) {cs : List ContractDecl} (hc : contractsOf sha si = .ok cs) (c : Case) {n : CoreNode} {l r : List CoreNode}
    (hl : i.translation.nodes = l ++ n :: r) :
    ∃ rep ds, si.reading.report = some rep ∧ Proto.Descriptors.ofFileDescriptorSet si.descriptor = .ok ds ∧ ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧
      ∃ sql snap tables moved fades, queryOf cs raw = .ok sql ∧
      OriginWith snap (deskOf si.ages ds si.responses cs (i.translation.treeDecls cs).env tables raw) si.ages tables moved raw sql fades n.source ∧
      (((∀ y ∈ n.source.nodes n.name (c n.name), y.gate = none) ∧ OneQuery snap (deskOf si.ages ds si.responses cs (i.translation.treeDecls cs).env tables raw) tables moved raw sql n.source) ∨
      ∃ t before texts cmds start outs all names,
        OfJobs (deskOf si.ages ds si.responses cs (i.translation.treeDecls cs).env tables raw) si.ages tables moved raw (c n.name) t before texts cmds (.script start outs all names) ∧
        t.follows before texts = true ∧ outs.map (·.2) = n.source.left n.name ∧
        GoogleSql.Tree.Extended (dueOf si.ages raw tables fades) cmds all ∧ (addedWarning n.name ∉ i.translation.warnings → ∃ k, GoogleSql.Tree.Asserted k cmds all) ∧
        ∀ (E : RunWorld) (F : FullTables U) (H : String → FullTables U), Setting i.translation i.unread L.contracts c E F → i.translation.Holds c H F →
          (∀ a ∈ i.stated, ∀ d : AssumptionDef, L.assume a = some d.toPremise → @d.holds (i.model.moment E) F.kept) →
          (∀ k, (H k).Fits (i.translation.inputs ++ i.translation.present c)) → (∀ k, (i.translation.declsAt L.contracts c).Fits (H k).kept) →
          (∀ m, GoogleSql.Tree.Regular (i.translation.caseDecls cs c) (E.at m)) →
          ∀ its, GoogleSql.Tree.Nodes.EvAt (fun m => (H m).stored) (fun m => GoogleSql.Tree.meaning (i.translation.caseDecls cs c) (E.at m) m) [] (l.flatMap fun m => m.source.nodes m.name (c m.name)) (.ok its) →
            ∀ (T : Nat → FullTables U) (ρ : String → Nat), i.translation.Moments L.contracts c raw tables H T → Finding H T ρ (n.source.nodes n.name (c n.name)) →
            (copyWarning n.name ∉ i.translation.warnings ∨ ∃ k, GoogleSql.Tree.Asserted k cmds all) →
            ∃ (ks : List Nat) (Z Own : String → Prop) (Out : GoogleSql.Tree.Fading → Prop), LossPlaces si.ages raw fades n.source.isUpdate cmds all (copyWarning n.name ∉ i.translation.warnings) tables before start Z Own Out ks ∧
            ∀ G last, Lapsing Z ks names all cmds (fun m => E.at m) (fun m => (GoogleSql.Tree.meaning (i.translation.caseDecls cs c) (E.at m) m).on (ρ m)) G last →
            ∀ S st0, Elapsed Out Own (AtNodes (GoogleSql.Tree.picksOf names ks) (fun m => (GoogleSql.Tree.meaning (i.translation.caseDecls cs c) (E.at m) m).on (ρ m)) (fun m => E.at m)) (fun N => GoogleSql.Tree.before (T N.moment).stored its start N) S →
            Opened before Own (fun N => GoogleSql.Tree.before (T N.moment).stored its start N) st0 →
            KeepsBranches t before texts start outs S st0 (fun j => (T j).stored) (fun m => GoogleSql.Tree.meaning (i.translation.caseDecls cs c) (E.at m) m) ρ G last its (n.source.nodes n.name (c n.name))) := by
  obtain ⟨rep, ds, h1, h2, raw, h3, h4, sql, snap, tables, moved, fades, h5, h6, h7⟩ := step_branches_run hstep hc c hl
  refine ⟨rep, ds, h1, h2, raw, h3, h4, sql, snap, tables, moved, fades, h5, h6, h7.imp_right ?_⟩
  rintro ⟨t, before, texts, cmds, start, outs, all, names, k1, k2, k3, k5, k6, k4⟩
  refine ⟨t, before, texts, cmds, start, outs, all, names, k1, k2, k3, k5, k6, fun E F H hs hH ha g1 g2 g3 its hits T ρ g4 g5 hall => k4 L.contracts E U H g1 g2 g3 its hits T ρ g4 g5 hall fun e he => ?_⟩
  -- the pipeline cannot fail
  obtain ⟨t, ht⟩ := (verified_run i L hstep hshape hf h c E F hs hH ha).2.1 (.error e) ⟨cs, hc, he⟩
  cases ht

end

end Flowtract.Verify
