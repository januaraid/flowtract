import Flowtract.Translate.Said.Shaped
import Flowtract.Verify.EndToEnd

/-!
# Flowtract.Verify.WrittenEstablished — what exit code 0 says about the scripts as they are written

`verified_written` joins `Translate.step_shaped_run`, whose premise is that the pipeline cannot fail, with `verified_run`, which shows it for an established verification. So a script as it is written cannot fail either.
-/

namespace Flowtract.Translate

/-- What the runs of a script are compared under may be replaced by anything that implies it. -/
theorem KeepsShaped.under {D : GoogleSql.Tree.Decls} {E : GoogleSql.Core.RunWorld} {normal normal' : GoogleSql.Core.RunWorld → (String → Nat) → Prop} {L : String → Prop} {Out : GoogleSql.Tree.Fading → Prop} {all : List GoogleSql.Tree.Command} {names : List String} {lasts : String → Bool}
    {before : GoogleSql.Tree.Scope} {cmds : List GoogleSql.Tree.Command} {start : GoogleSql.Tree.Names} {outs : List (String × String)} {U : Type} {T : Nat → FullTables U} {its : List (String × GoogleSql.Tree.Item)} {ns : List GoogleSql.Tree.Node} {F : List (String × GoogleSql.Tree.FunDef)} {ys : List ShapedJob}
    (h : KeepsShaped D E normal L Out all names lasts before cmds start outs T its ns F ys) (hn : ∀ E' ρ, normal' E' ρ → normal E' ρ) : KeepsShaped D E normal' L Out all names lasts before cmds start outs T its ns F ys :=
  fun world hw hx => h world hw fun τ σ ρ h1 h2 => hn _ _ (hx τ σ ρ h1 h2)

end Flowtract.Translate

namespace Flowtract.Verify

open Flowtract.Translate
open GoogleSql.Core (RunWorld)

section
variable {sha : ByteArray → String} {si : StepInput} {format : Cli.Format} {toFile : Bool} {U : Type}

/-- 意味: 実行の世界 `E` と、文ごとに見つかるテーブルの内容 `H` が、検証の前提をすべて満たすこと。宣言、契約、変換の外の前提、作者の述べた前提である。 -/
def Premised (i : Input) (L : Project) (c : Case) (E : RunWorld) (H : String → FullTables U) : Prop :=
  ∃ F : FullTables U, Setting i.translation i.unread L.contracts c E F ∧ i.translation.Holds c H F ∧ ∀ a ∈ i.stated, ∀ d : AssumptionDef, L.assume a = some d.toPremise → @d.holds (i.model.moment E) F.kept

/-- **Where the verification is established, the scripts as they are written cannot fail, and leave only what was verified.** The premise of `step_shaped_run` that the pipeline cannot fail is not assumed here: it follows from exit code 0.

題名: （カーネルの答えが正しいという仮定のもとで）終了コード 0 のとき、前提をすべて満たす入力で、どのノードの書かれたスクリプトも、別に示すことが成り立つなら、失敗せず、残すテーブルは、検証の対象にした文の並びでも許される

`KeepsShaped` の中で、パイプラインが失敗しえないことの代わりに求めるのは、書かれたスクリプトの時刻と外部の答えを持つどの世界も、検証の前提を満たすこと（`Premised`）だけである。

残る仮定: `verified_run` の前提と、`step_shaped_run` の仮定のうち、パイプラインが失敗しえないことのほかのもの。その中には、検査が別に示すこととして返したもの（`GoogleSql.Tree.Reference.Owed.Met`）と、名前の部分が 3 つでないテーブルが実行の前に無いことがある。どちらも、終了コード 0 からは出ない。

変数:
* `sha`、`si`、`format`、`toFile` — 変換の段の引数と、出力の指定
* `i`、`L`、`c`、`E` — `verified_run` と同じ
* `H` — パイプラインの文ごとの、見つけるテーブルの内容
* `T` — 時点ごとの、テーブルの内容
* `cs` — 渡された契約の全体
* `n` — ノード
* `l`、`r` — その前のノードと、後のノード -/
theorem verified_written (i : Input) (L : Project) (hstep : step sha si = .done format toFile i.translation) (hshape : L.toReqLib.shape = (libOf i.consts).toReqLib.shape)
    (hf : FactsHold i L) (h : Cli.exitCode (outcome i) = 0) {cs : List ContractDecl} (hc : contractsOf sha si = .ok cs) (c : Case) {n : CoreNode} {l r : List CoreNode}
    (hl : i.translation.nodes = l ++ n :: r) :
    ∃ rep ds, si.reading.report = some rep ∧ Proto.Descriptors.ofFileDescriptorSet si.descriptor = .ok ds ∧ ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧
      ∃ sql snap tables moved fades, queryOf cs raw = .ok sql ∧
      OriginWith snap (deskOf ds si.responses cs (i.translation.treeDecls cs).env tables raw) si.ages tables moved raw sql fades n.source ∧
      (((∀ y ∈ n.source.nodes n.name (c n.name), y.gate = none) ∧ OneQuery snap (deskOf ds si.responses cs (i.translation.treeDecls cs).env tables raw) tables moved raw sql n.source) ∨
      ∃ t before texts cmds start outs all names ys,
        OfJobs (deskOf ds si.responses cs (i.translation.treeDecls cs).env tables raw) si.ages tables moved raw (c n.name) t before texts cmds (.script start outs all names) ∧
        t.shapes before texts = .ok ys ∧ outs.map (·.2) = n.source.left n.name ∧
        ((copyWarning n.name ∉ i.translation.warnings ∨ ∃ k, GoogleSql.Tree.Asserted k cmds all) →
        ∀ (E : RunWorld) (H : String → FullTables U), (∀ k, (H k).Fits (i.translation.inputs ++ i.translation.present c)) → (∀ k, (i.translation.declsAt L.contracts c).Fits (H k).kept) →
          (∀ m, GoogleSql.Tree.Regular (i.translation.caseDecls cs c) (E.at m)) →
          ∀ its, GoogleSql.Tree.Nodes.EvAt (fun m => (H m).stored) (fun m => GoogleSql.Tree.meaning (i.translation.caseDecls cs c) (E.at m) m) [] (l.flatMap fun m => m.source.nodes m.name (c m.name)) (.ok its) →
            ∀ T : Nat → FullTables U, i.translation.Moments L.contracts c raw tables H T → (splitWarning n.name ∈ i.translation.warnings → ∀ i j, T i = T j) →
              (∀ (M : GoogleSql.Tree.Meaning) m r, isScriptVar m = true ∨ t.stays before m = false → ¬ GoogleSql.Tree.before (T M.moment).stored its start M m r) →
              KeepsShaped (i.translation.caseDecls cs c) E (fun E' ρ => Premised i L c E' (withMoments H (n.source.nodes n.name (c n.name)) T ρ)) (fun m => copyWarning n.name ∉ i.translation.warnings ∧ Lapses si.ages raw fades n.source.isUpdate cmds m)
                (fun f => copyWarning n.name ∉ i.translation.warnings ∧ f ∈ expiring tables) all names (t.stays before) before cmds start outs T its (n.source.nodes n.name (c n.name)) (GoogleSql.Tree.ownedDefs t.env before.funs) ys)) := by
  obtain ⟨rep, ds, h1, h2, raw, h3, h4, sql, snap, tables, moved, fades, h5, h6, h7⟩ := step_shaped_run hstep hc c hl
  refine ⟨rep, ds, h1, h2, raw, h3, h4, sql, snap, tables, moved, fades, h5, h6, h7.imp_right ?_⟩
  rintro ⟨t, before, texts, cmds, start, outs, all, names, ys, k1, k2, k3, -, -, k4⟩
  refine ⟨t, before, texts, cmds, start, outs, all, names, ys, k1, k2, k3, fun hall E H g1 g2 g3 its hits T g4 g5 own => (k4 hall L.contracts E U H g1 g2 g3 its hits T g4 g5 own).under ?_⟩
  rintro E' ρ ⟨F, hs, hH, ha⟩ e he
  -- the pipeline cannot fail
  obtain ⟨t, ht⟩ := (verified_run i L hstep hshape hf h c E' F hs hH ha).2.1 (.error e) ⟨cs, hc, he⟩
  cases ht

end

end Flowtract.Verify
