import Flowtract.GoogleSql.Tree.Script.ReferenceLimits
import Flowtract.Translate.ReferenceNodes
import Flowtract.Translate.Said.Kinds

/-!
# Flowtract.Translate.ReferenceSaid — forms of scripts for which the nodes permit the written script, with nothing left to ask of the reading

`step_written_run` asks for `Matched`. For the forms of `Reference.Says` — statements on tables, DECLARE, SET of one variable, IF, CASE WHEN and RAISE, in any nesting — `step_said_run` has it from the reading. What it still asks:

* `Says`: that `code` is the parse, place by place, relative to `Stmt` and `Command`;
* that the times and the answers of the outside of the written script are those of a world of the product (`hA`): for the time `j` at which a statement reads the clock and the time `k` at
  which it is run, which differ only inside a transaction (there `j` is its start). It is asked for all `j` and `k`, so that the forms of a transaction can be added to `Says`; for a script
  without one only `j = k` matters;
* that no view the script reads depends on a table it writes (`World.Still`; `Translate.step_live_run` has it from the translation);
* the premises of `step_written_run`: one job, a node that the answer does not name with `works_on_copy` (or to which only checks of keys were added), a pipeline that cannot fail, rows that go by expiration only where a table has one and only past their age (`Overdue`), and the contents of the tables: an input that is only read may change between two statements (`Delivered.Moments`, the warning `statement_in_parts`).
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree (Part Shape Scope State Tables Item Meaning Decls Node SameRows Left ReadJob)
open Flowtract.GoogleSql.Tree.Reference (Code Memory Says Role mark marks)
open GoogleSql.Core (RunWorld)
open Flowtract.GoogleSql.Tree.Control (Flow)

/-- One job is spoken of, so the variables are those of job 0.

意味: スクリプトの場所の役目。変数の名前も、文の種類と対象も、書かれた型も、構文木だけから取る。テーブルについての文と、IF、CASE WHEN の条件と、1 つの変数の SET と、DECLARE のほかは、証明が扱わない `other` である。 -/
def partRole (a : Part) : Role := match a.shape with
  | .statement _ | .routine _ | .change => .plain a.kind
  | .test none _ => .test
  | .set name _ => .sets (varTableOf 0 name)
  | .declare names _ _ => .declares (names.map (varTableOf 0)) a.kind
  | _ => .other

/-- 意味: `KeepsWritten` のうち、`Says` の形のスクリプトについてのもの。`Matched` は求めない。 -/
def KeepsSaid (D : Decls) (E : RunWorld) (normal : RunWorld → (String → Nat) → Prop) (L : String → Prop) (Out : GoogleSql.Tree.Fading → Prop) (all : List GoogleSql.Tree.Command) (is : List Nat) (names : List String) (t : Desk) (before : Scope) (texts : List String) (start : GoogleSql.Tree.Names)
    (outs : List (String × String)) {U : Type} (T : Nat → FullTables U) (its : List (String × Item)) (ns : List Node) : Prop :=
  ∀ (world : Nat → Nat → String → GoogleSql.Core.World), (∀ j k n, (world j k n).Lasts E.fns ∧ GoogleSql.Tree.Regular D (world j k n)) →
    (∀ τ σ ρ : String → Nat, Rising names τ → Tied T ρ → normal (E.with names fun n => world (τ n) (σ n) n) ρ) → ∀ (x : ReadJob Part) (p : Flow Part), t.readJobs 0 before texts = some [x] → FromTexts t 0 texts [p] [x] →
    ∀ (W : GoogleSql.Tree.Reference.World) (rd wr : String → Prop) (S' : Meaning → Tables) (O : State), Overdue L all world W.Gone → W.there = (start.has.lookup ·) →
      Aged D world L Out before start (fun N => GoogleSql.Tree.before (T N.moment).stored its start N) S' O → GoogleSql.Tree.Reference.Wrote wr O → W.Still rd wr S' →
    (∀ n j k, ∃ k' u, W.meaning j k none = (GoogleSql.Tree.meaning D (world j k' n) n).on u) →
    ∀ r : Flow (GoogleSql.Tree.Reading Part), p.Reads (mark 0) false (GoogleSql.Tree.withMeanings (marks is.length) x.2) r → (∀ a ∈ r.places, a.Uses rd wr) →
    ∀ (code : Code) (Γ : GoogleSql.Tree.Reference.Scene), Says W partRole isScriptVar {} code p r Γ → ∀ k : Nat,
    let M := fun (τ σ : String → Nat) (m : String) => GoogleSql.Tree.meaning D ((E.with names fun n => world (τ n) (σ n) n).at m) m
    (∀ m, code.Succeeds W k { tables := O } m → ∀ new, Left m.tables outs new →
        ∃ τ σ ρ, Rising names τ ∧ Tied T ρ ∧ ∃ its', GoogleSql.Tree.Nodes.EvAt (fun n => (T (ρ n)).stored) (M τ σ) its ns (.ok its') ∧ SameRows outs m.tables its') ∧
      ∀ m, ¬ code.Run W k { tables := O } (.failed m)

/-- The functions for the length and the digits of a type have their meaning in every world: no contract of the project has their names. -/
theorem case_limiting (d : Delivered) (cs : List ContractDecl) (p : String → GoogleSql.Core.Branch) (w : GoogleSql.Core.World) (m : String) : (GoogleSql.Tree.meaning (d.caseDecls cs p) w m).Limiting := by
  refine GoogleSql.Tree.Reference.limiting_meaning fun e he => ?_
  have he : e ∈ externs cs := he
  have key : ∀ s, GoogleSql.Tree.hasMeaning ("GoogleSQL:" ++ s) ≠ false → e.name ≠ "GoogleSQL:" ++ s := fun s hu hs => absurd (hs ▸ (externs_not_builtin cs e he s hs).2) hu
  exact ⟨key "$type_length" (by decide +kernel), key "$type_digits" (by decide +kernel)⟩

theorem KeepsWritten.said {D : Decls} {E : RunWorld} {normal : RunWorld → (String → Nat) → Prop} {L : String → Prop} {Out : GoogleSql.Tree.Fading → Prop} {all : List GoogleSql.Tree.Command} {is : List Nat} {names : List String} {t : Desk} {before : Scope} {texts : List String} {start : GoogleSql.Tree.Names}
    {outs : List (String × String)} {U : Type} {T : Nat → FullTables U} {its : List (String × Item)} {ns : List Node} (h : KeepsWritten D E normal L Out all is names t before texts start outs T its ns)
    (own : ∀ M n r, isScriptVar n = true → ¬ GoogleSql.Tree.before (T M.moment).stored its start M n r)
    (limits : ∀ w m, (GoogleSql.Tree.meaning D w m).Limiting) :
    KeepsSaid D E normal L Out all is names t before texts start outs T its ns := by
  intro world hw normal x p hj hp W rd wr S' O hg hW ha hwr hS hA r hr hu code Γ hc k
  refine h world hw normal x p hj hp W isScriptVar rd wr S' O hg hW ha hwr hS own r hr code [] Γ ?_ k
  rw [hc.trail]
  refine (GoogleSql.Tree.Reference.said_matched (fun a j k ha => ?_) (fun a k M ha hM => ?_) hc (fun _ _ => trivial) _ ?_ hu).weaker (Γ := .first [] O) fun _ _ _ => trivial
  · unfold GoogleSql.Tree.Reference.Placed
    rw [ite_eq_left ha]
    exact ⟨⟨0, hA _ j k⟩, fun i _ => hA _ j k⟩
  · unfold GoogleSql.Tree.Reference.Placed at hM
    rw [ite_eq_left ha] at hM
    obtain ⟨⟨i, k', u, rfl⟩, _⟩ := hM
    have := limits (world k k' (nodeOf names is i)) (nodeOf names is i)
    exact ⟨this.same, this.fits⟩
  · have := GoogleSql.Tree.Reference.numbered_map (fun x => x) r
    rw [this]; exact GoogleSql.Tree.Reference.map_same r

section
variable {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered}

/-- **The nodes of a delivered translation permit the script as it is written**, for scripts of statements on tables, DECLARE, SET of one variable, IF, CASE WHEN and RAISE.

題名: 渡された変換のどのノードについても、テーブルについての文と、DECLARE と、1 つの変数の SET と、IF と、CASE WHEN と、RAISE だけのスクリプトでは、書かれたスクリプトのどの成功する実行も、検証の対象にした文の並びに許され、書かれたスクリプトは失敗しない

書かれたスクリプト `code` は、構文木と、場所ごとに読んだ文から決まる（`Says`）。文から文の木への対応は、解析器の答えによる。変数を読む式は、答えの中の変数を、変数を読む関数に直したものである。変数に入れる値の式は、書かれた式か、その CAST か、その CAST に変数の型の長さか桁数の制限を当てはめたものとして読んだものに限る（`Assigns`）。書かれたスクリプトの書いた行が期限によって消えることは、`step_written_run` のとおりに含む。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `cs` — 渡された契約の全体
* `p` — 場合。例: どのテーブルも既に在り、全件更新は求められていない
* `n` — ノード
* `l`、`r` — その前のノードと、後のノード -/
theorem step_said_run (h : step sha i = .done format toFile d) {cs : List ContractDecl} (hc : contractsOf sha i = .ok cs) (p : String → GoogleSql.Core.Branch) {n : CoreNode}
    {l r : List CoreNode} (hl : d.nodes = l ++ n :: r) :
    ∃ rep ds, i.reading.report = some rep ∧ Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ ∃ sql snap tables moved fades, queryOf cs raw = .ok sql ∧
      OriginWith snap (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables moved raw sql fades n.source ∧
      (((∀ y ∈ n.source.nodes n.name (p n.name), y.gate = none) ∧ OneQuery snap (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) tables moved raw sql n.source) ∨
      ∃ t before texts cmds start outs all names,
        OfJobs (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables moved raw (p n.name) t before texts cmds (.script start outs all names) ∧
        t.follows before texts = true ∧ outs.map (·.2) = n.source.left n.name ∧
        GoogleSql.Tree.Extended (dueOf i.ages raw tables fades) cmds all ∧ (addedWarning n.name ∉ d.warnings → ∃ k, GoogleSql.Tree.Asserted k cmds all) ∧
        ViewsClear l p cmds ∧
        ((copyWarning n.name ∉ d.warnings ∨ ∃ k, GoogleSql.Tree.Asserted k cmds all) → ∃ is : List Nat, is.Pairwise (· < ·) ∧ (∀ i ∈ is, i < all.length) ∧
        ∀ (con : List GoogleSql.Core.Contract) (E : RunWorld) (U : Type) (H : String → FullTables U), (∀ k, (H k).Fits (d.inputs ++ d.present p)) → (∀ k, (d.declsAt con p).Fits (H k).kept) →
          (∀ m, GoogleSql.Tree.Regular (d.caseDecls cs p) (E.at m)) →
          ∀ its, GoogleSql.Tree.Nodes.EvAt (fun m => (H m).stored) (fun m => GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at m) m) [] (l.flatMap fun m => m.source.nodes m.name (p m.name)) (.ok its) →
            ∀ T : Nat → FullTables U, d.Moments con p raw tables H T → (splitWarning n.name ∈ d.warnings → ∀ i j, T i = T j) →
              KeepsSaid (d.caseDecls cs p) E (fun E' ρ => ∀ e, ¬ d.EvAt cs p E' (withMoments H (n.source.nodes n.name (p n.name)) T ρ) (.error e)) (fun m => copyWarning n.name ∉ d.warnings ∧ Lapses i.ages raw fades n.source.isUpdate cmds m) (fun f => copyWarning n.name ∉ d.warnings ∧ f ∈ expiring tables) all is names t before texts start outs T its (n.source.nodes n.name (p n.name)))) := by
  obtain ⟨rep, ds, h1, h2, raw, h3, h4, sql, snap, tables, moved, fades, h5, h6, h7⟩ := step_written_run h hc p hl
  refine ⟨rep, ds, h1, h2, raw, h3, h4, sql, snap, tables, moved, fades, h5, h6, h7.imp_right ?_⟩
  rintro ⟨t, before, texts, cmds, start, outs, all, names, k1, k2, k3, k6, k7, k8, k4⟩
  refine ⟨t, before, texts, cmds, start, outs, all, names, k1, k2, k3, k6, k7, k8, fun hall => ?_⟩
  obtain ⟨is, i1, i2, k5⟩ := k4 hall
  exact ⟨is, i1, i2, fun con E U H g1 g2 g3 its hits T g4 g5 => have k := k5 con E U H g1 g2 g3 its hits T g4 g5; k.2.1.said (fun M => k.1 M.moment M) (case_limiting d cs p)⟩

end

end Flowtract.Translate
