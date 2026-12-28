import Flowtract.Translate.Said.Shown
import Flowtract.GoogleSql.Tree.Script.OneWorld

/-!
# Flowtract.Translate.ReferenceAnswered — a written script whose calls are answered statement by statement

`step_shown_run` supposes that the clock and the answers of outside processing of the written script are those of worlds of the product, one per node, and that the pipeline cannot fail in any of them. Here the script brings its own:
`V j k` is the clock, the values of functions and the answers of the statement that begins at `k` and whose clock shows `j`. What is supposed of them is what the declared contracts say of the run (`Contract.Kept`), and that a function whose
value rests on its arguments only gives the same value in every statement. That these answers are among those a goal speaks about is then proved (`conforms_voiced`), and that the pipeline cannot fail is asked in worlds that follow the
contracts only, which is where a verification has shown it.

Not here: the answers of processing that a script starts as a statement of its own (CALL of a procedure, or EXECUTE IMMEDIATE, that rests on contracts). `Told` has no such form for a delivered translation yet.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree (Part Scope State Tables Item Meaning Decls Node SameRows Left ReadJob Command Generates)
open Flowtract.GoogleSql.Tree.Reference (Leg Chained ChainFails)
open GoogleSql.Core (RunWorld)
open Flowtract.GoogleSql.Tree.Control (Flow)

/-- 意味: スクリプトの文ごとの答え `V` を、ノードごとの世界にしたもの。どのノードも、選んだ時刻の文の答えを持つ。 -/
def voices (V : Nat → Nat → GoogleSql.Core.World) : Nat → Nat → String → GoogleSql.Core.World := fun j k _ => (V j k).voiced ""

/-- 意味: `KeepsJobsShown` のうち、時刻と外の答えを、書かれたスクリプトの文ごとの答え `V` から取ったもの。`one τ σ` は、どのノードにも、選んだ時刻の文の答えを与えた、1 つの実行の世界である。

* `V` は、契約 `con` の述べることを満たし（`Contract.Kept`）、引数だけで値の決まる関数には、実行の世界 `E` と同じ値を与え、どの答えも、契約の述べる列を持つ
* `normal` は、時刻が後戻りせず、契約に従う世界についてだけ求める
* 成功した実行の結果は、契約に従う世界での、検証の対象にした文の結果である -/
def KeepsAnswered (D : Decls) (con : List GoogleSql.Core.Contract) (E : RunWorld) (normal : RunWorld → (String → Nat) → Prop) (L : String → Prop) (Out : GoogleSql.Tree.Fading → Prop) (all : List Command) (names : List String)
    (t : Desk) (before : Scope) (texts : List String) (cmds : List Command) (start : GoogleSql.Tree.Names) (outs : List (String × String)) {U : Type} (T : Nat → FullTables U) (its : List (String × Item)) (ns : List Node) : Prop :=
  let S := fun N : Meaning => GoogleSql.Tree.before (T N.moment).stored its start N
  ∀ (V : Nat → Nat → GoogleSql.Core.World), (∀ j k, (V j k).Lasts E.fns ∧ GoogleSql.Tree.Regular D (V j k)) → (∀ c ∈ con, c.Kept E names V) →
    let one := fun τ σ : String → Nat => E.with names fun n => voices V (τ n) (σ n) n
    (∀ τ σ ρ : String → Nat, Rising names τ → Tied T ρ → (one τ σ).Conforms con → normal (one τ σ) ρ) →
    ∀ (js : List (ReadJob Part)) (ps : List (Flow Part)), t.readJobs 0 before texts = some js → FromTexts t 0 texts ps js →
    ∀ (W : GoogleSql.Tree.Reference.World) (P : String → Bool) (S' : Meaning → Tables) (O : State), Overdue L all (voices V) W.Gone → W.there = (start.has.lookup ·) →
      Aged D (voices V) L Out before start S S' O → W.ViewsBut (fun N => (T N.moment).stored) its start (fun n => ∃ f, Out f ∧ f.table = n) S' → (∀ M n r, P n = true → ¬ S M n r) →
    (∀ j k, ∃ k' u, W.meaning j k none = (GoogleSql.Tree.meaning D (V j k') "").on u) → (∀ j k z, z ≠ none → Generates (W.meaning j k z)) →
    ∀ (lasts : String → Bool) (codes : List Leg) (F : List (String × GoogleSql.Tree.FunDef)) (Q : List (String × GoogleSql.Tree.Reference.Procedure)) (b : Nat),
      JobsTold D (voices V) W S' (fun _ => True) (fun n => ∃ c ∈ cmds, n ∈ c.touched) lasts (fun _ => True) P (.first F O Q) codes ps js →
    (∀ m, Chained W lasts codes { funs := F, tables := O, procs := Q, now := b } m → ∀ new, Left m.tables outs new →
        ∃ τ σ ρ, Rising names τ ∧ Tied T ρ ∧ (one τ σ).Conforms con ∧
          ∃ its', GoogleSql.Tree.Nodes.EvAt (fun n => (T (ρ n)).stored) (fun m => GoogleSql.Tree.meaning D ((one τ σ).at m) m) its ns (.ok its') ∧ SameRows outs m.tables its') ∧
      ¬ ChainFails W lasts codes { funs := F, tables := O, procs := Q, now := b }

/-- 題名: ノードごとの世界について示したことは、書かれたスクリプトの文ごとの答えについても成り立つ

変数:
* `con` — 契約
* `E` — 実行の世界
* `h` — ノードごとの世界についての結論 -/
theorem KeepsJobsShown.answered {D : Decls} {con : List GoogleSql.Core.Contract} {E : RunWorld} {normal : RunWorld → (String → Nat) → Prop} {L : String → Prop} {Out : GoogleSql.Tree.Fading → Prop} {all : List Command}
    {names : List String} {t : Desk} {before : Scope} {texts : List String} {cmds : List Command} {start : GoogleSql.Tree.Names} {outs : List (String × String)} {U : Type} {T : Nat → FullTables U} {its : List (String × Item)} {ns : List Node}
    (hE : E.Conforms con) (h : KeepsJobsShown D E normal L Out all names t before texts cmds start outs T its ns) : KeepsAnswered D con E normal L Out all names t before texts cmds start outs T its ns := by
  intro V hV hc one hn js ps hj hp W P S' O hg hW ha hS hP hA hZ lasts codes F Q b hs
  have conf := GoogleSql.Core.conforms_voiced hE hc
  have key := h (voices V) (fun j k n => ⟨(hV j k).1, (hV j k).2.known, fun c hc s => (hV j k).2.width c hc _⟩) (fun τ σ ρ h1 h2 => hn τ σ ρ h1 h2 (conf τ σ)) js ps hj hp W P S' O hg hW ha hS hP
    (fun n j k => by
      obtain ⟨k', u, e⟩ := hA j k
      exact ⟨k', u, e.trans (by unfold voices; rw [GoogleSql.Tree.meaning_voiced])⟩) hZ lasts codes F Q b hs
  refine ⟨fun m hm new hl' => ?_, key.2⟩
  obtain ⟨τ, σ, ρ, h1, h2, its', h3, h4⟩ := key.1 m hm new hl'
  exact ⟨τ, σ, ρ, h1, h2, conf τ σ, its', h3, h4⟩

section
variable {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered}

/-- **The nodes of a delivered translation permit the script as it is written, whatever each statement is answered.** False only if two calls of a script could be given answers that the contracts permit in the run, and that no one world
following the contracts holds together: a script that calls one function twice and is answered differently, where the contract promises nothing about it, is a run the theorem speaks about.

題名: 渡された変換のどのノードについても、書かれたスクリプトの文ごとの時刻と外の処理の答えは、契約に従う 1 つの世界にまとまり、その世界で、書かれたジョブを順に行うどの成功する実行も許され、書かれたジョブはどれも失敗しない

扱うスクリプトの形と、ほかの仮定は、`step_shown_run` のとおりである。文ごとの答え `V` について仮定するのは、宣言した契約がこの実行について述べること（`Contract.Kept`）と、引数だけで値の決まる関数が、どの文でも同じ値を返すことである。
同じ関数の 2 度の呼び出しが違う答えを返すことは、契約が同じ結果を約束していないかぎり、含まれる。パイプラインが失敗しえないことは、契約に従う世界についてだけ仮定する。

述べていないこと: スクリプトが 1 つの文として始める外の処理（契約で扱う CALL と EXECUTE IMMEDIATE）の答え。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `cs` — 渡された契約の全体
* `p` — 場合。例: どのテーブルも既に在り、全件更新は求められていない
* `n` — ノード
* `l`、`r` — その前のノードと、後のノード -/
theorem step_answered_run (h : step sha i = .done format toFile d) {cs : List ContractDecl} (hc : contractsOf sha i = .ok cs) (p : String → GoogleSql.Core.Branch) {n : CoreNode}
    {l r : List CoreNode} (hl : d.nodes = l ++ n :: r) :
    ∃ rep ds, i.reading.report = some rep ∧ Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ ∃ sql snap tables moved fades, queryOf cs raw = .ok sql ∧
      OriginWith snap (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables moved raw sql fades n.source ∧
      (((∀ y ∈ n.source.nodes n.name (p n.name), y.gate = none) ∧ OneQuery snap (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) tables moved raw sql n.source) ∨
      ∃ t before texts cmds start outs all names,
        OfJobs (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables moved raw (p n.name) t before texts cmds (.script start outs all names) ∧
        t.follows before texts = true ∧ outs.map (·.2) = n.source.left n.name ∧
        GoogleSql.Tree.Extended (dueOf i.ages raw tables fades) cmds all ∧ (addedWarning n.name ∉ d.warnings → ∃ k, GoogleSql.Tree.Asserted k cmds all) ∧
        ((copyWarning n.name ∉ d.warnings ∨ ∃ k, GoogleSql.Tree.Asserted k cmds all) → ∃ is : List Nat, is.Pairwise (· < ·) ∧ (∀ i ∈ is, i < all.length) ∧
        ∀ (con : List GoogleSql.Core.Contract) (E : RunWorld), E.Conforms (d.declsAt con p).contracts → ∀ (U : Type) (H : String → FullTables U), (∀ k, (H k).Fits (d.inputs ++ d.present p)) → (∀ k, (d.declsAt con p).Fits (H k).kept) →
          (∀ m, GoogleSql.Tree.Regular (d.caseDecls cs p) (E.at m)) →
          ∀ its, GoogleSql.Tree.Nodes.EvAt (fun m => (H m).stored) (fun m => GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at m) m) [] (l.flatMap fun m => m.source.nodes m.name (p m.name)) (.ok its) →
            ∀ T : Nat → FullTables U, d.Moments con p raw tables H T →
              KeepsAnswered (d.caseDecls cs p) (d.declsAt con p).contracts E (fun E' ρ => ∀ e, ¬ d.EvAt cs p E' (withMoments H (n.source.nodes n.name (p n.name)) T ρ) (.error e)) (fun m => copyWarning n.name ∉ d.warnings ∧ Lapses i.ages raw fades n.source.isUpdate cmds m)
                (fun f => copyWarning n.name ∉ d.warnings ∧ f ∈ expiring tables) all names t before texts cmds start outs T its (n.source.nodes n.name (p n.name)))) := by
  obtain ⟨rep, ds, h1, h2, raw, h3, h4, sql, snap, tables, moved, fades, h5, h6, h7⟩ := step_shown_run h hc p hl
  refine ⟨rep, ds, h1, h2, raw, h3, h4, sql, snap, tables, moved, fades, h5, h6, h7.imp_right ?_⟩
  rintro ⟨t, before, texts, cmds, start, outs, all, names, k1, k2, k3, k6, k7, k4⟩
  refine ⟨t, before, texts, cmds, start, outs, all, names, k1, k2, k3, k6, k7, fun hall => ?_⟩
  obtain ⟨is, i1, i2, k5⟩ := k4 hall
  exact ⟨is, i1, i2, fun con E hE U H g1 g2 g3 its hits T g4 => (k5 con E U H g1 g2 g3 its hits T g4).2.answered hE⟩

end

end Flowtract.Translate
