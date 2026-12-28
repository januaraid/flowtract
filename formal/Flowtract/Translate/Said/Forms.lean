import Flowtract.GoogleSql.Tree.Script.Said.Told
import Flowtract.Translate.Said.Kinds
import Flowtract.Translate.ReferenceSaid
import Flowtract.Translate.Said.Outside
import Flowtract.Translate.Sends

/-!
# Flowtract.Translate.Said.Forms — the nodes permit the written script, for the forms of `Told`

`step_said_run` speaks of the forms of `Reference.Says`; `step_told_run` of those of `Reference.Told`, which has rules for them and besides: blocks, handlers that always fail, CASE x WHEN, SET of several variables, statements with
checks, functions, WHILE, REPEAT, LOOP, FOR, transactions, and RETURN outside loops and the statements of a handler (`Code.trail`). It begins where a script begins, with nothing written by the
script, but with the tables from before that can lose rows (`Scene.first F O`); rows of these, of inputs and of earlier nodes can expire on the way (`Aged`).

What it asks besides what `step_said_run` asks:

* every place that was read counts among those whose names are in `rd` and `wr`, also one behind a RAISE (`Flow.every`);
* the names `P` of the tables that Flowtract itself makes in the script are none of a table that was there before. For the variables (`isScriptVar`) this holds of every delivered translation (`step_written_run`). For a script with ROLLBACK the names of the
  copies belong to them (`heldName`), and that neither the table of the node nor a declared table has such a name is checked (`Desk.apart_held`);
* where `SET @@time_zone` set a zone, GENERATE_ARRAY has its meaning (`Generates`); without one this is proved;
* the premises in the constructors of `Told`.

That a delivered translation has the shapes `Told` asks for is what `Told` is asked for; the parts shown so far are `read_shut`, `leave_empty`, `turns_whilst`, `turns_repeats`, `turns_loop`, `listed_rounds`, `made_restored` and the tests `laysB`, `picksB`, `keepsB`.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree (Part Shape Scope Tables Item Meaning Decls Node SameRows Left ReadJob Generates)
open Flowtract.GoogleSql.Tree.Reference (Code Memory Told PlaceKind Scene mark marks Matched Placed places Between JobsMatched Chained ChainFails)
open GoogleSql.Core (RunWorld)
open Flowtract.GoogleSql.Tree.Control (Flow)

/-- 意味: 時刻 `k` に始まるどれかの文に選べる意味。 -/
def AnyAt (D : Decls) (world : Nat → Nat → String → GoogleSql.Core.World) (k : Nat) (M : Meaning) : Prop :=
  ∃ k' n u, M = (GoogleSql.Tree.meaning D (world k k' n) n).on u

/-- 意味: `KeepsWritten` のうち、`Told` の形のスクリプトについてのもの。`Matched` は求めない。`P` は、Flowtract がスクリプトの中に作るテーブルの名前であること。書かれたスクリプトの周りで期限によって消える行は、`L` のテーブルの、期限を過ぎた行だけとする（`Overdue`）。 -/
def KeepsTold (D : Decls) (E : RunWorld) (normal : RunWorld → (String → Nat) → Prop) (L : String → Prop) (Out : GoogleSql.Tree.Fading → Prop) (all : List GoogleSql.Tree.Command) (is : List Nat) (names : List String) (t : Desk) (before : Scope) (texts : List String) (start : GoogleSql.Tree.Names)
    (outs : List (String × String)) {U : Type} (T : Nat → FullTables U) (its : List (String × Item)) (ns : List Node) : Prop :=
  let S := fun N : Meaning => GoogleSql.Tree.before (T N.moment).stored its start N
  ∀ (world : Nat → Nat → String → GoogleSql.Core.World), (∀ j k n, (world j k n).Lasts E.fns ∧ GoogleSql.Tree.Regular D (world j k n)) →
    (∀ τ σ ρ : String → Nat, Rising names τ → Tied T ρ → normal (E.with names fun n => world (τ n) (σ n) n) ρ) → ∀ (x : ReadJob Part) (p : Flow Part), t.readJobs 0 before texts = some [x] → FromTexts t 0 texts [p] [x] →
    ∀ (W : GoogleSql.Tree.Reference.World) (P : String → Bool) (rd wr : String → Prop) (S' : Meaning → Tables) (O : GoogleSql.Tree.State), Overdue L all world W.Gone → W.there = (start.has.lookup ·) →
      Aged D world L Out before start S S' O → GoogleSql.Tree.Reference.Wrote wr O → W.Still rd wr S' → (∀ M n r, P n = true → ¬ S M n r) →
    (∀ n j k, ∃ k' u, W.meaning j k none = (GoogleSql.Tree.meaning D (world j k' n) n).on u) → (∀ j k z, z ≠ none → Generates (W.meaning j k z)) →
    ∀ r : Flow (GoogleSql.Tree.Reading Part), p.Reads (mark 0) false (GoogleSql.Tree.withMeanings (marks is.length) x.2) r → (∀ a ∈ r.every, a.Uses rd wr) →
    ∀ (code : Code) (F : List (String × GoogleSql.Tree.FunDef)) (Γ : Scene), Told S' P rd wr (AnyAt D world) (partKind (t.effectsAt texts) 0) W (.first F O) code.trail p r Γ → ∀ k : Nat,
    let M := fun (τ σ : String → Nat) (m : String) => GoogleSql.Tree.meaning D ((E.with names fun n => world (τ n) (σ n) n).at m) m
    (∀ m, code.Succeeds W k { funs := F, tables := O } m → ∀ new, Left m.tables outs new →
        ∃ τ σ ρ, Rising names τ ∧ Tied T ρ ∧ ∃ its', GoogleSql.Tree.Nodes.EvAt (fun n => (T (ρ n)).stored) (M τ σ) its ns (.ok its') ∧ SameRows outs m.tables its') ∧
      ∀ m, ¬ code.Run W k { funs := F, tables := O } (.failed m)

/-- A meaning of a statement does not depend on the moment at which it finds the tables. -/
theorem generates_on {M : Meaning} (h : Generates M) (u : Nat) : Generates (M.on u) := ⟨h.1, h.2, h.3⟩

/-- What a check says does not depend on the moment either. -/
theorem judging_on {M : Meaning} (h : M.Judging) (u : Nat) : (M.on u).Judging := ⟨h.1, h.2, h.3⟩

/-- GENERATE_ARRAY and arrays written out have their meaning in every world: no contract of the project has their names. -/
theorem case_makes (d : Delivered) (cs : List ContractDecl) (p : String → GoogleSql.Core.Branch) (w : GoogleSql.Core.World) (m : String) : Generates (GoogleSql.Tree.meaning (d.caseDecls cs p) w m) :=
  GoogleSql.Tree.generates_meaning fun e he => by
    constructor <;> intro h
    · have h1 := (externs_not_builtin cs e he "generate_array" h).2
      rw [h] at h1
      exact absurd h1 (by decide +kernel)
    · have h1 := (externs_not_builtin cs e he "$make_array" h).2
      rw [h] at h1
      exact absurd h1 (by decide +kernel)

/-- What `Told` says of a job is what `Matched` asks, with the meanings that the world of the run gives the statements; `o`: how many statements were read for the jobs before. -/
theorem told_places {Es : Nat → Part → Option GoogleSql.Tree.Reference.Effects} {D : Decls} {world : Nat → Nat → String → GoogleSql.Core.World} {names : List String} {is : List Nat} (limits : ∀ w m, (GoogleSql.Tree.meaning D w m).Limiting) (makes : ∀ w m, Generates (GoogleSql.Tree.meaning D w m)) (judges : ∀ w m, (GoogleSql.Tree.meaning D w m).Judging)
    {W : GoogleSql.Tree.Reference.World} {P : String → Bool} {rd wr : String → Prop} {S' : Meaning → Tables} (hS : W.Still rd wr S') (hP : ∀ M n r, P n = true → ¬ S' M n r)
    (hA : ∀ n j k, ∃ k' u, W.meaning j k none = (GoogleSql.Tree.meaning D (world j k' n) n).on u) (hZ : ∀ j k z, z ≠ none → Generates (W.meaning j k z)) (o : Nat) {r : Flow (GoogleSql.Tree.Reading Part)} (hu : ∀ a ∈ r.every, a.Uses rd wr)
    {code : Code} {p : Flow Part} {Γ Γ' : Scene} {j : Nat} (hc : Told S' P rd wr (AnyAt D world) (partKind Es j) W Γ code p r Γ') :
    Matched W S' P rd wr (Placed fun i => CanAt D world names is (o + i)) (places Part) Γ code r.numbered Γ' := by
  refine GoogleSql.Tree.Reference.told_matched (fun a j k ha => ?_) (fun a k M ha hM => ?_) (fun k M hM => ?_) (fun k M hM => ?_) (fun m N hN => ?_)
    (GoogleSql.Tree.Reference.placed_some fun _ _ => ⟨_, 0, 0, rfl⟩) hS (fun j k => let ⟨_, u, e⟩ := hA "" j k; e ▸ judging_on (judges _ _) u) hP hc _ ?_ hu
  · unfold GoogleSql.Tree.Reference.Placed
    rw [ite_eq_left ha]
    exact ⟨⟨0, hA _ j k⟩, fun i _ => hA _ j k⟩
  · unfold GoogleSql.Tree.Reference.Placed at hM
    rw [ite_eq_left ha] at hM
    obtain ⟨⟨i, k', u, e⟩, _⟩ := hM
    exact ⟨k', _, u, e⟩
  · obtain ⟨k', n, u, rfl⟩ := hM
    have := limits (world k k' n) n
    exact ⟨this.same, this.fits⟩
  · obtain ⟨k', n, u, rfl⟩ := hM
    exact (judging_on (judges _ _) u).compares
  · unfold GoogleSql.Tree.Reference.World.At at hN
    subst hN
    by_cases hz : m.zone = none
    · rw [hz]
      obtain ⟨k', u, e⟩ := hA "" (m.saved.elim m.now (·.time)) m.now
      rw [e]; exact generates_on (makes _ _) u
    · exact hZ _ _ _ hz
  · have := GoogleSql.Tree.Reference.numbered_map (fun x => x) r
    rw [this]; exact GoogleSql.Tree.Reference.map_same r

theorem KeepsWritten.told {D : Decls} {E : RunWorld} {normal : RunWorld → (String → Nat) → Prop} {L : String → Prop} {Out : GoogleSql.Tree.Fading → Prop} {all : List GoogleSql.Tree.Command} {is : List Nat} {names : List String} {t : Desk} {before : Scope} {texts : List String} {start : GoogleSql.Tree.Names}
    {outs : List (String × String)} {U : Type} {T : Nat → FullTables U} {its : List (String × Item)} {ns : List Node} (h : KeepsWritten D E normal L Out all is names t before texts start outs T its ns)
    (limits : ∀ w m, (GoogleSql.Tree.meaning D w m).Limiting) (makes : ∀ w m, Generates (GoogleSql.Tree.meaning D w m)) (judges : ∀ w m, (GoogleSql.Tree.meaning D w m).Judging) : KeepsTold D E normal L Out all is names t before texts start outs T its ns := by
  intro world hw normal x p hj hp W P rd wr S' O hg hW ha hw' hS hP hA hZ r hr hu code F Γ hc k
  refine h world hw normal x p hj hp W P rd wr S' O hg hW ha hw' hS hP r hr code F Γ ?_ k
  simpa only [Nat.zero_add] using told_places limits makes judges hS (fun M n r hn h => let ⟨r', h⟩ := ha.found.some h; hP M n r' hn h) hA hZ 0 hu hc

/-- **The jobs of a node, each of a form of `Told`.** `Between` says what is left of one job for the next.

意味: 書かれたジョブ `codes` が、読んだジョブ `js`（文字列から作ったスクリプトは `ps`）と、ジョブごとに `Told` の対応をし、ジョブの間が `Between` でつながること。`Es` は、外の処理について契約の述べる効果、`j` は、最初のジョブの番号、`P` と `Γ` は、それが使わない名前と、その前に見えるもの。`Q` は、読んだスクリプトのそれぞれに求めること。 -/
inductive JobsTold (D : Decls) (world : Nat → Nat → String → GoogleSql.Core.World) (Es : Nat → Part → Option GoogleSql.Tree.Reference.Effects) (W : GoogleSql.Tree.Reference.World) (S : Meaning → Tables) (rd wr : String → Prop) (lasts : String → Bool) (Q : Flow (GoogleSql.Tree.Reading Part) → Prop) :
    Nat → (String → Bool) → Scene → List Code → List (Flow Part) → List (ReadJob Part) → Prop
  | nil {j P Γ} : JobsTold D world Es W S rd wr lasts Q j P Γ [] [] []
  | cons {j P Γ c p x r Γ' P' Γ'' cs ps js} : (∀ M n r, P n = true → ¬ S M n r) → p.Reads (mark 0) false (GoogleSql.Tree.withMeanings (marks x.2.flatten.length) x.2) r → Q r →
      Told S P rd wr (AnyAt D world) (partKind Es j) W Γ c.trail p r Γ' → Between lasts P Γ' P' Γ'' → JobsTold D world Es W S rd wr lasts Q (j + 1) P' Γ'' cs ps js → JobsTold D world Es W S rd wr lasts Q j P Γ (c :: cs) (p :: ps) (x :: js)

/-- What is asked of every script that was read can be replaced by what follows for the statements of its job. -/
theorem JobsTold.imp {Es : Nat → Part → Option GoogleSql.Tree.Reference.Effects} {D : Decls} {world : Nat → Nat → String → GoogleSql.Core.World} {W : GoogleSql.Tree.Reference.World} {S : Meaning → Tables} {rd wr : String → Prop} {lasts : String → Bool} {Q Q' : Flow (GoogleSql.Tree.Reading Part) → Prop}
    {P : String → Bool} {Γ : Scene} {codes : List Code} {ps : List (Flow Part)} {js : List (ReadJob Part)} {j : Nat} (h : JobsTold D world Es W S rd wr lasts Q j P Γ codes ps js) :
    (∀ x ∈ js, ∀ (p : Flow Part) (n : Nat) r, p.Reads (mark 0) false (GoogleSql.Tree.withMeanings (marks n) x.2) r → Q r → Q' r) → JobsTold D world Es W S rd wr lasts Q' j P Γ codes ps js := by
  induction h with
  | nil => exact fun _ => .nil
  | cons hP hr hu hc hb _ ih => exact fun h => .cons hP hr (h _ List.mem_cons_self _ _ _ hr hu) hc hb (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem JobsTold.matched {Es : Nat → Part → Option GoogleSql.Tree.Reference.Effects} {D : Decls} {world : Nat → Nat → String → GoogleSql.Core.World} {names : List String} {is : List Nat} (limits : ∀ w m, (GoogleSql.Tree.meaning D w m).Limiting) (makes : ∀ w m, Generates (GoogleSql.Tree.meaning D w m)) (judges : ∀ w m, (GoogleSql.Tree.meaning D w m).Judging)
    {W : GoogleSql.Tree.Reference.World} {rd wr : String → Prop} {S' : Meaning → Tables} (hS : W.Still rd wr S') (hA : ∀ n j k, ∃ k' u, W.meaning j k none = (GoogleSql.Tree.meaning D (world j k' n) n).on u)
    (hZ : ∀ j k z, z ≠ none → Generates (W.meaning j k z)) {lasts : String → Bool} {P : String → Bool} {Γ : Scene} {codes : List Code} {ps : List (Flow Part)} {js : List (ReadJob Part)} {j : Nat} (h : JobsTold D world Es W S' rd wr lasts (fun r => ∀ a ∈ r.every, a.Uses rd wr) j P Γ codes ps js) :
    ∀ o, JobsMatched W S' rd wr lasts (CanAt D world names is) o P Γ codes ps js := by
  induction h with
  | nil => exact fun _ => .nil
  | cons hP hr hu hc hb _ ih => exact fun o => .cons hP hr (told_places limits makes judges hS hP hA hZ o hu hc) hb (ih _)

/-- 意味: `KeepsJobs` のうち、どのジョブも `Told` の形であるものについてのもの。`JobsMatched` は求めない。ほかは `KeepsTold` と同じ。 -/
def KeepsJobsTold (D : Decls) (E : RunWorld) (normal : RunWorld → (String → Nat) → Prop) (L : String → Prop) (Out : GoogleSql.Tree.Fading → Prop) (all : List GoogleSql.Tree.Command) (names : List String) (t : Desk) (before : Scope) (texts : List String) (start : GoogleSql.Tree.Names)
    (outs : List (String × String)) {U : Type} (T : Nat → FullTables U) (its : List (String × Item)) (ns : List Node) : Prop :=
  let S := fun N : Meaning => GoogleSql.Tree.before (T N.moment).stored its start N
  ∀ (world : Nat → Nat → String → GoogleSql.Core.World), (∀ j k n, (world j k n).Lasts E.fns ∧ GoogleSql.Tree.Regular D (world j k n)) →
    (∀ τ σ ρ : String → Nat, Rising names τ → Tied T ρ → normal (E.with names fun n => world (τ n) (σ n) n) ρ) → ∀ (js : List (ReadJob Part)) (ps : List (Flow Part)), t.readJobs 0 before texts = some js → FromTexts t 0 texts ps js →
    ∀ (W : GoogleSql.Tree.Reference.World) (P : String → Bool) (rd wr : String → Prop) (S' : Meaning → Tables) (O : GoogleSql.Tree.State), Overdue L all world W.Gone → W.there = (start.has.lookup ·) →
      Aged D world L Out before start S S' O → GoogleSql.Tree.Reference.Wrote wr O → W.Still rd wr S' → (∀ M n r, P n = true → ¬ S M n r) →
    (∀ n j k, ∃ k' u, W.meaning j k none = (GoogleSql.Tree.meaning D (world j k' n) n).on u) → (∀ j k z, z ≠ none → Generates (W.meaning j k z)) →
    ∀ (lasts : String → Bool) (codes : List Code) (F : List (String × GoogleSql.Tree.FunDef)), JobsTold D world (t.effectsAt texts) W S' rd wr lasts (fun r => ∀ a ∈ r.every, a.Uses rd wr) 0 P (.first F O) codes ps js →
    let M := fun (τ σ : String → Nat) (m : String) => GoogleSql.Tree.meaning D ((E.with names fun n => world (τ n) (σ n) n).at m) m
    (∀ m, Chained W lasts codes { funs := F, tables := O } m → ∀ new, Left m.tables outs new →
        ∃ τ σ ρ, Rising names τ ∧ Tied T ρ ∧ ∃ its', GoogleSql.Tree.Nodes.EvAt (fun n => (T (ρ n)).stored) (M τ σ) its ns (.ok its') ∧ SameRows outs m.tables its') ∧
      ¬ ChainFails W lasts codes { funs := F, tables := O }

theorem KeepsJobs.told {D : Decls} {E : RunWorld} {normal : RunWorld → (String → Nat) → Prop} {L : String → Prop} {Out : GoogleSql.Tree.Fading → Prop} {all : List GoogleSql.Tree.Command} {is : List Nat} {names : List String} {t : Desk} {before : Scope} {texts : List String} {start : GoogleSql.Tree.Names}
    {outs : List (String × String)} {U : Type} {T : Nat → FullTables U} {its : List (String × Item)} {ns : List Node} (h : KeepsJobs D E normal L Out all is names t before texts start outs T its ns)
    (limits : ∀ w m, (GoogleSql.Tree.meaning D w m).Limiting) (makes : ∀ w m, Generates (GoogleSql.Tree.meaning D w m)) (judges : ∀ w m, (GoogleSql.Tree.meaning D w m).Judging) : KeepsJobsTold D E normal L Out all names t before texts start outs T its ns :=
  fun world hw normal js ps hj hp W P rd wr S' O hg hW ha hw' hS hP hA hZ lasts codes F hc => h world hw normal js ps hj hp W P rd wr S' O hg hW ha hw' hS hP lasts codes F (hc.matched limits makes judges hS hA hZ 0)

section
variable {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered}

/-- **The nodes of a delivered translation permit the script as it is written**, for the forms of `Told`.

題名: 渡された変換のどのノードについても、どのジョブも `Told` の形のスクリプトなら、書かれたジョブを順に行うどの成功する実行も、検証の対象にした文の並びに許され、書かれたジョブはどれも失敗しない

ジョブが 1 つのとき（`KeepsTold`）は、ジョブの終わった時点の内容について、いくつかのとき（`KeepsJobsTold`）は、最後のジョブの後に残る内容について述べる。後のジョブが、前のジョブの一時テーブルと同じ名前のテーブルを作るときは、`Between` が成り立たず、何も述べない。

`step_said_run` の形に、ブロック、必ず失敗するハンドラー、CASE x WHEN、いくつもの変数の SET、検査の付く文、関数、繰り返し、トランザクション、RETURN（後に文の無いものと、IF の成り立つ側で終わるもの）を加えたものである。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `cs` — 渡された契約の全体
* `p` — 場合。例: どのテーブルも既に在り、全件更新は求められていない
* `n` — ノード
* `l`、`r` — その前のノードと、後のノード -/
theorem step_told_run (h : step sha i = .done format toFile d) {cs : List ContractDecl} (hc : contractsOf sha i = .ok cs) (p : String → GoogleSql.Core.Branch) {n : CoreNode}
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
              KeepsTold (d.caseDecls cs p) E (fun E' ρ => ∀ e, ¬ d.EvAt cs p E' (withMoments H (n.source.nodes n.name (p n.name)) T ρ) (.error e)) (fun m => copyWarning n.name ∉ d.warnings ∧ Lapses i.ages raw fades n.source.isUpdate cmds m) (fun f => copyWarning n.name ∉ d.warnings ∧ f ∈ expiring tables) all is names t before texts start outs T its (n.source.nodes n.name (p n.name)) ∧
              KeepsJobsTold (d.caseDecls cs p) E (fun E' ρ => ∀ e, ¬ d.EvAt cs p E' (withMoments H (n.source.nodes n.name (p n.name)) T ρ) (.error e)) (fun m => copyWarning n.name ∉ d.warnings ∧ Lapses i.ages raw fades n.source.isUpdate cmds m) (fun f => copyWarning n.name ∉ d.warnings ∧ f ∈ expiring tables) all names t before texts start outs T its (n.source.nodes n.name (p n.name)))) := by
  obtain ⟨rep, ds, h1, h2, raw, h3, h4, sql, snap, tables, moved, fades, h5, h6, h7⟩ := step_written_run h hc p hl
  refine ⟨rep, ds, h1, h2, raw, h3, h4, sql, snap, tables, moved, fades, h5, h6, h7.imp_right ?_⟩
  rintro ⟨t, before, texts, cmds, start, outs, all, names, k1, k2, k3, k6, k7, k8, k4⟩
  refine ⟨t, before, texts, cmds, start, outs, all, names, k1, k2, k3, k6, k7, k8, fun hall => ?_⟩
  obtain ⟨is, i1, i2, k5⟩ := k4 hall
  refine ⟨is, i1, i2, fun con E U H g1 g2 g3 its hits T g4 g5 => ?_⟩
  obtain ⟨-, k6, k7⟩ := k5 con E U H g1 g2 g3 its hits T g4 g5
  exact ⟨k6.told (case_limiting d cs p) (fun w m => case_makes d cs p w m) fun w m => case_judging d cs p w m, k7.told (case_limiting d cs p) (fun w m => case_makes d cs p w m) fun w m => case_judging d cs p w m⟩

end

end Flowtract.Translate
