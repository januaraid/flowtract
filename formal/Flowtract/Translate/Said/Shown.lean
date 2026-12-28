import Flowtract.Translate.ReferenceLive
import Flowtract.Translate.Said.Forms

/-!
# Flowtract.Translate.Said.Shown — the forms of `Told`, with every view evaluated when it is read

`step_told_run` asks that no view the script reads depends on a table it writes (`World.Still`) and which names it reads and writes. Here both come from the translation, as in `step_live_run`: a node of which this is not so is refused (`viewsFault?`), and
the names written are those that the commands of the node touch. `Told` is asked for with these names.
-/

namespace Flowtract.GoogleSql.Tree

/-- The premise about views, for fewer names that are read and written. -/
theorem Reference.World.Still.mono {W : Reference.World} {rd rd' wr wr' : String → Prop} {S : Meaning → Tables} (h : W.Still rd' wr' S) (hr : ∀ n, rd n → rd' n) (hw : ∀ n, wr n → wr' n) :
    W.Still rd wr S := fun st hs M n hn => h st (fun m x => hw m (hs m x)) M n (hr n hn)

theorem every_stmts {β : Type} (r : Control.Flow β) : ∀ ls : List β, (ls.foldr Control.Flow.stmt r).every = ls ++ r.every
  | [] => rfl
  | a :: ls => congrArg (a :: ·) (every_stmts r ls)

theorem off_every {α : Type} {M : Meaning} {es : List ReadStmt} : ∀ p : Control.Flow α, ∀ a ∈ (p.map (Reading.off M)).every, a.Of es
  | .done, _, h => by cases h
  | .stmt _ r, _, h | .raise _ r, _, h => (List.mem_cons.1 h).elim (fun e => e ▸ nofun) (off_every r _)
  | .ifs _ _ _ yes no r, _, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact nofun
    · rcases List.mem_append.1 h with h | h
      · exact off_every yes _ h
      · exact (List.mem_append.1 h).elim (off_every no _) (off_every r _)
  | .guarded b _ hd r, _, h => by
    rcases List.mem_append.1 h with h | h
    · exact off_every b _ h
    · exact (List.mem_append.1 h).elim (off_every hd _) (off_every r _)

/-- As `Control.Flow.Reads.of`, for the places behind a RAISE too. -/
theorem Control.Flow.Reads.of_every {α : Type} {M : Meaning} {u : Bool} {p : Control.Flow α} {gs} {r : Control.Flow (Reading α)} (h : p.Reads M u gs r) : ∀ a ∈ r.every, a.Of (readAll gs) := by
  induction h with
  | done => exact nofun
  | stmt _ ih =>
    intro a ha
    rw [every_stmts] at ha
    rcases List.mem_append.1 ha with ha | ha
    · exact (partsRead_of a ha).more fun e he => by simp only [readAll, List.flatten_cons, List.map_append, List.mem_append]; exact .inl he
    · exact (ih a ha).more fun e he => by simp only [readAll, List.flatten_cons, List.map_append, List.mem_append]; exact .inr he
  | raise _ ih =>
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact condRead_of.more fun e he => by simp only [readAll, List.flatten_cons, List.map_append, List.mem_append]; exact .inl he
    · exact (ih a ha).more fun e he => by simp only [readAll, List.flatten_cons, List.map_append, List.mem_append]; exact .inr he
  | ifs _ _ _ _ _ i1 i2 i3 =>
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact condRead_of.more fun e he => by simp only [readAll, List.cons_append, List.flatten_cons, List.map_append, List.mem_append]; exact .inl he
    · rcases List.mem_append.1 ha with ha | ha
      · exact (i1 a ha).more fun e he => by simp only [readAll, List.cons_append, List.flatten_cons, List.flatten_append, List.map_append, List.mem_append]; exact .inr (.inl (.inl he))
      · rcases List.mem_append.1 ha with ha | ha
        · exact (i2 a ha).more fun e he => by simp only [readAll, List.cons_append, List.flatten_cons, List.flatten_append, List.map_append, List.mem_append]; exact .inr (.inl (.inr he))
        · exact (i3 a ha).more fun e he => by simp only [readAll, List.cons_append, List.flatten_cons, List.flatten_append, List.map_append, List.mem_append]; exact .inr (.inr he)
  | failsYes _ _ _ i2 i3 =>
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact condRead_of.more fun e he => by simp only [readAll, List.cons_append, List.flatten_cons, List.map_append, List.mem_append]; exact .inl he
    · rcases List.mem_append.1 ha with ha | ha
      · exact off_every _ a ha
      · rcases List.mem_append.1 ha with ha | ha
        · exact (i2 a ha).more fun e he => by simp only [readAll, List.cons_append, List.flatten_cons, List.flatten_append, List.map_append, List.mem_append]; exact .inr (.inr (.inl he))
        · exact (i3 a ha).more fun e he => by simp only [readAll, List.cons_append, List.flatten_cons, List.flatten_append, List.map_append, List.mem_append]; exact .inr (.inr (.inr he))
  | failsNo _ _ _ _ i1 i3 =>
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact condRead_of.more fun e he => by simp only [readAll, List.cons_append, List.flatten_cons, List.map_append, List.mem_append]; exact .inl he
    · rcases List.mem_append.1 ha with ha | ha
      · exact (i1 a ha).more fun e he => by simp only [readAll, List.cons_append, List.flatten_cons, List.flatten_append, List.map_append, List.mem_append]; exact .inr (.inl (.inl he))
      · rcases List.mem_append.1 ha with ha | ha
        · exact off_every _ a ha
        · exact (i3 a ha).more fun e he => by simp only [readAll, List.cons_append, List.flatten_cons, List.flatten_append, List.map_append, List.mem_append]; exact .inr (.inr he)
  | guarded _ _ _ i1 i3 =>
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact (i1 a ha).more fun e he => by simp only [readAll, List.flatten_append, List.map_append, List.mem_append]; exact .inl (.inl he)
    · rcases List.mem_append.1 ha with ha | ha
      · exact off_every _ a ha
      · exact (i3 a ha).more fun e he => by simp only [readAll, List.flatten_append, List.map_append, List.mem_append]; exact .inr he

end Flowtract.GoogleSql.Tree

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree (Part Scope Tables Item Meaning Decls Node SameRows Left ReadJob Original Command Generates)
open Flowtract.GoogleSql.Tree.Reference (Code Leg Told Scene mark marks Chained ChainFails)
open GoogleSql.Core (RunWorld)
open Flowtract.GoogleSql.Tree.Control (Flow)

/-- 意味: `KeepsTold` のうち、前からあるものを読むとビューがそのたびに計算される世界（`World.ViewsBut`）についてのもの。書く名前は、ノードの文 `cmds` が触るテーブルの名前である。 -/
def KeepsShown (D : Decls) (E : RunWorld) (normal : RunWorld → (String → Nat) → Prop) (L : String → Prop) (Out : GoogleSql.Tree.Fading → Prop) (all : List Command) (is : List Nat) (names : List String) (t : Desk) (before : Scope) (texts : List String) (cmds : List Command) (start : GoogleSql.Tree.Names)
    (outs : List (String × String)) {U : Type} (T : Nat → FullTables U) (its : List (String × Item)) (ns : List Node) : Prop :=
  let S := fun N : Meaning => GoogleSql.Tree.before (T N.moment).stored its start N
  ∀ (world : Nat → Nat → String → GoogleSql.Core.World), (∀ j k n, (world j k n).Lasts E.fns ∧ GoogleSql.Tree.Regular D (world j k n)) →
    (∀ τ σ ρ : String → Nat, Rising names τ → Tied T ρ → normal (E.with names fun n => world (τ n) (σ n) n) ρ) → ∀ (x : ReadJob Part) (p : Flow Part), t.readJobs 0 before texts = some [x] → FromTexts t 0 texts [p] [x] →
    ∀ (W : GoogleSql.Tree.Reference.World) (P : String → Bool) (S' : Meaning → Tables) (O : GoogleSql.Tree.State), Overdue L all world W.Gone → W.there = (start.has.lookup ·) →
      Aged D world L Out before start S S' O → W.ViewsBut (fun N => (T N.moment).stored) its start (fun n => ∃ f, Out f ∧ f.table = n) S' → (∀ M n r, P n = true → ¬ S M n r) →
    (∀ n j k, ∃ k' u, W.meaning j k none = (GoogleSql.Tree.meaning D (world j k' n) n).on u) → (∀ j k z, z ≠ none → Generates (W.meaning j k z)) →
    ∀ r : Flow (GoogleSql.Tree.Reading Part), p.Reads (mark 0) false (GoogleSql.Tree.withMeanings (marks is.length) x.2) r →
    ∀ (code : Code) (F : List (String × GoogleSql.Tree.FunDef)) (Q : List (String × GoogleSql.Tree.Reference.Procedure)) (b : Nat) (Γ : Scene),
      Told S' P (fun _ => True) (fun n => ∃ c ∈ cmds, n ∈ c.touched) (AnyAt D world) partRole partKind W (.first F O Q) code.trail p r Γ → ∀ k : Nat,
    let M := fun (τ σ : String → Nat) (m : String) => GoogleSql.Tree.meaning D ((E.with names fun n => world (τ n) (σ n) n).at m) m
    (∀ m, code.Succeeds W k { funs := F, tables := O, procs := Q, now := b } m → ∀ new, Left m.tables outs new →
        ∃ τ σ ρ, Rising names τ ∧ Tied T ρ ∧ ∃ its', GoogleSql.Tree.Nodes.EvAt (fun n => (T (ρ n)).stored) (M τ σ) its ns (.ok its') ∧ SameRows outs m.tables its') ∧
      ∀ m, ¬ code.Run W k { funs := F, tables := O, procs := Q, now := b } (.failed m)

/-- 意味: `KeepsJobsTold` のうち、`KeepsShown` と同じ世界についてのもの。 -/
def KeepsJobsShown (D : Decls) (E : RunWorld) (normal : RunWorld → (String → Nat) → Prop) (L : String → Prop) (Out : GoogleSql.Tree.Fading → Prop) (all : List Command) (names : List String) (t : Desk) (before : Scope) (texts : List String) (cmds : List Command) (start : GoogleSql.Tree.Names)
    (outs : List (String × String)) {U : Type} (T : Nat → FullTables U) (its : List (String × Item)) (ns : List Node) : Prop :=
  let S := fun N : Meaning => GoogleSql.Tree.before (T N.moment).stored its start N
  ∀ (world : Nat → Nat → String → GoogleSql.Core.World), (∀ j k n, (world j k n).Lasts E.fns ∧ GoogleSql.Tree.Regular D (world j k n)) →
    (∀ τ σ ρ : String → Nat, Rising names τ → Tied T ρ → normal (E.with names fun n => world (τ n) (σ n) n) ρ) → ∀ (js : List (ReadJob Part)) (ps : List (Flow Part)), t.readJobs 0 before texts = some js → FromTexts t 0 texts ps js →
    ∀ (W : GoogleSql.Tree.Reference.World) (P : String → Bool) (S' : Meaning → Tables) (O : GoogleSql.Tree.State), Overdue L all world W.Gone → W.there = (start.has.lookup ·) →
      Aged D world L Out before start S S' O → W.ViewsBut (fun N => (T N.moment).stored) its start (fun n => ∃ f, Out f ∧ f.table = n) S' → (∀ M n r, P n = true → ¬ S M n r) →
    (∀ n j k, ∃ k' u, W.meaning j k none = (GoogleSql.Tree.meaning D (world j k' n) n).on u) → (∀ j k z, z ≠ none → Generates (W.meaning j k z)) →
    ∀ (lasts : String → Bool) (codes : List Leg) (F : List (String × GoogleSql.Tree.FunDef)) (Q : List (String × GoogleSql.Tree.Reference.Procedure)) (b : Nat),
      JobsTold D world W S' (fun _ => True) (fun n => ∃ c ∈ cmds, n ∈ c.touched) lasts (fun _ => True) P (.first F O Q) codes ps js →
    let M := fun (τ σ : String → Nat) (m : String) => GoogleSql.Tree.meaning D ((E.with names fun n => world (τ n) (σ n) n).at m) m
    (∀ m, Chained W lasts codes { funs := F, tables := O, procs := Q, now := b } m → ∀ new, Left m.tables outs new →
        ∃ τ σ ρ, Rising names τ ∧ Tied T ρ ∧ ∃ its', GoogleSql.Tree.Nodes.EvAt (fun n => (T (ρ n)).stored) (M τ σ) its ns (.ok its') ∧ SameRows outs m.tables its') ∧
      ¬ ChainFails W lasts codes { funs := F, tables := O, procs := Q, now := b }

section
variable {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered}

/-- **The nodes of a delivered translation permit the script as it is written**, for the forms of `Told`, with every view evaluated when it is read.

題名: 渡された変換のどのノードについても、ビューを読むたびに計算する世界でも、どのジョブも `Told` の形のスクリプトなら、書かれたジョブを順に行うどの成功する実行も、検証の対象にした文の並びに許され、書かれたジョブはどれも失敗しない

ほかの仮定は、`step_told_run` のとおりである。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `cs` — 渡された契約の全体
* `p` — 場合。例: どのテーブルも既に在り、全件更新は求められていない
* `n` — ノード
* `l`、`r` — その前のノードと、後のノード -/
theorem step_shown_run (h : step sha i = .done format toFile d) {cs : List ContractDecl} (hc : contractsOf sha i = .ok cs) (p : String → GoogleSql.Core.Branch) {n : CoreNode}
    {l r : List CoreNode} (hl : d.nodes = l ++ n :: r) :
    ∃ rep ds, i.reading.report = some rep ∧ Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ ∃ sql snap tables moved fades, queryOf cs raw = .ok sql ∧
      OriginWith snap (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables moved raw sql fades n.source ∧
      (((∀ y ∈ n.source.nodes n.name (p n.name), y.gate = none) ∧ OneQuery snap (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) tables moved raw sql n.source) ∨
      ∃ t before texts cmds start outs all names,
        OfJobs (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables moved raw (p n.name) t before texts cmds (.script start outs all names) ∧
        t.follows before texts = true ∧ outs.map (·.2) = n.source.left n.name ∧
        GoogleSql.Tree.Extended (dueOf i.ages raw tables fades) cmds all ∧ (addedWarning n.name ∉ d.warnings → ∃ k, GoogleSql.Tree.Asserted k cmds all) ∧
        ((copyWarning n.name ∉ d.warnings ∨ ∃ k, GoogleSql.Tree.Asserted k cmds all) → ∃ is : List Nat, is.Pairwise (· < ·) ∧ (∀ i ∈ is, i < all.length) ∧
        ∀ (con : List GoogleSql.Core.Contract) (E : RunWorld) (U : Type) (H : String → FullTables U), (∀ k, (H k).Fits (d.inputs ++ d.present p)) → (∀ k, (d.declsAt con p).Fits (H k).kept) →
          (∀ m, GoogleSql.Tree.Regular (d.caseDecls cs p) (E.at m)) →
          ∀ its, GoogleSql.Tree.Nodes.EvAt (fun m => (H m).stored) (fun m => GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at m) m) [] (l.flatMap fun m => m.source.nodes m.name (p m.name)) (.ok its) →
            ∀ T : Nat → FullTables U, d.Moments con p raw tables H T →
              KeepsShown (d.caseDecls cs p) E (fun E' ρ => ∀ e, ¬ d.EvAt cs p E' (withMoments H (n.source.nodes n.name (p n.name)) T ρ) (.error e)) (fun m => copyWarning n.name ∉ d.warnings ∧ Lapses i.ages raw fades n.source.isUpdate cmds m) (fun f => copyWarning n.name ∉ d.warnings ∧ f ∈ expiring tables) all is names t before texts cmds start outs T its (n.source.nodes n.name (p n.name)) ∧
              KeepsJobsShown (d.caseDecls cs p) E (fun E' ρ => ∀ e, ¬ d.EvAt cs p E' (withMoments H (n.source.nodes n.name (p n.name)) T ρ) (.error e)) (fun m => copyWarning n.name ∉ d.warnings ∧ Lapses i.ages raw fades n.source.isUpdate cmds m) (fun f => copyWarning n.name ∉ d.warnings ∧ f ∈ expiring tables) all names t before texts cmds start outs T its (n.source.nodes n.name (p n.name)))) := by
  obtain ⟨rep, ds, h1, h2, raw, h3, h4, sql, snap, tables, moved, fades, h5, h6, h7⟩ := step_told_run h hc p hl
  refine ⟨rep, ds, h1, h2, raw, h3, h4, sql, snap, tables, moved, fades, h5, h6, h7.imp_right ?_⟩
  rintro ⟨t, before, texts, cmds, start, outs, all, names, k1, k2, k3, k6, k7, k8, k4⟩
  refine ⟨t, before, texts, cmds, start, outs, all, names, k1, k2, k3, k6, k7, fun hall => ?_⟩
  obtain ⟨is, i1, i2, k5⟩ := k4 hall
  refine ⟨is, i1, i2, fun con E U H g1 g2 g3 its hits T g4 => ?_⟩
  obtain ⟨ws, w1, w2⟩ := k8
  obtain ⟨s', hjobs⟩ := k1.jobs
  have out : GoogleSql.Tree.ViewsOut its ws := fun n s hx => by
    rcases GoogleSql.Tree.nodesAt_views hits rfl n s hx with h | ⟨y, hy, hy', rfl⟩
    · cases h
    · exact w2 y hy hy'
  have still : ∀ {world : Nat → Nat → String → GoogleSql.Core.World} {W : GoogleSql.Tree.Reference.World} {S' : Meaning → Tables} {O : GoogleSql.Tree.State} {L : String → Prop},
      Aged (d.caseDecls cs p) world L (fun f => copyWarning n.name ∉ d.warnings ∧ f ∈ expiring tables) before start (fun N => GoogleSql.Tree.before (T N.moment).stored its start N) S' O →
      W.ViewsBut (fun N => (T N.moment).stored) its start (fun m => ∃ f, (copyWarning n.name ∉ d.warnings ∧ f ∈ expiring tables) ∧ f.table = m) S' →
      W.Still (fun _ => True) (fun n => ∃ c ∈ cmds, n ∈ c.touched) S' := fun ha hV =>
    (GoogleSql.Tree.still_of_but hV out fun m hm M r => ((ha.found m).resolve_right fun ⟨_, _, f, hf, e, _⟩ => hm ⟨f, hf, e⟩) M r).mono (rd := fun _ => True) (fun _ _ => trivial) (wr := fun n => ∃ c ∈ cmds, n ∈ c.touched) fun n h => by
      obtain ⟨c, hc, hn⟩ := h
      exact w1 c hc n hn
  have wrote : ∀ {world : Nat → Nat → String → GoogleSql.Core.World} {S' : Meaning → Tables} {O : GoogleSql.Tree.State},
      Aged (d.caseDecls cs p) world (fun m => copyWarning n.name ∉ d.warnings ∧ Lapses i.ages raw fades n.source.isUpdate cmds m) (fun f => copyWarning n.name ∉ d.warnings ∧ f ∈ expiring tables) before start (fun N => GoogleSql.Tree.before (T N.moment).stored its start N) S' O →
      GoogleSql.Tree.Reference.Wrote (fun n => ∃ c ∈ cmds, n ∈ c.touched) O := fun {_ _ O} ha m hm => by
    cases hO : O.lookup m with
    | none => exact absurd hO hm
    | some c =>
      obtain ⟨c, hc, h⟩ := List.mem_flatMap.1 (ha.opens m c hO).1.1.2.1
      exact ⟨c, hc, List.mem_append_left _ h⟩
  have uses : ∀ {js : List (ReadJob Part)}, t.readJobs 0 before texts = some js → ∀ x ∈ js, ∀ (p : Flow Part) (n : Nat) r, p.Reads (mark 0) false (GoogleSql.Tree.withMeanings (marks n) x.2) r →
      ∀ a ∈ r.every, a.Uses (fun _ => True) (fun n => ∃ c ∈ cmds, n ∈ c.touched) := fun hj x hx p n r hr a ha on => by
    refine ⟨GoogleSql.Tree.Reference.expr_all _, fun c hc => ⟨GoogleSql.Tree.Reference.command_all c, fun w hw => ?_⟩, fun b _ => GoogleSql.Tree.Reference.scan_all _⟩
    obtain ⟨e, he, e1⟩ := hr.of_every a ha on
    obtain ⟨c', hc', e2⟩ := hjobs.stmts_touched hj e (List.mem_flatMap.2 ⟨x, hx, GoogleSql.Tree.meanings_read _ _ e he⟩)
    refine ⟨c', hc', ?_⟩
    rw [e2, ← e1, hc]; exact hw
  obtain ⟨h8, h9⟩ := k5 con E U H g1 g2 g3 its hits T g4
  refine ⟨?_, ?_⟩
  · intro world hw normal x q hj hq W P S' O hg hW ha hV hP hA hZ r hr code F Q b Γ hs k
    exact h8 world hw normal x q hj hq W P _ _ S' O hg hW ha (wrote ha) (still ha hV) hP hA hZ r hr (uses hj x List.mem_cons_self _ _ r hr) code F Q b Γ hs k
  · intro world hw normal js ps hj hp W P S' O hg hW ha hV hP hA hZ lasts codes F Q b hs
    exact h9 world hw normal js ps hj hp W P _ _ S' O hg hW ha (wrote ha) (still ha hV) hP hA hZ lasts codes F Q b (hs.imp fun x hx p n r hr _ => uses hj x hx p n r hr)

end

end Flowtract.Translate
