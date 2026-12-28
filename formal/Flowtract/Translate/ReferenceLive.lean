import Flowtract.Translate.ReferenceSaid

/-!
# Flowtract.Translate.ReferenceLive — the written script, with every view evaluated when it is read

`step_said_run` asks that no view the script reads depends on a table it writes (`World.Still`), and which names it reads and writes. Here nothing is asked: the world is one that evaluates each view on what stands at that moment
(`World.ViewsBut`), and that the views show nothing the script writes is known from the translation, because a node of which this is not so is refused (`viewsFault?`; `step_live_run`).

What would have to be false for it to fail: `viewsBefore`, for a delivered node. A script that writes `a` and then reads a view over `a` is an example; the translation refuses such a node.
-/

namespace Flowtract.GoogleSql.Tree

namespace Reference

/-- What asks for nothing but the names of the tables is met when every name will do. -/
theorem from_all : Asks.From (ι := Empty) (fun e => nomatch e) (.within fun _ => True) :=
  ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial, fun _ _ => trivial⟩

theorem expr_all (a : Expr) : a.Meets (.within fun _ => True) := Expr.Meets.of from_all a nofun
theorem scan_all (s : Scan) : s.Meets (.within fun _ => True) := Scan.Meets.of from_all s nofun

theorem command_all : ∀ c : Command, c.Meets (.within fun _ => True)
  | .dml t d => ⟨scan_all _, match d with
    | .insert _ => fun _ _ => ⟨scan_all _, fun _ _ => expr_all _⟩
    | .update _ _ => ⟨expr_all _, fun _ _ => expr_all _⟩
    | .delete _ => expr_all _
    | .truncate => trivial
    | .merge _ _ _ => ⟨scan_all _, expr_all _, fun c _ => by cases c <;> simp only [Clause.Meets] <;> repeat' first | exact expr_all _ | exact trivial | intro _ | constructor⟩⟩
  | .create .. | .set .. | .assert _ | .query .. => scan_all _
  | .empty .. | .drop .. => trivial
  | .gated _ c => ⟨trivial, fun _ _ _ _ => scan_all _, command_all c⟩

end Reference

theorem free_touches (w : Original) : w.free.touches = w.touches := by
  cases w with
  | set | setIf => rfl
  | other c => cases c <;> rfl

/-- 意味: 読んだ部分 `a` が、読まない部分か、`es` のどれかの文から来ていて、その文と同じテーブルに触ること。 -/
def Reading.Of {α : Type} (es : List ReadStmt) (a : Reading α) : Prop := a.on = true → ∃ e ∈ es, a.stmt.touches = e.stmt.touches

theorem bare_touches (u : Bool) (e : ReadStmt) : (e.bare u).touches = e.stmt.touches := by
  unfold ReadStmt.bare; split
  · exact free_touches _
  · rfl

theorem partsRead_of {α : Type} {u : Bool} {a : α} : ∀ {es : List (Meaning × ReadStmt)}, ∀ x ∈ partsRead u a es, x.Of (es.map (·.2))
  | [], _, h => by cases h
  | [e], x, h => by
    cases List.mem_singleton.1 h
    exact fun _ => ⟨e.2, List.mem_singleton_self _, bare_touches _ _⟩
  | d :: e :: es, x, h => by
    unfold partsRead at h
    split at h
    · rcases List.mem_cons.1 h with rfl | h
      · exact fun _ => ⟨e.2, by simp, bare_touches _ _⟩
      · intro on
        obtain ⟨y, hy, e⟩ := partsRead_of (es := es) x h on
        exact ⟨y, by simp only [List.map_cons, List.mem_cons]; exact .inr (.inr hy), e⟩
    · rcases List.mem_cons.1 h with rfl | h
      · exact fun _ => ⟨d.2, by simp, bare_touches _ _⟩
      · intro on
        obtain ⟨y, hy, e⟩ := partsRead_of (es := e :: es) x h on
        exact ⟨y, by rw [List.map_cons]; exact List.mem_cons_of_mem _ hy, e⟩

theorem condRead_of {α : Type} {M : Meaning} {u : Bool} {aim : Aim} {n : Nat} {c : α} {es : List (Meaning × ReadStmt)} : (condRead M u aim n c es).Of (es.map (·.2)) := by
  unfold condRead
  split
  · rename_i x hx
    exact fun _ => ⟨x.2, List.mem_map_of_mem (List.mem_of_getElem? hx), bare_touches _ _⟩
  · exact fun h => by cases h

theorem Reading.Of.more {α : Type} {es fs : List ReadStmt} {a : Reading α} (h : a.Of es) (hs : ∀ e ∈ es, e ∈ fs) : a.Of fs := fun on => (h on).imp fun _ x => ⟨hs _ x.1, x.2⟩

theorem places_stmts {β : Type} (r : Control.Flow β) : ∀ ls : List β, (ls.foldr Control.Flow.stmt r).places = ls ++ r.places
  | [] => rfl
  | a :: ls => congrArg (a :: ·) (places_stmts r ls)

theorem off_places {α : Type} {M : Meaning} {es : List ReadStmt} : ∀ p : Control.Flow α, ∀ a ∈ (p.map (Reading.off M)).places, a.Of es
  | .done, _, h | .raise .., _, h => by cases h
  | .stmt _ r, _, h => (List.mem_cons.1 h).elim (fun e => e ▸ nofun) (off_places r _)
  | .ifs _ _ _ yes no r, _, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact nofun
    · rcases List.mem_append.1 h with h | h
      · exact off_places yes _ h
      · exact (List.mem_append.1 h).elim (off_places no _) (off_places r _)
  | .guarded b _ hd r, _, h => by
    rcases List.mem_append.1 h with h | h
    · exact off_places b _ h
    · exact (List.mem_append.1 h).elim (off_places hd _) (off_places r _)

/-- 意味: 要素ごとに読んだ文の全体。 -/
def readAll (gs : List (List (Meaning × ReadStmt))) : List ReadStmt := gs.flatten.map (·.2)

/-- Every place of a script that was read touches what the statements read for it touch. -/
theorem Control.Flow.Reads.of {α : Type} {M : Meaning} {u : Bool} {p : Control.Flow α} {gs} {r : Control.Flow (Reading α)} (h : p.Reads M u gs r) : ∀ a ∈ r.places, a.Of (readAll gs) := by
  induction h with
  | done => exact nofun
  | stmt _ ih =>
    intro a ha
    rw [places_stmts] at ha
    rcases List.mem_append.1 ha with ha | ha
    · exact (partsRead_of a ha).more fun e he => by simp only [readAll, List.flatten_cons, List.map_append, List.mem_append]; exact .inl he
    · exact (ih a ha).more fun e he => by simp only [readAll, List.flatten_cons, List.map_append, List.mem_append]; exact .inr he
  | raise => exact nofun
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
      · exact off_places _ a ha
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
        · exact off_places _ a ha
        · exact (i3 a ha).more fun e he => by simp only [readAll, List.cons_append, List.flatten_cons, List.flatten_append, List.map_append, List.mem_append]; exact .inr (.inr he)
  | guarded _ _ _ i1 i3 =>
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact (i1 a ha).more fun e he => by simp only [readAll, List.flatten_append, List.map_append, List.mem_append]; exact .inl (.inl he)
    · rcases List.mem_append.1 ha with ha | ha
      · exact off_places _ a ha
      · exact (i3 a ha).more fun e he => by simp only [readAll, List.flatten_append, List.map_append, List.mem_append]; exact .inr he

theorem meanings_read : ∀ (gs : List (List ReadStmt)) (Ms : List Meaning), ∀ e ∈ readAll (withMeanings Ms gs), e ∈ gs.flatten
  | [], _, _, h => by cases h
  | es :: gs, Ms, e, h => by
    simp only [readAll, withMeanings, List.flatten_cons, List.map_append, List.mem_append] at h ⊢
    rcases h with h | h
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
      exact .inl (List.of_mem_zip hx).2
    · exact .inr (meanings_read gs _ e h)

end Flowtract.GoogleSql.Tree

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree (Part Scope State Tables Item Meaning Decls Node SameRows Left ReadJob Original Command)
open Flowtract.GoogleSql.Tree.Reference (Code Says mark marks)
open GoogleSql.Core (RunWorld)
open Flowtract.GoogleSql.Tree.Control (Flow)

/-- What the statements that were read touch, the commands made from them touch. -/
theorem Jobs.stmts_touched {t : Desk} {s : Scope} {texts : List String} {cs : List Command} {s' : Scope} (h : Jobs t 0 s texts cs s')
    {js : List (ReadJob Part)} (hj : t.readJobs 0 s texts = some js) : ∀ e ∈ GoogleSql.Tree.stmtsOf js, ∃ c ∈ cs, c.touched = e.stmt.touches := by

  let E : RunWorld := ⟨fun _ => .sample, .plain, fun _ _ _ => .error .external, fun _ => .plain⟩
  let M := GoogleSql.Tree.meaning { tables := fun _ => none } (E.at "") ""
  have hP : GoogleSql.Tree.Helpers M := GoogleSql.Tree.helpers_meaning fun _ he => absurd he List.not_mem_nil
  obtain ⟨ws, h1, -, h3⟩ := h.original (ms := List.replicate cs.length M) List.length_replicate fun N hN => (List.eq_of_mem_replicate hN).symm ▸ hP
  obtain ⟨js', _, a1, -, a3⟩ := h1.readJobs
  cases hj.symm.trans a1
  intro e he
  have : (e.vars, e.stmt) ∈ ws.map (·.2) := a3 ▸ List.mem_map_of_mem he
  obtain ⟨w, hw, e1⟩ := List.mem_map.1 this
  obtain ⟨c, hc, e2⟩ := reads_from h3 w hw
  exact ⟨c.2, (List.of_mem_zip hc).2, by rw [e2, e1]⟩

/-- 意味: `KeepsSaid` のうち、前からあるものを読むとビューがそのたびに計算される世界（`World.ViewsBut`）についてのもの。スクリプトの読む名前と書く名前にも、ビューが何に依存するかにも、何も求めない。 -/
def KeepsLive (D : Decls) (E : RunWorld) (normal : RunWorld → (String → Nat) → Prop) (L : String → Prop) (Out : GoogleSql.Tree.Fading → Prop) (all : List GoogleSql.Tree.Command) (is : List Nat) (names : List String) (t : Desk) (before : Scope) (texts : List String) (start : GoogleSql.Tree.Names)
    (outs : List (String × String)) {U : Type} (T : Nat → FullTables U) (its : List (String × Item)) (ns : List Node) : Prop :=
  ∀ (world : Nat → Nat → String → GoogleSql.Core.World), (∀ j k n, (world j k n).Lasts E.fns ∧ GoogleSql.Tree.Regular D (world j k n)) →
    (∀ τ σ ρ : String → Nat, Rising names τ → Tied T ρ → normal (E.with names fun n => world (τ n) (σ n) n) ρ) → ∀ (x : ReadJob Part) (p : Flow Part), t.readJobs 0 before texts = some [x] → FromTexts t 0 texts [p] [x] →
    ∀ (W : GoogleSql.Tree.Reference.World) (S' : Meaning → Tables) (O : State), Overdue L all world W.Gone → W.there = (start.has.lookup ·) →
      Aged D world L Out before start (fun N => GoogleSql.Tree.before (T N.moment).stored its start N) S' O → W.ViewsBut (fun N => (T N.moment).stored) its start (fun n => ∃ f, Out f ∧ f.table = n) S' →
    (∀ n j k, ∃ k' u, W.meaning j k none = (GoogleSql.Tree.meaning D (world j k' n) n).on u) →
    ∀ r : Flow (GoogleSql.Tree.Reading Part), p.Reads (mark 0) false (GoogleSql.Tree.withMeanings (marks is.length) x.2) r →
    ∀ (code : Code) (Γ : GoogleSql.Tree.Reference.Scene), Says W partRole isScriptVar {} code p r Γ → ∀ k : Nat,
    let M := fun (τ σ : String → Nat) (m : String) => GoogleSql.Tree.meaning D ((E.with names fun n => world (τ n) (σ n) n).at m) m
    (∀ m, code.Succeeds W k { tables := O } m → ∀ new, Left m.tables outs new →
        ∃ τ σ ρ, Rising names τ ∧ Tied T ρ ∧ ∃ its', GoogleSql.Tree.Nodes.EvAt (fun n => (T (ρ n)).stored) (M τ σ) its ns (.ok its') ∧ SameRows outs m.tables its') ∧
      ∀ m, ¬ code.Run W k { tables := O } (.failed m)

section
variable {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered}

/-- **The nodes of a delivered translation permit the script as it is written, with every view evaluated when it is read**.

題名: 渡された変換のどのノードについても、ビューを読むたびに計算する世界でも、書かれたスクリプトのどの成功する実行も、検証の対象にした文の並びに許され、書かれたスクリプトは失敗しない

扱うスクリプトの形と、ほかの仮定は、`step_said_run` のとおりである。前からあるものの内容は、前のノードの内容から決まる。ビューは、スクリプトがその時点までに書いたテーブルを読む（`World.ViewsBut`）。行が期限で消えるテーブルを直接に読むと、その時点で期限を過ぎた行が欠けていてよい（`Aged`）。ビューの問い合わせがそれを読むときに行が欠けることは、ビューの問い合わせが、すでに許している（`GoogleSql.Tree.Stmt.lossy`）。
過去の版、ワイルドカードのテーブル、プロジェクトがノードとして宣言しないビューは、外部の入力の名前で、その内容は、スクリプトの書くものによって変わらないとしている。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `cs` — 渡された契約の全体
* `p` — 場合。例: どのテーブルも既に在り、全件更新は求められていない
* `n` — ノード
* `l`、`r` — その前のノードと、後のノード -/
theorem step_live_run (h : step sha i = .done format toFile d) {cs : List ContractDecl} (hc : contractsOf sha i = .ok cs) (p : String → GoogleSql.Core.Branch) {n : CoreNode}
    {l r : List CoreNode} (hl : d.nodes = l ++ n :: r) :
    ∃ rep ds, i.reading.report = some rep ∧ Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ ∃ sql snap tables moved fades, queryOf cs raw = .ok sql ∧
      OriginWith snap (deskOf i.ages ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables moved raw sql fades n.source ∧
      (((∀ y ∈ n.source.nodes n.name (p n.name), y.gate = none) ∧ OneQuery snap (deskOf i.ages ds i.responses cs (d.treeDecls cs).env tables raw) tables moved raw sql n.source) ∨
      ∃ t before texts cmds start outs all names,
        OfJobs (deskOf i.ages ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables moved raw (p n.name) t before texts cmds (.script start outs all names) ∧
        t.follows before texts = true ∧ outs.map (·.2) = n.source.left n.name ∧
        GoogleSql.Tree.Extended (dueOf i.ages raw tables fades) cmds all ∧ (addedWarning n.name ∉ d.warnings → ∃ k, GoogleSql.Tree.Asserted k cmds all) ∧
        ((copyWarning n.name ∉ d.warnings ∨ ∃ k, GoogleSql.Tree.Asserted k cmds all) → ∃ is : List Nat, is.Pairwise (· < ·) ∧ (∀ i ∈ is, i < all.length) ∧
        ∀ (con : List GoogleSql.Core.Contract) (E : RunWorld) (U : Type) (H : String → FullTables U), (∀ k, (H k).Fits (d.inputs ++ d.present p)) → (∀ k, (d.declsAt con p).Fits (H k).kept) →
          (∀ m, GoogleSql.Tree.Regular (d.caseDecls cs p) (E.at m)) →
          ∀ its, GoogleSql.Tree.Nodes.EvAt (fun m => (H m).stored) (fun m => GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at m) m) [] (l.flatMap fun m => m.source.nodes m.name (p m.name)) (.ok its) →
            ∀ T : Nat → FullTables U, d.Moments con p raw tables H T → (splitWarning n.name ∈ d.warnings → ∀ i j, T i = T j) →
              KeepsLive (d.caseDecls cs p) E (fun E' ρ => ∀ e, ¬ d.EvAt cs p E' (withMoments H (n.source.nodes n.name (p n.name)) T ρ) (.error e)) (fun m => copyWarning n.name ∉ d.warnings ∧ Lapses i.ages raw fades n.source.isUpdate cmds m) (fun f => copyWarning n.name ∉ d.warnings ∧ f ∈ expiring tables) all is names t before texts start outs T its (n.source.nodes n.name (p n.name)))) := by
  obtain ⟨rep, ds, h1, h2, raw, h3, h4, sql, snap, tables, moved, fades, h5, h6, h7⟩ := step_said_run h hc p hl
  refine ⟨rep, ds, h1, h2, raw, h3, h4, sql, snap, tables, moved, fades, h5, h6, h7.imp_right ?_⟩
  rintro ⟨t, before, texts, cmds, start, outs, all, names, k1, k2, k3, k6, k7, k8, k4⟩
  refine ⟨t, before, texts, cmds, start, outs, all, names, k1, k2, k3, k6, k7, fun hall => ?_⟩
  obtain ⟨is, i1, i2, k5⟩ := k4 hall
  refine ⟨is, i1, i2, fun con E U H g1 g2 g3 its hits T g4 g5 => ?_⟩
  obtain ⟨ws, w1, w2⟩ := k8
  obtain ⟨s', hjobs⟩ := k1.jobs
  intro world hw normal x q hj hq W S' O hg hW ha hV hA r hr code Γ hs k
  have out : GoogleSql.Tree.ViewsOut its ws := fun n s hx => by
    rcases GoogleSql.Tree.nodesAt_views hits rfl n s hx with h | ⟨y, hy, hy', rfl⟩
    · cases h
    · exact w2 y hy hy'
  refine k5 con E U H g1 g2 g3 its hits T g4 g5 world hw normal x q hj hq W (fun _ => True) (· ∈ ws) S' O hg hW ha (fun m hm => ?_)
    (GoogleSql.Tree.still_of_but hV out fun m hm M r => ((ha.found m).resolve_right fun ⟨_, _, f, hf, e, _⟩ => hm ⟨f, hf, e⟩) M r) hA r hr (fun a ha on => ?_) code Γ hs k
  · cases hO : O.lookup m with
    | none => exact absurd hO hm
    | some c =>
      obtain ⟨c, hc, h⟩ := List.mem_flatMap.1 (ha.opens m c hO).1.1.2.1
      exact w1 c hc m (List.mem_append_left _ h)
  refine ⟨GoogleSql.Tree.Reference.expr_all _, fun c hc => ⟨GoogleSql.Tree.Reference.command_all c, fun w hw => ?_⟩, fun b _ => GoogleSql.Tree.Reference.scan_all _⟩
  obtain ⟨e, he, e1⟩ := hr.of a ha on
  obtain ⟨c', hc', e2⟩ := hjobs.stmts_touched hj e (by
    simpa [GoogleSql.Tree.stmtsOf] using GoogleSql.Tree.meanings_read _ _ e he)
  refine w1 c' hc' w ?_
  rw [e2, ← e1, hc]; exact hw

end

end Flowtract.Translate
