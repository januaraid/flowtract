import Flowtract.GoogleSql.Tree.Script.ReferenceOnward
import Flowtract.GoogleSql.Tree.Script.Said.Followed
import Flowtract.Translate.Said.Shown
import Flowtract.Translate.Said.Shape

/-!
# Flowtract.Translate.Said.Shaped — jobs that pass the test have the shape `Told`

`shapesOf_ok`: where `shapesOf` accepts the jobs of a node, and what it leaves to be shown is shown, `JobsTold` holds, which is what `step_told_run` asks for.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree (Part Tables Decls ReadJob Stmt)
open Flowtract.GoogleSql.Tree.Reference (Code Told Scene Seen Owed FunTest mark marks AtPlace Between need_ok orElse_ok isDone_ok)
open Flowtract.GoogleSql.Tree.Control (Flow Prog)

/-- What is visible before a job, and what the names say that it must not use. -/
structure Before (lasts P : String → Bool) (s : Seen) (Γ : Scene) : Prop where
  vars : Γ.vars = s.vars
  funs : Γ.funs = s.funs
  zone : Γ.zone = none
  depth : Γ.depth = s.depth
  saved : Γ.saved = none
  holds : ∀ n x, Γ.holds n (some x) → lasts n = false → P n = true

/-- 意味: ジョブの後に持っているテーブルは、残るものか、ジョブの文が書いたか消したもの（`ms`）であること。 -/
def leftBy (lasts : String → Bool) (ms : List String) : AtPlace := ⟨fun n x => x ≠ none → lasts n = false → n ∈ ms, fun _ h _ => h nofun⟩

theorem append_done {β : Type} : ∀ {p : Flow β}, p.append .done = p
  | .done => rfl
  | .stmt a _ => congrArg (Flow.stmt a) append_done
  | .raise a _ => congrArg (Flow.raise a) append_done
  | .ifs a b c y n _ => congrArg (Flow.ifs a b c y n) append_done
  | .guarded a b c _ => congrArg (Flow.guarded a b c) append_done

variable {E : Nat → Part → Option GoogleSql.Tree.Reference.Effects} {D : Decls} {world : Nat → Nat → String → GoogleSql.Core.World} {W : GoogleSql.Tree.Reference.World} {S : GoogleSql.Tree.Meaning → Tables} {rd wr : String → Prop} {lasts P : String → Bool} {Q : Flow (GoogleSql.Tree.Reading Part) → Prop}

/-- One job. -/
theorem shapeOf_ok {j : Nat} {s s' : Seen} {p : Prog Part} {x : ReadJob Part} {qs : List (Part × Fact)} {c : Code} {ms : List String} {os : List Owed} (h : shapeOf E j P s p x qs = .ok (c, ms, s', os)) (hS : ∀ M n r, lasts n = false → ¬ S M n r) (hr : c.returns = false)
    {Γ : Scene} (hb : Before lasts P s Γ) (ho : ∀ o ∈ os, o.Met W S P wr (AnyAt D world)) (hu : ∀ r, p.unroll.Reads (mark 0) false (GoogleSql.Tree.withMeanings (marks x.2.flatten.length) x.2) r → ∀ a ∈ r.every, a.Uses rd wr) :
    ∃ r Γ', p.unroll.Reads (mark 0) false (GoogleSql.Tree.withMeanings (marks x.2.flatten.length) x.2) r ∧ Told S P rd wr (AnyAt D world) (partKind E j) W Γ c.trail p.unroll r Γ' ∧
      Γ'.saved = none ∧ Γ'.funs = s'.funs ∧ Γ'.procs = Γ.procs ∧ Γ'.holds = leftBy lasts ms := by
  simp only [shapeOf, GoogleSql.Tree.Reference.bind_ok, need_ok, orElse_ok, Except.ok.injEq, Prod.mk.injEq, Bool.and_eq_true, isDone_ok, Prod.exists, List.isEmpty_iff] at h
  obtain ⟨r, rest, h1, rfl, c', h2, s1, p1, r1, os1, h3, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨g, h4, h5⟩ := GoogleSql.Tree.readFlow_reads h1
  rw [List.append_nil] at h4
  subst h4
  have hi : s.Is false { Γ with holds := .any } := ⟨hb.vars, hb.funs, hb.zone, rfl, by simp [hb.saved], hb.depth⟩
  obtain ⟨q, u, h6, h7, h8⟩ := GoogleSql.Tree.Reference.follow_ok (W := W) (S := S) (rd := rd) (wr := wr) (Any := AnyAt D world) 4096 h3 hi ho (hu r h5)
  rw [append_done] at h6 h7
  subst h6 h7
  refine ⟨_, { s1.on { Γ with holds := .any } with holds := leftBy lasts (GoogleSql.Tree.Reference.touchedOf r) }, h5, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show c'.trail = c' from GoogleSql.Tree.Reference.then_none hr]
    refine .holds (J := leftBy lasts (GoogleSql.Tree.Reference.touchedOf r)) (.weaker (I := .any) (fun _ _ _ => trivial) h8) fun {n m t st u} hm _ hu' hn k hk hl => ?_
    refine Decidable.byContradiction fun hne => hk ?_
    have h0 : m.tables.lookup k = none := by
      cases hy : m.tables.lookup k with
      | none => rfl
      | some y =>
        have := hm.holds k
        rw [hy] at this
        exact hy ▸ hm.clean k (hb.holds k y this hl)
    have h1 : P k = true ∨ st.lookup k = none := by
      rcases hm.tables k with e | ⟨-, e⟩ | ⟨-, -, rows, -, e⟩
      · exact .inr (e.trans h0)
      · exact .inl e
      · exact absurd ((e (GoogleSql.Tree.meaning D (world 0 0 "") "") _).2 rfl) (hS _ _ _ hl)
    rcases h1 with h1 | h1
    · exact hu'.clean k h1
    · rcases hu'.tables k with e | ⟨e, -⟩ | ⟨e, -⟩
      · exact e.symm.trans (hn k hne h1)
      · exact e
      · exact e
  · exact hb.saved
  all_goals rfl

/-- **Jobs that pass the test have the shape `Told`.**

題名: 検査を通ったジョブの並びは、別に示すことが成り立てば、`Told` の形のスクリプトの並びである

変数:
* `D` — 変換の宣言
* `world` — 時刻と、文の始まる時刻と、文ごとの世界
* `W` — 書かれたスクリプトの周り
* `S` — スクリプトの前からあるものの内容
* `rd`、`wr` — 読む名前と、書く名前
* `P` — Flowtract がスクリプトの中に作るテーブルの名前であること
* `lasts` — 名前が、ジョブの後にも残ること
* `Q` — 読んだスクリプトのそれぞれに求めること
* `used`、`j`、`s`、`Γ` — 前のジョブとともに終わった名前と、最初のジョブの番号と、その前に見えるもの
* `E` — 外の処理について契約の述べる効果
* `ps`、`js`、`qs` — 構文木のスクリプトと、読んだジョブと、FOR の問い合わせ
* `ys` — 検査の答え -/
theorem shapesOf_ok (hS : ∀ M n r, P n = true ∨ lasts n = false → ¬ S M n r) (hQ : ∀ r, Q r → ∀ a ∈ r.every, a.Uses rd wr) :
    ∀ {ps : List (Prog Part)} {js : List (ReadJob Part)} {used : List String} {j : Nat} {s : Seen} {qs : List (List (Part × Fact))} {ys : List ShapedJob}, shapesOf E P lasts used j s ps js qs = .ok ys →
      (∀ n ∈ used, lasts n = false) → ∀ {Γ : Scene}, Before lasts (jobNames P used) s Γ → (∀ y ∈ ys, ∀ o ∈ y.owed, o.Met W S (jobNames P y.used) wr (AnyAt D world)) →
      (∀ x ∈ js, ∀ (p : Flow Part) (n : Nat) r, p.Reads (mark 0) false (GoogleSql.Tree.withMeanings (marks n) x.2) r → Q r) → JobsTold D world E W S rd wr lasts Q j (jobNames P used) Γ (ys.map (·.code)) (ps.map (·.unroll)) js
  | [], [], _, _, _, _, _, h, _, _, _, _, _ => by cases h; exact .nil
  | [], _ :: _, _, _, _, _, _, h, _, _, _, _, _ => by cases h
  | _ :: _, [], _, _, _, _, _, h, _, _, _, _, _ => by cases h
  | p :: ps, x :: js, used, j, s, qs, ys, h, hused, Γ, hb, ho, hq => by
    simp only [shapesOf, GoogleSql.Tree.Reference.bind_ok, need_ok, Except.ok.injEq, Bool.not_eq_true', Prod.exists] at h
    obtain ⟨c, ms, s', os, h1, h3, rest, h4, rfl⟩ := h
    have hP : ∀ M n r, jobNames P used n = true → ¬ S M n r := fun M n r hn => hS M n r (by
      simp only [jobNames, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hn; exact hn.imp_right (hused n))
    obtain ⟨r, Γ1, h5, h6, h7, h8, h9, h10⟩ := shapeOf_ok (W := W) (S := S) (D := D) (world := world) (rd := rd) h1 (fun M n r hn => hS M n r (.inr hn)) h3 hb (ho _ List.mem_cons_self) fun r hr => hQ r (hq x List.mem_cons_self _ _ r hr)
    let used' := used ++ ms.filter (!lasts ·)
    have names : ∀ n, jobNames P used' n = true ↔ jobNames P used n = true ∨ (n ∈ ms ∧ lasts n = false) := fun n => by simp [jobNames, used', or_assoc]
    let Γ2 : Scene := { Γ1 with vars := [], funs := Γ1.funs.filter (lasts ·.1), procs := Γ1.procs.filter (lasts ·.1), zone := none, depth := 0, callers := [], saved := none, holds := ⟨fun n y => ∃ x, Γ1.holds n x ∧ y = if lasts n = true then x else none, fun {n _ _ _} hg ⟨x, hx, e⟩ => by
      by_cases hl : lasts n = true
      · rw [ite_eq_left hl] at e; subst e; exact ⟨_, Γ1.holds.fewer hg hx, by rw [ite_eq_left hl]⟩
      · rw [ite_eq_right hl] at e; cases e⟩ }
    have hbet : Between lasts (jobNames P used) Γ1 (jobNames P used') Γ2 :=
      { closed := h7, vars := rfl, funs := rfl, procs := rfl, zone := rfl, depth := rfl, callers := rfl, saved := rfl
        more := fun n hn => (names n).2 (.inl hn)
        same := fun n hl hn => ((names n).1 hn).resolve_right fun h => by rw [hl] at h; exact Bool.noConfusion h.2
        left := fun n x hl hx => (names n).2 (.inr ⟨by rw [h10] at hx; exact hx nofun hl, hl⟩)
        holds := fun _ x hx => ⟨x, hx, rfl⟩ }
    refine .cons hP h5 (hq x List.mem_cons_self _ _ r h5) h6 hbet (shapesOf_ok hS hQ h4 ?_ ⟨rfl, congrArg (List.filter _) h8, rfl, rfl, rfl, ?_⟩ (fun y hy => ho y (List.mem_cons_of_mem _ hy)) fun x hx => hq x (List.mem_cons_of_mem _ hx))
    · intro n hn
      rcases List.mem_append.1 hn with hn | hn
      · exact hused n hn
      · simpa using (List.mem_filter.1 hn).2
    · rintro n y ⟨z, _, e⟩ hl
      rw [ite_eq_right (by rw [hl]; exact Bool.false_ne_true)] at e
      cases e

/-! ## In a run -/

/-- The scripts of the test are those of the theorems. -/
theorem FromTexts.progs {t : Desk} : ∀ {texts : List String} {j : Nat} {ps : List (Flow Part)} {js : List (ReadJob Part)} {qs : List (Prog Part)}, FromTexts t j texts ps js → t.progsOf j texts = some qs → ps = qs.map (·.unroll)
  | [], _, [], [], _, _, h => by cases h; rfl
  | text :: texts, j, p :: ps, x :: js, qs, ⟨⟨r, m, q, p', n, h1, h2, h3, h4, e0, _⟩, h5⟩, h => by
    subst e0
    obtain ⟨b, hb⟩ := answered_answer h2
    have e : t.progOf j text = some p' := by simp only [Desk.progOf, h1, hb, h3, h4]
    simp only [Desk.progsOf, e, Option.bind_some, Option.map_eq_some_iff] at h
    obtain ⟨rest, h6, rfl⟩ := h
    rw [h5.progs h6]; rfl
  | [], _, _ :: _, _, _, h, _ | [], _, [], _ :: _, _, h, _ | _ :: _, _, [], _, _, h, _ | _ :: _, _, _ :: _, [], _, h, _ => h.elim

/-- 意味: ノードの並び `ns` が、書かれたジョブ `ys` を順に行うことを許すこと。`KeepsJobsShown` のうち、書かれたスクリプトが `Told` の形であることを求めず、別に示すこと（`Owed.Met`）だけを求めるもの。ジョブの後に残るのは、`lasts` の名前のものである。 -/
def KeepsShaped (D : Decls) (E : GoogleSql.Core.RunWorld) (normal : GoogleSql.Core.RunWorld → (String → Nat) → Prop) (L : String → Prop) (Out : GoogleSql.Tree.Fading → Prop) (all : List GoogleSql.Tree.Command) (names : List String) (lasts : String → Bool) (before : GoogleSql.Tree.Scope) (cmds : List GoogleSql.Tree.Command)
    (start : GoogleSql.Tree.Names) (outs : List (String × String)) {U : Type} (T : Nat → FullTables U) (its : List (String × GoogleSql.Tree.Item)) (ns : List GoogleSql.Tree.Node) (F : List (String × GoogleSql.Tree.FunDef)) (ys : List ShapedJob) : Prop :=
  let S := fun N : GoogleSql.Tree.Meaning => GoogleSql.Tree.before (T N.moment).stored its start N
  ∀ (world : Nat → Nat → String → GoogleSql.Core.World), (∀ j k n, (world j k n).Lasts E.fns ∧ GoogleSql.Tree.Regular D (world j k n)) →
    (∀ τ σ ρ : String → Nat, Rising names τ → Tied T ρ → normal (E.with names fun n => world (τ n) (σ n) n) ρ) →
    ∀ (W : GoogleSql.Tree.Reference.World) (S' : GoogleSql.Tree.Meaning → Tables) (O : GoogleSql.Tree.State), Overdue L all world W.Gone → W.there = (start.has.lookup ·) →
      Aged D world L Out before start S S' O → W.ViewsBut (fun N => (T N.moment).stored) its start (fun n => ∃ f, Out f ∧ f.table = n) S' →
    (∀ n j k, ∃ k' u, W.meaning j k none = (GoogleSql.Tree.meaning D (world j k' n) n).on u) → (∀ j k z, z ≠ none → GoogleSql.Tree.Generates (W.meaning j k z)) →
    (∀ y ∈ ys, ∀ o ∈ y.owed, o.Met W S' (jobNames isScriptVar y.used) (fun n => ∃ c ∈ cmds, n ∈ c.touched) (AnyAt D world)) →
    let M := fun (τ σ : String → Nat) (m : String) => GoogleSql.Tree.meaning D ((E.with names fun n => world (τ n) (σ n) n).at m) m
    (∀ m, GoogleSql.Tree.Reference.Chained W lasts (ys.map (·.code)) { funs := F, tables := O } m → ∀ new, GoogleSql.Tree.Left m.tables outs new →
        ∃ τ σ ρ, Rising names τ ∧ Tied T ρ ∧ ∃ its', GoogleSql.Tree.Nodes.EvAt (fun n => (T (ρ n)).stored) (M τ σ) its ns (.ok its') ∧ GoogleSql.Tree.SameRows outs m.tables its') ∧
      ¬ GoogleSql.Tree.Reference.ChainFails W lasts (ys.map (·.code)) { funs := F, tables := O }

/-- What was read for the jobs writes the tables of their statements only. -/
theorem Jobs.uses {t : Desk} {before s : GoogleSql.Tree.Scope} {texts : List String} {cmds : List GoogleSql.Tree.Command} (hjobs : Jobs t 0 before texts cmds s) {js : List (ReadJob Part)} (hj : t.readJobs 0 before texts = some js) :
    ∀ x ∈ js, ∀ (p : Flow Part) (n : Nat) r, p.Reads (mark 0) false (GoogleSql.Tree.withMeanings (marks n) x.2) r → ∀ a ∈ r.every, a.Uses (fun _ => True) (fun n => ∃ c ∈ cmds, n ∈ c.touched) := fun x hx p n r hr a ha on => by
  refine ⟨GoogleSql.Tree.Reference.expr_all _, fun c hc => ⟨GoogleSql.Tree.Reference.command_all c, fun w hw => ?_⟩, fun b _ => GoogleSql.Tree.Reference.scan_all _⟩
  obtain ⟨e, he, e1⟩ := hr.of_every a ha on
  obtain ⟨c', hc', e2⟩ := hjobs.stmts_touched hj e (List.mem_flatMap.2 ⟨x, hx, GoogleSql.Tree.meanings_read _ _ e he⟩)
  refine ⟨c', hc', ?_⟩
  rw [e2, ← e1, hc]; exact hw

theorem KeepsJobsShown.shaped {D : Decls} {E : GoogleSql.Core.RunWorld} {normal : GoogleSql.Core.RunWorld → (String → Nat) → Prop} {L : String → Prop} {Out : GoogleSql.Tree.Fading → Prop} {all : List GoogleSql.Tree.Command} {names : List String} {t : Desk} {before : GoogleSql.Tree.Scope}
    {texts : List String} {cmds : List GoogleSql.Tree.Command} {start : GoogleSql.Tree.Names} {outs : List (String × String)} {U : Type} {T : Nat → FullTables U} {its : List (String × GoogleSql.Tree.Item)} {ns : List GoogleSql.Tree.Node} {s : GoogleSql.Tree.Scope} {ys : List ShapedJob}
    (h : KeepsJobsShown D E normal L Out all names t before texts cmds start outs T its ns) (hj : Jobs t 0 before texts cmds s) (hs : t.shapes before texts = .ok ys)
    (own : ∀ M n r, isScriptVar n = true ∨ t.stays before n = false → ¬ GoogleSql.Tree.before (T M.moment).stored its start M n r) : KeepsShaped D E normal L Out all names (t.stays before) before cmds start outs T its ns (GoogleSql.Tree.ownedDefs t.env before.funs) ys := by
  intro world hw normal W S' O hg hW ha hV hA hZ ho
  simp only [Desk.shapes, GoogleSql.Tree.Reference.bind_ok, orElse_ok] at hs
  obtain ⟨js, h1, ps, h2, qs, -, h3⟩ := hs
  obtain ⟨_, hw'⟩ := hj.written
  obtain ⟨js', ps', h4, h5, -⟩ := hw'.readJobs
  cases h1.symm.trans h4
  cases h5.progs h2
  have own' : ∀ M n r, isScriptVar n = true ∨ t.stays before n = false → ¬ S' M n r := fun M n r hn hx => let ⟨r', h⟩ := ha.found.some hx; own M n r' hn h
  refine h world hw normal js _ h1 h5 W (jobNames isScriptVar (keptFor (t.stays before) js)) S' O hg hW ha hV (fun M n r hn => own M n r (by simp only [jobNames, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hn; exact hn.imp_right (keptFor_ends n))) hA hZ (t.stays before) _ _ ?_
  refine (shapesOf_ok (Q := fun r => ∀ a ∈ r.every, a.Uses (fun _ => True) fun n => ∃ c ∈ cmds, n ∈ c.touched) own' (fun _ h => h) h3 keptFor_ends ⟨rfl, rfl, rfl, rfl, rfl, fun n x hx hl => ?_⟩ ho fun x hx p n r hr => hj.uses h1 x hx p n r hr).imp fun _ _ _ _ _ _ _ => trivial
  change GoogleSql.Tree.Reference.Since (O.lookup n) (some x) at hx
  cases hO : O.lookup n with
  | none => rw [hO] at hx; cases hx
  | some c =>
    obtain ⟨-, _, K, -, -, hK⟩ := ha.opens n c hO
    exact absurd (((hK (GoogleSql.Tree.meaning D (world 0 0 "") "")).only _).2 rfl) (own _ _ _ (.inr hl))

/-- The written scripts of a node that was read, and what is left to show of them. -/
theorem Desk.follows_shapes {t : Desk} {before : GoogleSql.Tree.Scope} {texts : List String} (h : t.follows before texts = true) : ∃ ys, t.shapes before texts = .ok ys := Desk.shaped_ok (Bool.and_eq_true_iff.1 h).2

section
variable {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered}

/-- **Every script of a delivered translation was compared with the script as it is written.** What `step_shown_run` asks of the written script, the shape `Told`, was computed while the translation was made (`Desk.shapes`), and a script without it is refused.

題名: 渡された変換のどのノードについても、書かれたスクリプトは、変換のときに組み立てて比べてあり、別に示すことが成り立つなら、それを行うどの成功する実行も、検証の対象にした文の並びに許され、書かれたジョブはどれも失敗しない

書かれたスクリプトの形についての仮定は無い。残る仮定は次のとおりで、確かめたものとしては扱わない。

* 検査が、別に示すこととして返したもの（`Owed.Met`）。確かめの文に結果があること、行も列も変えない文と、関数を作る文を、BigQuery が断らないことと、CREATE TABLE IF NOT EXISTS のために何も読まなかった所で、そのテーブルが既に在ること、外の処理に渡す式に、値かエラーのどちらかがあること、外の処理が、契約の述べるとおりにすること、計算した `EXECUTE IMMEDIATE` の文字列を、BigQuery が、読んだ文と読むことである。変換が、文字列を確かめる文と中の文とを、同じ文字列から書くことは、`EffectsDeclared` が述べる。この仮定には、まだつないでいない
* 場所のために読んだ文、条件、式が、その場所の文字列への解析器の答えであること。`Told` が場所と比べるのは、構文木だけから分かるもの、つまり、変数の名前、宣言の型、文の種類、書くテーブルの名前である（`StatementKind.fits`、`partKind`）。式と、文のほかの中身は比べない。答えを場所に結び付ける定理は別にある（`AnswerFor`、`item_change`、`item_makes`）。この定理には、まだつないでいない
* 宣言された入力とノード自身のテーブルのほかに、名前の部分が 3 つでないテーブルが、実行の前に無いこと。BigQuery のテーブルの名前についての前提で、報告には載っていない
* そのほかの、`step_shown_run` の仮定

渡された変換の外から取る仮定なので、成立した検証から、これらが成り立つことは出ない。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `cs` — 渡された契約の全体
* `p` — 場合。例: どのテーブルも既に在り、全件更新は求められていない
* `n` — ノード
* `l`、`r` — その前のノードと、後のノード -/
theorem step_shaped_run (h : step sha i = .done format toFile d) {cs : List ContractDecl} (hc : contractsOf sha i = .ok cs) (p : String → GoogleSql.Core.Branch) {n : CoreNode}
    {l r : List CoreNode} (hl : d.nodes = l ++ n :: r) :
    ∃ rep ds, i.reading.report = some rep ∧ Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ ∃ sql snap tables moved fades, queryOf cs raw = .ok sql ∧
      OriginWith snap (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables moved raw sql fades n.source ∧
      (((∀ y ∈ n.source.nodes n.name (p n.name), y.gate = none) ∧ OneQuery snap (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) tables moved raw sql n.source) ∨
      ∃ t before texts cmds start outs all names ys,
        OfJobs (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables moved raw (p n.name) t before texts cmds (.script start outs all names) ∧
        t.shapes before texts = .ok ys ∧ outs.map (·.2) = n.source.left n.name ∧
        GoogleSql.Tree.Extended (dueOf i.ages raw tables fades) cmds all ∧ (addedWarning n.name ∉ d.warnings → ∃ k, GoogleSql.Tree.Asserted k cmds all) ∧
        ((copyWarning n.name ∉ d.warnings ∨ ∃ k, GoogleSql.Tree.Asserted k cmds all) →
        ∀ (con : List GoogleSql.Core.Contract) (E : GoogleSql.Core.RunWorld) (U : Type) (H : String → FullTables U), (∀ k, (H k).Fits (d.inputs ++ d.present p)) → (∀ k, (d.declsAt con p).Fits (H k).kept) →
          (∀ m, GoogleSql.Tree.Regular (d.caseDecls cs p) (E.at m)) →
          ∀ its, GoogleSql.Tree.Nodes.EvAt (fun m => (H m).stored) (fun m => GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at m) m) [] (l.flatMap fun m => m.source.nodes m.name (p m.name)) (.ok its) →
            ∀ T : Nat → FullTables U, d.Moments con p raw tables H T → (splitWarning n.name ∈ d.warnings → ∀ i j, T i = T j) →
              (∀ (M : GoogleSql.Tree.Meaning) m r, isScriptVar m = true ∨ t.stays before m = false → ¬ GoogleSql.Tree.before (T M.moment).stored its start M m r) →
              KeepsShaped (d.caseDecls cs p) E (fun E' ρ => ∀ e, ¬ d.EvAt cs p E' (withMoments H (n.source.nodes n.name (p n.name)) T ρ) (.error e)) (fun m => copyWarning n.name ∉ d.warnings ∧ Lapses i.ages raw fades n.source.isUpdate cmds m) (fun f => copyWarning n.name ∉ d.warnings ∧ f ∈ expiring tables)
                all names (t.stays before) before cmds start outs T its (n.source.nodes n.name (p n.name)) (GoogleSql.Tree.ownedDefs t.env before.funs) ys)) := by
  obtain ⟨rep, ds, h1, h2, raw, h3, h4, sql, snap, tables, moved, fades, h5, h6, h7⟩ := step_shown_run h hc p hl
  refine ⟨rep, ds, h1, h2, raw, h3, h4, sql, snap, tables, moved, fades, h5, h6, h7.imp_right ?_⟩
  rintro ⟨t, before, texts, cmds, start, outs, all, names, k1, k2, k3, k6, k7, k4⟩
  obtain ⟨ys, hs⟩ := Desk.follows_shapes k2
  refine ⟨t, before, texts, cmds, start, outs, all, names, ys, k1, hs, k3, k6, k7, fun hall con E U H g1 g2 g3 its hits T g4 g5 own => ?_⟩
  obtain ⟨is, -, -, k5⟩ := k4 hall
  obtain ⟨s', hj⟩ := k1.jobs
  exact (k5 con E U H g1 g2 g3 its hits T g4 g5).2.shaped hj hs own

end

end Flowtract.Translate
