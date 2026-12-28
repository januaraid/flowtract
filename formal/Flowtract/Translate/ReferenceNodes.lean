import Flowtract.GoogleSql.Tree.Script.NodeWorlds
import Flowtract.GoogleSql.Tree.Script.ReferenceJoin
import Flowtract.Translate.StepBranches

/-!
# Flowtract.Translate.ReferenceNodes — from the script as it is written to the nodes a goal is made of

`Reference.job_permits` leads from a run of the written script to the script made of the statements that were read, with a time and a meaning for each of them. `KeepsLines` leads from there to the nodes, for the meanings one `RunWorld`
gives them. `nodes_permit` joins the two: the times and the answers of the outside that the run had, statement by statement, are put into one world (`RunWorld.with`), and the times rise along the statements, as the goals
ask of the clock.

It is about one job, and relative to the parse of the text into `Code`: that `Code` is what the text says is what `Matched` is asked for, place by place. What is not shown here: that `Matched` holds for what the
reader delivers.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree (Part Scope State Tables Item Meaning Decls Node SameRows Left stmtsOf ReadJob)
open Flowtract.GoogleSql.Tree.Reference (Code Memory Scene Matched Placed places mark marks Timed)
open GoogleSql.Core (RunWorld)
open Flowtract.GoogleSql.Tree.Control (Flow)

theorem fromText_unique {t : Desk} {j : Nat} {text : String} {p p' : Flow Part} {x x' : ReadJob Part} (h : FromText t j text p x) (h' : FromText t j text p' x') : p = p' := by
  obtain ⟨r, m, q, p1, n, h1, h2, h3, h4, rfl, _⟩ := h
  obtain ⟨r', m', q', p1', n', h1', h2', h3', h4', rfl, _⟩ := h'
  cases h1.symm.trans h1'
  cases answered_unique h2 h2'
  cases h3.symm.trans h3'
  cases h4.symm.trans h4'
  rfl

/-- 意味: 読んだ文の `i` 番目（先頭が 0）の意味を持つノード。`is` は、文ごとの、`names` での番号。 -/
def nodeOf (names : List String) (is : List Nat) (i : Nat) : String := names.getD (is.getD i 0) ""

theorem nodeOf_map {names : List String} {is : List Nat} : (List.range is.length).map (nodeOf names is) = is.map fun i => names.getD i "" :=
  List.ext_getElem (by simp) fun i h1 h2 => by
    simp only [List.length_map, List.length_range] at h1
    simp [nodeOf, List.getD, List.getElem?_eq_getElem h1]

theorem nodeOf_nodup {names : List String} {is : List Nat} (h1 : is.Pairwise (· < ·)) (h2 : ∀ i ∈ is, i < names.length) (hn : names.Nodup) : ((List.range is.length).map (nodeOf names is)).Nodup := by
  rw [nodeOf_map]
  refine List.pairwise_map.2 (List.Pairwise.imp_of_mem (fun {a b} ha hb hab e => ?_) h1)
  have ha := h2 a ha; have hb := h2 b hb
  simp only [List.getD, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, Option.getD_some] at e
  exact Nat.ne_of_lt hab ((hn.getElem_inj).1 e)

/-- 意味: ノードごとの時刻 `τ` が、文の順に後戻りしないこと。`is` は、文ごとの、`names` での番号。 -/
def Rising (is : List Nat) (names : List String) (τ : String → Nat) : Prop := ((is.map fun i => names.getD i "").map τ).Pairwise (· ≤ ·)

/-- 意味: 読んだ文の `i` 番目に、時刻 `j` に選べる意味。その文のノードの、どれかの文の時刻での世界 `world j k` の意味である。`j` は、現在の時刻を返す関数の時刻、`k` は、文の始まる時刻。 -/
def CanAt (D : Decls) (world : Nat → Nat → String → GoogleSql.Core.World) (names : List String) (is : List Nat) (i j : Nat) (M : Meaning) : Prop :=
  ∃ k, M = GoogleSql.Tree.meaning D (world j k (nodeOf names is i)) (nodeOf names is i)

/-- **The nodes made of a script permit what the script does as it is written.** Relative to the parse into `code`, and for one job.

題名: 書かれたスクリプトのどの実行にも、文のノードごとに 1 つずつの、文の順に後戻りしない時刻があって、その時刻の世界を 1 つにまとめた世界で、ノードの並びは、書かれたスクリプトの残すのと同じ行を残して成功しうる。
そうでなければ、読んだ文のどれかの UPDATE、DELETE、MERGE に、書かれた文だけに起きうる失敗がある（`Idles`）。書かれたスクリプトが失敗しうるのも、そのときだけである。

仮定のうち、`hk` は `step_lines_run` が渡すもので、パイプラインが失敗しえないことを含む。`h` は、書かれたスクリプトと、読んだ文から作ったスクリプトの、場所ごとの対応である。

変数:
* `D` — 宣言されたもの
* `E` — 実行の世界。このノードの文のほかでは、変わらない
* `world` — 時刻と、文の始まる時刻と、ノードごとの世界。書かれたスクリプトの周りの時刻と、外部の答えを表す
* `is`、`names` — 文ごとの、ノードの番号と、ノードの名前
* `x`、`p` — ジョブの、読んだ文と、文字列から作ったスクリプト
* `outs` — 残すテーブルの、スクリプトでの名前と、後のノードが読む名前の組
* `ns` — ノードの並び
* `W` — 書かれたスクリプトの周り
* `code` — 書かれたスクリプト
* `F` — 始まりに在る関数
* `k` — 追う深さ -/
theorem nodes_permit {D : Decls} {E : RunWorld} {world : Nat → Nat → String → GoogleSql.Core.World} (hl : ∀ j k n, (world j k n).Lasts E.fns)
    {is : List Nat} {names : List String} (h1 : is.Pairwise (· < ·)) (h2 : ∀ i ∈ is, i < names.length) (hn : names.Nodup)
    {t : Desk} {before : Scope} {texts : List String} {x : ReadJob Part} {p : Flow Part} (hj : t.readJobs 0 before texts = some [x]) (hp : FromTexts t 0 texts [p] [x])
    {start : GoogleSql.Tree.Names} {outs : List (String × String)} {T : Tables} {its : List (String × Item)} {ns : List Node}
    (hk : ∀ τ σ : String → Nat, Rising is names τ → KeepsLines is names t before texts start outs T (fun m => GoogleSql.Tree.meaning D ((E.with names fun n => world (τ n) (σ n) n).at m) m) its ns)
    {W : GoogleSql.Tree.Reference.World} {P : String → Bool} {rd wr : String → Prop} (hW : W.there = (start.has.lookup ·)) (hS : W.Still rd wr (GoogleSql.Tree.before T its start))
    (hP : ∀ M n r, P n = true → ¬ GoogleSql.Tree.before T its start M n r) {r : Flow (GoogleSql.Tree.Reading Part)} (hr : p.Reads (mark 0) false (GoogleSql.Tree.withMeanings (marks is.length) x.2) r)
    {code : Code} {F : List (String × GoogleSql.Tree.FunDef)} {Γ' : Scene}
    (h : Matched W (GoogleSql.Tree.before T its start) P rd wr (Placed (CanAt D world names is)) (places Part) { funs := F } code.trail r.numbered Γ') (k : Nat) :
    let M := fun (τ σ : String → Nat) (m : String) => GoogleSql.Tree.meaning D ((E.with names fun n => world (τ n) (σ n) n).at m) m
    let Idles := fun (τ σ : String → Nat) => GoogleSql.Tree.Idles (GoogleSql.Tree.before T its start) (GoogleSql.Tree.entries (is.map fun i => M τ σ (names.getD i "")) (GoogleSql.Tree.stmtsOf [x]))
    (∀ m, code.Succeeds W k { funs := F } m → ∀ new, Left m.tables outs new →
        ∃ τ σ, Rising is names τ ∧ ((∃ its', GoogleSql.Tree.Nodes.Ev T (M τ σ) its ns (.ok its') ∧ SameRows outs m.tables its') ∨ Idles τ σ)) ∧
      ∀ m, code.Run W k { funs := F } (.failed m) → ∃ τ σ, Rising is names τ ∧ Idles τ σ := by
  classical
  intro M Idles
  have dist := nodeOf_nodup h1 h2 hn
  -- the number of the statements
  have len : x.2.flatten.length = is.length := by
    obtain ⟨js, _, _, b1, _, b3, _⟩ := hk (fun _ => 0) (fun _ => 0) (by unfold Rising; rw [List.map_const']; exact List.pairwise_replicate.2 (.inr (Nat.le_refl 0))) (mark 0)
    cases hj.symm.trans b1
    simpa [stmtsOf] using b3.symm
  -- one choice for the statements is one world, and the script that was read is the one the nodes keep to
  have join : ∀ {κ : Nat → Nat × Meaning}, Timed (CanAt D world names is) 0 is.length κ → ∀ {r' : Flow (GoogleSql.Tree.Reading Part)}, p.Reads (mark 0) false (GoogleSql.Tree.withMeanings ((List.range is.length).map fun i => (κ i).2) x.2) r' →
      ∃ τ σ, Rising is names τ ∧
        (∀ st new, r'.Ends (GoogleSql.Tree.Reference.reads (GoogleSql.Tree.readings Part) W.there (GoogleSql.Tree.before T its start)) [] (.on st) → Left st outs new →
          ∃ its', GoogleSql.Tree.Nodes.Ev T (M τ σ) its ns (.ok its') ∧ SameRows outs st its') ∧
        ∀ st, r'.Ends (GoogleSql.Tree.Reference.reads (GoogleSql.Tree.readings Part) W.there (GoogleSql.Tree.before T its start)) [] (.fail st) → Idles τ σ := by
    intro κ hκ r' hr'
    let τ : String → Nat := fun n => if h : ∃ i, i < is.length ∧ nodeOf names is i = n then (κ h.choose).1 else 0
    let σ : String → Nat := fun n => if h : ∃ i, i < is.length ∧ nodeOf names is i = n then (hκ.can h.choose).choose else 0
    have at_ : ∀ i < is.length, τ (nodeOf names is i) = (κ i).1 ∧ σ (nodeOf names is i) = (hκ.can i).choose := fun i hi => by
      have h : ∃ j, j < is.length ∧ nodeOf names is j = nodeOf names is i := ⟨i, hi, rfl⟩
      have e : h.choose = i := GoogleSql.Tree.Reference.nodup_same dist (List.mem_range.2 h.choose_spec.1) (List.mem_range.2 hi) h.choose_spec.2
      constructor
      · show (if h : ∃ j, j < is.length ∧ nodeOf names is j = nodeOf names is i then (κ h.choose).1 else 0) = _
        rw [dite_eq_left h, e]
      · show (if h : ∃ j, j < is.length ∧ nodeOf names is j = nodeOf names is i then (hκ.can h.choose).choose else 0) = _
        rw [dite_eq_left h]; congr 1; rw [e]
    have mem : ∀ i < is.length, nodeOf names is i ∈ names := fun i hi => by
      have hi' := h2 _ (List.getElem_mem hi)
      unfold nodeOf
      simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some, List.getElem?_eq_getElem hi']
      exact List.getElem_mem hi'
    have same : (is.map fun i => M τ σ (names.getD i "")) = (List.range is.length).map fun i => (κ i).2 := by
      have e : (is.map fun i => M τ σ (names.getD i "")) = (List.range is.length).map fun i => M τ σ (nodeOf names is i) := by
        have := congrArg (List.map (M τ σ)) (nodeOf_map (names := names) (is := is))
        rw [List.map_map, List.map_map] at this
        exact this.symm
      rw [e]
      refine List.map_congr_left fun i hi => ?_
      have hi := List.mem_range.1 hi
      show GoogleSql.Tree.meaning D _ _ = _
      have e1 := GoogleSql.Tree.meaning_with (D := D) (E := E) (w := fun n => world (τ n) (σ n) n) (mem i hi) (hl _ _ _)
      rw [(at_ i hi).1, (at_ i hi).2] at e1
      exact e1.trans (hκ.can i).choose_spec.symm
    have rises : Rising is names τ := by
      show ((is.map fun i => names.getD i "").map τ).Pairwise (· ≤ ·)
      rw [← nodeOf_map, List.map_map, List.map_congr_left (f := τ ∘ nodeOf names is) (g := fun i => (κ i).1) fun i hi => (at_ i (List.mem_range.1 hi)).1]
      exact (List.pairwise_cons.1 hκ.ordered).2
    refine ⟨τ, σ, rises, ?_⟩
    · obtain ⟨js, ps, rs, b1, b2, _, b4, b5, b6⟩ := hk τ σ rises (mark 0)
      cases hj.symm.trans b1
      have e : ps = [p] := by
        cases texts with
        | nil => exact hp.elim
        | cons text texts =>
          obtain ⟨c1, c2⟩ := hp
          match ps, b2 with
          | q :: qs, b2 =>
            obtain ⟨d1, d2⟩ := b2
            cases texts with
            | cons => exact c2.elim
            | nil =>
              cases qs with
              | cons => exact d2.elim
              | nil => rw [fromText_unique c1 d1]
      subst e
      have b4 : GoogleSql.Tree.JobsRead (mark 0) ((List.range is.length).map fun i => (κ i).2) [p] [x] rs := same ▸ b4
      have mine : GoogleSql.Tree.JobsRead (mark 0) ((List.range is.length).map fun i => (κ i).2) [p] [x] [r'] :=
        ⟨r', [], rfl, by rw [List.take_of_length_le (by simp [len])]; exact hr', rfl⟩
      cases GoogleSql.Tree.jobsRead_unique b4 mine
      rw [hW]
      exact ⟨fun st new hst hleft => b5 st new ⟨_, GoogleSql.Tree.Reference.reads_does _ _ _, .inr ⟨st, hst, rfl⟩⟩ hleft, fun st hst => b6 st ⟨_, GoogleSql.Tree.Reference.reads_does _ _ _, .inl ⟨st, rfl, hst⟩⟩⟩
  obtain ⟨h3, h4⟩ := GoogleSql.Tree.Reference.job_permits (fun i j => ⟨_, 0, rfl⟩) hS hP hr h (m := { funs := F }) (s := ([], 0)) GoogleSql.Tree.Reference.Like.start k
  refine ⟨fun m hm new hleft => ?_, fun m hm => ?_⟩
  · obtain ⟨κ, hκ, r', hr', h5⟩ := h3 m hm
    obtain ⟨τ, σ, g1, g2, g3⟩ := join hκ hr'
    refine ⟨τ, σ, g1, h5.imp (fun ⟨u, h6, j, h7⟩ => ?_) fun ⟨u, h6⟩ => g3 u h6⟩
    have old : ∀ n rows, m.tables.lookup n = some (some rows) → u.lookup n = some (some rows) := fun n rows ht => by
      rcases h7.1.tables n with e | e | e
      · rw [e]; exact ht
      · rw [ht] at e; cases e.1
      · rw [ht] at e; cases e.1
    obtain ⟨its', g4, g5⟩ := g2 u new h6 (each_imp (fun ⟨rows, e1, e2⟩ => ⟨rows, e1, old _ _ e2⟩) hleft)
    refine ⟨its', g4, fun o ho => ?_⟩
    obtain ⟨rows, e1, e2⟩ := g5 o ho
    obtain ⟨i, hi⟩ := List.getElem?_of_mem ho
    obtain ⟨y, -, rows', -, e3⟩ := GoogleSql.Core.Each.get hleft hi
    cases (old _ _ e3).symm.trans e1
    exact ⟨rows, e3, e2⟩
  · obtain ⟨κ, hκ, r', hr', u, h6⟩ := h4 m hm
    obtain ⟨τ, σ, g1, _, g3⟩ := join hκ hr'
    exact ⟨τ, σ, g1, g3 u h6⟩

/-! ## In a delivered translation -/

/-- 意味: ノードの並び `ns` が、スクリプト `texts` が書かれたとおりにすること（`Code.Run`）を許すこと。`nodes_permit` の結論である。`world` は、時刻と、文の始まる時刻と、ノードごとの世界で、
値を返す関数のうち、どの実行でも同じ値を返すものは、`E` のとおりであるもの。`normal` は、`world` から文ごとに 1 つずつ選んでまとめた世界のうち、時刻が文の順に後戻りしないものでは、パイプラインが失敗しえないこと。 -/
def KeepsWritten (D : Decls) (E : RunWorld) (normal : RunWorld → Prop) (is : List Nat) (names : List String) (t : Desk) (before : Scope) (texts : List String) (start : GoogleSql.Tree.Names)
    (outs : List (String × String)) (T : Tables) (its : List (String × Item)) (ns : List Node) : Prop :=
  ∀ (world : Nat → Nat → String → GoogleSql.Core.World), (∀ j k n, (world j k n).Lasts E.fns ∧ GoogleSql.Tree.Regular D (world j k n)) →
    (∀ τ σ : String → Nat, Rising is names τ → normal (E.with names fun n => world (τ n) (σ n) n)) → ∀ (x : ReadJob Part) (p : Flow Part), t.readJobs 0 before texts = some [x] → FromTexts t 0 texts [p] [x] →
    ∀ (W : GoogleSql.Tree.Reference.World) (P : String → Bool) (rd wr : String → Prop), W.there = (start.has.lookup ·) → W.Still rd wr (GoogleSql.Tree.before T its start) →
    (∀ M n r, P n = true → ¬ GoogleSql.Tree.before T its start M n r) → ∀ r : Flow (GoogleSql.Tree.Reading Part), p.Reads (mark 0) false (GoogleSql.Tree.withMeanings (marks is.length) x.2) r →
    ∀ (code : Code) (F : List (String × GoogleSql.Tree.FunDef)) (Γ' : Scene),
    Matched W (GoogleSql.Tree.before T its start) P rd wr (Placed (CanAt D world names is)) (places Part) { funs := F } code.trail r.numbered Γ' → ∀ k : Nat,
    let M := fun (τ σ : String → Nat) (m : String) => GoogleSql.Tree.meaning D ((E.with names fun n => world (τ n) (σ n) n).at m) m
    let Idles := fun (τ σ : String → Nat) => GoogleSql.Tree.Idles (GoogleSql.Tree.before T its start) (GoogleSql.Tree.entries (is.map fun i => M τ σ (names.getD i "")) (GoogleSql.Tree.stmtsOf [x]))
    (∀ m, code.Succeeds W k { funs := F } m → ∀ new, Left m.tables outs new →
        ∃ τ σ, Rising is names τ ∧ ((∃ its', GoogleSql.Tree.Nodes.Ev T (M τ σ) its ns (.ok its') ∧ SameRows outs m.tables its') ∨ Idles τ σ)) ∧
      ∀ m, code.Run W k { funs := F } (.failed m) → ∃ τ σ, Rising is names τ ∧ Idles τ σ

theorem regular_with {D : Decls} {E : RunWorld} {ns : List String} {w : String → GoogleSql.Core.World} (h : ∀ m, GoogleSql.Tree.Regular D (E.at m)) (hw : ∀ m, GoogleSql.Tree.Regular D (w m)) (m : String) :
    GoogleSql.Tree.Regular D ((E.with ns w).at m) := by
  refine ⟨(h m).known, fun c hc s a t he => ?_⟩
  have he : (if s.node ∈ ns then (w s.node).ext s else E.ext s) c.callee a = .ok t := he
  split at he
  · exact (hw s.node).width c hc s a t he
  · exact (h m).width c hc s a t he

theorem nodes_local {T : Tables} {M M' : String → Meaning} {ns : List Node} {its : List (String × Item)} {res} (h : GoogleSql.Tree.Nodes.Ev T M its ns res) (hm : ∀ n ∈ ns.map (·.name), M' n = M n) :
    GoogleSql.Tree.Nodes.Ev T M' its ns res := by
  induction h with
  | nil => exact .nil
  | view _ ih => exact .view (ih fun n hn => hm n (List.mem_cons_of_mem _ hn))
  | table h _ ih => exact .table (hm _ List.mem_cons_self ▸ h) (ih fun n hn => hm n (List.mem_cons_of_mem _ hn))
  | fail h => exact .fail (hm _ List.mem_cons_self ▸ h)

section
variable {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered}

/-- **The nodes of a delivered translation permit what a script does as it is written**, once the written script is matched with what was read for it, place by place (`Matched`). For one job, and where Flowtract adds nothing to the
statements (`all = cmds`).

題名: 渡された変換のどのノードのスクリプトについても、書かれたスクリプトと、読んだ文との場所ごとの対応があるなら、書かれたスクリプトのどの実行も、検証の対象にした文の並びに許されるか、読んだ UPDATE、DELETE、MERGE だけに起きうる失敗を伴う

スクリプトの文のノードの名前が、前のノードの名前と違うことは、変換が確かめる（`GoogleSql.Tree.Stages.signed`）。仮定のうち、パイプラインが失敗しえないことは、検証が成立したときに、前提に合う世界について成り立つ。
`Matched` を、読み取りから求めることは、まだしていない。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `cs` — 渡された契約の全体
* `p` — 場合。例: どのテーブルも既に在り、全件更新は求められていない
* `n` — ノード
* `l`、`r` — その前のノードと、後のノード -/
theorem step_written_run (h : step sha i = .done format toFile d) {cs : List ContractDecl} (hc : contractsOf sha i = .ok cs) (p : String → GoogleSql.Core.Branch) {n : CoreNode}
    {l r : List CoreNode} (hl : d.nodes = l ++ n :: r) :
    ∃ rep ds, i.reading.report = some rep ∧ Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ ∃ sql snap tables moved, queryOf cs raw = .ok sql ∧
      Origin snap (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables moved raw sql n.source ∧
      (((∀ y ∈ n.source.nodes n.name (p n.name), y.gate = none) ∧ OneQuery snap (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) tables moved raw sql n.source) ∨
      ∃ t before texts cmds start outs all names,
        OfJobs (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables moved raw (p n.name) t before texts cmds (.script start outs all names) ∧
        t.follows before texts = true ∧ outs.map (·.2) = n.source.left n.name ∧
        (all = cmds → ∃ is : List Nat, is.Pairwise (· < ·) ∧ (∀ i ∈ is, i < cmds.length) ∧
        ∀ (con : List GoogleSql.Core.Contract) (E : RunWorld) (U : Type) (F : FullTables U), F.Fits (d.inputs ++ d.present p) → (d.declsAt con p).Fits F.kept →
          F.Fits (tables.filter (raw.beside.contains ·.table)) → (∀ m, isScriptVar m = true → F m = none) → (∀ m, GoogleSql.Tree.Regular (d.caseDecls cs p) (E.at m)) →
          ∀ its, GoogleSql.Tree.Nodes.Ev F.stored (fun m => GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at m) m) [] (l.flatMap fun m => m.source.nodes m.name (p m.name)) (.ok its) →
            (∀ M n r, isScriptVar n = true → ¬ GoogleSql.Tree.before F.stored its start M n r) ∧ KeepsWritten (d.caseDecls cs p) E (fun E' => ∀ e, ¬ d.Ev cs p E' F (.error e)) is names t before texts start outs F.stored its (n.source.nodes n.name (p n.name)))) := by
  obtain ⟨rep, ds, h1, h2, raw, h3, h4, sql, snap, tables, moved, h5, h6, h7⟩ := step_lines_run h hc p hl
  refine ⟨rep, ds, h1, h2, raw, h3, h4, sql, snap, tables, moved, h5, h6, h7.imp_right ?_⟩
  rintro ⟨t, before, texts, cmds, start, outs, all, names, k1, k2, k3, k4⟩
  refine ⟨t, before, texts, cmds, start, outs, all, names, k1, k2, k3, fun hall => ?_⟩
  obtain ⟨is, i1, i2, k5⟩ := k4 hall
  refine ⟨is, i1, i2, fun con E U F g1 g2 g3 g4 g5 its hits => ⟨(k5 con E U F g1 g2 g3 g4 g5 its hits).2.1, ?_⟩⟩
  intro world hw normal x p' hj hp W P rd wr hW hS hP r hr code G Γ' hm k
  obtain ⟨len, nodup, apart⟩ := (k5 con E U F g1 g2 g3 g4 g5 its hits).1
  refine nodes_permit (fun j k n => (hw j k n).1) i1 (fun i hi => len ▸ i2 i hi) nodup hj hp (fun τ σ rises => ?_) hW hS hP hr hm k
  exact (k5 con _ U F g1 g2 g3 g4 (regular_with g5 fun m => (hw _ _ m).2) its (nodes_local hits fun m hm => GoogleSql.Tree.meaning_without fun h => apart m h hm)).2.2 (normal τ σ rises)

end

end Flowtract.Translate
