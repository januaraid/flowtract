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

/-- 意味: ノードごとの時刻 `τ` が、検証の対象にした文の順に後戻りしないこと。`names` は、そのすべての文のノードの名前で、Flowtract の加えた文のものも含む。 -/
def Rising (names : List String) (τ : String → Nat) : Prop := (names.map τ).Pairwise (· ≤ ·)

/-- **A time for every statement of the list, from those of the statements that were read.** A statement that Flowtract made or added has the time of the next one that was read, and behind the last one the time of that.

意味: 番号と時刻の組の並び `l` から決めた、番号 `j` の文の時刻。`j` 以後の最初の組の時刻で、無ければ、最後の組の時刻。組が 1 つも無ければ `d`。 -/
def timeAt : List (Nat × Nat) → (d j : Nat) → Nat
  | [], d, _ => d
  | x :: l, _, j => if j ≤ x.1 then x.2 else timeAt l x.2 j

theorem timeAt_le : ∀ {l : List (Nat × Nat)} {d j : Nat}, (d :: l.map (·.2)).Pairwise (· ≤ ·) → d ≤ timeAt l d j
  | [], _, _, _ => Nat.le_refl _
  | x :: l, d, j, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    have h1 := h1 x.2 List.mem_cons_self
    unfold timeAt
    split
    · exact h1
    · exact Nat.le_trans h1 (timeAt_le h2)

theorem timeAt_mono : ∀ {l : List (Nat × Nat)} {d i j : Nat}, (d :: l.map (·.2)).Pairwise (· ≤ ·) → i ≤ j → timeAt l d i ≤ timeAt l d j
  | [], _, _, _, _, _ => Nat.le_refl _
  | x :: l, d, i, j, h, hij => by
    have h2 := (List.pairwise_cons.1 h).2
    unfold timeAt
    split <;> split
    · exact Nat.le_refl _
    · exact timeAt_le h2
    · omega
    · exact timeAt_mono h2 hij

theorem timeAt_at : ∀ {l : List (Nat × Nat)} {d : Nat}, (l.map (·.1)).Pairwise (· < ·) → ∀ x ∈ l, timeAt l d x.1 = x.2
  | y :: l, d, h, x, hx => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    unfold timeAt
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ite_eq_left (Nat.le_refl _)
    · rw [ite_eq_right (Nat.not_le.2 (h1 _ (List.mem_map_of_mem hx)))]
      exact timeAt_at h2 x hx

/-- 意味: 読んだ文の `i` 番目に、時刻 `j` に選べる意味。その文のノードの、どれかの文の時刻での世界 `world j k` の意味に、テーブルを見つける時点の番号 `u` を付けたものである。`j` は、現在の時刻を返す関数の時刻、`k` は、文の始まる時刻。 -/
def CanAt (D : Decls) (world : Nat → Nat → String → GoogleSql.Core.World) (names : List String) (is : List Nat) (i j : Nat) (M : Meaning) : Prop :=
  ∃ k u, M = (GoogleSql.Tree.meaning D (world j k (nodeOf names is i)) (nodeOf names is i)).on u

/-- 意味: 1 つの SQL の文から作ったノードが、番号 `ρ` の時点の、同じ内容を見つけること。 -/
def Tied {β : Type} (T : Nat → β) (ρ : String → Nat) : Prop := ∀ a b, GoogleSql.Tree.statementOf a = GoogleSql.Tree.statementOf b → T (ρ a) = T (ρ b)

/-- **A moment for every node, from those of the statements that were read.**

意味: 読んだ文 `n` 個の、ノードの名前 `node` と、時点の番号 `u` から決めた、名前 `m` のノードの時点。そのノードの文のもので、無ければ、同じ SQL の文から作った文のもの。どちらも無ければ 0。 -/
noncomputable def momentOf (n : Nat) (node : Nat → String) (u : Nat → Nat) (m : String) : Nat :=
  open Classical in
  if h : ∃ i, i < n ∧ node i = m then u h.choose else if h : ∃ i, i < n ∧ GoogleSql.Tree.statementOf (node i) = GoogleSql.Tree.statementOf m then u h.choose else 0

theorem momentOf_at {n : Nat} {node : Nat → String} {u : Nat → Nat} (h : ((List.range n).map node).Nodup) {i : Nat} (hi : i < n) : momentOf n node u (node i) = u i := by
  have e : ∃ j, j < n ∧ node j = node i := ⟨i, hi, rfl⟩
  unfold momentOf
  rw [dite_eq_left e, GoogleSql.Tree.Reference.nodup_same h (List.mem_range.2 e.choose_spec.1) (List.mem_range.2 hi) e.choose_spec.2]

theorem momentOf_tied {n : Nat} {node : Nat → String} {u : Nat → Nat} (h : ∀ i < n, ∀ j < n, GoogleSql.Tree.statementOf (node i) = GoogleSql.Tree.statementOf (node j) → i = j) {β : Type} {T : Nat → β} :
    Tied T (momentOf n node u) := by
  have key : ∀ {m i}, i < n → GoogleSql.Tree.statementOf (node i) = GoogleSql.Tree.statementOf m → momentOf n node u m = u i := fun {m i} hi e => by
    have g2 : ∃ i, i < n ∧ GoogleSql.Tree.statementOf (node i) = GoogleSql.Tree.statementOf m := ⟨i, hi, e⟩
    unfold momentOf
    split
    · rename_i g; rw [h _ g.choose_spec.1 i hi (by rw [g.choose_spec.2, e])]
    · rw [h _ g2.choose_spec.1 i hi (g2.choose_spec.2.trans e.symm)]
  have none : ∀ {m}, (¬ ∃ i, i < n ∧ GoogleSql.Tree.statementOf (node i) = GoogleSql.Tree.statementOf m) → momentOf n node u m = 0 := fun {m} hm => by
    unfold momentOf
    rw [dite_eq_right fun ⟨i, hi, e⟩ => hm ⟨i, hi, congrArg _ e⟩, dite_eq_right hm]
  intro a b e
  by_cases ha : ∃ i, i < n ∧ GoogleSql.Tree.statementOf (node i) = GoogleSql.Tree.statementOf a
  · obtain ⟨i, hi, h1⟩ := ha
    rw [key hi h1, key hi (h1.trans e)]
  · rw [none ha, none (e ▸ ha)]

/-- **The nodes made of a script permit what the script does as it is written.** Relative to the parse into `code`, and for one job.

題名: 書かれたスクリプトのどの実行にも、文のノードごとに 1 つずつの、文の順に後戻りしない時刻と、テーブルを見つける時点があって、その時刻の世界を 1 つにまとめた世界で、ノードの並びは、書かれたスクリプトの残すのと同じ行を残して成功しうる。
書かれたスクリプトは、失敗しない。

仮定のうち、`hk` は `step_lines_run` が渡すもので、パイプラインが失敗しえないことを含む。`h` は、書かれたスクリプトと、読んだ文から作ったスクリプトの、場所ごとの対応である。

変数:
* `D` — 宣言されたもの
* `E` — 実行の世界。このノードの文のほかでは、変わらない
* `world` — 時刻と、文の始まる時刻と、ノードごとの世界。書かれたスクリプトの周りの時刻と、外部の答えを表す
* `is`、`names` — 文ごとの、ノードの番号と、ノードの名前
* `x`、`p` — ジョブの、読んだ文と、文字列から作ったスクリプト
* `outs` — 残すテーブルの、スクリプトでの名前と、後のノードが読む名前の組
* `T` — 時点の番号ごとの、パイプラインの外のテーブルの内容。`hone`: 読んだ文が、どれも別の SQL の文から来るか、内容が時点で変わらない
* `ns` — ノードの並び
* `W` — 書かれたスクリプトの周り
* `code` — 書かれたスクリプト
* `F` — 始まりに在る関数
* `k` — 追う深さ -/
theorem nodes_permit {D : Decls} {E : RunWorld} {world : Nat → Nat → String → GoogleSql.Core.World} (hl : ∀ j k n, (world j k n).Lasts E.fns)
    {is : List Nat} {names : List String} (h1 : is.Pairwise (· < ·)) (h2 : ∀ i ∈ is, i < names.length) (hn : names.Nodup)
    {t : Desk} {before : Scope} {texts : List String} {x : ReadJob Part} {p : Flow Part} (hj : t.readJobs 0 before texts = some [x]) (hp : FromTexts t 0 texts [p] [x])
    {start : GoogleSql.Tree.Names} {outs : List (String × String)} {U : Type} {T : Nat → FullTables U} {its : List (String × Item)} {ns : List Node}
    (hone : (∀ i < is.length, ∀ j < is.length, GoogleSql.Tree.statementOf (nodeOf names is i) = GoogleSql.Tree.statementOf (nodeOf names is j) → i = j) ∨ ∀ i j, T i = T j)
    (hk : ∀ τ σ ρ : String → Nat, Rising names τ → Tied T ρ → KeepsLines is names t before texts start outs (fun j => (T j).stored) (fun m => GoogleSql.Tree.meaning D ((E.with names fun n => world (τ n) (σ n) n).at m) m) ρ GoogleSql.Tree.noLoss (fun _ _ => False) its ns)
    {W : GoogleSql.Tree.Reference.World} {P : String → Bool} {rd : String → Prop} {wr : GoogleSql.Tree.Reference.Writes} (hW : W.there = (start.has.lookup ·)) (hS : W.Still rd wr (fun N => GoogleSql.Tree.before (T N.moment).stored its start N))
    (hP : ∀ M n r, P n = true → ¬ GoogleSql.Tree.before (T M.moment).stored its start M n r) {r : Flow (GoogleSql.Tree.Reading Part)} (hr : p.Reads (mark 0) false (GoogleSql.Tree.withMeanings (marks is.length) x.2) r)
    {code : Code} {F : List (String × GoogleSql.Tree.FunDef)} {Γ' : Scene}
    (h : Matched W (fun N => GoogleSql.Tree.before (T N.moment).stored its start N) P rd wr (Placed (CanAt D world names is)) (places Part) { funs := F } code.trail r.numbered Γ') (k : Nat) :
    let M := fun (τ σ : String → Nat) (m : String) => GoogleSql.Tree.meaning D ((E.with names fun n => world (τ n) (σ n) n).at m) m
    (∀ m, code.Succeeds W k { funs := F } m → ∀ new, Left m.tables outs new →
        ∃ τ σ ρ, Rising names τ ∧ Tied T ρ ∧ ∃ its', GoogleSql.Tree.Nodes.EvAt (fun n => (T (ρ n)).stored) (M τ σ) its ns (.ok its') ∧ SameRows outs m.tables its') ∧
      ∀ m, ¬ code.Run W k { funs := F } (.failed m) := by
  classical
  intro M
  have dist := nodeOf_nodup h1 h2 hn
  -- the number of the statements
  have len : x.2.flatten.length = is.length := by
    obtain ⟨js, _, _, b1, _, b3, _⟩ := hk (fun _ => 0) (fun _ => 0) (fun _ => 0) (by unfold Rising; rw [List.map_const']; exact List.pairwise_replicate.2 (.inr (Nat.le_refl 0))) (fun _ _ _ => rfl) (mark 0)
    cases hj.symm.trans b1
    simpa [stmtsOf] using b3.symm
  -- one choice for the statements is one world, and the script that was read is the one the nodes keep to
  have join : ∀ {κ : Nat → Nat × Meaning}, Timed (CanAt D world names is) 0 is.length κ → ∀ {r' : Flow (GoogleSql.Tree.Reading Part)}, p.Reads (mark 0) false (GoogleSql.Tree.withMeanings ((List.range is.length).map fun i => (κ i).2) x.2) r' →
      ∃ τ σ ρ, Rising names τ ∧ Tied T ρ ∧
        (∀ st new, r'.Ends (GoogleSql.Tree.Reference.reads (GoogleSql.Tree.readings Part) W.there (fun N => GoogleSql.Tree.before (T N.moment).stored its start N)) [] (.on st) → Left st outs new →
          ∃ its', GoogleSql.Tree.Nodes.EvAt (fun n => (T (ρ n)).stored) (M τ σ) its ns (.ok its') ∧ SameRows outs st its') ∧
        ∀ st, ¬ r'.Ends (GoogleSql.Tree.Reference.reads (GoogleSql.Tree.readings Part) W.there (fun N => GoogleSql.Tree.before (T N.moment).stored its start N)) [] (.fail st) := by
    intro κ hκ r' hr'
    let l : List (Nat × Nat) := is.zip ((List.range is.length).map fun i => (κ i).1)
    have l1 : l.map (·.1) = is := List.map_fst_zip (by simp)
    have l2 : l.map (·.2) = (List.range is.length).map fun i => (κ i).1 := List.map_snd_zip (by simp)
    let τ : String → Nat := fun n => timeAt l 0 (names.idxOf n)
    let σ : String → Nat := fun n => if h : ∃ i, i < is.length ∧ nodeOf names is i = n then (hκ.can h.choose).choose else 0
    let ρ : String → Nat := momentOf is.length (nodeOf names is) fun i => (hκ.can i).choose_spec.choose
    have tied : Tied T ρ := hone.elim (fun h => momentOf_tied h) fun h _ _ _ => h _ _
    have at_ : ∀ i < is.length, τ (nodeOf names is i) = (κ i).1 ∧ σ (nodeOf names is i) = (hκ.can i).choose := fun i hi => by
      have h : ∃ j, j < is.length ∧ nodeOf names is j = nodeOf names is i := ⟨i, hi, rfl⟩
      have e : h.choose = i := GoogleSql.Tree.Reference.nodup_same dist (List.mem_range.2 h.choose_spec.1) (List.mem_range.2 hi) h.choose_spec.2
      constructor
      · have hi' := h2 _ (List.getElem_mem hi)
        have e2 : names.idxOf (nodeOf names is i) = is[i] := by
          unfold nodeOf
          simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some, List.getElem?_eq_getElem hi']
          exact hn.idxOf_getElem _ hi'
        show timeAt l 0 (names.idxOf (nodeOf names is i)) = _
        rw [e2]
        have hm : (is[i], (κ i).1) ∈ l := List.mem_iff_getElem.2 ⟨i, by simp [l, hi], by simp [l]⟩
        exact timeAt_at (l1.symm ▸ h1) _ hm
      · show (if h : ∃ j, j < is.length ∧ nodeOf names is j = nodeOf names is i then (hκ.can h.choose).choose else 0) = _
        rw [dite_eq_left h]; congr 1; rw [e]
    have mem : ∀ i < is.length, nodeOf names is i ∈ names := fun i hi => by
      have hi' := h2 _ (List.getElem_mem hi)
      unfold nodeOf
      simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some, List.getElem?_eq_getElem hi']
      exact List.getElem_mem hi'
    have same : (is.map fun i => (M τ σ (names.getD i "")).on (ρ (names.getD i ""))) = (List.range is.length).map fun i => (κ i).2 := by
      have e : (is.map fun i => (M τ σ (names.getD i "")).on (ρ (names.getD i ""))) = (List.range is.length).map fun i => (M τ σ (nodeOf names is i)).on (ρ (nodeOf names is i)) := by
        have := congrArg (List.map fun m => (M τ σ m).on (ρ m)) (nodeOf_map (names := names) (is := is))
        rw [List.map_map, List.map_map] at this
        exact this.symm
      rw [e]
      refine List.map_congr_left fun i hi => ?_
      have hi := List.mem_range.1 hi
      show (GoogleSql.Tree.meaning D _ _).on (ρ (nodeOf names is i)) = _
      have e1 := GoogleSql.Tree.meaning_with (D := D) (E := E) (w := fun n => world (τ n) (σ n) n) (mem i hi) (hl _ _ _)
      rw [(at_ i hi).1, (at_ i hi).2] at e1
      rw [show ρ (nodeOf names is i) = (hκ.can i).choose_spec.choose from momentOf_at dist hi]
      exact (congrArg (fun M => M.on (hκ.can i).choose_spec.choose) e1).trans (hκ.can i).choose_spec.choose_spec.symm
    have rises : Rising names τ := by
      refine List.pairwise_map.2 (List.pairwise_iff_getElem.2 fun i j hi hj hij => ?_)
      show timeAt l 0 (names.idxOf names[i]) ≤ timeAt l 0 (names.idxOf names[j])
      rw [hn.idxOf_getElem _ hi, hn.idxOf_getElem _ hj]
      exact timeAt_mono (l2.symm ▸ hκ.ordered) (Nat.le_of_lt hij)
    refine ⟨τ, σ, ρ, rises, tied, ?_⟩
    · obtain ⟨js, ps, rs, b1, b2, _, b4, b5, b6⟩ := hk τ σ ρ rises tied (mark 0)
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
      exact ⟨fun st new hst hleft => b5 st new ⟨_, GoogleSql.Tree.Reference.reads_does _ _ _ _, .inl ⟨_, _, rfl, .inr ⟨st, hst, rfl⟩, .refl⟩⟩ hleft, fun st hst => b6 st ⟨_, GoogleSql.Tree.Reference.reads_does _ _ _ _, .inr ⟨_, rfl, .inl ⟨st, rfl, hst⟩⟩⟩⟩
  obtain ⟨h3, h4⟩ := GoogleSql.Tree.Reference.job_permits (fun i j => ⟨_, 0, 0, rfl⟩) hS hP hr h (m := { funs := F }) (s := ([], 0)) GoogleSql.Tree.Reference.Like.start k
  refine ⟨fun m hm new hleft => ?_, fun m hm => ?_⟩
  · obtain ⟨κ, hκ, r', hr', h5⟩ := h3 m hm
    obtain ⟨τ, σ, ρ, g1, g0, g2, g3⟩ := join hκ hr'
    rcases h5 with ⟨u, h6, j, h7⟩ | ⟨u, h6⟩
    case inr => exact (g3 u h6).elim
    refine ⟨τ, σ, ρ, g1, g0, ?_⟩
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
    obtain ⟨τ, σ, ρ, g1, _, _, g3⟩ := join hκ hr'
    exact g3 u h6

/-! ## In a delivered translation -/

/-- 意味: ノードの並び `ns` が、スクリプト `texts` が書かれたとおりにすること（`Code.Run`）を許すこと。`nodes_permit` の結論である。`world` は、時刻と、文の始まる時刻と、ノードごとの世界で、
値を返す関数のうち、どの実行でも同じ値を返すものは、`E` のとおりであるもの。`normal` は、`world` から文ごとに 1 つずつ選んでまとめた世界のうち、時刻が、検証の対象にした文の順に後戻りしないものでは、文ごとに 1 つずつ選んだ時点 `ρ` の、どの内容の上でも、パイプラインが失敗しえないこと。`T` は、時点の番号ごとの、外のテーブルの内容である。 -/
def KeepsWritten (D : Decls) (E : RunWorld) (normal : RunWorld → (String → Nat) → Prop) (is : List Nat) (names : List String) (t : Desk) (before : Scope) (texts : List String) (start : GoogleSql.Tree.Names)
    (outs : List (String × String)) {U : Type} (T : Nat → FullTables U) (its : List (String × Item)) (ns : List Node) : Prop :=
  ∀ (world : Nat → Nat → String → GoogleSql.Core.World), (∀ j k n, (world j k n).Lasts E.fns ∧ GoogleSql.Tree.Regular D (world j k n)) →
    (∀ τ σ ρ : String → Nat, Rising names τ → Tied T ρ → normal (E.with names fun n => world (τ n) (σ n) n) ρ) → ∀ (x : ReadJob Part) (p : Flow Part), t.readJobs 0 before texts = some [x] → FromTexts t 0 texts [p] [x] →
    ∀ (W : GoogleSql.Tree.Reference.World) (P : String → Bool) (rd : String → Prop) (wr : GoogleSql.Tree.Reference.Writes), W.there = (start.has.lookup ·) → W.Still rd wr (fun N => GoogleSql.Tree.before (T N.moment).stored its start N) →
    (∀ M n r, P n = true → ¬ GoogleSql.Tree.before (T M.moment).stored its start M n r) → ∀ r : Flow (GoogleSql.Tree.Reading Part), p.Reads (mark 0) false (GoogleSql.Tree.withMeanings (marks is.length) x.2) r →
    ∀ (code : Code) (F : List (String × GoogleSql.Tree.FunDef)) (Γ' : Scene),
    Matched W (fun N => GoogleSql.Tree.before (T N.moment).stored its start N) P rd wr (Placed (CanAt D world names is)) (places Part) { funs := F } code.trail r.numbered Γ' → ∀ k : Nat,
    let M := fun (τ σ : String → Nat) (m : String) => GoogleSql.Tree.meaning D ((E.with names fun n => world (τ n) (σ n) n).at m) m
    (∀ m, code.Succeeds W k { funs := F } m → ∀ new, Left m.tables outs new →
        ∃ τ σ ρ, Rising names τ ∧ Tied T ρ ∧ ∃ its', GoogleSql.Tree.Nodes.EvAt (fun n => (T (ρ n)).stored) (M τ σ) its ns (.ok its') ∧ SameRows outs m.tables its') ∧
      ∀ m, ¬ code.Run W k { funs := F } (.failed m)

theorem regular_with {D : Decls} {E : RunWorld} {ns : List String} {w : String → GoogleSql.Core.World} (h : ∀ m, GoogleSql.Tree.Regular D (E.at m)) (hw : ∀ m, GoogleSql.Tree.Regular D (w m)) (m : String) :
    GoogleSql.Tree.Regular D ((E.with ns w).at m) := by
  refine ⟨(h m).known, fun c hc s a t he => ?_⟩
  have he : (if s.node ∈ ns then (w s.node).ext s else E.ext s) c.callee a = .ok t := he
  split at he
  · exact (hw s.node).width c hc s a t he
  · exact (h m).width c hc s a t he

/-- 意味: パイプラインの文ごとの、見つける内容 `H` のうち、ノードの並び `ns` のものを、番号 `ρ` の時点の内容に替えたもの。 -/
def withMoments {U : Type} (H : String → FullTables U) (ns : List Node) (T : Nat → FullTables U) (ρ : String → Nat) : String → FullTables U := fun m => if m ∈ ns.map (·.name) then T (ρ m) else H m

/-- 意味: 読んだ文のどれもが、書かれた SQL の文 1 つであるか、時点で内容が変わらないこと。Flowtract が、行を変える文の前に、落とす行の上の計算を文として置くとき（`Command.query true`）は、2 つの文が 1 つの SQL の文から来て、
同じ時点の内容を見つけるが、書かれた実行がそうであることを、まだ導いていない。 -/
def OnePerStatement {β : Type} (cs : List GoogleSql.Tree.Command) (T : Nat → β) : Prop := (∀ c ∈ cs, c.isBeside = false) ∨ ∀ i j, T i = T j

/-- Where no command is a part of the next one, the statements of the list have numbers of their own. -/
theorem numbers_apart {cs : List GoogleSql.Tree.Command} (h : ∀ c ∈ cs, c.isBeside = false) : ∀ {k}, GoogleSql.Tree.Script.numbers k cs = List.range' k cs.length := by
  induction cs with
  | nil => intro k; rfl
  | cons c cs ih => intro k; simp only [GoogleSql.Tree.Script.numbers, h c List.mem_cons_self, List.length_cons, List.range'_succ, ih fun c hc => h c (List.mem_cons_of_mem _ hc)]; rfl

theorem names_apart {cs : List GoogleSql.Tree.Command} {names : List String} (h : GoogleSql.Tree.Script.together cs names = true) (hl : names.length = cs.length) (hc : ∀ c ∈ cs, c.isBeside = false)
    {is : List Nat} (h1 : is.Pairwise (· < ·)) (h2 : ∀ i ∈ is, i < names.length) :
    ∀ i < is.length, ∀ j < is.length, GoogleSql.Tree.statementOf (nodeOf names is i) = GoogleSql.Tree.statementOf (nodeOf names is j) → i = j := by
  intro i hi j hj e
  have at_ : ∀ {i} (hi : i < is.length), (GoogleSql.Tree.statementOf (nodeOf names is i), is[i]) ∈ (names.map GoogleSql.Tree.statementOf).zip (GoogleSql.Tree.Script.numbers 0 cs) := fun {i} hi => by
    have h3 := h2 _ (List.getElem_mem hi)
    refine List.mem_iff_getElem.2 ⟨is[i], by simp [numbers_apart hc]; omega, ?_⟩
    simp [numbers_apart hc, nodeOf, List.getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem h3]
  simp only [GoogleSql.Tree.Script.together, Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 _ (at_ hi) _ (at_ hj)
  simp only [e, bne_self_eq_false, Bool.false_or, beq_iff_eq] at this
  rcases Nat.lt_trichotomy i j with g | g | g
  · exact absurd this (Nat.ne_of_lt (List.pairwise_iff_getElem.1 h1 i j hi hj g))
  · exact g
  · exact absurd this.symm (Nat.ne_of_lt (List.pairwise_iff_getElem.1 h1 j i hj hi g))

section
variable {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered}

/-- **The nodes of a delivered translation permit what a script does as it is written**, once the written script is matched with what was read for it, place by place (`Matched`). For one job, and for a node that
the answer does not name with `works_on_copy`, or to which nothing is added but checks of keys before the first statement and after the last (`GoogleSql.Tree.Asserted`).

題名: 渡された変換のどのノードのスクリプトについても、書かれたスクリプトと、読んだ文との場所ごとの対応があるなら、書かれたスクリプトのどの成功する実行も、検証の対象にした文の並びに許され、書かれたスクリプトは失敗しない

スクリプトの文のノードの名前が、前のノードの名前と違うことは、変換が確かめる（`GoogleSql.Tree.Stages.signed`）。仮定のうち、パイプラインが失敗しえないことは、検証が成立したときに、前提に合う世界について成り立つ。
`Matched` を読み取りから求めたものは、`step_said_run` にある（形は限られる）。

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
            (∀ j M n r, isScriptVar n = true → ¬ GoogleSql.Tree.before (T j).stored its start M n r) ∧
              KeepsWritten (d.caseDecls cs p) E (fun E' ρ => ∀ e, ¬ d.EvAt cs p E' (withMoments H (n.source.nodes n.name (p n.name)) T ρ) (.error e)) is names t before texts start outs T its (n.source.nodes n.name (p n.name)))) := by
  obtain ⟨rep, ds, h1, h2, raw, h3, h4, sql, snap, tables, moved, fades, h5, h6, h7⟩ := step_lines_run h hc p hl
  refine ⟨rep, ds, h1, h2, raw, h3, h4, sql, snap, tables, moved, fades, h5, h6, h7.imp_right ?_⟩
  rintro ⟨t, before, texts, cmds, start, outs, all, names, k1, k2, k3, k6, k7, k8, k4⟩
  refine ⟨t, before, texts, cmds, start, outs, all, names, k1, k2, k3, k6, k7, k8, fun hall => ?_⟩
  obtain ⟨is, _, _, -, -, i1, i2, i3, k5⟩ := k4 hall
  refine ⟨is, i1, i2, fun con E U H g1 g2 g3 its hits T hT hcm => ⟨(k5 con E U H g1 g2 g3 its hits T hT).2.1, ?_⟩⟩
  intro world hw normal x p' hj hp W P rd wr hW hS hP r hr code G Γ' hm k
  obtain ⟨len, nodup, apart, far, k9⟩ := (k5 con E U H g1 g2 g3 its hits T hT).1
  have hone := (Classical.em (splitWarning n.name ∈ d.warnings)).symm.imp (fun hc => names_apart k9 len (i3 hc) i1 fun i hi => len ▸ i2 i hi) hcm
  refine nodes_permit (fun j k n => (hw j k n).1) i1 (fun i hi => len ▸ i2 i hi) nodup hj hp hone (fun τ σ ρ rises tied => ?_) hW hS hP hr hm k
  have mine : ∀ {m}, m ∈ (n.source.nodes n.name (p n.name)).map (·.name) → withMoments H (n.source.nodes n.name (p n.name)) T ρ m = T (ρ m) := fun h => ite_eq_left h
  have all_ : ∀ {Q : FullTables U → Prop}, (∀ k, Q (H k)) → (∀ i, Q (T i)) → ∀ k, Q (withMoments H (n.source.nodes n.name (p n.name)) T ρ k) := fun h1 h2 k => by
    unfold withMoments; split
    · exact h2 _
    · exact h1 _
  refine (k5 con _ U (withMoments H (n.source.nodes n.name (p n.name)) T ρ) (all_ (Q := fun F => F.Fits (d.inputs ++ d.present p)) g1 hT.fits) (all_ (Q := fun F => (d.declsAt con p).Fits F.kept) g2 hT.kept) (regular_with g3 fun m => (hw _ _ m).2) its (GoogleSql.Tree.nodesAt_as hits fun y hy => ⟨?_, 0, ?_⟩) T
    { hT with same := fun i k m hv => ?_ }).2.2 ρ ⟨fun y hy => mine (List.mem_map_of_mem hy), fun x _ y _ e => ?_⟩ (normal τ σ ρ rises tied) _ _ .none
  · exact congrArg FullTables.stored (ite_eq_right fun hx => by
      obtain ⟨z, hz, e⟩ := List.mem_map.1 hx
      exact far z hz (e ▸ List.mem_map_of_mem hy))
  · exact .inl (GoogleSql.Tree.meaning_without fun h => apart _ h (List.mem_map_of_mem hy))
  · exact all_ (Q := fun F => T i m = F m) (fun k => hT.same i k m hv) (fun j => (hT.same i "" m hv).trans (hT.same j "" m hv).symm) k
  · exact tied _ _ e

end

end Flowtract.Translate
