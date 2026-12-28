import Flowtract.GoogleSql.Tree.Script.NodeWorlds
import Flowtract.GoogleSql.Tree.Script.ReferenceChain
import Flowtract.Translate.ReferenceGone

/-!
# Flowtract.Translate.ReferenceNodes — from the script as it is written to the nodes a goal is made of

`Reference.job_permits` leads from a run of the written script to the script made of the statements that were read, with a time and a meaning for each of them. `KeepsLines` leads from there to the nodes, for the meanings one `RunWorld`
gives them. `nodes_permit` joins the two: the times and the answers of the outside that the run had, statement by statement, are put into one world (`RunWorld.with`), and the times rise along the statements, as the goals
ask of the clock.

It is about one job, and relative to the parse of the text into `Code`: that `Code` is what the text says is what `Matched` is asked for, place by place. What is not shown here: that `Matched` holds for what the
reader delivers.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree (Part Scope State Fading Tables Item Meaning Decls Node SameRows Left stmtsOf ReadJob)
open Flowtract.GoogleSql.Tree.Reference (Code Leg Memory Scene Matched Placed places mark marks Timed JobsMatched Chained ChainFails)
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

/-- 意味: 読んだ文の `i` 番目に、時刻 `j` に選べる意味。その文のノードの、どれかの文の時刻での世界 `world j k` の意味に、テーブルを見つける時点の番号 `u` を付けたものである。`j` は、現在の時刻を返す関数の時刻、`k` は、文の始まる時刻。 -/
def CanAt (D : Decls) (world : Nat → Nat → String → GoogleSql.Core.World) (names : List String) (is : List Nat) (i j : Nat) (M : Meaning) : Prop :=
  ∃ k u, M = (GoogleSql.Tree.meaning D (world j k (nodeOf names is i)) (nodeOf names is i)).on u

/-- **Only the moment of the tables is tied.** The clock, the random values and the answers of outside processing are chosen for each node, so a calculation in front of a statement may have others than the statement: more runs are asked of the goals than happen, and none is lost.

意味: 1 つの SQL の文から作ったノードが、番号 `ρ` の時点の、同じ内容を見つけること。時計、乱数、外の処理の答えは、ノードごとに選ぶ。 -/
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

theorem bounded (f : Nat → Nat) : ∀ n, ∃ e, ∀ i < n, f i ≤ e
  | 0 => ⟨0, nofun⟩
  | n + 1 => by
    obtain ⟨e, h⟩ := bounded f n
    refine ⟨max e (f n), fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact Nat.le_trans (h i hi) (Nat.le_max_left ..)
    · exact Nat.le_max_right ..

/-- 意味: 意味 `N` が、`world` のどれかの世界の、どれかのノードのもので、`now` が、その世界の現在の時刻であること。 -/
def AtWorld (D : Decls) (world : Nat → Nat → String → GoogleSql.Core.World) (N : Meaning) (now : Int) : Prop :=
  ∃ j k n u, N = (GoogleSql.Tree.meaning D (world j k n) n).on u ∧ now = (world j k n).env.now

theorem fromTexts_unique {t : Desk} : ∀ {texts : List String} {j : Nat} {ps ps' : List (Flow Part)} {xs xs' : List (ReadJob Part)}, FromTexts t j texts ps xs → FromTexts t j texts ps' xs' → ps = ps'
  | [], _, [], [], [], [], _, _ => rfl
  | _ :: _, _, _ :: _, _ :: _, _ :: _, _ :: _, ⟨h1, h2⟩, ⟨h1', h2'⟩ => by rw [fromText_unique h1 h1', fromTexts_unique h2 h2']
  | [], _, _ :: _, _, _, _, h, _ | [], _, [], _, _ :: _, _, h, _ | _ :: _, _, [], _, _, _, h, _ | _ :: _, _, _ :: _, _, [], _, h, _ => h.elim
  | [], _, [], _ :: _, [], _, _, h | [], _, [], [], [], _ :: _, _, h | _ :: _, _, _ :: _, [], _ :: _, _, _, h | _ :: _, _, _ :: _, _ :: _, _ :: _, [], _, h => h.elim

/-- **One choice for the statements is one world**, and the jobs that were read are the ones the nodes keep to. The common part of `nodes_permit` and `nodes_permit_jobs`; it knows nothing of the written script but what stands around it. -/
theorem read_nodes {D : Decls} {E : RunWorld} {world : Nat → Nat → String → GoogleSql.Core.World} (hl : ∀ j k n, (world j k n).Lasts E.fns)
    {is : List Nat} {names : List String} (h1 : is.Pairwise (· < ·)) (h2 : ∀ i ∈ is, i < names.length) (hn : names.Nodup)
    {t : Desk} {before : Scope} {texts : List String} {js : List (ReadJob Part)} {ps : List (Flow Part)} (hj : t.readJobs 0 before texts = some js) (hp : FromTexts t 0 texts ps js)
    {start : GoogleSql.Tree.Names} {outs : List (String × String)} {U : Type} {T : Nat → FullTables U} {its : List (String × Item)} {ns : List Node}
    (hone : ∀ i < is.length, ∀ j < is.length, GoogleSql.Tree.statementOf (nodeOf names is i) = GoogleSql.Tree.statementOf (nodeOf names is j) → i = j)
    {L Own : String → Prop} {Out : Fading → Prop} {ks : List Nat} {all cmds : List GoogleSql.Tree.Command} (hD : GoogleSql.Tree.Aging.Free D) (hrises : ks.Pairwise (· < ·)) (inside : ∀ k ∈ ks, k < all.length) (hlen : names.length = all.length)
    (own : ∀ k ∈ is, ∃ (a : Nat) (c : GoogleSql.Tree.Command), ks[a]? = some k ∧ cmds[a]? = some c ∧ c.isBeside = false)
    (hk : ∀ τ σ ρ : String → Nat, Rising names τ → Tied T ρ → ∀ G last,
      Lapsing L ks names all cmds (fun m => (E.with names fun n => world (τ n) (σ n) n).at m) (fun m => (GoogleSql.Tree.meaning D ((E.with names fun n => world (τ n) (σ n) n).at m) m).on (ρ m)) G last →
      ∀ S' O, Elapsed Out Own (AtNodes (GoogleSql.Tree.picksOf names ks) (fun m => (GoogleSql.Tree.meaning D ((E.with names fun n => world (τ n) (σ n) n).at m) m).on (ρ m)) (fun m => (E.with names fun n => world (τ n) (σ n) n).at m)) (fun N => GoogleSql.Tree.before (T N.moment).stored its start N) S' →
        Opened before Own (fun N => GoogleSql.Tree.before (T N.moment).stored its start N) O → KeepsLines is names t before texts start outs S' O (fun j => (T j).stored) (fun m => GoogleSql.Tree.meaning D ((E.with names fun n => world (τ n) (σ n) n).at m) m) ρ G last its ns)
    {W : GoogleSql.Tree.Reference.World} {P : String → Bool} (hg : Overdue L all world W.Gone) (hW : W.there = (start.has.lookup ·)) {S' : Meaning → Tables} {O : State}
    (hE : Elapsed Out Own (AtWorld D world) (fun N => GoogleSql.Tree.before (T N.moment).stored its start N) S') (ho : Opened before Own (fun N => GoogleSql.Tree.before (T N.moment).stored its start N) O) :
    let M := fun (τ σ : String → Nat) (m : String) => GoogleSql.Tree.meaning D ((E.with names fun n => world (τ n) (σ n) n).at m) m
    (stmtsOf js).length = is.length ∧ ∀ {κ : Nat → Nat × Meaning}, Timed (CanAt D world names is) 0 is.length κ → ∀ {e : Nat}, (∀ i < is.length, (κ i).1 ≤ e) →
      ∀ {rs : List (Flow (GoogleSql.Tree.Reading Part))}, GoogleSql.Tree.JobsRead (mark 0) ((List.range is.length).map fun i => (κ i).2) ps js rs →
      ∃ τ σ ρ, Rising names τ ∧ Tied T ρ ∧
        (∀ u st new, GoogleSql.Tree.endsAll (GoogleSql.Tree.Reference.losing (goneAt D world (W.Off P)) (GoogleSql.Tree.readings Part) W.there S') rs O (.on u) → u.Worn (W.Off P e) st →
          Left st outs new → ∃ its', GoogleSql.Tree.Nodes.EvAt (fun n => (T (ρ n)).stored) (M τ σ) its ns (.ok its') ∧ SameRows outs st its') ∧
        ∀ st, ¬ GoogleSql.Tree.endsAll (GoogleSql.Tree.Reference.losing (goneAt D world (W.Off P)) (GoogleSql.Tree.readings Part) W.there S') rs O (.fail st) := by
  classical
  intro M
  have names_world : ∀ τ σ ρ : String → Nat, ∀ N now, AtNodes (GoogleSql.Tree.picksOf names ks) (fun m => (M τ σ m).on (ρ m)) (fun m => (E.with names fun n => world (τ n) (σ n) n).at m) N now → AtWorld D world N now := by
    rintro τ σ ρ _ _ ⟨m, hm, rfl, rfl⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hm
    have hk := hlen ▸ inside k hk
    have hm : names.getD k "" ∈ names := by simp only [List.getD, List.getElem?_eq_getElem hk, Option.getD_some]; exact List.getElem_mem hk
    exact ⟨_, _, _, _, congrArg (fun M => M.on (ρ (names.getD k ""))) (GoogleSql.Tree.meaning_with (D := D) (E := E) (w := fun n => world (τ n) (σ n) n) hm (hl _ _ _)),
      congrArg (·.now) (GoogleSql.Core.RunWorld.with_env (w := fun n => world (τ n) (σ n) n) hm (hl _ _ _))⟩
  have dist := nodeOf_nodup h1 h2 hn
  refine ⟨?_, ?_⟩
  · obtain ⟨js', _, _, b1, _, b3, _⟩ := hk (fun _ => 0) (fun _ => 0) (fun _ => 0) (by unfold Rising; rw [List.map_const']; exact List.pairwise_replicate.2 (.inr (Nat.le_refl 0))) (fun _ _ _ => rfl) GoogleSql.Tree.noLoss (fun _ _ => False) .none S' O (hE.mono (fun _ h => h) (fun _ h => h) (names_world _ _ _)) ho (mark 0)
    cases hj.symm.trans b1
    exact b3.symm
  · intro κ hκ e he rs' hr'
    let l : List (Nat × Nat) := is.zip ((List.range is.length).map fun i => (κ i).1) ++ [(names.length, e)]
    have l1 : l.map (·.1) = is ++ [names.length] := by rw [List.map_append, List.map_fst_zip (by simp)]; rfl
    have l2 : l.map (·.2) = ((List.range is.length).map fun i => (κ i).1) ++ [e] := by rw [List.map_append, List.map_snd_zip (by simp)]; rfl
    have l3 : (0 :: l.map (·.2)).Pairwise (· ≤ ·) := by
      rw [l2, ← List.cons_append]
      refine List.pairwise_append.2 ⟨hκ.ordered, List.pairwise_singleton .., fun a ha b hb => ?_⟩
      cases List.mem_singleton.1 hb
      rcases List.mem_cons.1 ha with rfl | ha
      · exact Nat.zero_le _
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha; exact he i (List.mem_range.1 hi)
    have l4 : (l.map (·.1)).Pairwise (· < ·) := by
      rw [l1]
      refine List.pairwise_append.2 ⟨h1, List.pairwise_singleton .., fun a ha b hb => ?_⟩
      cases List.mem_singleton.1 hb; exact h2 a ha
    let τ : String → Nat := fun n => timeAt l 0 (names.idxOf n)
    let σ : String → Nat := fun n => if h : ∃ i, i < is.length ∧ nodeOf names is i = n then (hκ.can h.choose).choose else 0
    let ρ : String → Nat := momentOf is.length (nodeOf names is) fun i => (hκ.can i).choose_spec.choose
    have tied : Tied T ρ := momentOf_tied hone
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
        have hm : (is[i], (κ i).1) ∈ l := List.mem_append_left _ (List.mem_iff_getElem.2 ⟨i, by simp [hi], by simp⟩)
        exact timeAt_at l4 _ hm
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
      exact timeAt_mono l3 (Nat.le_of_lt hij)
    refine ⟨τ, σ, ρ, rises, tied, ?_⟩
    · obtain ⟨js, ps, rs, b1, b2, _, b4, b5, b6⟩ := hk τ σ ρ rises tied _ _
        (lapsing_gone (E := E) (σ := σ) (ρ := ρ) (e := e) (d := 0) hD hl (gone := W.Off P) (hg.mono (fun _ h => h) fun _ _ _ h => h.2) (cmds := cmds) hrises inside hn hlen own) S' O (hE.mono (fun _ h => h) (fun _ h => h) (names_world _ _ _)) ho (mark 0)
      cases hj.symm.trans b1
      cases fromTexts_unique hp b2
      cases GoogleSql.Tree.jobsRead_unique (same ▸ b4) hr'
      rw [hW]
      exact ⟨fun u st new hst hw hleft => b5 st new ⟨_, GoogleSql.Tree.Reference.losing_does _ _ _ _, .inl ⟨_, _, rfl, hst, hw⟩⟩ hleft, fun st hst => b6 st ⟨_, GoogleSql.Tree.Reference.losing_does _ _ _ _, .inr ⟨_, rfl, hst⟩⟩⟩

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
* `L` — 期限で行が消えうるテーブル
* `ks`、`all`、`cmds` — 読んだ文ごとの、検証の対象にした文の番号と、検証の対象にした文の並びと、読んだ文の並び
* `ns` — ノードの並び
* `W` — 書かれたスクリプトの周り。`hg`: その周りで期限によって消える行が、`L` のテーブルの、期限を過ぎた行であること
* `code` — 書かれたスクリプト
* `S'` — 書かれたスクリプトの文が、意味ごとに、スクリプトの外に見つける内容。`hE`: `Out` のテーブルから、文の時点で期限を過ぎた行が欠けていてよいほかは、パイプラインの見つける内容のとおりであること
* `O` — 始まりの状態で、スクリプトの持つテーブル。`ho`: 前から在る、行が期限で消えうる対象のテーブルであること。そのほかの、前から在るテーブルは、`S'` に見つける
* `F`、`Q` — 始まりに在る関数と手続き
* `b` — 始まりの時刻
* `k` — 追う深さ -/
theorem nodes_permit {D : Decls} {E : RunWorld} {world : Nat → Nat → String → GoogleSql.Core.World} (hl : ∀ j k n, (world j k n).Lasts E.fns)
    {is : List Nat} {names : List String} (h1 : is.Pairwise (· < ·)) (h2 : ∀ i ∈ is, i < names.length) (hn : names.Nodup)
    {t : Desk} {before : Scope} {texts : List String} {x : ReadJob Part} {p : Flow Part} (hj : t.readJobs 0 before texts = some [x]) (hp : FromTexts t 0 texts [p] [x])
    {start : GoogleSql.Tree.Names} {outs : List (String × String)} {U : Type} {T : Nat → FullTables U} {its : List (String × Item)} {ns : List Node}
    (hone : ∀ i < is.length, ∀ j < is.length, GoogleSql.Tree.statementOf (nodeOf names is i) = GoogleSql.Tree.statementOf (nodeOf names is j) → i = j)
    {L Own : String → Prop} {Out : Fading → Prop} {ks : List Nat} {all cmds : List GoogleSql.Tree.Command} (hD : GoogleSql.Tree.Aging.Free D) (hrises : ks.Pairwise (· < ·)) (inside : ∀ k ∈ ks, k < all.length) (hlen : names.length = all.length)
    (own : ∀ k ∈ is, ∃ (a : Nat) (c : GoogleSql.Tree.Command), ks[a]? = some k ∧ cmds[a]? = some c ∧ c.isBeside = false)
    (hk : ∀ τ σ ρ : String → Nat, Rising names τ → Tied T ρ → ∀ G last,
      Lapsing L ks names all cmds (fun m => (E.with names fun n => world (τ n) (σ n) n).at m) (fun m => (GoogleSql.Tree.meaning D ((E.with names fun n => world (τ n) (σ n) n).at m) m).on (ρ m)) G last →
      ∀ S' O, Elapsed Out Own (AtNodes (GoogleSql.Tree.picksOf names ks) (fun m => (GoogleSql.Tree.meaning D ((E.with names fun n => world (τ n) (σ n) n).at m) m).on (ρ m)) (fun m => (E.with names fun n => world (τ n) (σ n) n).at m)) (fun N => GoogleSql.Tree.before (T N.moment).stored its start N) S' →
        Opened before Own (fun N => GoogleSql.Tree.before (T N.moment).stored its start N) O → KeepsLines is names t before texts start outs S' O (fun j => (T j).stored) (fun m => GoogleSql.Tree.meaning D ((E.with names fun n => world (τ n) (σ n) n).at m) m) ρ G last its ns)
    {W : GoogleSql.Tree.Reference.World} {P : String → Bool} {rd wr : String → Prop} (hg : Overdue L all world W.Gone) (hW : W.there = (start.has.lookup ·)) {S' : Meaning → Tables} {O : State}
    (hE : Elapsed Out Own (AtWorld D world) (fun N => GoogleSql.Tree.before (T N.moment).stored its start N) S') (ho : Opened before Own (fun N => GoogleSql.Tree.before (T N.moment).stored its start N) O) (hw : GoogleSql.Tree.Reference.Wrote wr O) (hS : W.Still rd wr S')
    (hP : ∀ M n r, P n = true → ¬ GoogleSql.Tree.before (T M.moment).stored its start M n r) {r : Flow (GoogleSql.Tree.Reading Part)} (hr : p.Reads (mark 0) false (GoogleSql.Tree.withMeanings (marks is.length) x.2) r)
    {code : Code} {F : List (String × GoogleSql.Tree.FunDef)} {Q : List (String × GoogleSql.Tree.Reference.Procedure)} {b : Nat} {Γ' : Scene}
    (h : Matched W S' P rd wr (Placed (CanAt D world names is)) (places Part) (.first F O Q) code.trail r.numbered Γ') (k : Nat) :
    let M := fun (τ σ : String → Nat) (m : String) => GoogleSql.Tree.meaning D ((E.with names fun n => world (τ n) (σ n) n).at m) m
    (∀ m, code.Succeeds W k { funs := F, tables := O, procs := Q, now := b } m → ∀ new, Left m.tables outs new →
        ∃ τ σ ρ, Rising names τ ∧ Tied T ρ ∧ ∃ its', GoogleSql.Tree.Nodes.EvAt (fun n => (T (ρ n)).stored) (M τ σ) its ns (.ok its') ∧ SameRows outs m.tables its') ∧
      ∀ m, ¬ code.Run W k { funs := F, tables := O, procs := Q, now := b } (.failed m) := by
  classical
  intro M
  have free : ∀ n, P n = true → O.lookup n = none := fun n hn => Option.eq_none_iff_forall_ne_some.2 fun c hc => by
    obtain ⟨-, _, _, -, -, e⟩ := ho _ _ hc
    exact hP anyMeaning n _ hn (((e anyMeaning).only _).2 rfl)
  obtain ⟨len, joins⟩ := read_nodes hl h1 h2 hn hj hp hone hD hrises inside hlen own hk hg hW hE ho
  have len : x.2.flatten.length = is.length := by simpa [stmtsOf] using len
  have join : ∀ {κ : Nat → Nat × Meaning}, Timed (CanAt D world names is) 0 is.length κ → ∀ {e : Nat}, (∀ i < is.length, (κ i).1 ≤ e) →
      ∀ {r' : Flow (GoogleSql.Tree.Reading Part)}, p.Reads (mark 0) false (GoogleSql.Tree.withMeanings ((List.range is.length).map fun i => (κ i).2) x.2) r' →
      ∃ τ σ ρ, Rising names τ ∧ Tied T ρ ∧
        (∀ u st new, r'.Ends (GoogleSql.Tree.Reference.losing (goneAt D world (W.Off P)) (GoogleSql.Tree.readings Part) W.there S') O (.on u) → u.Worn (W.Off P e) st →
          Left st outs new → ∃ its', GoogleSql.Tree.Nodes.EvAt (fun n => (T (ρ n)).stored) (M τ σ) its ns (.ok its') ∧ SameRows outs st its') ∧
        ∀ st, ¬ r'.Ends (GoogleSql.Tree.Reference.losing (goneAt D world (W.Off P)) (GoogleSql.Tree.readings Part) W.there S') O (.fail st) := fun hκ _ he r' hr' => by
    obtain ⟨τ, σ, ρ, g1, g2, g3, g4⟩ := joins hκ he (rs := [r']) ⟨r', [], rfl, by rw [List.take_of_length_le (by simp [len])]; exact hr', rfl⟩
    exact ⟨τ, σ, ρ, g1, g2, fun u st new h => g3 u st new (.inr ⟨u, h, rfl⟩), fun st h => g4 st (.inl ⟨st, rfl, h⟩)⟩
  obtain ⟨h3, h4⟩ := GoogleSql.Tree.Reference.job_permits (G := goneAt D world (W.Off P)) (fun i j N ⟨k, u, e⟩ n r h => ⟨j, k, _, u, e, h⟩) (fun i j => ⟨_, 0, 0, rfl⟩) hS (fun M n r hn h => let ⟨r', h⟩ := hE.some h; hP M n r' hn h) hr h (m := { funs := F, tables := O, procs := Q, now := b }) (s := (O, 0)) (GoogleSql.Tree.Reference.Like.opened free hw) k
  refine ⟨fun m hm new hleft => ?_, fun m hm => ?_⟩
  · obtain ⟨κ, hκ, r', hr', h5⟩ := h3 m hm
    rcases h5 with ⟨u, h6, j, ⟨⟨st, h7, h8⟩, h9⟩, -, h10⟩ | ⟨u, h6⟩
    case inr =>
      obtain ⟨e, he⟩ := bounded (fun i => (κ i).1) is.length
      obtain ⟨_, _, _, _, _, _, g3⟩ := join hκ he hr'
      exact (g3 u h6).elim
    obtain ⟨τ, σ, ρ, g1, g0, g2, g3⟩ := join hκ (fun i hi => Nat.le_trans (h10 i hi) h9.1) hr'
    refine ⟨τ, σ, ρ, g1, g0, ?_⟩
    have old : ∀ n rows, m.tables.lookup n = some (some rows) → st.lookup n = some (some rows) := fun n rows ht => by
      rcases h8.tables n with e | e | e
      · rw [e]; exact ht
      · rw [ht] at e; cases e.1
      · rw [ht] at e; cases e.1
    obtain ⟨its', g4, g5⟩ := g2 u st new h6 h7 (each_imp (fun ⟨rows, e1, e2⟩ => ⟨rows, e1, old _ _ e2⟩) hleft)
    refine ⟨its', g4, fun o ho => ?_⟩
    obtain ⟨rows, e1, e2⟩ := g5 o ho
    obtain ⟨i, hi⟩ := List.getElem?_of_mem ho
    obtain ⟨y, -, rows', -, e3⟩ := GoogleSql.Core.Each.get hleft hi
    cases (old _ _ e3).symm.trans e1
    exact ⟨rows, e3, e2⟩
  · obtain ⟨κ, hκ, r', hr', u, h6⟩ := h4 m hm
    obtain ⟨e, he⟩ := bounded (fun i => (κ i).1) is.length
    obtain ⟨_, _, _, _, _, _, g3⟩ := join hκ he hr'
    exact g3 u h6

/-- **From the written jobs of a node to the nodes of the list that is verified.** As `nodes_permit`, for a node that sends several jobs: the written jobs are run one after the other (`Chained`), and one time and one meaning for every statement of all of them make one world.

題名: 書かれたジョブの 1 つずつが、読んだジョブと対応し、どの世界でもパイプラインが失敗しえないなら、書かれたジョブを順に行って成功して終わりうる結果は、ノードの並びでも許され、残すテーブルの行は同じであり、書かれたジョブはどれも失敗しない

変数:
* `js`、`ps` — ジョブごとの、読んだ文と、文字列から作ったスクリプト
* `codes` — 書かれたジョブ
* `lasts` — ジョブの後に残るものの名前。例: データセットの名前が付いたテーブル
* `P` — 最初のジョブの、値を持つためだけの名前
* ほかの変数は、`nodes_permit` と同じ -/
theorem nodes_permit_jobs {D : Decls} {E : RunWorld} {world : Nat → Nat → String → GoogleSql.Core.World} (hl : ∀ j k n, (world j k n).Lasts E.fns)
    {is : List Nat} {names : List String} (h1 : is.Pairwise (· < ·)) (h2 : ∀ i ∈ is, i < names.length) (hn : names.Nodup)
    {t : Desk} {before : Scope} {texts : List String} {js : List (ReadJob Part)} {ps : List (Flow Part)} (hj : t.readJobs 0 before texts = some js) (hp : FromTexts t 0 texts ps js)
    {start : GoogleSql.Tree.Names} {outs : List (String × String)} {U : Type} {T : Nat → FullTables U} {its : List (String × Item)} {ns : List Node}
    (hone : ∀ i < is.length, ∀ j < is.length, GoogleSql.Tree.statementOf (nodeOf names is i) = GoogleSql.Tree.statementOf (nodeOf names is j) → i = j)
    {L Own : String → Prop} {Out : Fading → Prop} {ks : List Nat} {all cmds : List GoogleSql.Tree.Command} (hD : GoogleSql.Tree.Aging.Free D) (hrises : ks.Pairwise (· < ·)) (inside : ∀ k ∈ ks, k < all.length) (hlen : names.length = all.length)
    (own : ∀ k ∈ is, ∃ (a : Nat) (c : GoogleSql.Tree.Command), ks[a]? = some k ∧ cmds[a]? = some c ∧ c.isBeside = false)
    (hk : ∀ τ σ ρ : String → Nat, Rising names τ → Tied T ρ → ∀ G last,
      Lapsing L ks names all cmds (fun m => (E.with names fun n => world (τ n) (σ n) n).at m) (fun m => (GoogleSql.Tree.meaning D ((E.with names fun n => world (τ n) (σ n) n).at m) m).on (ρ m)) G last →
      ∀ S' O, Elapsed Out Own (AtNodes (GoogleSql.Tree.picksOf names ks) (fun m => (GoogleSql.Tree.meaning D ((E.with names fun n => world (τ n) (σ n) n).at m) m).on (ρ m)) (fun m => (E.with names fun n => world (τ n) (σ n) n).at m)) (fun N => GoogleSql.Tree.before (T N.moment).stored its start N) S' →
        Opened before Own (fun N => GoogleSql.Tree.before (T N.moment).stored its start N) O → KeepsLines is names t before texts start outs S' O (fun j => (T j).stored) (fun m => GoogleSql.Tree.meaning D ((E.with names fun n => world (τ n) (σ n) n).at m) m) ρ G last its ns)
    {W : GoogleSql.Tree.Reference.World} {P : String → Bool} {rd wr : String → Prop} (hg : Overdue L all world W.Gone) (hW : W.there = (start.has.lookup ·)) {S' : Meaning → Tables} {O : State}
    (hE : Elapsed Out Own (AtWorld D world) (fun N => GoogleSql.Tree.before (T N.moment).stored its start N) S') (ho : Opened before Own (fun N => GoogleSql.Tree.before (T N.moment).stored its start N) O) (hw : GoogleSql.Tree.Reference.Wrote wr O) (hS : W.Still rd wr S')
    (hP : ∀ M n r, P n = true → ¬ GoogleSql.Tree.before (T M.moment).stored its start M n r)
    {lasts : String → Bool} {codes : List Leg} {F : List (String × GoogleSql.Tree.FunDef)} {Q : List (String × GoogleSql.Tree.Reference.Procedure)} {b : Nat} (h : JobsMatched W S' rd wr lasts (CanAt D world names is) 0 P (.first F O Q) codes ps js) :
    let M := fun (τ σ : String → Nat) (m : String) => GoogleSql.Tree.meaning D ((E.with names fun n => world (τ n) (σ n) n).at m) m
    (∀ m, Chained W lasts codes { funs := F, tables := O, procs := Q, now := b } m → ∀ new, Left m.tables outs new →
        ∃ τ σ ρ, Rising names τ ∧ Tied T ρ ∧ ∃ its', GoogleSql.Tree.Nodes.EvAt (fun n => (T (ρ n)).stored) (M τ σ) its ns (.ok its') ∧ SameRows outs m.tables its') ∧
      ¬ ChainFails W lasts codes { funs := F, tables := O, procs := Q, now := b } := by
  classical
  intro M
  have free : ∀ n, P n = true → O.lookup n = none := fun n hn => Option.eq_none_iff_forall_ne_some.2 fun c hc => by
    obtain ⟨-, _, _, -, -, e⟩ := ho _ _ hc
    exact hP anyMeaning n _ hn (((e anyMeaning).only _).2 rfl)
  obtain ⟨len, joins⟩ := read_nodes hl h1 h2 hn hj hp hone hD hrises inside hlen own hk hg hW hE ho
  obtain ⟨h3, h4⟩ := GoogleSql.Tree.Reference.jobs_permit (P0 := P) (G := goneAt D world (W.Off P)) (fun i j N ⟨k, u, e⟩ n r h => ⟨j, k, _, u, e, h⟩) (fun i j => ⟨_, 0, 0, rfl⟩) hS h (fun _ h => h)
    (m := { funs := F, tables := O, procs := Q, now := b }) (s := (O, 0)) (GoogleSql.Tree.Reference.Like.opened free hw)
  simp only [Nat.zero_add] at h3 h4
  rw [len] at h3 h4
  refine ⟨fun m hm new hleft => ?_, fun hm => ?_⟩
  · obtain ⟨κ, hκ, rs, hrs, h5⟩ := h3 m hm
    rcases h5 with ⟨u, h6, j, Q, Δ, ⟨⟨st, h7, h8⟩, h9⟩, hq, -, h10⟩ | ⟨u, h6⟩
    case inr =>
      obtain ⟨e, he⟩ := bounded (fun i => (κ i).1) is.length
      obtain ⟨_, _, _, _, _, _, g3⟩ := joins hκ he hrs
      exact (g3 u h6).elim
    obtain ⟨τ, σ, ρ, g1, g0, g2, g3⟩ := joins hκ (fun i hi => Nat.le_trans (h10 i hi) h9.1) hrs
    refine ⟨τ, σ, ρ, g1, g0, ?_⟩
    have old : ∀ n rows, m.tables.lookup n = some (some rows) → st.lookup n = some (some rows) := fun n rows ht => by
      rcases h8.tables n with e | e | e
      · rw [e]; exact ht
      · rw [ht] at e; cases e.1
      · rw [ht] at e; cases e.1
    have h7 : u.Worn (W.Off P m.clock) st := h7.mono fun n r h => ⟨Bool.eq_false_iff.2 fun e => (by have := hq n e; rw [h.1] at this; cases this), h.2⟩
    obtain ⟨its', g4, g5⟩ := g2 u st new h6 h7 (each_imp (fun ⟨rows, e1, e2⟩ => ⟨rows, e1, old _ _ e2⟩) hleft)
    refine ⟨its', g4, fun o ho => ?_⟩
    obtain ⟨rows, e1, e2⟩ := g5 o ho
    obtain ⟨i, hi⟩ := List.getElem?_of_mem ho
    obtain ⟨y, -, rows', -, e3⟩ := GoogleSql.Core.Each.get hleft hi
    cases (old _ _ e3).symm.trans e1
    exact ⟨rows, e3, e2⟩
  · obtain ⟨κ, hκ, rs, hrs, u, h6⟩ := h4 hm
    obtain ⟨e, he⟩ := bounded (fun i => (κ i).1) is.length
    obtain ⟨_, _, _, _, _, _, g3⟩ := joins hκ he hrs
    exact g3 u h6

/-! ## In a delivered translation -/

/-- **What the written script finds and starts with, where rows expire.** The reference says of a table what a statement finds of it. A table that the script only reads can lack rows at every statement for itself; the rows of the table
of the node that stands before the script are in the state of the script from the start, and go there like those the script writes.

What each part asks of the world. `found` says that nothing is missing but rows of a table with a declared expiration, and those only once they are past the declared age. The answer prints this as `Adapter.expirationPremise`: nothing removes rows by age beyond the
declared loss, no expiration is undeclared, and a declared one is and was never shorter than declared, each statement reading its rows within 24 hours after it began. `opens` asks nothing of the world: it fixes where these rows stand in the reference, in the
state of the script or outside it, and both are determined by the content the pipeline finds.

意味: 書かれたスクリプトの文が、意味ごとに、外に見つける内容 `S'` と、最初の文の前に、スクリプトの持つテーブル `O` が、パイプラインの見つける内容 `S` から、期限のとおりに決まること。
* `found` — `S'` は、`Out` のテーブルから、文の時点で期限を過ぎた行が欠けていてよいほかは、`S` のとおりである。対象のテーブルは、欠けない
* `opens` — `O` にあるのは、行が期限で消えうるテーブル `L` で、最初の文の前に在ると分かっている対象のテーブルだけであり、その行のすべてがある。そこから行が消えることは、書かれたスクリプトの周りの `gone` が述べる。`O` に無ければ、その行は、スクリプトが書くまで消えない -/
structure Aged (D : Decls) (world : Nat → Nat → String → GoogleSql.Core.World) (L : String → Prop) (Out : Fading → Prop) (before : Scope) (start : GoogleSql.Tree.Names) (S S' : Meaning → Tables) (O : State) : Prop where
  found : Elapsed Out (· = before.target) (AtWorld D world) S S'
  opens : Opened before (fun n => L n ∧ start.has.lookup n = some true) S O

/-- 意味: ノードの並び `ns` が、スクリプト `texts` が書かれたとおりにすること（`Code.Run`）を許すこと。`nodes_permit` の結論である。`world` は、時刻と、文の始まる時刻と、ノードごとの世界で、
値を返す関数のうち、どの実行でも同じ値を返すものは、`E` のとおりであるもの。`normal` は、`world` から文ごとに 1 つずつ選んでまとめた世界のうち、時刻が、検証の対象にした文の順に後戻りしないものでは、文ごとに 1 つずつ選んだ時点 `ρ` の、どの内容の上でも、パイプラインが失敗しえないこと。`T` は、時点の番号ごとの、外のテーブルの内容である。書かれたスクリプトの周りで期限によって消える行は、`L` のテーブルの、期限を過ぎた行だけとする（`Overdue`）。書かれたスクリプトの文の見つける内容 `S'` と、始まりにスクリプトの持つテーブル `O` は、`Aged` のとおりとする。`all` は、検証の対象にした文の並び。 -/
def KeepsWritten (D : Decls) (E : RunWorld) (normal : RunWorld → (String → Nat) → Prop) (L : String → Prop) (Out : Fading → Prop) (all : List GoogleSql.Tree.Command) (is : List Nat) (names : List String) (t : Desk) (before : Scope) (texts : List String) (start : GoogleSql.Tree.Names)
    (outs : List (String × String)) {U : Type} (T : Nat → FullTables U) (its : List (String × Item)) (ns : List Node) : Prop :=
  ∀ (world : Nat → Nat → String → GoogleSql.Core.World), (∀ j k n, (world j k n).Lasts E.fns ∧ GoogleSql.Tree.Regular D (world j k n)) →
    (∀ τ σ ρ : String → Nat, Rising names τ → Tied T ρ → normal (E.with names fun n => world (τ n) (σ n) n) ρ) → ∀ (x : ReadJob Part) (p : Flow Part), t.readJobs 0 before texts = some [x] → FromTexts t 0 texts [p] [x] →
    ∀ (W : GoogleSql.Tree.Reference.World) (P : String → Bool) (rd wr : String → Prop) (S' : Meaning → Tables) (O : State), Overdue L all world W.Gone → W.there = (start.has.lookup ·) →
      Aged D world L Out before start (fun N => GoogleSql.Tree.before (T N.moment).stored its start N) S' O → GoogleSql.Tree.Reference.Wrote wr O → W.Still rd wr S' →
    (∀ M n r, P n = true → ¬ GoogleSql.Tree.before (T M.moment).stored its start M n r) → ∀ r : Flow (GoogleSql.Tree.Reading Part), p.Reads (mark 0) false (GoogleSql.Tree.withMeanings (marks is.length) x.2) r →
    ∀ (code : Code) (F : List (String × GoogleSql.Tree.FunDef)) (Q : List (String × GoogleSql.Tree.Reference.Procedure)) (b : Nat) (Γ' : Scene),
    Matched W S' P rd wr (Placed (CanAt D world names is)) (places Part) (.first F O Q) code.trail r.numbered Γ' → ∀ k : Nat,
    let M := fun (τ σ : String → Nat) (m : String) => GoogleSql.Tree.meaning D ((E.with names fun n => world (τ n) (σ n) n).at m) m
    (∀ m, code.Succeeds W k { funs := F, tables := O, procs := Q, now := b } m → ∀ new, Left m.tables outs new →
        ∃ τ σ ρ, Rising names τ ∧ Tied T ρ ∧ ∃ its', GoogleSql.Tree.Nodes.EvAt (fun n => (T (ρ n)).stored) (M τ σ) its ns (.ok its') ∧ SameRows outs m.tables its') ∧
      ∀ m, ¬ code.Run W k { funs := F, tables := O, procs := Q, now := b } (.failed m)

/-- **As `KeepsWritten`, for all jobs of the node.** After every job stays what `lasts` names, and the next one begins without variables, temporary tables or an open transaction (`Reference.Memory.Next`).

意味: ノードの並び `ns` が、ジョブ `texts` が書かれたとおりに順にすること（`Chained`）を許すこと。書かれたジョブ `codes` は、ジョブごとに読んだ文 `js` と、`JobsMatched` の対応をする。`nodes_permit_jobs` の結論である。ほかは `KeepsWritten` と同じ。 -/
def KeepsJobs (D : Decls) (E : RunWorld) (normal : RunWorld → (String → Nat) → Prop) (L : String → Prop) (Out : Fading → Prop) (all : List GoogleSql.Tree.Command) (is : List Nat) (names : List String) (t : Desk) (before : Scope) (texts : List String) (start : GoogleSql.Tree.Names)
    (outs : List (String × String)) {U : Type} (T : Nat → FullTables U) (its : List (String × Item)) (ns : List Node) : Prop :=
  ∀ (world : Nat → Nat → String → GoogleSql.Core.World), (∀ j k n, (world j k n).Lasts E.fns ∧ GoogleSql.Tree.Regular D (world j k n)) →
    (∀ τ σ ρ : String → Nat, Rising names τ → Tied T ρ → normal (E.with names fun n => world (τ n) (σ n) n) ρ) → ∀ (js : List (ReadJob Part)) (ps : List (Flow Part)), t.readJobs 0 before texts = some js → FromTexts t 0 texts ps js →
    ∀ (W : GoogleSql.Tree.Reference.World) (P : String → Bool) (rd wr : String → Prop) (S' : Meaning → Tables) (O : State), Overdue L all world W.Gone → W.there = (start.has.lookup ·) →
      Aged D world L Out before start (fun N => GoogleSql.Tree.before (T N.moment).stored its start N) S' O → GoogleSql.Tree.Reference.Wrote wr O → W.Still rd wr S' →
    (∀ M n r, P n = true → ¬ GoogleSql.Tree.before (T M.moment).stored its start M n r) →
    ∀ (lasts : String → Bool) (codes : List Leg) (F : List (String × GoogleSql.Tree.FunDef)) (Q : List (String × GoogleSql.Tree.Reference.Procedure)) (b : Nat), JobsMatched W S' rd wr lasts (CanAt D world names is) 0 P (.first F O Q) codes ps js →
    let M := fun (τ σ : String → Nat) (m : String) => GoogleSql.Tree.meaning D ((E.with names fun n => world (τ n) (σ n) n).at m) m
    (∀ m, Chained W lasts codes { funs := F, tables := O, procs := Q, now := b } m → ∀ new, Left m.tables outs new →
        ∃ τ σ ρ, Rising names τ ∧ Tied T ρ ∧ ∃ its', GoogleSql.Tree.Nodes.EvAt (fun n => (T (ρ n)).stored) (M τ σ) its ns (.ok its') ∧ SameRows outs m.tables its') ∧
      ¬ ChainFails W lasts codes { funs := F, tables := O, procs := Q, now := b }

theorem regular_with {D : Decls} {E : RunWorld} {ns : List String} {w : String → GoogleSql.Core.World} (h : ∀ m, GoogleSql.Tree.Regular D (E.at m)) (hw : ∀ m, GoogleSql.Tree.Regular D (w m)) (m : String) :
    GoogleSql.Tree.Regular D ((E.with ns w).at m) := by
  refine ⟨(h m).known, fun c hc s a t he => ?_⟩
  have he : (if s.node ∈ ns then (w s.node).ext s else E.ext s) c.callee a = .ok t := he
  split at he
  · exact (hw s.node).width c hc s a t he
  · exact (h m).width c hc s a t he

/-- 意味: パイプラインの文ごとの、見つける内容 `H` のうち、ノードの並び `ns` のものを、番号 `ρ` の時点の内容に替えたもの。 -/
def withMoments {U : Type} (H : String → FullTables U) (ns : List Node) (T : Nat → FullTables U) (ρ : String → Nat) : String → FullTables U := fun m => if m ∈ ns.map (·.name) then T (ρ m) else H m

theorem numbers_length : ∀ {cs : List GoogleSql.Tree.Command} {k : Nat}, (GoogleSql.Tree.Script.numbers k cs).length = cs.length
  | [], _ => rfl
  | _ :: _, _ => congrArg (· + 1) numbers_length

/-- The number of a statement is not before the one the counting starts with, and a statement that is a statement of its own raises it. -/
theorem numbers_rise : ∀ {cs : List GoogleSql.Tree.Command} {k i : Nat} {a : GoogleSql.Tree.Command}, cs[i]? = some a → ∃ m, (GoogleSql.Tree.Script.numbers k cs)[i]? = some m ∧ k ≤ m ∧
    (a.isBeside = false → ∀ j m', i < j → (GoogleSql.Tree.Script.numbers k cs)[j]? = some m' → m < m')
  | [], _, _, _, h => by cases h
  | c :: cs, k, 0, _, h => by
    cases h
    refine ⟨k, rfl, Nat.le_refl _, fun hb j m' hj hm => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    simp only [GoogleSql.Tree.Script.numbers, hb, List.getElem?_cons_succ] at hm
    have hl : j < cs.length := numbers_length (k := k + 1) ▸ (List.getElem?_eq_some_iff.1 hm).1
    obtain ⟨m, h1, h2, -⟩ := numbers_rise (k := k + 1) (List.getElem?_eq_getElem hl)
    cases h1.symm.trans hm; exact h2
  | c :: cs, k, i + 1, a, h => by
    simp only [GoogleSql.Tree.Script.numbers, List.getElem?_cons_succ]
    obtain ⟨m, h1, h2, h3⟩ := numbers_rise (cs := cs) (k := if c.isBeside then k else k + 1) (i := i) (a := a) (by simpa using h)
    refine ⟨m, h1, Nat.le_trans (by split <;> omega) h2, fun hb j m' hj hm => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    exact h3 hb j m' (by omega) (by simpa using hm)

/-- **What was read for two statements stands for two written statements.** `is`: where the statements that were read stand in the verified list `cs`. A calculation in front of an UPDATE or a MERGE (`Command.isBeside`) is none of them: it has
the number of the statement behind it, so its node finds what that statement finds (`Tied`, which ties the tables and not the clock, random values or outside answers). -/
theorem names_apart {cs : List GoogleSql.Tree.Command} {names : List String} (h : GoogleSql.Tree.Script.together cs names = true) (hl : names.length = cs.length)
    {is : List Nat} (h1 : is.Pairwise (· < ·)) (h2 : ∀ k ∈ is, ∃ a, cs[k]? = some a ∧ a.isBeside = false) :
    ∀ i < is.length, ∀ j < is.length, GoogleSql.Tree.statementOf (nodeOf names is i) = GoogleSql.Tree.statementOf (nodeOf names is j) → i = j := by
  intro i hi j hj e
  have at_ : ∀ {i} (hi : i < is.length), ∃ m, (GoogleSql.Tree.Script.numbers 0 cs)[is[i]]? = some m ∧ (GoogleSql.Tree.statementOf (nodeOf names is i), m) ∈ (names.map GoogleSql.Tree.statementOf).zip (GoogleSql.Tree.Script.numbers 0 cs) ∧
      ∀ j m', is[i] < j → (GoogleSql.Tree.Script.numbers 0 cs)[j]? = some m' → m < m' := fun {i} hi => by
    obtain ⟨a, h3, h4⟩ := h2 _ (List.getElem_mem hi)
    obtain ⟨m, h5, -, h6⟩ := numbers_rise (k := 0) h3
    have h7 : is[i] < names.length := hl ▸ (List.getElem?_eq_some_iff.1 h3).1
    refine ⟨m, h5, List.mem_iff_getElem?.2 ⟨is[i], List.getElem?_zip_eq_some.2 ⟨?_, h5⟩⟩, h6 h4⟩
    simp [nodeOf, List.getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem h7]
  obtain ⟨m, a1, a2, a3⟩ := at_ hi
  obtain ⟨m', b1, b2, b3⟩ := at_ hj
  simp only [GoogleSql.Tree.Script.together, Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 _ a2 _ b2
  simp only [e, bne_self_eq_false, Bool.false_or, beq_iff_eq] at this
  rcases Nat.lt_trichotomy i j with g | g | g
  · exact absurd this (Nat.ne_of_lt (a3 _ _ (List.pairwise_iff_getElem.1 h1 i j hi hj g) b1))
  · exact g
  · exact absurd this.symm (Nat.ne_of_lt (b3 _ _ (List.pairwise_iff_getElem.1 h1 j i hj hi g) a1))

section
variable {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered}

/-- **The nodes of a delivered translation permit what a script does as it is written**, once the written script is matched with what was read for it, place by place (`Matched`). For one job, and for a node that
the answer does not name with `works_on_copy`, or to which nothing is added but checks of keys before the first statement and after the last (`GoogleSql.Tree.Asserted`).

題名: 渡された変換のどのノードのスクリプトについても、書かれたスクリプトと、読んだ文との場所ごとの対応があるなら、書かれたスクリプトのどの成功する実行も、検証の対象にした文の並びに許され、書かれたスクリプトは失敗しない

スクリプトの文のノードの名前が、前のノードの名前と違うことは、変換が確かめる（`GoogleSql.Tree.Stages.signed`）。仮定のうち、パイプラインが失敗しえないことは、検証が成立したときに、前提に合う世界について成り立つ。
`Matched` を読み取りから求めたものは、`step_said_run` にある（形は限られる）。書かれたスクリプトの書いた行と、対象のテーブルに前から在る行は、いつでも、期限によって消えてよい。どの行が消えてよいかは、仮定 `Overdue` が述べる。読むだけのテーブルの行は、前のノードの書いたものも、入力も、文や条件が読む時点で期限を過ぎていれば、欠けていてよい（`Aged`）。答えが `works_on_copy` で名前を挙げるノードでは、行は消えないとする。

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
            ∀ T : Nat → FullTables U, d.Moments con p raw tables H T →
            (∀ j M n r, isScriptVar n = true → ¬ GoogleSql.Tree.before (T j).stored its start M n r) ∧
              KeepsWritten (d.caseDecls cs p) E (fun E' ρ => ∀ e, ¬ d.EvAt cs p E' (withMoments H (n.source.nodes n.name (p n.name)) T ρ) (.error e)) (fun m => copyWarning n.name ∉ d.warnings ∧ Lapses i.ages raw fades n.source.isUpdate cmds m) (fun f => copyWarning n.name ∉ d.warnings ∧ f ∈ expiring tables) all is names t before texts start outs T its (n.source.nodes n.name (p n.name)) ∧
              KeepsJobs (d.caseDecls cs p) E (fun E' ρ => ∀ e, ¬ d.EvAt cs p E' (withMoments H (n.source.nodes n.name (p n.name)) T ρ) (.error e)) (fun m => copyWarning n.name ∉ d.warnings ∧ Lapses i.ages raw fades n.source.isUpdate cmds m) (fun f => copyWarning n.name ∉ d.warnings ∧ f ∈ expiring tables) all is names t before texts start outs T its (n.source.nodes n.name (p n.name)))) := by
  obtain ⟨rep, ds, h1, h2, raw, h3, h4, sql, snap, tables, moved, fades, h5, h6, h7⟩ := step_lines_run h hc p hl
  refine ⟨rep, ds, h1, h2, raw, h3, h4, sql, snap, tables, moved, fades, h5, h6, h7.imp_right ?_⟩
  rintro ⟨t, before, texts, cmds, start, outs, all, names, k1, k2, k3, k6, k7, k8, k4⟩
  refine ⟨t, before, texts, cmds, start, outs, all, names, k1, k2, k3, k6, k7, k8, fun hall => ?_⟩
  obtain ⟨is, ks, L, Own, Out, lost, own, i1, i2, i3, k5⟩ := k4 hall
  refine ⟨is, i1, i2, fun con E U H g1 g2 g3 its hits T hT => ⟨(k5 con E U H g1 g2 g3 its hits T hT).2.1, ?_⟩⟩
  obtain ⟨len, nodup, apart, far, k9⟩ := (k5 con E U H g1 g2 g3 its hits T hT).1
  have hone := names_apart k9 len i1 i3
  have HK : ∀ {world : Nat → Nat → String → GoogleSql.Core.World}, (∀ j k n, (world j k n).Lasts E.fns ∧ GoogleSql.Tree.Regular (d.caseDecls cs p) (world j k n)) →
      (∀ τ σ ρ : String → Nat, Rising names τ → Tied T ρ → ∀ e, ¬ d.EvAt cs p (E.with names fun n => world (τ n) (σ n) n) (withMoments H (n.source.nodes n.name (p n.name)) T ρ) (.error e)) →
      ∀ τ σ ρ : String → Nat, Rising names τ → Tied T ρ → ∀ G last,
      Lapsing L ks names all cmds (fun m => (E.with names fun n => world (τ n) (σ n) n).at m) (fun m => (GoogleSql.Tree.meaning (d.caseDecls cs p) ((E.with names fun n => world (τ n) (σ n) n).at m) m).on (ρ m)) G last →
      ∀ S' O, Elapsed Out Own (AtNodes (GoogleSql.Tree.picksOf names ks) (fun m => (GoogleSql.Tree.meaning (d.caseDecls cs p) ((E.with names fun n => world (τ n) (σ n) n).at m) m).on (ρ m)) (fun m => (E.with names fun n => world (τ n) (σ n) n).at m)) (fun N => GoogleSql.Tree.before (T N.moment).stored its start N) S' →
        Opened before Own (fun N => GoogleSql.Tree.before (T N.moment).stored its start N) O → KeepsLines is names t before texts start outs S' O (fun j => (T j).stored) (fun m => GoogleSql.Tree.meaning (d.caseDecls cs p) ((E.with names fun n => world (τ n) (σ n) n).at m) m) ρ G last its (n.source.nodes n.name (p n.name)) := by
    intro world hw normal τ σ ρ rises tied G last hG S' O hE hO
    have mine : ∀ {m}, m ∈ (n.source.nodes n.name (p n.name)).map (·.name) → withMoments H (n.source.nodes n.name (p n.name)) T ρ m = T (ρ m) := fun h => ite_eq_left h
    have all_ : ∀ {Q : FullTables U → Prop}, (∀ k, Q (H k)) → (∀ i, Q (T i)) → ∀ k, Q (withMoments H (n.source.nodes n.name (p n.name)) T ρ k) := fun h1 h2 k => by
      unfold withMoments; split
      · exact h2 _
      · exact h1 _
    refine (k5 con _ U (withMoments H (n.source.nodes n.name (p n.name)) T ρ) (all_ (Q := fun F => F.Fits (d.inputs ++ d.present p)) g1 hT.fits) (all_ (Q := fun F => (d.declsAt con p).Fits F.kept) g2 hT.kept) (regular_with g3 fun m => (hw _ _ m).2) its (GoogleSql.Tree.nodesAt_as hits fun y hy => ⟨?_, 0, ?_⟩) T
      { hT with same := fun i k m hv => ?_ }).2.2 ρ ⟨fun y hy => mine (List.mem_map_of_mem hy), fun x _ y _ e => ?_⟩ (normal τ σ ρ rises tied) G last hG S' O hE hO
    · exact congrArg FullTables.stored (ite_eq_right fun hx => by
        obtain ⟨z, hz, e⟩ := List.mem_map.1 hx
        exact far z hz (e ▸ List.mem_map_of_mem hy))
    · exact .inl (GoogleSql.Tree.meaning_without fun h => apart _ h (List.mem_map_of_mem hy))
    · exact all_ (Q := fun F => T i m = F m) (fun k => hT.same i k m hv) (fun j => (hT.same i "" m hv).trans (hT.same j "" m hv).symm) k
    · exact tied _ _ e
  refine ⟨?_, ?_⟩
  · intro world hw normal x p' hj hp W P rd wr S' O hg hW hA hwr hS hP r hr code G Q b Γ' hm k
    exact nodes_permit (fun j k n => (hw j k n).1) i1 (fun i hi => len ▸ i2 i hi) nodup hj hp hone (ages_free rfl) lost.rises lost.inside len own (HK hw normal) (hg.mono (fun m h => lost.tables h.1 m h.2) fun _ _ _ h => h) hW
      (hA.found.mono (fun f h => lost.reads h.1 f h.2) (fun n h => lost.sole n h) fun _ _ h => h) (hA.opens.mono fun n h => lost.own h.1.1 n h.1.2 h.2) hwr hS hP hr hm k
  · intro world hw normal js ps hj hp W P rd wr S' O hg hW hA hwr hS hP lasts codes F Q b hm
    exact nodes_permit_jobs (fun j k n => (hw j k n).1) i1 (fun i hi => len ▸ i2 i hi) nodup hj hp hone (ages_free rfl) lost.rises lost.inside len own (HK hw normal) (hg.mono (fun m h => lost.tables h.1 m h.2) fun _ _ _ h => h) hW
      (hA.found.mono (fun f h => lost.reads h.1 f h.2) (fun n h => lost.sole n h) fun _ _ h => h) (hA.opens.mono fun n h => lost.own h.1.1 n h.1.2 h.2) hwr hS hP hm

end

end Flowtract.Translate
