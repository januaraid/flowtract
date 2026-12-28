import Flowtract.GoogleSql.Tree.PipelineRun
import Flowtract.GoogleSql.Tree.Script.Equiv
import Flowtract.GoogleSql.Tree.Script.VariablesScript

/-!
# Flowtract.GoogleSql.Tree.Script.Answers — a script comes to no statement without a determined meaning

`Nodes.run` says that a converted pipeline has a run. Here the same is said from every point a run can come to (`Nodes.run_after`): whatever the nodes before gave, the nodes after them
have an outcome. With the correspondence of a script and its nodes (`steps_ok`) no statement of the script is without an outcome (`Script.free`), which is what the comparison of a
script with its nodes needs (`Script.Stuck`).
-/

namespace Flowtract.GoogleSql.Tree

open Core (Each World RunWorld Err Value Closure SqlType)

variable {D D0 : Decls} {T : Tables}

/-- The rows of a statement have one value for every column. -/
theorem Stmt.ev_length {M : Meaning} {s : Stmt} {t : List (List Value)} (h : Stmt.Ev M T s (.ok t)) : ∀ r ∈ t, r.length = s.output.length := by
  cases h with
  | rows _ h1 h2 =>
    intro r hr
    obtain ⟨j, hj⟩ := List.getElem?_of_mem (h2.mem_iff.1 hr)
    obtain ⟨a, _, h3⟩ := Each.get (Each.flip (mapM_some.1 h1)) hj
    simpa using (Each.length (mapM_some.1 h3)).symm

theorem Stmt.conv_length {s : Stmt} {cols : List (String × SqlType)} {q : Core.Rel} (h : s.conv D = .ok (cols, q)) : cols.length = s.output.length := by
  have h := Stmt.conv_ok h
  simp only [Stmt.convPlain, bind_ok] at h
  obtain ⟨_, -, ts, h2, _, -, h⟩ := h
  have h3 := Each.length (mapM_ok h2)
  repeat' split at h
  all_goals first | (cases h; done) | skip
  all_goals
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simp only [Stmt.plain] at h3
    simp only [Stmt.plain, List.length_zip, List.length_map, ← h3, Nat.min_self]

/-- Whatever a node writes has one value for every column of its statement. -/
theorem ran_length {M : Meaning} {its : List (String × Item)} {g : Option Core.Gate} {s : Stmt} {rows : List (List Value)} (h : Ran T M its g s (.ok rows)) :
    ∀ r ∈ rows, r.length = s.output.length := by
  have one : ∀ {s' : Stmt}, Written T M its s' (.ok rows) → ∀ r ∈ rows, r.length = s'.output.length := by
    rintro s' ⟨res, h1, h2⟩
    cases res with
    | error e => cases h2
    | ok l => exact written_length (Stmt.ev_length h1) h2.symm
  cases g with
  | none => exact one h
  | some g =>
    obtain ⟨res, -, h⟩ := h
    cases res with
    | error e => cases h
    | ok l =>
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · exact one h
      · cases hb : g.before with
        | none => rw [hb] at h; cases h; exact nofun
        | some b =>
          rw [hb] at h
          have := one h
          simpa [Stmt.keeps] using this

variable {E : RunWorld}

/-- **From every point a run can come to, the rest has an outcome.**

題名: 変換が受け付けたノードの並びでは、前のノードをどう実行し終えても、残りのノードに、許される結果かエラーが必ずある

変数:
* `D0`、`D`、`C`、`vs` — 変換が使う宣言
* `a` — 前のノード
* `b` — 残りのノード
* `cl` — 変換した閉包
* `its` — 最初の内容
* `i1` — 前のノードを実行し終えた内容
* `T` — 外部の入力テーブルの内容
* `E` — 日付と、外部の処理の答え -/
theorem Nodes.run_after (hE : ∀ n, Regular D0 (E.at n)) (b : List Node) : ∀ (a : List Node) {D : Decls} {C : Core.Decls} {vs : Core.Views} {cl : Closure}
    {its i1 : List (String × Item)}, nodesConv D C vs (a ++ b) = .ok cl → (D.externs = D0.externs ∧ D.models = D0.models ∧ D.contracts = D0.contracts) →
    (∀ n, TablesRun D (seen T (meaning D0 (E.at n) n) its)) → (∀ m, its.lookup m ≠ none → ∀ n, ∃ r, Content T (meaning D0 (E.at n) n) its m r) →
    Nodes.Ev T (fun n => meaning D0 (E.at n) n) its a (.ok i1) → ∃ res, Nodes.Ev T (fun n => meaning D0 (E.at n) n) i1 b res
  | [], _, _, _, _, _, _, h, hD, hT, hc, ha => by
    cases ha
    obtain ⟨res, h1, -⟩ := Nodes.run hE b h hD hT hc
    exact ⟨res, h1⟩
  | ⟨name, isView, s, g⟩ :: a, D, C, vs, cl, its, i1, h, hD, hT, hc, ha => by
    obtain ⟨-, cols, q, cl', h2, -, -, hg, h⟩ := nodesConv_cons h
    have hr : ∀ n, Regular D (E.at n) := fun n => by
      obtain ⟨t, e, c, m⟩ := D
      obtain ⟨t', e', c', m'⟩ := D0
      obtain ⟨rfl, rfl, rfl⟩ := hD
      exact ⟨(hE n).known, (hE n).width⟩
    have hold : ∀ (i : Item) (M : Meaning) m, m ≠ name → ∀ r, seen T M its m r → seen T M ((name, i) :: its) m r := fun i M m e r h => by
      unfold seen; rwa [ite_eq_right e]
    have hcold : ∀ (i : Item), (∀ n, ∃ r, Content T (meaning D0 (E.at n) n) ((name, i) :: its) name r) →
        ∀ m, ((name, i) :: its).lookup m ≠ none → ∀ n, ∃ r, Content T (meaning D0 (E.at n) n) ((name, i) :: its) m r := fun i hi m hm n => by
      by_cases e : m = name
      · subst e; exact hi n
      · simp only [List.lookup_cons, beq_eq_false_iff_ne.2 e] at hm
        obtain ⟨r, h⟩ := hc m hm n
        exact ⟨r, by unfold Content; rwa [ite_eq_right e]⟩
    rcases h with ⟨hv, h5, -⟩ | ⟨hv, h5, -⟩ <;> dsimp only at hv h5 <;> subst hv
    · have hs : ∀ n, ∃ res, Stmt.Ev (meaning D0 (E.at n) n) (seen T (meaning D0 (E.at n) n) its) s res ∧
          ∀ t, res = .ok t → ∀ r ∈ t, r.length = (cols.map (·.2)).length := fun n => by
        rw [← meaning_externs (D := D) ⟨hD.1, hD.2.1⟩]
        have := hT n
        rw [← meaning_externs (D := D) ⟨hD.1, hD.2.1⟩] at this
        exact Stmt.run (hr n) this h2
      cases ha with
      | view ha =>
        refine Nodes.run_after hE b a h5 hD (fun n => tables_add (hT n) (hold _ _) ?_) (hcold _ fun n => ?_) ha
        · obtain ⟨res, h6, h7⟩ := hs n
          exact ⟨res, by unfold seen; rw [ite_eq_left rfl]; exact ⟨res, h6, rfl⟩, h7⟩
        · obtain ⟨res, h6, -⟩ := hs n
          exact ⟨_, by unfold Content; rw [ite_eq_left rfl]; exact ⟨res, Stmt.ev_read.2 h6, rfl⟩⟩
    · cases ha with
      | @table _ _ _ _ _ rows _ h6 ha =>
        have hl : ∀ r ∈ rows, r.length = (cols.map (·.2)).length := by
          rw [List.length_map, Stmt.conv_length h2]; exact ran_length h6
        exact Nodes.run_after hE b a h5 hD
          (fun n => tables_add (hT n) (hold _ _) ⟨.ok rows, by unfold seen; rw [ite_eq_left rfl]; rfl, by rintro _ ⟨⟩; exact hl⟩)
          (hcold _ fun n => ⟨.ok rows, by unfold Content; rw [ite_eq_left rfl]⟩) ha

/-- 題名: 変換が受け付けたパイプラインでは、前のノードをどう実行し終えても、残りのノードに、許される結果かエラーが必ずある

変数:
* `D` — 変換が使う宣言
* `a` — 前のノード
* `b` — 残りのノード
* `target` — 対象のノードの名前
* `cl` — 変換した閉包
* `i1` — 前のノードを実行し終えた内容
* `T` — 外部の入力テーブルの内容
* `E` — 日付と、外部の処理の答え -/
theorem Pipeline.run_after {a b : List Node} {target : String} {cl : Closure} {i1 : List (String × Item)} (h : Pipeline.conv D (a ++ b) target = .ok cl)
    (hE : ∀ n, Regular D (E.at n)) (hT : TablesRun D T) (ha : Nodes.Ev T (fun n => meaning D (E.at n) n) [] a (.ok i1)) :
    ∃ res, Nodes.Ev T (fun n => meaning D (E.at n) n) i1 b res := by
  unfold Pipeline.conv at h
  split at h
  · rw [bind_ok] at h; obtain ⟨_, h, -⟩ := h; simp at h
  · simp only [refuse_else] at h
    exact Nodes.run_after (its := []) hE b a h.2 ⟨rfl, rfl, rfl⟩ (fun _ => hT) (fun _ hm => absurd rfl hm) ha

/-! ## A script -/

variable {M : String → Meaning} {its0 its : List (String × Item)} {start s s' : Names} {st : State}

/-- 意味: ノードの並び `ns` を、内容 `its` から実行するとき、途中のどこまで実行し終えても、残りに、許される結果かエラーがあること。 -/
def Goes (T : Tables) (M : String → Meaning) (its : List (String × Item)) (ns : List Node) : Prop :=
  ∀ a b i1, ns = a ++ b → Nodes.Ev T M its a (.ok i1) → ∃ res, Nodes.Ev T M i1 b res

/-- 意味: 並び `cs` の、普通に終わったどの始まりの部分の後にも、次の文に、許される結果かエラーがあること。 -/
def Script.Lives (E : String → Option Bool) (S : Meaning → Tables) (st : State) (cs : List (Meaning × Command)) : Prop :=
  ∀ before after M c st', cs = before ++ (M, c) :: after → Script.Ev E S st before (st', none) → ∃ res, Step.Ev M E (S M) st' c res

theorem Script.Lives.free {E S st cs} (h : Script.Lives E S st cs) : ¬ Script.Stuck E S st cs := fun ⟨b, a, M, c, st', h1, _, h2, h3⟩ =>
  let ⟨res, h4⟩ := h b a M c st' h1 h2; h3 res h4

theorem steps_live (hP : ∀ n, Helpers (M n)) {may : List String} {others : List (String × String)} {target final : String} : ∀ {cs : List Command} {i : Nat} {s s' : Names} {st : State}
    {its : List (String × Item)} {ns : List Node} {ms : List String}, Script.steps may others target final i s cs = .ok (ns, ms, s') → Keeps T its0 start s st its →
    Goes T M its ns → Script.Lives (start.has.lookup ·) (before T its0 start) st (withMeaning M ms cs)
  | [], _, _, _, _, _, _, _, h, _, _ => by
    cases h
    intro b a M' c st' h1
    simp [withMeaning] at h1
  | c :: cs, i, s, s', st, its, ns, ms, h, hk, hg => by
    unfold Script.steps at h
    obtain ⟨⟨n1, m1, s1⟩, h1, h⟩ := bind_ok.1 h
    obtain ⟨⟨n2, m2, s2⟩, h2, h⟩ := bind_ok.1 h
    cases h
    obtain ⟨b1, f1, e1⟩ := step_ok hP h1 hk
    intro b a M' c' st' h3 h4
    cases b with
    | nil =>
      simp only [withMeaning, List.map_cons, List.zip_cons_cons, List.nil_append, List.cons.injEq, Prod.mk.injEq] at h3
      obtain ⟨⟨rfl, rfl⟩, -⟩ := h3
      cases h4
      obtain ⟨res, h6⟩ := hg [] _ its rfl .nil
      rcases nodes_append.1 h6 with ⟨i1, h7, -⟩ | ⟨e, h7, -⟩
      · obtain ⟨st1, h8, -⟩ := b1 _ h7; exact ⟨_, h8⟩
      · obtain ⟨e', h8⟩ := e1.1 ⟨_, h7⟩; exact ⟨_, h8⟩
    | cons x b =>
      simp only [withMeaning, List.map_cons, List.zip_cons_cons, List.cons_append, List.cons.injEq] at h3
      obtain ⟨rfl, h3⟩ := h3
      cases h4 with
      | next h6 h7 =>
        obtain ⟨i1, h8, h9⟩ := f1 _ h6
        exact steps_live hP h2 (h9 _ hk) (fun a' b' i2 he h10 => hg (n1 ++ a') b' i2 (by rw [he, List.append_assoc]) (nodes_append.2 (.inl ⟨i1, h8, h10⟩))) b a M' c' st' h3 h7

/-- What `Script.nodes` accepted, as the steps it consists of. -/
theorem scriptNodes_steps {helpers : List String} {target final : String} {cs : List Command} {ns : List Node} {ms : List String}
    (h : Script.nodes helpers start target final cs = .ok (ns, ms)) (hr : start.Right T its) :
    ∃ s', Script.steps (target :: helpers) [] target final 0 start cs = .ok (ns, ms, s') ∧ Keeps T its start start [] its := by
  unfold Script.nodes at h
  simp only [bind, Except.bind, noScript, refuse] at h
  repeat' split at h
  all_goals first | (cases h; done) | skip
  rename_i h1 _ v h2 h3 h4 _
  cases h
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_eq_mem, bne_iff_ne, List.isEmpty_iff] at h1
  obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := h1
  exact ⟨_, h2, ⟨fun _ _ _ _ => .rfl, fun _ _ h => (by cases h), fun _ _ => ⟨rfl, rfl⟩, fun _ _ h => (by cases h),
    fun n ts h => ⟨a3 _ (lookup_in h), hr n ts h⟩, by rw [a4]; nofun, fun c hc => (a2 c hc).1, a1⟩⟩

/-- 題名: 残りのノードにいつも結果かエラーがあるなら、スクリプトは、許される結果の無い文に着かない

変数:
* `M` — ノードごとの、関数の意味
* `T` — スクリプトの外のテーブルの内容
* `its` — スクリプトより前のノードの内容
* `helpers` — 対象のほかに、スクリプトが書いてよいテーブル
* `start` — スクリプトの前に分かっていること
* `target` — 対象のテーブル
* `final` — 対象の最後の版の名前
* `cs` — 文
* `ns` — 直したノード
* `ms` — 文ごとの、式を計算するノードの名前 -/
theorem Script.free (hP : ∀ n, Helpers (M n)) {helpers : List String} {target final : String} {cs : List Command} {ns : List Node} {ms : List String}
    (h : Script.nodes helpers start target final cs = .ok (ns, ms)) (hr : start.Right T its) (hg : Goes T M its ns) :
    ¬ Script.Stuck (start.has.lookup ·) (before T its start) [] (withMeaning M ms cs) := by
  obtain ⟨s', h1, h2⟩ := scriptNodes_steps h hr
  exact (steps_live hP h1 h2 hg).free

end Flowtract.GoogleSql.Tree
