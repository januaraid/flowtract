import Flowtract.GoogleSql.Tree.Script.Instants
import Flowtract.GoogleSql.Tree.Script.Starts
import Flowtract.GoogleSql.Tree.Script.WiderStep

/-!
# Flowtract.GoogleSql.Tree.Script.LivesAt — no statement is without an outcome, where every statement finds contents of its own

`Nodes.run_after`, `steps_live` and `Turned.lives` say this for one content of the tables outside. Others may write such a table while the script runs. Here every statement finds the content of its own moment (`Nodes.EvAt`), and
from every point a run can come to, the next statement still has an outcome.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Each World RunWorld Err Value Closure SqlType)

variable {D D0 : Decls} {E : RunWorld} {H : String → Tables} {M : String → Meaning} {its its0 : List (String × Item)} {start : Names}

/-! ## The moment a meaning carries -/

/-- 意味: 関数の意味 `M` に、テーブルを見つける時点の番号 `i` を付けたもの。どの文のすることも変わらない（`stmt_on`）。 -/
def Meaning.on (M : Meaning) (i : Nat) : Meaning := { M with moment := i }

theorem stmt_on {M : Meaning} {i : Nat} {T : Tables} {q : Stmt} : Stmt.Ev (M.on i) T q = Stmt.Ev M T q :=
  funext fun _ => propext ⟨fun h => h.wider (Meaning.Wider.moment M i).2 fun _ _ h => h, fun h => h.wider (Meaning.Wider.moment M i).1 fun _ _ h => h⟩

theorem seen_on {M : Meaning} {i : Nat} {T : Tables} : ∀ {its : List (String × Item)}, seen T (M.on i) its = seen T M its
  | [] => rfl
  | (m, x) :: its => by
    funext n r
    cases x with
    | table => simp only [seen]; rw [seen_on (its := its)]
    | view => simp only [seen]; rw [seen_on (its := its), stmt_on]

theorem written_on {M : Meaning} {i : Nat} {T : Tables} {s : Stmt} : Written T (M.on i) its s = Written T M its s := by
  funext r; unfold Written; rw [seen_on, stmt_on]

theorem ran_on {M : Meaning} {i : Nat} {T : Tables} {g : Option Core.Gate} {s : Stmt} : Ran T (M.on i) its g s = Ran T M its g s := by
  funext r
  cases g with
  | none => simp only [Ran, written_on]
  | some g => simp only [Ran, written_on, seen_on]

/-- Only the statements that run have to agree on the contents and on the meanings, and the number of a moment does not count. -/
theorem nodesAt_as {H' : String → Tables} {M' : String → Meaning} {ns : List Node} {res} (h : Nodes.EvAt H M its ns res)
    (hn : ∀ y ∈ ns, H' y.name = H y.name ∧ ∃ i, M' y.name = (M y.name).on i ∨ M y.name = (M' y.name).on i) : Nodes.EvAt H' M' its ns res := by
  have key : ∀ {y : Node} {its r}, (H' y.name = H y.name ∧ ∃ i, M' y.name = (M y.name).on i ∨ M y.name = (M' y.name).on i) →
      Ran (H y.name) (M y.name) its y.gate y.stmt r → Ran (H' y.name) (M' y.name) its y.gate y.stmt r := by
    rintro y its r ⟨h1, i, h2 | h2⟩ h
    · rw [h1, h2, ran_on]; exact h
    · rw [h1]; rwa [h2, ran_on] at h
  induction h with
  | nil => exact .nil
  | view _ ih => exact .view (ih fun y hy => hn y (.tail _ hy))
  | table h _ ih => exact .table (key (hn _ (.head _)) h) (ih fun y hy => hn y (.tail _ hy))
  | fail h => exact .fail (key (hn _ (.head _)) h)

/-- What was there before the nodes is still there under its name, unless one of them has the name. -/
theorem nodesAt_lookup {ns : List Node} {res} (h : Nodes.EvAt H M its ns res) : ∀ {its'}, res = .ok its' → ∀ n ∉ ns.map (·.name), its'.lookup n = its.lookup n := by
  induction h with
  | nil => rintro _ ⟨⟩ _ _; rfl
  | view _ ih | table _ _ ih =>
    intro its' e n hn
    rw [List.map_cons, List.mem_cons, not_or] at hn
    rw [ih e n hn.2, List.lookup_cons, beq_eq_false_iff_ne.2 hn.1]
  | fail => intro _ e; cases e

/-- The names of what is there after the nodes. -/
theorem nodesAt_names {ns : List Node} {res} (h : Nodes.EvAt H M its ns res) : ∀ {its'}, res = .ok its' → ∀ n ∈ its'.map (·.1), n ∈ ns.map (·.name) ∨ n ∈ its.map (·.1) := by
  induction h with
  | nil => rintro _ ⟨⟩ _ h; exact .inr h
  | view _ ih | table _ _ ih =>
    intro its' e n hn
    rcases ih e n hn with h | h
    · exact .inl (List.mem_cons_of_mem _ h)
    · rw [List.map_cons, List.mem_cons] at h
      exact h.elim (fun h => .inl (by rw [h]; exact List.mem_cons_self)) .inr
  | fail => intro _ e; cases e

/-- The views that a run leaves are those of its nodes. -/
theorem nodesAt_views {ns : List Node} {res} (h : Nodes.EvAt H M its ns res) : ∀ {its'}, res = .ok its' → ∀ n s, (n, Item.view s) ∈ its' → (n, Item.view s) ∈ its ∨ ∃ y ∈ ns, y.isView = true ∧ y.stmt = s := by
  induction h with
  | nil => intro _ e n s hx; cases e; exact .inl hx
  | view _ ih =>
    intro _ e n s hx
    rcases ih e n s hx with h | ⟨y, hy, h⟩
    · rcases List.mem_cons.1 h with h | h
      · cases h; exact .inr ⟨_, List.mem_cons_self, rfl, rfl⟩
      · exact .inl h
    · exact .inr ⟨y, List.mem_cons_of_mem _ hy, h⟩
  | table _ _ ih =>
    intro _ e n s hx
    rcases ih e n s hx with h | ⟨y, hy, h⟩
    · rcases List.mem_cons.1 h with h | h
      · cases h
      · exact .inl h
    · exact .inr ⟨y, List.mem_cons_of_mem _ hy, h⟩
  | fail => intro _ e; cases e

theorem nodesAt_split {ns ms : List Node} {res} : ∀ {its : List (String × Item)}, Nodes.EvAt H M its (ns ++ ms) res →
    (∃ i1, Nodes.EvAt H M its ns (.ok i1) ∧ Nodes.EvAt H M i1 ms res) ∨ ∃ e, Nodes.EvAt H M its ns (.error e) ∧ res = .error e := by
  induction ns with
  | nil => intro its h; exact .inl ⟨its, .nil, h⟩
  | cons y ns ih =>
    intro its h
    cases h with
    | view h => exact (ih h).imp (fun ⟨i, a, b⟩ => ⟨i, .view a, b⟩) fun ⟨e, a, b⟩ => ⟨e, .view a, b⟩
    | table h1 h => exact (ih h).imp (fun ⟨i, a, b⟩ => ⟨i, .table h1 a, b⟩) fun ⟨e, a, b⟩ => ⟨e, .table h1 a, b⟩
    | fail h => exact .inr ⟨_, .fail h, rfl⟩

/-! ## From every point there is an outcome -/

/-- **From every point a run can come to, the rest has an outcome, whatever moment the contents are of.** The nodes before found the contents of their own moments; the rest is run on any contents `T` for which the same is known (`Q`). -/
theorem Nodes.run_after_at (hE : ∀ n, Regular D0 (E.at n)) {Q : Tables → Prop} (hQ : ∀ n, Q (H n)) {T : Tables} (hTQ : Q T) (b : List Node) : ∀ (a : List Node) {D : Decls} {C : Core.Decls} {vs : Core.Views} {cl : Closure}
    {its i1 : List (String × Item)}, nodesConv D C vs (a ++ b) = .ok cl → (D.externs = D0.externs ∧ D.models = D0.models ∧ D.contracts = D0.contracts) →
    (∀ T, Q T → ∀ n, TablesRun D (seen T (meaning D0 (E.at n) n) its)) → (∀ m, its.lookup m ≠ none → ∀ T, Q T → ∀ n, ∃ r, Content T (meaning D0 (E.at n) n) its m r) →
    Nodes.EvAt H (fun n => meaning D0 (E.at n) n) its a (.ok i1) → ∃ res, Nodes.Ev T (fun n => meaning D0 (E.at n) n) i1 b res
  | [], _, _, _, _, _, _, h, hD, hT, hc, ha => by
    cases ha
    obtain ⟨res, h1, -⟩ := Nodes.run hE b h hD (hT T hTQ) fun m hm => hc m hm T hTQ
    exact ⟨res, h1⟩
  | ⟨name, isView, s, g⟩ :: a, D, C, vs, cl, its, i1, h, hD, hT, hc, ha => by
    obtain ⟨-, cols, q, cl', h2, -, -, hg, h⟩ := nodesConv_cons h
    have hr : ∀ n, Regular D (E.at n) := fun n => by
      obtain ⟨t, e, c, m⟩ := D
      obtain ⟨t', e', c', m'⟩ := D0
      obtain ⟨rfl, rfl, rfl⟩ := hD
      exact ⟨(hE n).known, (hE n).width⟩
    have hold : ∀ (T : Tables) (i : Item) (M : Meaning) m, m ≠ name → ∀ r, seen T M its m r → seen T M ((name, i) :: its) m r := fun T i M m e r h => by
      unfold seen; rwa [ite_eq_right e]
    have hcold : ∀ (i : Item), (∀ T, Q T → ∀ n, ∃ r, Content T (meaning D0 (E.at n) n) ((name, i) :: its) name r) →
        ∀ m, ((name, i) :: its).lookup m ≠ none → ∀ T, Q T → ∀ n, ∃ r, Content T (meaning D0 (E.at n) n) ((name, i) :: its) m r := fun i hi m hm T hT n => by
      by_cases e : m = name
      · subst e; exact hi T hT n
      · simp only [List.lookup_cons, beq_eq_false_iff_ne.2 e] at hm
        obtain ⟨r, h⟩ := hc m hm T hT n
        exact ⟨r, by unfold Content; rwa [ite_eq_right e]⟩
    rcases h with ⟨hv, h5, -⟩ | ⟨hv, h5, -⟩ <;> dsimp only at hv h5 <;> subst hv
    · have hs : ∀ T, Q T → ∀ n, ∃ res, Stmt.Ev (meaning D0 (E.at n) n) (seen T (meaning D0 (E.at n) n) its) s res ∧
          ∀ t, res = .ok t → ∀ r ∈ t, r.length = (cols.map (·.2)).length := fun T hq n => by
        rw [← meaning_externs (D := D) ⟨hD.1, hD.2.1⟩]
        have := hT T hq n
        rw [← meaning_externs (D := D) ⟨hD.1, hD.2.1⟩] at this
        exact Stmt.run (hr n) this h2
      cases ha with
      | view ha =>
        refine Nodes.run_after_at hE hQ hTQ b a h5 hD (fun T hq n => tables_add (hT T hq n) (hold _ _ _) ?_) (hcold _ fun T hq n => ?_) ha
        · obtain ⟨res, h6, h7⟩ := hs T hq n
          exact ⟨res, by unfold seen; rw [ite_eq_left rfl]; exact ⟨res, h6, rfl⟩, h7⟩
        · obtain ⟨res, h6, -⟩ := hs T hq n
          exact ⟨_, by unfold Content; rw [ite_eq_left rfl]; exact ⟨res, Stmt.ev_read.2 h6, rfl⟩⟩
    · cases ha with
      | @table _ _ _ _ _ rows _ h6 ha =>
        have hl : ∀ r ∈ rows, r.length = (cols.map (·.2)).length := by
          rw [List.length_map, Stmt.conv_length h2]; exact ran_length h6
        exact Nodes.run_after_at hE hQ hTQ b a h5 hD
          (fun T hq n => tables_add (hT T hq n) (hold _ _ _) ⟨.ok rows, by unfold seen; rw [ite_eq_left rfl]; rfl, by rintro _ ⟨⟩; exact hl⟩)
          (hcold _ fun T hq n => ⟨.ok rows, by unfold Content; rw [ite_eq_left rfl]⟩) ha

/-- 題名: 変換が受け付けたパイプラインでは、前のノードが、それぞれの時点の内容の上で、どう実行し終えても、残りのノードに、宣言のとおりのどの内容の上でも、許される結果かエラーが必ずある

変数:
* `D` — 変換が使う宣言
* `a` — 前のノード
* `b` — 残りのノード
* `target` — 対象のノードの名前
* `cl` — 変換した閉包
* `i1` — 前のノードを実行し終えた内容
* `H` — 文ごとの、外部の入力テーブルの内容
* `E` — 日付と、外部の処理の答え
* `T` — 残りのノードの見つける内容 -/
theorem Pipeline.run_after_at {a b : List Node} {target : String} {cl : Closure} {i1 : List (String × Item)} (h : Pipeline.conv D (a ++ b) target = .ok cl)
    (hE : ∀ n, Regular D (E.at n)) (hT : ∀ j, TablesRun D (H j)) {T : Tables} (hT0 : TablesRun D T) (ha : Nodes.EvAt H (fun n => meaning D (E.at n) n) [] a (.ok i1)) :
    ∃ res, Nodes.Ev T (fun n => meaning D (E.at n) n) i1 b res := by
  unfold Pipeline.conv at h
  split at h
  · rw [bind_ok] at h; obtain ⟨_, h, -⟩ := h; simp at h
  · simp only [refuse_else] at h
    exact Nodes.run_after_at (its := []) (Q := TablesRun D) hE hT hT0 b a h.2 ⟨rfl, rfl, rfl⟩ (fun _ h _ => h) (fun _ hm => absurd rfl hm) ha

/-- 意味: ノードの並び `ns` を、内容 `its` から、それぞれの時点の内容 `H` の上で実行するとき、途中のどこまで実行し終えても、残りに、どの文の時点の内容の上でも、許される結果かエラーがあること。 -/
def GoesAt (H : String → Tables) (M : String → Meaning) (its : List (String × Item)) (ns : List Node) : Prop :=
  ∀ k a b i1, ns = a ++ b → Nodes.EvAt H M its a (.ok i1) → ∃ res, Nodes.Ev (H k) M i1 b res

theorem steps_live_at (hP : ∀ n, Helpers (M n)) {S : Meaning → Tables} (hS : ∀ n, S (M n) = before (H n) its0 start (M n)) {may : List String} {others : List (String × String)} {target final : String} :
    ∀ {cs : List Command} {i : Nat} {s s' : Names} {st : State} {its : List (String × Item)} {ns : List Node} {ms : List String}, Script.steps may others target final i s cs = .ok (ns, ms, s') →
    (∀ k, Keeps (H k) its0 start s st its) → OneMoment H ns → Unshared H its0 start cs → GoesAt H M its ns → Script.Lives (start.has.lookup ·) S st (withMeaning M ms cs)
  | [], _, _, _, _, _, _, _, h, _, _, _, _ => by
    cases h
    intro b a M' c st' h1
    simp [withMeaning] at h1
  | c :: cs, i, s, s', st, its, ns, ms, h, hk, h1, hq, hg => by
    unfold Script.steps at h
    obtain ⟨⟨n1, m1, s1⟩, h2, h⟩ := bind_ok.1 h
    obtain ⟨⟨n2, m2, s2⟩, h3, h⟩ := bind_ok.1 h
    cases h
    obtain ⟨b1, f1, e1⟩ := step_ok hP h2 (hk m1)
    have here := fun {res} => step_at (M := M) (res := res) h2 hk (h1.sub fun _ => List.mem_append_left _) (hq c (.head _))
    intro b a M' c' st' h4 h5
    cases b with
    | nil =>
      simp only [withMeaning, List.map_cons, List.zip_cons_cons, List.nil_append, List.cons.injEq, Prod.mk.injEq] at h4
      obtain ⟨⟨rfl, rfl⟩, -⟩ := h4
      cases h5
      rw [hS]
      obtain ⟨res, h6⟩ := hg m1 [] _ its rfl .nil
      rcases nodes_append.1 h6 with ⟨i1, h7, -⟩ | ⟨e, h7, -⟩
      · obtain ⟨st1, h8, -⟩ := b1 _ h7; exact ⟨_, h8⟩
      · obtain ⟨e', h8⟩ := e1.1 ⟨_, h7⟩; exact ⟨_, h8⟩
    | cons x b =>
      simp only [withMeaning, List.map_cons, List.zip_cons_cons, List.cons_append, List.cons.injEq] at h4
      obtain ⟨rfl, h4⟩ := h4
      cases h5 with
      | next h6 h7 =>
        rw [hS] at h6
        obtain ⟨i1, h8, h9⟩ := f1 _ h6
        exact steps_live_at hP hS h3 (fun k => h9 _ (hk k)) (h1.sub fun _ => List.mem_append_right _) (fun c h => hq c (.tail _ h))
          (fun k a' b' i2 he h10 => hg k (n1 ++ a') b' i2 (by rw [he, List.append_assoc]) (nodesAt_append (here h8) h10)) b a M' c' st' h4 h7

/-- 題名: 残りのノードにいつも結果かエラーがあるなら、文ごとに違う内容を見つけるスクリプトも、途中のどこまで普通に終わっても、次の文に、許される結果かエラーがある

変数:
* `M` — ノードごとの、関数の意味
* `Z` — 文の意味ごとの、スクリプトの外のテーブルの内容
* `names` — スクリプトのものである名前
* `its` — スクリプトより前のノードの内容
* `start` — スクリプトの前に分かっていること
* `outs` — 残るテーブル
* `cs` — 文
* `ns` — 直したノード
* `ms` — 文ごとの、式を計算するノードの名前 -/
theorem Turned.lives_at (hP : ∀ n, Helpers (M n)) {Z : Meaning → Tables} {names : List String} {ns : List Node} {outs : List (String × String)} {cs : List Command} {ms : List String}
    (h : ∀ N, Turned (Z N) names ns (.script start outs cs ms)) (hi : ∀ n ∈ names, its.lookup n = none) (h1 : OneMoment (fun n => Z (M n)) ns) (hq : Unshared (fun n => Z (M n)) its start cs)
    (hg : GoesAt (fun n => Z (M n)) M its ns) : Script.Lives (start.has.lookup ·) (fun N => before (Z N) its start N) [] (withMeaning M ms cs) := by
  have hr : ∀ k, start.Right (Z (M k)) its := fun k => by cases h (M k) with | script _ h2 => exact h2 its hi | tables _ _ h2 => exact h2 its hi
  have all : ∀ {T}, Turned T names ns (.script start outs cs ms) → start.Right T its → ∃ may others target final s', Script.steps may others target final 0 start cs = .ok (ns, ms, s') ∧
      ∀ {T'}, start.Right T' its → Keeps T' its start start [] its := by
    intro T h hr
    cases h with
    | script h1 _ =>
      obtain ⟨s', a, _⟩ := scriptNodes_steps h1 hr
      exact ⟨_, _, _, _, s', a, fun hr' => (scriptNodes_steps h1 hr').choose_spec.2⟩
    | tables h1 _ _ => exact ⟨_, _, _, _, _, (scriptTables_steps h1 hr).1, fun hr' => (scriptTables_steps h1 hr').2⟩
  obtain ⟨_, _, _, _, _, h2, h3⟩ := all (h (M "")) (hr "")
  exact steps_live_at (H := fun n => Z (M n)) hP (fun _ => rfl) h2 (fun k => h3 (hr k)) h1 hq hg

end Flowtract.GoogleSql.Tree
