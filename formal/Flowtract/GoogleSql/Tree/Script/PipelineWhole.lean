import Flowtract.GoogleSql.Tree.Script.ReferenceConverted
import Flowtract.GoogleSql.Tree.Reads

/-!
# Flowtract.GoogleSql.Tree.Script.PipelineWhole — every statement of a converted pipeline has a meaning in every part, wherever a run gets to it

`Stmt.whole` speaks of one statement over tables that are full. Here the tables are those a run finds: the inputs, and what the nodes before have left.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Err Value Closure SqlType RunWorld)

/-- **No outcome of a part is missing.** `E` are the functions of outside, which the way of writing a statement anew depends on (`Stmt.plain`).

意味: 問い合わせ文 `s` を変換が読む形に書き直したものは、`s` とちょうど同じ結果を許し、どの部分の書き方にも、使うどの関数にも意味があること。関数の意味は `M`、テーブルの内容は `T`。 -/
structure Stmt.Whole (E : List Extern) (M : Meaning) (T : Tables) (s : Stmt) : Prop where
  same : ∀ res, Stmt.Ev M T s res ↔ Stmt.Ev M T (s.plain E) res
  calls : (s.plain E).scan.Meets (.answered M T)
  parts : (s.plain E).Fits M T

variable {D D0 : Decls} {T : Tables} {M : Meaning}

theorem Stmt.ev_width {s : Stmt} {cols : List (String × SqlType)} {q : Core.Rel} (h : s.conv D = .ok (cols, q)) {t} (hr : Stmt.Ev M T s (.ok t)) : ∀ r ∈ t, r.length = (cols.map (·.2)).length := by
  have hl : (cols.map (·.2)).length = s.output.length := by
    replace h := Stmt.conv_ok h
    simp only [Stmt.convPlain, bind_ok] at h
    obtain ⟨P, _, ts, h2, ps, _, h⟩ := h
    generalize (if ps = List.range P.cols.length then P.rel else Core.Rel.project (ps.map .col) P.rel) = q' at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      simp [← (mapM_ok h2).length, Stmt.plain]
    · simp at h
  cases hr with
  | rows _ h2 h3 =>
    intro r hr
    obtain ⟨j, hj⟩ := List.getElem?_of_mem (h3.mem_iff.1 hr)
    obtain ⟨a, _, h4⟩ := Core.Each.get (Each.flip (mapM_some.1 h2)) hj
    rw [vals_length h4, hl, List.length_map]

/-- The second statement of a node with a condition. -/
theorem Node.gated_keeps {C : Core.Decls} {vs : Core.Views} {x : Node} {ts : List SqlType} (h : x.gated D C vs ts = true) {g : Core.Gate} (hg : x.gate = some g) {b : String} (hb : g.before = some b) :
    ∃ cols q, (x.stmt.keeps b).conv D = .ok (cols, q) ∧ cols.map (·.2) = ts := by
  unfold Node.gated at h
  rw [hg] at h
  simp only [Option.all_some, Bool.and_eq_true, hb] at h
  have h := h.2.2
  split at h
  · rename_i cols m e; exact ⟨cols, _, e, (of_decide_eq_true h).2⟩
  · cases h

theorem Ran.width {its : List (String × Item)} {C : Core.Decls} {vs : Core.Views} {x : Node} {cols : List (String × SqlType)} {q : Core.Rel} (h : x.stmt.conv D = .ok (cols, q))
    (hg : x.gated D C vs (cols.map (·.2)) = true) {rows} (hr : Ran T M its x.gate x.stmt (.ok rows)) : ∀ r ∈ rows, r.length = (cols.map (·.2)).length := by
  have one : ∀ {s' : Stmt} {cols' q'}, s'.conv D = .ok (cols', q') → Written T M its s' (.ok rows) → ∀ r ∈ rows, r.length = (cols'.map (·.2)).length := by
    rintro s' cols' q' h' ⟨res, h1, h2⟩
    cases res with
    | error e => cases h2
    | ok l => exact written_length (Stmt.ev_width h' h1) h2.symm
  unfold Ran at hr
  split at hr
  · exact one h hr
  · rename_i g e
    obtain ⟨res, _, hr⟩ := hr
    split at hr
    · cases hr
    · rcases hr with ⟨_, hr⟩ | ⟨_, hr⟩
      · exact one h hr
      · split at hr
        · rename_i b hb
          obtain ⟨cols', q', h1, h2⟩ := Node.gated_keeps hg e hb
          rw [← h2]; exact one h1 hr
        · cases hr; exact nofun

/-- What a statement reads later is full, whatever of its outcomes a view has. -/
theorem tables_full {n : String} {ns : List String} {ts : List SqlType} {T T' : Tables} (hT : TablesFull D T) (ho : ∀ m, m ≠ n → ∀ r, T' m r ↔ T m r) (hr : ∃ r, T' n r)
    (hn : ∀ t, T' n (.ok t) → ∃ rows : List (List Value), t = rows.map store ∧ ∀ r ∈ rows, r.length = ts.length) : TablesFull (D.add n ns ts) T' := by
  intro m l hl
  simp only [Decls.add] at hl
  split at hl
  · rename_i e; subst e; cases hl
    refine ⟨hr, fun t ht r hr i p hp => ?_⟩
    obtain ⟨rows, rfl, h2⟩ := hn t ht
    obtain ⟨r, hr', rfl⟩ := List.mem_map.1 hr
    have hi : i < ts.length := by
      obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.1 hp
      simpa using hi
    exact ⟨_, List.getElem?_eq_getElem (h2 r hr' ▸ hi)⟩
  · rename_i e
    obtain ⟨⟨res, h1⟩, h2⟩ := hT m l hl
    exact ⟨⟨res, (ho m e res).2 h1⟩, fun t ht => h2 t ((ho m e _).1 ht)⟩

/-- 意味: パイプラインのノード `x` の文と、`x` の条件が閉じているときに代わりに読む文に、`Stmt.Whole` が成り立つこと。 -/
def Node.Whole (E : List Extern) (M : Meaning) (T : Tables) (x : Node) : Prop :=
  x.stmt.Whole E M T ∧ ∀ g b, x.gate = some g → g.before = some b → (x.stmt.keeps b).Whole E M T

variable {E : RunWorld} {H : String → Tables}

theorem Regular.moved {w : Core.World} (h : Regular D0 w) (hD : D.externs = D0.externs ∧ D.models = D0.models ∧ D.contracts = D0.contracts) : Regular D w := by
  obtain ⟨t, e, c, m⟩ := D
  obtain ⟨t', e', c', m'⟩ := D0
  obtain ⟨rfl, rfl, rfl⟩ := hD
  exact ⟨h.known, h.width⟩

theorem Node.whole_of {w : Core.World} {node : String} (hE : Regular D0 w) (hN : Silent (meaning D0 w node)) (hD : D.externs = D0.externs ∧ D.models = D0.models ∧ D.contracts = D0.contracts) (hT : TablesFull D T) {x : Node}
    {cols : List (String × SqlType)} {q : Core.Rel} {C : Core.Decls} {vs : Core.Views} (h2 : x.stmt.conv D = .ok (cols, q)) (hg : x.gated D C vs (cols.map (·.2)) = true) : x.Whole D0.externs (meaning D0 w node) T := by
  have hr := hE.moved hD
  rw [← meaning_externs (D := D) ⟨hD.1, hD.2.1⟩] at hN ⊢
  rw [← hD.1]
  refine ⟨?_, fun g b h3 h4 => ?_⟩
  · obtain ⟨a, b, c⟩ := Stmt.whole hr hN hT h2; exact ⟨c, a, b⟩
  · obtain ⟨cols', q', h5, _⟩ := Node.gated_keeps hg h3 h4
    obtain ⟨a, b, c⟩ := Stmt.whole hr hN hT h5; exact ⟨c, a, b⟩

/-- **What a run has left is full where the conversion of the rest knows it.** -/
theorem Nodes.full (hE : ∀ n, Regular D0 (E.at n)) (hN : ∀ n, Silent (meaning D0 (E.at n) n)) {rest : List Node} :
    ∀ (before : List Node) {D : Decls} {C : Core.Decls} {vs : Core.Views} {cl : Closure} {its its' : List (String × Item)},
    nodesConv D C vs (before ++ rest) = .ok cl → (D.externs = D0.externs ∧ D.models = D0.models ∧ D.contracts = D0.contracts) →
    (∀ n, TablesFull D (seen (H n) (meaning D0 (E.at n) n) its)) → Nodes.EvAt H (fun n => meaning D0 (E.at n) n) its before (.ok its') →
    ∃ D' C' vs' cl', nodesConv D' C' vs' rest = .ok cl' ∧ (D'.externs = D0.externs ∧ D'.models = D0.models ∧ D'.contracts = D0.contracts) ∧ ∀ n, TablesFull D' (seen (H n) (meaning D0 (E.at n) n) its')
  | [], D, C, vs, cl, _, _, h, hD, hT, hr => by cases hr; exact ⟨D, C, vs, cl, h, hD, hT⟩
  | ⟨name, isView, s, g⟩ :: before, D, C, vs, cl, its, its', h, hD, hT, hr => by
    obtain ⟨-, cols, q, cl', h2, -, -, hg, h⟩ := nodesConv_cons h
    have other : ∀ (i : Item) (T : Tables) (M : Meaning) m, m ≠ name → ∀ r, seen T M ((name, i) :: its) m r ↔ seen T M its m r := fun i T M m e r => by
      conv => lhs; unfold seen
      rw [ite_eq_right e]
    cases hr with
    | view hr =>
      rcases h with ⟨_, h5, -⟩ | ⟨hv, _⟩
      · refine Nodes.full hE hN before h5 hD (fun n => tables_full (hT n) (other _ _ _) ?_ ?_) hr
        · obtain ⟨c, a, b⟩ := (Node.whole_of (hE n) (hN n) hD (hT n) (x := ⟨name, true, s, none⟩) h2 hg).1
          obtain ⟨res, h6⟩ := Stmt.outcome a b
          exact ⟨_, by unfold seen; rw [ite_eq_left rfl]; exact ⟨res, (c res).2 h6, rfl⟩⟩
        · intro t ht
          unfold seen at ht
          rw [ite_eq_left rfl] at ht
          obtain ⟨res, h6, h7⟩ := ht
          cases res with
          | error e => cases h7
          | ok l => cases h7; exact ⟨l, rfl, Stmt.ev_width h2 h6⟩
      · cases hv
    | table h6 hr =>
      rcases h with ⟨hv, _⟩ | ⟨_, h5, -⟩
      · cases hv
      · refine Nodes.full hE hN before h5 hD (fun n => tables_full (hT n) (other _ _ _) ⟨_, by unfold seen; rw [ite_eq_left rfl]⟩ ?_) hr
        intro t ht
        unfold seen at ht
        rw [ite_eq_left rfl] at ht
        cases ht
        exact ⟨_, rfl, Ran.width (x := ⟨name, false, s, g⟩) h2 hg h6⟩

/-- **Wherever a run of a converted pipeline gets to a node, no outcome of a part of its statement is missing.**

題名: 変換が受け付けたパイプラインでは、実行がどのノードに達しても、そのノードの文のどの部分にも、使うどの関数にも、そこで読める内容の上での意味がある

変数:
* `D` — 変換が使う宣言
* `before`、`x`、`after` — 依存の順に並べたノードのうち、あるノード `x` と、その前のものと後のもの
* `target` — 対象のノードの名前
* `cl` — 変換した閉包
* `H` — それぞれの文が見つける、外部の入力テーブルの内容
* `E` — 環境と、外部の処理の答え
* `its` — `x` の前のノードが残したもの
* `n` — `x` を計算するノード。`x` がビューなら、それを読むノードのこともある -/
theorem Pipeline.whole {before after : List Node} {x : Node} {target : String} {cl : Closure} (h : Pipeline.conv D (before ++ x :: after) target = .ok cl)
    (hE : ∀ n, Regular D (E.at n)) (hN : ∀ n, Silent (meaning D (E.at n) n)) (hT : ∀ n, TablesFull D (H n)) {its : List (String × Item)}
    (hr : Nodes.EvAt H (fun n => meaning D (E.at n) n) [] before (.ok its)) (n : String) :
    x.Whole D.externs (meaning D (E.at n) n) (seen (H n) (meaning D (E.at n) n) its) := by
  unfold Pipeline.conv at h
  split at h
  · rw [bind_ok] at h; obtain ⟨_, h, -⟩ := h; simp at h
  · simp only [refuse_else] at h
    obtain ⟨D', _, _, _, h1, hD, hT⟩ := Nodes.full hE hN before h.2 ⟨rfl, rfl, rfl⟩
      (fun n => show TablesFull D (seen (H n) _ []) by rw [show seen (H n) (meaning D (E.at n) n) [] = H n from funext fun _ => funext fun _ => by unfold seen; rfl]; exact hT n) hr
    obtain ⟨-, cols, q, -, h2, -, -, hg, -⟩ := nodesConv_cons h1
    exact Node.whole_of (hE n) (hN n) hD (hT n) h2 hg

end Flowtract.GoogleSql.Tree
