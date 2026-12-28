import Flowtract.GoogleSql.Tree.Progress
import Flowtract.GoogleSql.Tree.PipelineSim

/-!
# Flowtract.GoogleSql.Tree.PipelineRun — a converted pipeline has a run

`Pipeline.preserved` speaks about every run the meaning of the trees permits. `Pipeline.run` shows that
there is one. Together: what the conversion accepts has a meaning, and what is established about its
conversion holds of all of it.

The answers of table functions have the columns their contracts state (`Regular.width`). A conforming
world has them for every well-typed call; what it answers to a call with wrong types is free. That this
is no restriction is `World.fitted`: a conforming world stays one, and no answer to a well-typed call changes,
when the answers of another width are replaced by an error.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Each World RunWorld Site Callee Row Err Value Contract Table Closure SqlType Args)

/-! ## The answers of table functions -/

/-- 意味: どの契約の相手の、成功した答えも、契約の列の数を持つ行だけから成ること。 -/
def Widths (w : World) (cs : List Contract) : Prop :=
  ∀ c ∈ cs, ∀ s a t, w.ext s c.callee a = .ok t → ∀ r ∈ t, r.length = c.form.output.length

open Classical in
/-- 意味: 契約と列の数が違う答えを、外部の処理のエラーに置き換えた世界。 -/
noncomputable def fitted (w : World) (cs : List Contract) : World :=
  { w with ext := fun s f a => match w.ext s f a with
      | .ok t => if ∀ c ∈ cs, c.callee = f → ∀ r ∈ t, r.length = c.form.output.length then .ok t else .error .external
      | .error e => .error e }

variable {w : World} {cs : List Contract}

theorem eq_of_callee {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | x :: l, h, a, b, ha, hb, e => by
    simp only [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd (List.mem_map.2 ⟨b, hb', e.symm⟩) h.1
    · exact absurd (List.mem_map.2 ⟨a, ha', e⟩) h.1
    · exact eq_of_callee h.2 ha' hb' e

/-- 題名: 契約に従う世界で、型の合う呼び出しの答えは、列の数の違う答えをエラーに置き換えても変わらない -/
theorem fitted_typed (hn : (cs.map (·.callee)).Nodup) (hw : w.Conforms cs) {c : Contract} (hc : c ∈ cs) (s : Site) {a : Args} (ha : c.TypedArgs a) :
    (fitted w cs).ext s c.callee a = w.ext s c.callee a := by
  have hp := (hw c hc).permits s a ha
  simp only [fitted]
  split
  · rename_i t ht
    rw [ht] at hp
    rw [ite_eq_left, ht]
    intro c' hc' e r hr
    obtain rfl : c' = c := eq_of_callee hn hc' hc e
    exact Row.Typed.length (hp.1.1 r hr)
  · rename_i e he; exact he.symm

/-- 題名: 列の数の違う答えを失敗に置き換えても、世界は契約に従ったままである -/
theorem fitted_conforms (hn : (cs.map (·.callee)).Nodup) (hw : w.Conforms cs) : (fitted w cs).Conforms cs := fun c hc => by
  constructor
  · intro s a ha; rw [fitted_typed hn hw hc s ha]; exact (hw c hc).permits s a ha
  · intro k hk s s' a b t u hs ha hb hab ht hu
    rw [fitted_typed hn hw hc s ha] at ht
    rw [fitted_typed hn hw hc s' hb] at hu
    exact (hw c hc).same k hk s s' a b t u hs ha hb hab ht hu
  · exact (hw c hc).known

theorem fitted_widths : Widths (fitted w cs) cs := by
  intro c hc s a t h r hr
  simp only [fitted] at h
  split at h
  · split at h
    · rename_i h1; cases h; exact h1 c hc rfl r hr
    · cases h
  · cases h

/-! ## One statement -/

theorem write_length : ∀ {r r' : Row} {ts : List SqlType}, Core.Datum.writeFields r ts = some r' → r'.length = r.length
  | [], _, _, h => by unfold Core.Datum.writeFields at h; cases h; rfl
  | none :: _, _, [], h | some _ :: _, _, [], h => by unfold Core.Datum.writeFields at h; cases h; rfl
  | none :: r, _, t :: ts, h => by
    unfold Core.Datum.writeFields at h
    obtain ⟨r', h1, rfl⟩ := Option.map_eq_some_iff.1 h
    exact congrArg (· + 1) (write_length h1)
  | some _ :: r, _, t :: ts, h => by
    unfold Core.Datum.writeFields at h
    split at h
    · cases h; exact congrArg (· + 1) (write_length (by assumption))
    · cases h

theorem give_length {r r' : Row} : ∀ {d : Core.Delivery}, r.give d = some r' → r'.length = r.length
  | ⟨_, false, _⟩, h => write_length h
  | ⟨_, true, _⟩, h => by rw [Core.Row.give_asRead h]

variable {D D0 : Decls} {node : String} {T : Tables}

/-- **Every converted statement has an outcome**, and its rows have the columns of the conversion. -/
theorem Stmt.run (hw : Regular D w) (hT : TablesRun D T) {s : Stmt} {cols : List (String × SqlType)} {q : Core.Rel} (h : s.conv D = .ok (cols, q)) :
    ∃ res, Stmt.Ev (meaning D w node) T s res ∧ ∀ t, res = .ok t → ∀ r ∈ t, r.length = (cols.map (·.2)).length := by
  replace h : (s.plain D.externs).convPlain D = .ok (cols, q) := Stmt.conv_ok h
  simp only [fun res => Stmt.plain_ev (D := D) (w := w) (node := node) (tables := T) (s := s) (res := res)]
  generalize s.plain D.externs = s at h ⊢
  simp only [Stmt.convPlain, bind_ok] at h
  obtain ⟨P, h1, ts, h2, ps, h3, h⟩ := h
  generalize (if ps = List.range P.cols.length then P.rel else Core.Rel.project (ps.map .col) P.rel) = q' at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨res, h4, h5⟩ := Scan.run (node := node) hw (x := .mk T []) (W := []) ⟨hT, trivial⟩ (O := {}) (o := .empty) ⟨[], Sees.empty _ _⟩ s.scan h1
    cases res with
    | error e => exact ⟨_, .err h4, nofun⟩
    | ok l =>
      rw [conv_cols h1] at h3
      obtain ⟨vs, h6, h7⟩ := rows_vals (ids := s.output.map (·.2.id)) (l := l) fun r hr => vals_some fun i hi => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hi
        obtain ⟨j, hj⟩ := List.getElem?_of_mem hc
        obtain ⟨k, _, h8⟩ := Each.get (mapM_ok h3) hj
        exact (h5 l rfl r hr).place h8
      refine ⟨_, .rows h4 h6 (.refl _), ?_⟩
      rintro _ ⟨⟩ r hr
      rw [h7 r hr]
      simp [← (mapM_ok h2).length]
  · simp at h

/-! ## The nodes one after the other -/

/-- What a statement reads later: a value at every place of a table that was written, or of a view. -/
theorem tables_add {n : String} {ns : List String} {ts : List SqlType} {T T' : Tables} (hT : TablesRun D T) (ho : ∀ m, m ≠ n → ∀ r, T m r → T' m r)
    (hn : ∃ res : Except Err (List (List Value)), T' n (res.map (·.map store)) ∧ ∀ t, res = .ok t → ∀ r ∈ t, r.length = ts.length) :
    TablesRun (D.add n ns ts) T' := by
  intro m l hl
  simp only [Decls.add] at hl
  split at hl
  · rename_i e; subst e; cases hl
    obtain ⟨res, h1, h2⟩ := hn
    refine ⟨_, h1, ?_⟩
    cases res with
    | error e => exact nofun
    | ok t =>
      rintro _ ⟨⟩ r hr i p hp
      obtain ⟨r, hr', rfl⟩ := List.mem_map.1 hr
      have hi : i < ts.length := by
        obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.1 hp
        simpa using hi
      exact ⟨_, List.getElem?_eq_getElem (h2 t rfl r hr' ▸ hi)⟩
  · rename_i e
    obtain ⟨res, h1, h2⟩ := hT m l hl
    exact ⟨res, ho m e res h1, h2⟩

/-- What a statement writes has the columns of the conversion. -/
theorem written_length {s : Stmt} {k : Nat} {t : List (List Value)} {rows : List (List Value)} (h : ∀ r ∈ t, r.length = k) (hw : s.written t = .ok rows) :
    ∀ r ∈ rows, r.length = k := by
  unfold Stmt.written at hw
  split at hw
  · rename_i rs h8
    cases hw
    intro r hr
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hr
    obtain ⟨r0, h9, h10⟩ := Each.get (Each.flip (mapM_some.1 h8)) hj
    rw [give_length h10]; exact h r0 (List.mem_of_getElem? h9)
  · cases hw

/-- What a flag reads, and whether the version before is there, does not hang on the statement: a node with a condition has an outcome where every
converted statement has one. -/
theorem Stmt.ran {M : Meaning} {its : List (String × Item)} {C : Core.Decls} {vs : Core.Views} {n : String} {s : Stmt} {g : Option Core.Gate} {ts : List SqlType}
    (hT : TablesRun D (seen T M its)) (hg : Node.gated D C vs ⟨n, false, s, g⟩ ts = true)
    (hs : ∀ (s' : Stmt) (cols : List (String × SqlType)) (q : Core.Rel), s'.conv D = .ok (cols, q) →
      ∃ res, Stmt.Ev M (seen T M its) s' res ∧ ∀ t, res = .ok t → ∀ r ∈ t, r.length = (cols.map (·.2)).length) :
    ∀ {cols : List (String × SqlType)} {q : Core.Rel}, s.conv D = .ok (cols, q) → cols.map (·.2) = ts →
      ∃ out, Ran T M its g s out ∧ ∀ t, out = .ok t → ∀ r ∈ t, r.length = ts.length := by
  intro cols q h ht
  have one : ∀ (s' : Stmt) (cols : List (String × SqlType)) (q : Core.Rel), s'.conv D = .ok (cols, q) → cols.map (·.2) = ts →
      ∃ out, Written T M its s' out ∧ ∀ t, out = .ok t → ∀ r ∈ t, r.length = ts.length := by
    rintro s' cols q h rfl
    obtain ⟨res, h1, h2⟩ := hs s' cols q h
    refine ⟨_, ⟨res, h1, rfl⟩, fun t e => ?_⟩
    cases res with
    | error e' => cases e
    | ok l => exact written_length (h2 l rfl) e
  cases g with
  | none => exact one s cols q h ht
  | some g =>
    simp only [Node.gated, Option.all_some, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨-, g3⟩, g4⟩ := hg
    obtain ⟨lay, h4, -⟩ := Option.map_eq_some_iff.1 g3
    obtain ⟨res, k1, -⟩ := hT g.flag lay h4
    cases res with
    | error e => exact ⟨.error e, ⟨_, k1, rfl⟩, nofun⟩
    | ok l =>
      by_cases ho : Opened l
      · obtain ⟨out, h1, h2⟩ := one s cols q h ht
        exact ⟨out, ⟨_, k1, .inl ⟨ho, h1⟩⟩, h2⟩
      · cases hb : g.before with
        | none => exact ⟨.ok [], ⟨_, k1, .inr ⟨ho, by rw [hb]⟩⟩, by rintro _ ⟨⟩; simp⟩
        | some b =>
          rw [hb] at g4
          simp only [Option.all_some, Bool.and_eq_true] at g4
          have g4 := g4.2
          split at g4
          · rename_i cols' m b5
            obtain ⟨-, b6⟩ := of_decide_eq_true g4
            obtain ⟨out, h1, h2⟩ := one _ cols' _ b5 b6
            exact ⟨out, ⟨_, k1, .inr ⟨ho, by rw [hb]; exact h1⟩⟩, h2⟩
          · cases g4

variable {E : RunWorld}

theorem Nodes.run (hE : ∀ n, Regular D0 (E.at n)) : ∀ (nodes : List Node) {D : Decls} {C : Core.Decls} {vs : Core.Views} {cl : Closure} {its : List (String × Item)},
    nodesConv D C vs nodes = .ok cl → (D.externs = D0.externs ∧ D.models = D0.models ∧ D.contracts = D0.contracts) →
    (∀ n, TablesRun D (seen T (meaning D0 (E.at n) n) its)) → (∀ m, its.lookup m ≠ none → ∀ n, ∃ r, Content T (meaning D0 (E.at n) n) its m r) →
    ∃ res, Nodes.Ev T (fun n => meaning D0 (E.at n) n) its nodes res ∧
      ∀ its', res = .ok its' → ∀ m, its'.lookup m ≠ none → ∀ n, ∃ r, Content T (meaning D0 (E.at n) n) its' m r
  | [], _, _, _, _, its, _, _, _, hc => ⟨_, .nil, by rintro _ ⟨⟩; exact hc⟩
  | ⟨name, isView, s, g⟩ :: rest, D, C, vs, cl, its, h, hD, hT, hc => by
    obtain ⟨-, cols, q, cl', h2, -, -, hg, h⟩ := nodesConv_cons h
    have hr : ∀ n, Regular D (E.at n) := fun n => by
      obtain ⟨t, e, c, m⟩ := D
      obtain ⟨t', e', c', m'⟩ := D0
      obtain ⟨rfl, rfl, rfl⟩ := hD
      exact ⟨(hE n).known, (hE n).width⟩
    have hs : ∀ n, ∃ res, Stmt.Ev (meaning D0 (E.at n) n) (seen T (meaning D0 (E.at n) n) its) s res ∧
        ∀ t, res = .ok t → ∀ r ∈ t, r.length = (cols.map (·.2)).length := fun n => by
      rw [← meaning_externs (D := D) ⟨hD.1, hD.2.1⟩]
      have := hT n
      rw [← meaning_externs (D := D) ⟨hD.1, hD.2.1⟩] at this
      exact Stmt.run (hr n) this h2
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
    · obtain rfl := Node.gated_view hg
      obtain ⟨res, h6, h7⟩ := Nodes.run hE rest (its := (name, .view s) :: its) h5 hD
        (fun n => tables_add (hT n) (hold _ _) (by
          obtain ⟨res, h6, h7⟩ := hs n
          exact ⟨res, by unfold seen; rw [ite_eq_left rfl]; exact ⟨res, h6, rfl⟩, h7⟩))
        (hcold _ fun n => by
          obtain ⟨res, h6, -⟩ := hs n
          exact ⟨_, by unfold Content; rw [ite_eq_left rfl]; exact ⟨res, Stmt.ev_read.2 h6, rfl⟩⟩)
      exact ⟨res, .view h6, h7⟩
    · obtain ⟨res, h6, h7⟩ := Stmt.ran (hT name) hg (fun s' cols' q' h => by
        rw [← meaning_externs (D := D) ⟨hD.1, hD.2.1⟩]
        have := hT name
        rw [← meaning_externs (D := D) ⟨hD.1, hD.2.1⟩] at this
        exact Stmt.run (hr name) this (cols := cols') h) h2 rfl
      cases res with
      | error e => exact ⟨_, .fail h6, nofun⟩
      | ok rows =>
        have hl := h7 rows rfl
        obtain ⟨res', h8, h9⟩ := Nodes.run hE rest (its := (name, .table rows) :: its) h5 hD
          (fun n => tables_add (hT n) (hold _ _) ⟨.ok rows, by unfold seen; rw [ite_eq_left rfl]; rfl, by rintro _ ⟨⟩; exact hl⟩)
          (hcold _ fun n => ⟨.ok rows, by unfold Content; rw [ite_eq_left rfl]⟩)
        exact ⟨res', .table h6 h8, h9⟩

/-- **A converted pipeline has a run**: an outcome of the target, rows or an error.

題名: 変換が受け付けたパイプラインには、解析木の意味で許される実行が必ずある

意味: 変換が受け付けたどのパイプラインにも、解析木の意味（`Pipeline.Ev`）で許される、対象の内容かエラーが、少なくとも 1 つある。したがって
`Pipeline.preserved` は、空虚には成り立たない。

述べていないこと: エラーの無い実行が存在すること。

変数:
* `D` — 変換が使う宣言
* `nodes` — 依存の順に並べた、ノードの解析木
* `target` — 対象のノードの名前
* `cl` — 変換した閉包
* `T` — 外部の入力テーブルの内容
* `E` — 日付と、外部の処理の答え -/
theorem Pipeline.run {nodes : List Node} {target : String} {cl : Closure} (h : Pipeline.conv D nodes target = .ok cl)
    (hE : ∀ n, Regular D (E.at n)) (hT : TablesRun D T) : ∃ res, Pipeline.Ev T (fun n => meaning D (E.at n) n) nodes target res := by
  unfold Pipeline.conv at h
  split at h
  · rw [bind_ok] at h; obtain ⟨_, h, -⟩ := h; simp at h
  · rename_i x hx
    simp only [refuse_else] at h
    obtain ⟨-, h⟩ := h
    obtain rfl : x.name = target := by simpa using List.find?_some hx
    obtain ⟨-, -, n3⟩ := nodesConv_names _ h
    obtain ⟨res, h1, h2⟩ := Nodes.run (T := T) (its := []) hE nodes h ⟨rfl, rfl, rfl⟩ (fun _ => hT) (fun _ hm => absurd rfl hm)
    cases res with
    | error e => exact ⟨_, .fail h1⟩
    | ok its' =>
      have := (Nodes.Ev.items h1).2 n3 x (List.mem_of_find?_eq_some hx)
      obtain ⟨r, h3⟩ := h2 its' rfl x.name (by
        intro e
        cases hb : x.isView <;> simp_all) x.name
      exact ⟨r, .content h1 h3⟩

end Flowtract.GoogleSql.Tree
