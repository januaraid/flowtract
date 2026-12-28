import Flowtract.Translate.Before
import Flowtract.GoogleSql.Tree.Stages

/-!
# Flowtract.Translate.ConvertedAt — the declarations with which the pipeline is converted

While the nodes are read, a statement is converted with the declarations `declsBefore` gives; the pipeline that is delivered is converted once more at the end, node by node. Here: with
which declarations the query of each node is converted there (`stagesConv_at`), as a function of the trees, and that these agree with those of the reading (`convertedBefore_within`).
-/

namespace Flowtract.Translate

open GoogleSql.Tree (Stage Stages Stmt Decls Converted Node)
open GoogleSql.Core (SqlType Views after)

/-- 意味: 渡されたパイプラインの変換で、名前 `x.1` の、処理 `x.2` のノードの後の文から見える宣言。加わるのは、ノードの後に読む名前だけである。更新するノードでは、その後の内容の名前だけ、操作では、
残すテーブルのそれぞれである。 -/
def convertedDecls (D : Decls) (x : String × Stage) : Decls :=
  match x.2 with
  | .single .. | .cached _ => D.addCols x.1 (ownColumns x.1 x.2)
  | .script _ outs => D.grow (outs.map fun o => (o.2, x.2.columnsOf o.2))
  | .update .. => D.addCols (after x.1) (ownColumns x.1 x.2)

/-- 意味: 渡されたパイプラインの変換で、ノードの並び `es` の後の文から見える宣言。`D` は、はじめの宣言。 -/
def convertedBefore (D : Decls) (es : Stages) : Decls := es.foldl convertedDecls D

/-- 意味: スクリプトの処理 `x.2` の残すテーブルの、最後の版の名前が、ノード自身のテーブルでは、その名前 `x.1` のまま、ほかのテーブル `w` では `after w` であること。スクリプトでなければ、何も求めない。 -/
def OutsNamed (x : String × Stage) : Prop := ∀ ns outs, x.2 = .script ns outs → ∀ o ∈ outs, o = (x.1, x.1) ∨ o.1 ≠ x.1 ∧ o.2 = after o.1

/-- 意味: ノードの並び `es` の、ノードと、操作が自分の名前のほかに残すテーブルの、名前のすべて。 -/
def keptNames (es : Stages) : List String := es.flatMap fun x => x.1 :: (x.2.others x.1).map (·.1)

theorem firsts_zip {α : Type} {β : Type} (p : α → Bool) : ∀ (l : List α) (k : List β), k.length = l.length → ((l.zip k).find? (p ·.1)).map (·.1) = l.find? p
  | [], _, _ => rfl
  | a :: l, b :: k, h => by
    rw [List.zip_cons_cons, List.find?_cons, List.find?_cons]
    cases p a with
    | true => rfl
    | false => exact firsts_zip p l k (Nat.succ.inj h)

theorem nodesConv_length {ns : List Node} {D : Decls} {C : GoogleSql.Core.Decls} {vs : Views} {cl} (h : GoogleSql.Tree.nodesConv D C vs ns = .ok cl) : cl.length = ns.length := by
  simpa using congrArg List.length (GoogleSql.Tree.nodesConv_names _ h).1

/-- The columns a statement of a script was converted to are those of its tree. -/
theorem nodesConv_cols : ∀ {ns : List Node} {D : Decls} {C : GoogleSql.Core.Decls} {vs : Views} {cl}, GoogleSql.Tree.nodesConv D C vs ns = .ok cl →
    ∀ x ∈ ns.zip cl, (x.1.stmt.output.map (·.1)).zip x.2.2.cols = outColumns x.1.stmt
  | [], _, _, _, _, _, _, hx => by cases hx
  | n :: ns, D, C, vs, cl, h, x, hx => by
    obtain ⟨-, cols, r, cl', h1, -, -, -, h2⟩ := GoogleSql.Tree.nodesConv_cons h
    have e : (n.stmt.output.map (·.1)).zip (cols.map (·.2)) = outColumns n.stmt := by
      rw [← outColumns_conv h1, ← (GoogleSql.Tree.Stmt.conv_columns h1).1]; exact (List.zip_of_prod rfl rfl).symm
    rcases h2 with ⟨-, h2, rfl⟩ | ⟨-, h2, rfl⟩ <;>
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact e
      · exact nodesConv_cols h2 x hx

theorem tableCols_version {ns : List Node} {D : Decls} {C : GoogleSql.Core.Decls} {vs : Views} {cl v cols} (h : GoogleSql.Tree.nodesConv D C vs ns = .ok cl)
    (hc : GoogleSql.Tree.tableCols ns cl v = .ok cols) : cols = (ns.find? (·.name == v)).elim [] (outColumns ·.stmt) ∧ v ∈ ns.map (·.name) := by
  have hz := firsts_zip (fun x : Node => x.name == v) ns cl (nodesConv_length h)
  unfold GoogleSql.Tree.tableCols at hc
  split at hc
  · rename_i x y hf
    rw [hf] at hz
    have hm := List.mem_of_find?_eq_some hf
    simp only [GoogleSql.Tree.bad_else, Except.ok.injEq] at hc
    obtain ⟨-, rfl⟩ := hc
    refine ⟨?_, List.mem_map.2 ⟨x, (List.of_mem_zip hm).1, by simpa using List.find?_some hf⟩⟩
    rw [← hz]
    exact nodesConv_cols h _ hm
  · cases hc

theorem columnsOf_script (ns : List Node) (outs : List (String × String)) (v : String) : (Stage.script ns outs).columnsOf v = (ns.find? (·.name == v)).elim [] (outColumns ·.stmt) := by
  unfold Stage.columnsOf
  dsimp only
  cases ns.find? (·.name == v) <;> rfl

theorem outsConv_versions {ns : List Node} {D : Decls} {C : GoogleSql.Core.Decls} {vs : Views} {cl} (h : GoogleSql.Tree.nodesConv D C vs ns = .ok cl) (all : List (String × String)) :
    ∀ {outs made}, GoogleSql.Tree.outsConv ns cl outs = .ok made → made.map (·.2) = outs.map (fun o => (o.2, (Stage.script ns all).columnsOf o.2)) ∧
      made.map (fun o => (o.1, o.2.2)) = outs.map (fun o => (o.1, (Stage.script ns all).columnsOf o.2)) ∧ ∀ o ∈ outs, o.2 ∈ ns.map (·.name)
  | [], _, hm => by cases hm; exact ⟨rfl, rfl, nofun⟩
  | (t, v) :: outs, _, hm => by
    simp only [GoogleSql.Tree.outsConv, GoogleSql.Tree.bind_ok, Except.ok.injEq] at hm
    obtain ⟨cols, h1, rest, h2, rfl⟩ := hm
    obtain ⟨a, b, c⟩ := outsConv_versions h all h2
    obtain ⟨e, m⟩ := tableCols_version h h1
    simp only [List.map_cons, a, b, columnsOf_script, e]
    exact ⟨trivial, trivial, List.forall_mem_cons.2 ⟨m, c⟩⟩

theorem segmentConv_own {ns : List Node} {D : Decls} {C : GoogleSql.Core.Decls} {vs : Views} {out : String} {seg cols} (h : GoogleSql.Tree.segmentConv D C vs out ns = .ok (seg, cols)) :
    cols = (ns.find? (·.name == out)).elim [] (outColumns ·.stmt) ∧ out ∈ ns.map (·.name) := by
  simp only [GoogleSql.Tree.segmentConv, GoogleSql.Tree.bind_ok, GoogleSql.Tree.bad_else, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨cl, h1, -, cols', h3, -, rfl⟩ := h
  exact tableCols_version h1 h3

/-- **With which declarations the query of a node is converted**, and that its columns are those of its tree. -/
theorem stagesConv_at : ∀ {es : Stages} {D : Decls} {C : GoogleSql.Core.Decls} {vs : Views} {cs : List Converted}, GoogleSql.Tree.stagesConv D C vs es = .ok cs →
    ∀ (k : Nat) (x : String × Stage) (c : Converted), es[k]? = some x → cs[k]? = some c → ∀ s, (∃ v, x.2 = .single v s) ∨ x.2 = .cached s →
      ∃ cols q, s.conv (convertedBefore D (es.take k)) = .ok (cols, q) ∧ (c.stage = .view q (cols.map (·.2)) ∨ c.stage = .cached q (cols.map (·.2)) ∨ ∃ d, c.stage = .result q d ∧ d.types = cols.map (·.2))
  | [], _, _, _, _, _, k, _, _, hk, _, _, _ => by simp at hk
  | (n, .single v s) :: rest, D, C, vs, cs, h, k, x, c, hk, hc, t, ht => by
    simp only [GoogleSql.Tree.stagesConv, GoogleSql.Tree.bind_ok] at h
    obtain ⟨cl, h1, h⟩ := h
    obtain ⟨-, cols, r, cl', g1, -, -, -, g4⟩ := GoogleSql.Tree.nodesConv_cons h1
    have hz : (s.output.map (·.1)).zip (cols.map (·.2)) = cols := by
      rw [← (GoogleSql.Tree.Stmt.conv_columns g1).1]; exact (List.zip_of_prod rfl rfl).symm
    have hcols : cols = ownColumns n (.single v s) := by rw [ownColumns_single]; exact outColumns_conv g1
    rcases g4 with ⟨-, g4, rfl⟩ | ⟨-, g4, rfl⟩ <;> cases g4 <;> dsimp only at h <;>
    · simp only [hz, GoogleSql.Tree.bad_else, GoogleSql.Tree.bind_ok, Except.ok.injEq] at h
      obtain ⟨-, cs', h', rfl⟩ := h
      cases k with
      | zero =>
        cases hk; cases hc
        have : t = s := by rcases ht with ⟨_, h⟩ | h <;> cases h; rfl
        subst this
        exact ⟨cols, r, g1, by simp⟩
      | succ k =>
        rw [hcols] at h'
        exact stagesConv_at h' k x c hk hc t ht
  | (n, .cached s) :: rest, D, C, vs, cs, h, k, x, c, hk, hc, t, ht => by
    simp only [GoogleSql.Tree.stagesConv, GoogleSql.Tree.bind_ok] at h
    obtain ⟨cl, h1, h⟩ := h
    obtain ⟨-, cols, r, cl', g1, -, -, -, g4⟩ := GoogleSql.Tree.nodesConv_cons h1
    have hz : (s.output.map (·.1)).zip (cols.map (·.2)) = cols := by
      rw [← (GoogleSql.Tree.Stmt.conv_columns g1).1]; exact (List.zip_of_prod rfl rfl).symm
    have hcols : cols = ownColumns n (.cached s) := by rw [ownColumns_cached]; exact outColumns_conv g1
    rcases g4 with ⟨-, g4, rfl⟩ | ⟨e, -⟩
    · cases g4
      dsimp only at h
      simp only [hz, GoogleSql.Tree.bad_else, GoogleSql.Tree.bind_ok, Except.ok.injEq] at h
      obtain ⟨-, cs', h', rfl⟩ := h
      cases k with
      | zero =>
        cases hk; cases hc
        have : t = s := by rcases ht with ⟨_, h⟩ | h <;> cases h; rfl
        subst this
        exact ⟨cols, r, g1, by simp⟩
      | succ k =>
        rw [hcols] at h'
        exact stagesConv_at h' k x c hk hc t ht
    · cases e
  | (n, .script s outs) :: rest, D, C, vs, cs, h, k, x, c, hk, hc, t, ht => by
    simp only [GoogleSql.Tree.stagesConv, GoogleSql.Tree.bind_ok, Except.ok.injEq] at h
    obtain ⟨⟨seg, made⟩, h1, cs', h', rfl⟩ := h
    simp only [GoogleSql.Tree.scriptConv, GoogleSql.Tree.bind_ok, GoogleSql.Tree.bad_else, Except.ok.injEq, Prod.mk.injEq] at h1
    obtain ⟨cl, h1, -, made', h3, -, rfl⟩ := h1
    cases k with
    | zero => cases hk; rcases ht with ⟨_, h⟩ | h <;> cases h
    | succ k =>
      rw [(outsConv_versions h1 outs h3).1] at h'
      exact stagesConv_at h' k x c hk hc t ht
  | (n, .update a u r) :: rest, D, C, vs, cs, h, k, x, c, hk, hc, t, ht => by
    simp only [GoogleSql.Tree.stagesConv, GoogleSql.Tree.bind_ok, GoogleSql.Tree.refuse_else, Except.ok.injEq] at h
    obtain ⟨⟨seg, cols⟩, h1, _, -, -, _, -, cs', h', rfl⟩ := h
    cases k with
    | zero => cases hk; rcases ht with ⟨_, h⟩ | h <;> cases h
    | succ k =>
      have hcols : cols = ownColumns n (.update a u r) := by
        obtain ⟨e, m⟩ := segmentConv_own h1
        rw [e, ownColumns]
        simp only [Stage.isUpdate, Stage.every, GoogleSql.Tree.everyCase, ↓reduceIte, List.append_assoc, List.find?_append]
        cases hf : a.find? (·.name == after n) with
        | some y => rfl
        | none =>
          obtain ⟨y, hy, e⟩ := List.mem_map.1 m
          exact absurd (List.find?_eq_none.1 hf y hy) (by simp [e])
      rw [hcols] at h'
      exact stagesConv_at h' k x c hk hc t ht

/-! ## The two declarations agree -/

/-- What a declared table is read as. -/
def layoutCols (cols : List (String × SqlType)) : GoogleSql.Tree.Layout := ⟨cols.map (·.1), cols.map (·.2), (List.range (cols.map (·.2)).length).map some⟩

theorem addCols_tables (D : Decls) (n : String) (cols : List (String × SqlType)) (m : String) : (D.addCols n cols).tables m = if m = n then some (layoutCols cols) else D.tables m := rfl

theorem grow_tables (c : String → List (String × SqlType)) (m : String) : ∀ (outs : List (String × String)) (D : Decls),
    (D.grow (outs.map fun o => (o.2, c o.2))).tables m = if m ∈ outs.map (·.2) then some (layoutCols (c m)) else D.tables m
  | [], _ => rfl
  | o :: outs, D => by
    show ((D.addCols o.2 (c o.2)).grow (outs.map fun o => (o.2, c o.2))).tables m = _
    rw [grow_tables c m outs, addCols_tables, List.map_cons]
    by_cases h1 : m ∈ outs.map (·.2)
    · rw [ite_eq_left h1, ite_eq_left (.tail _ h1)]
    · rw [ite_eq_right h1]
      by_cases h2 : m = o.2
      · rw [ite_eq_left h2, ite_eq_left (h2 ▸ .head _), h2]
      · rw [ite_eq_right h2, ite_eq_right (by simp only [List.mem_cons, h2, h1, or_self, not_false_eq_true])]

theorem wrote_tables (s : Stage) (m : String) : ∀ (l : List (String × String)) (D : Decls), (∀ o ∈ l, m ≠ o.1) →
    (l.foldl (wrote s) D).tables m = if m ∈ l.map (·.2) then some (layoutCols (s.columnsOf m)) else D.tables m
  | [], _, _ => rfl
  | o :: l, D, h => by
    rw [List.foldl_cons, wrote_tables s m l _ fun o ho => h o (.tail _ ho), List.map_cons]
    show (if _ then _ else ((D.addCols o.1 (s.columnsOf o.2)).addCols o.2 (s.columnsOf o.2)).tables m) = _
    rw [addCols_tables, addCols_tables, ite_eq_right (c := m = o.1) (h o (.head _))]
    by_cases h1 : m ∈ l.map (·.2)
    · rw [ite_eq_left h1, ite_eq_left (.tail _ h1)]
    · rw [ite_eq_right h1]
      by_cases h2 : m = o.2
      · rw [ite_eq_left h2, ite_eq_left (h2 ▸ .head _), h2]
      · rw [ite_eq_right h2, ite_eq_right (by simp only [List.mem_cons, h2, h1, or_self, not_false_eq_true])]

theorem leftDecls_within {D D' : Decls} (h : D.Within D') {x : String × Stage} (ho : OutsNamed x) (hf : ∀ m ∈ x.1 :: (x.2.others x.1).map (·.1), D.tables m = none ∧ ∀ k, m ≠ after k) :
    (convertedDecls D x).Within (leftDecls D' x) := by
  obtain ⟨n, st⟩ := x
  cases st with
  | single v s => exact h.add _ _ _
  | cached s => exact h.add _ _ _
  | update c u r =>
    have key : D.Within (D'.add n ((ownColumns n (.update c u r)).map (·.1)) ((ownColumns n (.update c u r)).map (·.2))) := ⟨fun m l hm => ?_, h.contracts, h.externs, h.models, h.inner⟩
    · exact key.add (after n) _ _
    have hne : m ≠ n := fun e => by rw [e, (hf n (.head _)).1] at hm; cases hm
    show (if m = n then _ else D'.tables m) = _
    rw [ite_eq_right hne]; exact h.tables m l hm
  | script ns outs =>
    have he : ∀ (l : List (String × String)) (E : Decls), (l.foldl (wrote (.script ns outs)) E).externs = E.externs ∧ (l.foldl (wrote (.script ns outs)) E).models = E.models ∧
        (l.foldl (wrote (.script ns outs)) E).inner = E.inner ∧ ∀ f, (l.foldl (wrote (.script ns outs)) E).core.contract? f = E.core.contract? f := by
      intro l
      induction l with
      | nil => exact fun _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩
      | cons o l ih => exact fun E => ih _
    have hg : ∀ (l : List (String × List (String × SqlType))) (E : Decls), (E.grow l).externs = E.externs ∧ (E.grow l).models = E.models ∧ (E.grow l).inner = E.inner ∧
        ∀ f, (E.grow l).core.contract? f = E.core.contract? f := by
      intro l
      induction l with
      | nil => exact fun _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩
      | cons o l ih => exact fun E => ih _
    obtain ⟨a1, a2, a3, a4⟩ := hg (outs.map fun o => (o.2, (Stage.script ns outs).columnsOf o.2)) D
    obtain ⟨b1, b2, b3, b4⟩ := he (outs.filter (·.1 != n)) D'
    refine ⟨fun m l hm => ?_, fun f c hc => (b4 f).trans (h.contracts f c ((a4 f).symm.trans hc)), b1.trans (h.externs.trans a1.symm), b2.trans (h.models.trans a2.symm), b3.trans (h.inner.trans a3.symm)⟩
    have hm : (if m ∈ outs.map (·.2) then some (layoutCols ((Stage.script ns outs).columnsOf m)) else D.tables m) = some l := (grow_tables (Stage.script ns outs).columnsOf m outs D).symm.trans hm
    show (if m = n then some (layoutCols (ownColumns n (.script ns outs))) else ((outs.filter (·.1 != n)).foldl (wrote (.script ns outs)) D').tables m) = some l
    have hown : ownColumns n (.script ns outs) = (Stage.script ns outs).columnsOf n := by rw [columnsOf_script]; rfl
    have hin : ∀ o ∈ outs, o.1 ≠ n → o ∈ outs.filter (·.1 != n) := fun o h1 h2 => List.mem_filter.2 ⟨h1, by simpa using h2⟩
    split at hm
    · rename_i h1
      obtain ⟨o, h2, e⟩ := List.mem_map.1 h1
      rcases ho ns outs rfl o h2 with rfl | ⟨h3, h4⟩
      · cases e
        rw [ite_eq_left rfl, hown]; exact hm
      · have e : m = after o.1 := e.symm.trans h4
        rw [ite_eq_right fun e' => (hf n (.head _)).2 o.1 (e'.symm.trans e), wrote_tables (.script ns outs) m (outs.filter (·.1 != n)) D' fun o' ho' e' => (hf o'.1 (.tail _ (List.mem_map_of_mem ho'))).2 o.1 (e'.symm.trans e),
          ite_eq_left (List.mem_map.2 ⟨o, hin o h2 h3, by assumption⟩)]
        exact hm
    · rename_i h1
      have hne : ∀ w ∈ n :: (outs.filter (·.1 != n)).map (·.1), m ≠ w := fun w hw e => by rw [e, (hf w hw).1] at hm; cases hm
      rw [ite_eq_right (hne n (.head _)), wrote_tables (.script ns outs) m (outs.filter (·.1 != n)) D' fun o' ho' => hne _ (.tail _ (List.mem_map_of_mem ho')), ite_eq_right fun h2 => h1 ?_]
      · exact h.tables m l hm
      · obtain ⟨o, h3, e⟩ := List.mem_map.1 h2
        exact List.mem_map.2 ⟨o, (List.mem_filter.1 h3).1, e⟩

/-- What a node adds to the declarations has its name, or one of `after`. -/
theorem convertedDecls_free {D : Decls} {x : String × Stage} (ho : OutsNamed x) {m : String} (h : D.tables m = none) (hn : m ≠ x.1) (ha : ∀ k, m ≠ after k) : (convertedDecls D x).tables m = none := by
  obtain ⟨n, st⟩ := x
  cases st with
  | single v s => exact (ite_eq_right hn).trans h
  | cached s => exact (ite_eq_right hn).trans h
  | update c u r => exact (ite_eq_right (ha n)).trans h
  | script ns outs =>
    refine (grow_tables (Stage.script ns outs).columnsOf m outs D).trans ((ite_eq_right fun hm => ?_).trans h)
    obtain ⟨o, h2, e⟩ := List.mem_map.1 hm
    rcases ho ns outs rfl o h2 with rfl | ⟨-, h4⟩
    · exact hn e.symm
    · exact ha o.1 (e.symm.trans h4)

/-- **Both declarations agree**: what the pipeline is converted with is there, with the same columns, in what the statements were read with. -/
theorem convertedBefore_within : ∀ (es : Stages) {D D' : Decls}, D.Within D' → (es.map (·.1)).Nodup → (∀ x ∈ es, OutsNamed x) → (∀ x ∈ es, ∀ w ∈ (x.2.others x.1).map (·.1), ∀ y ∈ es, y.1 ≠ w) →
    (∀ m ∈ keptNames es, D.tables m = none ∧ ∀ k, m ≠ after k) → (convertedBefore D es).Within (declsBefore D' es)
  | [], _, _, h, _, _, _, _ => h
  | x :: es, D, D', h, hn, ho, hw, hf => by
    have hn' := List.nodup_cons.1 hn
    have hx : ∀ m ∈ x.1 :: (x.2.others x.1).map (·.1), m ∈ keptNames (x :: es) := fun m hm => List.mem_flatMap.2 ⟨x, .head _, hm⟩
    refine convertedBefore_within es (leftDecls_within h (ho x (.head _)) fun m hm => hf m (hx m hm)) hn'.2 (fun y hy => ho y (.tail _ hy)) (fun y hy w hw' z hz => hw y (.tail _ hy) w hw' z (.tail _ hz)) fun m hm => ?_
    obtain ⟨y, hy, hm'⟩ := List.mem_flatMap.1 hm
    obtain ⟨h1, h2⟩ := hf m (List.mem_flatMap.2 ⟨y, .tail _ hy, hm'⟩)
    refine ⟨convertedDecls_free (ho x (.head _)) h1 ?_ h2, h2⟩
    rcases List.mem_cons.1 hm' with rfl | hm'
    · exact fun e => hn'.1 (List.mem_map.2 ⟨y, hy, e⟩)
    · exact fun e => hw y (.tail _ hy) m hm' x (.head _) e.symm

end Flowtract.Translate
