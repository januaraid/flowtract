import Flowtract.GoogleSql.Tree.Script.Fit

/-!
# Flowtract.GoogleSql.Tree.Script.Runs — a whole pipeline of statements, and its nodes

`script_nodes` compares one script with its nodes. Here the comparison is made for a pipeline: a list of queries and scripts, run one
after the other, where a later one reads of a script only the table it leaves. `Works.Ev` says what such a run permits without the
nodes a script was turned into; `works_nodes` says that the nodes permit the same.

What makes the parts fit together is that no statement reads a name that belongs to the inside of another script (`NodeWork.Apart`).
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err SqlType Row)

/-! ## The meaning -/

/-- 意味: パイプラインの 1 つのノードが、1 つの場合に実行するもの。
* `query` — 渡された木のままの問い合わせの並び `ns`。テーブルと論理ビューでは 1 つ、マテリアライズドビューでは、作成と更新の計算と、読む文に見える
  問い合わせの 2 つ。
* `script` — 文の並び `cs`。`start` は、文の前に分かっている名前、`target` は、文の中での対象の名前、`final` は、後のノードが読む、対象の
  その後の内容の名前。`ms` は、文ごとの、使う関数の意味を決める名前。 -/
inductive Work where
  | query (ns : List Node)
  | script (start : Names) (target final : String) (cs : List Command) (ms : List String)

/-- **A run of queries and scripts, said on the statements.** No node that a script was turned into occurs here.

意味: 問い合わせとスクリプトを、順に実行した結果として許されるもの。スクリプトは、それより前の内容の上で、文を順に実行する（`Script.Ev`）。後の
ものが読めるのは、スクリプトが成功した後の対象の内容だけである。対象のテーブルが残らないスクリプトは、翻訳が断る。 -/
inductive Works.Ev (T : Tables) (M : String → Meaning) : List (String × Item) → List Work → Except Err (List (String × Item)) → Prop
  | nil {its} : Works.Ev T M its [] (.ok its)
  | query {its ns its' rest res} : Nodes.Ev T M its ns (.ok its') → Works.Ev T M its' rest res → Works.Ev T M its (.query ns :: rest) res
  | queryErr {its ns rest e} : Nodes.Ev T M its ns (.error e) → Works.Ev T M its (.query ns :: rest) (.error e)
  | script {its start target final cs ms st rows rest res} :
      Script.Ev (start.has.lookup ·) (before T its start) [] (withMeaning M ms cs) (st, none) → st.lookup target = some (some rows) →
      Works.Ev T M ((final, .table rows) :: its) rest res → Works.Ev T M its (.script start target final cs ms :: rest) res
  | scriptErr {its start target final cs ms st e rest} :
      Script.Ev (start.has.lookup ·) (before T its start) [] (withMeaning M ms cs) (st, some e) →
      Works.Ev T M its (.script start target final cs ms :: rest) (.error e)

/-- 意味: 問い合わせとスクリプトを順に実行した後の、`target` の行か、エラーとして許されるもの。 -/
inductive Works.Leaves (T : Tables) (M : String → Meaning) (ws : List Work) (target : String) : Except Err (List (List Value)) → Prop
  | content {its r} : Works.Ev T M [] ws (.ok its) → Content T (M target) its target r → Works.Leaves T M ws target r
  | fail {e} : Works.Ev T M [] ws (.error e) → Works.Leaves T M ws target (.error e)

/-! ## Two states that show the same -/

/-- 意味: `p` を満たす名前のどれについても、2 つの状態で読める内容が同じであること。 -/
def SameReads (T : Tables) (p : String → Bool) (its its' : List (String × Item)) : Prop :=
  ∀ n, p n = true → (∀ M r, seen T M its n r ↔ seen T M its' n r) ∧ ∀ M r, Content T M its n r ↔ Content T M its' n r

section
variable {T : Tables} {M : String → Meaning} {p q : String → Bool} {its its' : List (String × Item)}

theorem SameReads.symm (h : SameReads T p its its') : SameReads T p its' its := fun n hn => ⟨fun M r => ((h n hn).1 M r).symm, fun M r => ((h n hn).2 M r).symm⟩

theorem SameReads.written (h : SameReads T p its its') (hw : p Core.workName = true) {m : Meaning} {s : Stmt} (hs : s.scan.only p = true) {r} : Written T m its s r ↔ Written T m its' s r := by
  have e : ∀ res, Stmt.Ev m (seen T m its) s res ↔ Stmt.Ev m (seen T m its') s res := fun res => by
    have := Stmt.ev_rename (M := m) (σ := id) (τ := id) (res := res) ⟨fun n hn r => (h n hn).1 m r, hw, rfl⟩ (fun _ _ => rfl) hs
    simpa only [Stmt.rename, Scan.rename_id] using this
  simp only [Written, e]

theorem SameReads.push (h : SameReads T p its its') (hw : p Core.workName = true) {n : String} {i : Item} (hi : ∀ s, i = .view s → s.scan.only p = true) :
    SameReads T p ((n, i) :: its) ((n, i) :: its') := by
  intro m hm
  simp only [seen, Content]
  by_cases e : m = n
  · simp only [ite_eq_left e]
    cases i with
    | table => exact ⟨fun _ _ => .rfl, fun _ _ => .rfl⟩
    | view s =>
      refine ⟨fun M r => exists_congr fun res => and_congr_left fun _ => ?_, fun M r => h.written hw (hi s rfl)⟩
      have := Stmt.ev_rename (M := M) (σ := id) (τ := id) (res := res) ⟨fun n hn r => (h n hn).1 M r, hw, rfl⟩ (fun _ _ => rfl) (hi s rfl)
      simpa only [Stmt.rename, Scan.rename_id] using this
  · simp only [ite_eq_right e]; exact h m hm

theorem seen_append_none {m : Meaning} {n : String} : ∀ {extra : List (String × Item)}, n ∉ extra.map (·.1) →
    (∀ r, seen T m (extra ++ its) n r ↔ seen T m its n r) ∧ ∀ r, Content T m (extra ++ its) n r ↔ Content T m its n r
  | [], _ => ⟨fun _ => .rfl, fun _ => .rfl⟩
  | x :: extra, h => by
    rw [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.cons_append, seen, Content, ite_eq_right h.1]
    exact seen_append_none h.2

/-- A table in the state is its content. -/
theorem content_lookup {m : Meaning} {n : String} {rows r} : ∀ {its : List (String × Item)}, its.lookup n = some (.table rows) →
    (Content T m its n r ↔ r = .ok rows)
  | (a, i) :: its, h => by
    rw [List.lookup_cons] at h
    by_cases e : n = a
    · rw [beq_iff_eq.2 e] at h
      cases h
      simp only [Content, ite_eq_left e]
    · rw [beq_eq_false_iff_ne.2 e] at h
      simp only [Content, ite_eq_right e]
      exact content_lookup h

/-- Names that no state has read the same in both: the input table. -/
theorem SameReads.fresh (h : SameReads T p its its') (h1 : ∀ n, q n = true → p n = true ∨ n ∉ its.map (·.1) ∧ n ∉ its'.map (·.1)) : SameReads T q its its' := by
  intro n hn
  rcases h1 n hn with h2 | ⟨h2, h3⟩
  · exact h n h2
  · have a := fun M => seen_append_none (T := T) (its := []) (m := M) h2
    have b := fun M => seen_append_none (T := T) (its := []) (m := M) h3
    simp only [List.append_nil] at a b
    exact ⟨fun M r => ((a M).1 r).trans ((b M).1 r).symm, fun M r => ((a M).2 r).trans ((b M).2 r).symm⟩

/-- The same statements do the same on both, and add the same. -/
theorem SameReads.nodes (hw : p Core.workName = true) : ∀ {ns : List Node} {its its' : List (String × Item)} {res}, SameReads T p its its' → (∀ y ∈ ns, y.stmt.scan.only p = true) →
    Nodes.Ev T M its ns res →
    (∀ i, res = .ok i → ∃ extra, i = extra ++ its ∧ Nodes.Ev T M its' ns (.ok (extra ++ its')) ∧ SameReads T p i (extra ++ its') ∧
      extra.map (·.1) = (ns.map (·.name)).reverse) ∧
    (∀ e, res = .error e → Nodes.Ev T M its' ns (.error e))
  | [], its, its', res, h, _, h1 => by
    cases h1
    exact ⟨fun i e => by cases e; exact ⟨[], rfl, .nil, h, rfl⟩, nofun⟩
  | y :: ns, its, its', res, h, hs, h1 => by
    have hs' := fun z hz => hs z (List.mem_cons_of_mem _ hz)
    have next : ∀ {i : Item}, SameReads T p ((y.name, i) :: its) ((y.name, i) :: its') → Nodes.Ev T M ((y.name, i) :: its) ns res →
        (∀ {r}, Nodes.Ev T M ((y.name, i) :: its') ns r → Nodes.Ev T M its' (y :: ns) r) →
        (∀ i, res = .ok i → ∃ extra, i = extra ++ its ∧ Nodes.Ev T M its' (y :: ns) (.ok (extra ++ its')) ∧ SameReads T p i (extra ++ its') ∧
          extra.map (·.1) = ((y :: ns).map (·.name)).reverse) ∧ (∀ e, res = .error e → Nodes.Ev T M its' (y :: ns) (.error e)) := by
      intro i h2 h3 back
      obtain ⟨a, b⟩ := SameReads.nodes hw h2 hs' h3
      refine ⟨fun j e => ?_, fun e he => back (b e he)⟩
      obtain ⟨extra, rfl, h4, h5, h6⟩ := a j e
      exact ⟨extra ++ [(y.name, i)], by simp, by simpa using back h4, by simpa using h5, by simp [h6]⟩
    cases h1 with
    | view h2 => exact next (h.push hw fun s e => by cases e; exact hs _ List.mem_cons_self) h2 .view
    | table h2 h3 => exact next (h.push hw fun _ e => by cases e) h3 (.table ((h.written hw (hs _ List.mem_cons_self)).1 h2))
    | fail h2 => exact ⟨nofun, fun e he => by cases he; exact .fail ((h.written hw (hs _ List.mem_cons_self)).1 h2)⟩

end

/-! ## A pipeline -/

/-- 意味: 問い合わせかスクリプト `w` と、それを直したノード `ns`。スクリプトは、対象の前の内容 `own` を前のノードが作っていなければ始められる。 -/
inductive Turned (T : Tables) (own : String) : List Node → Work → Prop
  | query {ns} : Turned T own ns (.query ns)
  | script {helpers start target final cs ns ms} : Script.nodes helpers start target final cs = .ok (ns, ms) →
      (∀ its : List (String × Item), its.lookup own = none → start.Right T its) → Turned T own ns (.script start target final cs ms)

/-- 意味: パイプラインの 1 つのノードの処理。`names` は、そのノードのものである名前のすべて。 -/
structure NodeWork where
  own : String
  names : List String
  nodes : List Node
  work : Work

def Work.final? : Work → Option String
  | .query _ => none
  | .script _ _ final _ _ => some final

/-- 意味: ノードの処理が作る名前と、読む名前が、ほかのノードと混ざらないこと。`hidden` は、スクリプトの途中の名前。 -/
structure NodeWork.Apart (T : Tables) (hidden : String → Bool) (x : NodeWork) : Prop where
  turned : Turned T x.own x.nodes x.work
  own : x.own ∈ x.names
  made : ∀ y ∈ x.nodes, y.name ∈ x.names
  final : ∀ f, x.work.final? = some f → f ∈ x.names
  inside : ∀ f, x.work.final? = some f → ∀ y ∈ x.nodes, y.name ≠ f → hidden y.name = true
  reads : ∀ y ∈ x.nodes, y.stmt.scan.only (fun n => !hidden n || x.names.contains n) = true

variable {T : Tables} {M : String → Meaning} {hidden : String → Bool}

/-- One step: the nodes on their state, the statements on theirs. -/
theorem works_nodes_from (hP : ∀ n, Helpers (M n)) (hw : hidden Core.workName = false) : ∀ {xs : List NodeWork} {its its' : List (String × Item)}, (∀ x ∈ xs, x.Apart T hidden) →
    (xs.flatMap (·.names)).Nodup → (∀ n ∈ xs.flatMap (·.names), n ∉ its.map (·.1) ∧ n ∉ its'.map (·.1)) → SameReads T (!hidden ·) its its' →
    (∀ i, Nodes.Ev T M its (xs.flatMap (·.nodes)) (.ok i) → ∃ i', Works.Ev T M its' (xs.map (·.work)) (.ok i') ∧ SameReads T (!hidden ·) i i') ∧
    (∀ i', Works.Ev T M its' (xs.map (·.work)) (.ok i') → ∃ i, Nodes.Ev T M its (xs.flatMap (·.nodes)) (.ok i) ∧ SameReads T (!hidden ·) i i') ∧
    ((∃ e, Nodes.Ev T M its (xs.flatMap (·.nodes)) (.error e)) ↔ ∃ e, Works.Ev T M its' (xs.map (·.work)) (.error e))
  | [], its, its', _, _, _, ha => by
    refine ⟨fun i h => ?_, fun i h => ?_, ⟨fun ⟨e, h⟩ => (by cases h), fun ⟨e, h⟩ => (by cases h)⟩⟩
    · cases h; exact ⟨its', .nil, ha⟩
    · cases h; exact ⟨its, .nil, ha⟩
  | x :: xs, its, its', hx, hn, hf, ha => by
    obtain ⟨own, names, ns, w⟩ := x
    have hX := hx _ List.mem_cons_self
    rw [List.flatMap_cons] at hn
    obtain ⟨-, hn2, hn3⟩ := List.nodup_append.1 hn
    have hfx : ∀ n ∈ names, n ∉ its.map (·.1) ∧ n ∉ its'.map (·.1) := fun n h => hf n (by rw [List.flatMap_cons]; exact List.mem_append_left _ h)
    have hq : SameReads T (fun n => !hidden n || names.contains n) its its' := ha.fresh fun n h => by
      rcases Bool.or_eq_true_iff.1 h with h | h
      · exact .inl h
      · exact .inr (hfx n (by simpa using h))
    -- what the step has to give, and what follows from it
    have cons : ∀ {i1 i1' : List (String × Item)}, (∃ e, i1 = e ++ its ∧ ∀ n ∈ e.map (·.1), n ∈ names) → (∃ e, i1' = e ++ its' ∧ ∀ n ∈ e.map (·.1), n ∈ names) →
        ∀ n ∈ xs.flatMap (·.names), n ∉ i1.map (·.1) ∧ n ∉ i1'.map (·.1) := by
      rintro _ _ ⟨e, rfl, h1⟩ ⟨e', rfl, h2⟩ n h
      obtain ⟨h3, h4⟩ := hf n (by rw [List.flatMap_cons]; exact List.mem_append_right _ h)
      rw [List.map_append, List.map_append, List.mem_append, List.mem_append]
      exact ⟨fun h5 => h5.elim (fun h5 => hn3 n (h1 n h5) n h rfl) h3, fun h5 => h5.elim (fun h5 => hn3 n (h2 n h5) n h rfl) h4⟩
    have made : ∀ {e : List (String × Item)}, e.map (·.1) = (ns.map (·.name)).reverse → ∀ n ∈ e.map (·.1), n ∈ names := by
      intro e h n hm
      rw [h, List.mem_reverse] at hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm
      exact hX.made y hy
    have weaken : ∀ {a b : List (String × Item)}, SameReads T (fun n => !hidden n || names.contains n) a b → SameReads T (!hidden ·) a b :=
      fun h n hm => h n (by simp only [hm, Bool.true_or])
    have ih := fun {i1 i1' : List (String × Item)} (h1 : ∃ e, i1 = e ++ its ∧ ∀ n ∈ e.map (·.1), n ∈ names)
      (h2 : ∃ e, i1' = e ++ its' ∧ ∀ n ∈ e.map (·.1), n ∈ names) (h3 : SameReads T (!hidden ·) i1 i1') =>
        works_nodes_from hP hw (fun y hy => hx y (List.mem_cons_of_mem _ hy)) hn2 (cons h1 h2) h3
    simp only [List.flatMap_cons, List.map_cons]
    have hw' : (!hidden Core.workName || names.contains Core.workName) = true := by rw [hw]; rfl
    have forth := fun {res} => SameReads.nodes hw' hq (M := M) (ns := ns) (res := res) hX.reads
    have back := fun {res} => SameReads.nodes hw' hq.symm (M := M) (ns := ns) (res := res) hX.reads
    have hT : Turned T own ns w := hX.turned
    cases hT with
    | query =>
      refine ⟨fun i h => ?_, fun i' h => ?_, fun ⟨e, h⟩ => ?_, fun ⟨e, h⟩ => ?_⟩
      · rcases nodes_append.1 h with ⟨i1, h1, h2⟩ | ⟨_, _, h2⟩
        · obtain ⟨e, rfl, h3, h4, h5⟩ := (forth h1).1 _ rfl
          obtain ⟨i', h6, h7⟩ := (ih ⟨e, rfl, made h5⟩ ⟨e, rfl, made h5⟩ (weaken h4)).1 i h2
          exact ⟨i', .query h3 h6, h7⟩
        · cases h2
      · cases h with
        | query h1 h2 =>
          obtain ⟨e, rfl, h3, h4, h5⟩ := (back h1).1 _ rfl
          obtain ⟨i, h6, h7⟩ := (ih ⟨e, rfl, made h5⟩ ⟨e, rfl, made h5⟩ (weaken h4.symm)).2.1 i' h2
          exact ⟨i, nodes_append.2 (.inl ⟨_, h3, h6⟩), h7⟩
      · rcases nodes_append.1 h with ⟨i1, h1, h2⟩ | ⟨e1, h1, _⟩
        · obtain ⟨e, rfl, h3, h4, h5⟩ := (forth h1).1 _ rfl
          obtain ⟨e', h6⟩ := (ih ⟨e, rfl, made h5⟩ ⟨e, rfl, made h5⟩ (weaken h4)).2.2.1 ⟨_, h2⟩
          exact ⟨e', .query h3 h6⟩
        · exact ⟨e1, .queryErr ((forth h1).2 _ rfl)⟩
      · cases h with
        | query h1 h2 =>
          obtain ⟨e, rfl, h3, h4, h5⟩ := (back h1).1 _ rfl
          obtain ⟨e', h6⟩ := (ih ⟨e, rfl, made h5⟩ ⟨e, rfl, made h5⟩ (weaken h4.symm)).2.2.2 ⟨_, h2⟩
          exact ⟨e', nodes_append.2 (.inl ⟨_, h3, h6⟩)⟩
        | queryErr h1 => exact ⟨e, nodes_append.2 (.inr ⟨e, (back h1).2 _ rfl, rfl⟩)⟩
    | @script helpers start target final cs _ ms hN hR =>
      have hR := hR its' (by
        rw [List.lookup_eq_none_iff]
        exact fun p hp => bne_iff_ne.2 fun e => (hfx _ hX.own).2 (by rw [show own = p.1 from e]; exact List.mem_map_of_mem hp))
      obtain ⟨s1, s2, s3⟩ := script_nodes hP hN hR
      -- after the script only its table counts
      have after : ∀ {e : List (String × Item)} {rows}, e.map (·.1) = (ns.map (·.name)).reverse → (e ++ its').lookup final = some (.table rows) →
          SameReads T (fun n => !hidden n || names.contains n) (e ++ its) (e ++ its') → SameReads T (!hidden ·) (e ++ its) ((final, .table rows) :: its') := by
        intro e rows h1 h2 h3 n hm
        by_cases h4 : n = final
        · subst h4
          have h5 := weaken h3 n hm
          refine ⟨fun M r => (h5.1 M r).trans ?_, fun M r => (h5.2 M r).trans ?_⟩
          · rw [seen_table h2]; simp [seen]
          · rw [content_lookup h2]; simp [Content]
        · have h5 : n ∉ e.map (·.1) := fun h5 => by
            rw [h1, List.mem_reverse] at h5
            obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h5
            have := hX.inside _ rfl y hy h4
            simp only [this, Bool.not_true, Bool.false_eq_true] at hm
          have a := fun M => seen_append_none (T := T) (its := its) (m := M) h5
          simp only [seen, Content, ite_eq_right h4]
          exact ⟨fun M r => ((a M).1 r).trans ((ha n hm).1 M r), fun M r => ((a M).2 r).trans ((ha n hm).2 M r)⟩
      have one : ∀ {rows}, ∃ e : List (String × Item), (final, Item.table rows) :: its' = e ++ its' ∧ ∀ n ∈ e.map (·.1), n ∈ names := fun {rows} =>
        ⟨[(final, .table rows)], rfl, fun n h => by obtain rfl := List.mem_singleton.1 h; exact hX.final _ rfl⟩
      -- a run of the nodes gives a run of the statements, and the other way
      have go : ∀ {i1}, Nodes.Ev T M its ns (.ok i1) → ∃ st rows, Script.Ev (start.has.lookup ·) (before T its' start) [] (withMeaning M ms cs) (st, none) ∧
          st.lookup target = some (some rows) ∧ SameReads T (!hidden ·) i1 ((final, .table rows) :: its') ∧ ∃ e, i1 = e ++ its ∧ ∀ n ∈ e.map (·.1), n ∈ names := by
        intro i1 h1
        obtain ⟨e, rfl, h3, h4, h5⟩ := (forth h1).1 _ rfl
        obtain ⟨rows, h6⟩ := s2 _ h3
        obtain ⟨st, h7, h8⟩ := (s1 rows).1 ⟨_, h3, h6⟩
        exact ⟨st, rows, h7, h8, after h5 h6 h4, e, rfl, made h5⟩
      have come : ∀ {st rows}, Script.Ev (start.has.lookup ·) (before T its' start) [] (withMeaning M ms cs) (st, none) → st.lookup target = some (some rows) →
          ∃ i1, Nodes.Ev T M its ns (.ok i1) ∧ SameReads T (!hidden ·) i1 ((final, .table rows) :: its') ∧ ∃ e, i1 = e ++ its ∧ ∀ n ∈ e.map (·.1), n ∈ names := by
        intro st rows h1 h2
        obtain ⟨i1, h3, h4⟩ := (s1 rows).2 ⟨st, h1, h2⟩
        obtain ⟨e, rfl, h5, h6, h7⟩ := (back h3).1 _ rfl
        exact ⟨_, h5, after h7 h4 h6.symm, e, rfl, made h7⟩
      refine ⟨fun i h => ?_, fun i' h => ?_, fun ⟨e, h⟩ => ?_, fun ⟨e, h⟩ => ?_⟩
      · rcases nodes_append.1 h with ⟨i1, h1, h2⟩ | ⟨_, _, h2⟩
        · obtain ⟨st, rows, h3, h4, h5, h6⟩ := go h1
          obtain ⟨i', h7, h8⟩ := (ih h6 one h5).1 i h2
          exact ⟨i', .script h3 h4 h7, h8⟩
        · cases h2
      · cases h with
        | script h1 h2 h3 =>
          obtain ⟨i1, h4, h5, h6⟩ := come h1 h2
          obtain ⟨i, h7, h8⟩ := (ih h6 one h5).2.1 i' h3
          exact ⟨i, nodes_append.2 (.inl ⟨_, h4, h7⟩), h8⟩
      · rcases nodes_append.1 h with ⟨i1, h1, h2⟩ | ⟨e1, h1, _⟩
        · obtain ⟨st, rows, h3, h4, h5, h6⟩ := go h1
          obtain ⟨e', h7⟩ := (ih h6 one h5).2.2.1 ⟨_, h2⟩
          exact ⟨e', .script h3 h4 h7⟩
        · obtain ⟨st, e2, h2⟩ := s3.1 ⟨e1, (forth h1).2 _ rfl⟩
          exact ⟨e2, .scriptErr h2⟩
      · cases h with
        | script h1 h2 h3 =>
          obtain ⟨i1, h4, h5, h6⟩ := come h1 h2
          obtain ⟨e', h7⟩ := (ih h6 one h5).2.2.2 ⟨_, h3⟩
          exact ⟨e', nodes_append.2 (.inl ⟨_, h4, h7⟩)⟩
        | scriptErr h1 =>
          obtain ⟨e2, h2⟩ := s3.2 ⟨_, _, h1⟩
          exact ⟨e2, nodes_append.2 (.inr ⟨e2, (back h2).2 _ rfl, rfl⟩)⟩

/-- **The nodes of a pipeline permit what its statements permit.**

題名: 問い合わせとスクリプトの並びを直したノードには、元の文の並びに許される結果がちょうど許される

どのエラーが起きるかは、比べない。

変数:
* `T` — 外部のテーブルの内容
* `M` — 名前ごとの、関数の意味
* `hidden` — スクリプトの途中の名前。再帰の作業テーブルの名前は、含まない
* `xs` — ノードごとの、問い合わせかスクリプトと、それを直したノード
* `target` — 対象の名前 -/
theorem works_nodes (hP : ∀ n, Helpers (M n)) {xs : List NodeWork} (hx : ∀ x ∈ xs, x.Apart T hidden) (hn : (xs.flatMap (·.names)).Nodup) {target : String}
    (ht : hidden target = false) (hw : hidden Core.workName = false) :
    (∀ rows, Pipeline.Ev T M (xs.flatMap (·.nodes)) target (.ok rows) ↔ Works.Leaves T M (xs.map (·.work)) target (.ok rows)) ∧
    ((∃ e, Pipeline.Ev T M (xs.flatMap (·.nodes)) target (.error e)) ↔ ∃ e, Works.Leaves T M (xs.map (·.work)) target (.error e)) := by
  obtain ⟨a, b, c⟩ := works_nodes_from hP hw (its := []) (its' := []) hx hn (fun _ _ => ⟨nofun, nofun⟩) (fun _ _ => ⟨fun _ _ => .rfl, fun _ _ => .rfl⟩)
  have ht : (!hidden target) = true := by rw [ht]; rfl
  have forth : ∀ {i r}, Nodes.Ev T M [] (xs.flatMap (·.nodes)) (.ok i) → Content T (M target) i target r → Works.Leaves T M (xs.map (·.work)) target r := fun h1 h2 =>
    let ⟨_, h3, h4⟩ := a _ h1
    .content h3 (((h4 target ht).2 _ _).1 h2)
  have back : ∀ {i r}, Works.Ev T M [] (xs.map (·.work)) (.ok i) → Content T (M target) i target r → Pipeline.Ev T M (xs.flatMap (·.nodes)) target r := fun h1 h2 =>
    let ⟨_, h3, h4⟩ := b _ h1
    .content h3 (((h4 target ht).2 _ _).2 h2)
  refine ⟨fun rows => ⟨fun h => ?_, fun h => ?_⟩, fun ⟨e, h⟩ => ?_, fun ⟨e, h⟩ => ?_⟩
  · cases h with | content h1 h2 => exact forth h1 h2
  · cases h with | content h1 h2 => exact back h1 h2
  · cases h with
    | content h1 h2 => exact ⟨e, forth h1 h2⟩
    | fail h1 => obtain ⟨e', h2⟩ := c.1 ⟨e, h1⟩; exact ⟨e', .fail h2⟩
  · cases h with
    | content h1 h2 => exact ⟨e, back h1 h2⟩
    | fail h1 => obtain ⟨e', h2⟩ := c.2 ⟨e, h1⟩; exact ⟨e', .fail h2⟩

end Flowtract.GoogleSql.Tree
