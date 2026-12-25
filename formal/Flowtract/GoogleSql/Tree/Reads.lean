import Flowtract.GoogleSql.Tree.Script.Moved
import Flowtract.GoogleSql.Tree.Pipeline

/-!
# Flowtract.GoogleSql.Tree.Reads — inputs that change while a pipeline runs

An external input table is written by others, at any time. So every statement finds its own state of the inputs. One statement finds one state,
wherever it refers to a table. A logical view is evaluated by the statement that reads it, on the inputs that statement finds.

* `Nodes.EvAt`, `Pipeline.EvAt`: the meaning, with a state `T n` of the inputs for every statement `n`.
* `split ρ`: the same nodes over one database, in which every reading has a name of its own: `ρ n t` is the name of the input `t` as the
  statement `n` reads it. A view gets a copy for every statement that reads it.
* `Pipeline.split_same`: both permit the same results. So the goals, which speak about one database, lose no history of the inputs, and a
  counterexample is a history.
* `Pipeline.evAt_once`: where no two statements read the same input, nothing has to be renamed.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err)

/-! ## The meaning -/

/-- 意味: ノードを順に実行する。`T n` は、ノード `n` の文が見つける、外部の入力テーブルの内容。文ごとに違ってよい。ビューは、それを読む文が見つける
内容の上で評価される。 -/
inductive Nodes.EvAt (T : String → Tables) (M : String → Meaning) : List (String × Item) → List Node → Except Err (List (String × Item)) → Prop
  | nil {its} : Nodes.EvAt T M its [] (.ok its)
  | view {its n s rest res} : Nodes.EvAt T M ((n, .view s) :: its) rest res → Nodes.EvAt T M its (⟨n, true, s⟩ :: rest) res
  | table {its n s rest rows res} : Written (T n) (M n) its s (.ok rows) → Nodes.EvAt T M ((n, .table rows) :: its) rest res →
      Nodes.EvAt T M its (⟨n, false, s⟩ :: rest) res
  | fail {its n s rest e} : Written (T n) (M n) its s (.error e) → Nodes.EvAt T M its (⟨n, false, s⟩ :: rest) (.error e)

/-- 意味: 入力が文ごとに変わってよいパイプラインを 1 回実行した後の、対象の行の集まりか、エラー。対象がビューなら、それを読む文が見つける入力の上で評価した
結果。 -/
inductive Pipeline.EvAt (T : String → Tables) (M : String → Meaning) (nodes : List Node) (target : String) : Except Err (List (List Value)) → Prop
  | content {its r} : Nodes.EvAt T M [] nodes (.ok its) → Content (T target) (M target) its target r → Pipeline.EvAt T M nodes target r
  | fail {e} : Nodes.EvAt T M [] nodes (.error e) → Pipeline.EvAt T M nodes target (.error e)

/-- 題名: どの文も同じ内容の入力を見つけるなら、実行の意味は、入力を 1 つのデータベースとした意味と同じである -/
theorem Nodes.evAt_const {T : Tables} {M : String → Meaning} {nodes : List Node} :
    ∀ {its res}, Nodes.EvAt (fun _ => T) M its nodes res ↔ Nodes.Ev T M its nodes res := by
  intro its res
  constructor <;> intro h
  · induction h with
    | nil => exact .nil
    | view _ ih => exact .view ih
    | table h _ ih => exact .table h ih
    | fail h => exact .fail h
  · induction h with
    | nil => exact .nil
    | view _ ih => exact .view ih
    | table h _ ih => exact .table h ih
    | fail h => exact .fail h

/-! ## One name for every reading -/

/-- 意味: 論理ビューの名前と問い合わせの並び。新しいものが先。 -/
abbrev ViewList := List (String × Stmt)

/-- 意味: 実行の途中で、名前の付いているもののうち、ビュー。 -/
def viewsOf : List (String × Item) → ViewList
  | [] => []
  | (n, .view s) :: its => (n, s) :: viewsOf its
  | (_, .table _) :: its => viewsOf its

section
variable (ρ : String → String → String) (reads : String → String → Bool)

/-- 意味: ビュー `vs` のうち文 `n` の読むものを、`n` の読み取りの名前に書き直した写し。 -/
def copiesFor (n : String) (vs : ViewList) : ViewList := (vs.filter fun v => reads n v.1).map fun v => (ρ n v.1, v.2.rename (ρ n))

/-- 意味: どの文も、入力を自分の読み取りの名前で読むように書き直したノードの並び。ビューの写しは、それを読む文の直前に置く。 -/
def split : ViewList → List Node → List Node
  | _, [] => []
  | vs, ⟨n, true, s⟩ :: rest => split ((n, s) :: vs) rest
  | vs, ⟨n, false, s⟩ :: rest => ((copiesFor ρ reads n vs).reverse.map fun v => ⟨v.1, true, v.2⟩) ++ ⟨n, false, s.rename (ρ n)⟩ :: split vs rest

/-- 意味: ノードの並びの後にあるビュー。 -/
def viewsAfter : ViewList → List Node → ViewList
  | vs, [] => vs
  | vs, ⟨n, true, s⟩ :: rest => viewsAfter ((n, s) :: vs) rest
  | vs, ⟨_, false, _⟩ :: rest => viewsAfter vs rest

/-- 意味: `split` に、対象がビューのときの、対象を読む時点の写しを加えたもの。 -/
def Pipeline.split (nodes : List Node) (target : String) : List Node :=
  Tree.split ρ reads [] nodes ++ if (viewsAfter [] nodes).any (·.1 == target) then
    (copiesFor ρ reads target (viewsAfter [] nodes)).reverse.map fun v => ⟨v.1, true, v.2⟩ else []

end

variable {ρ τ : String → String → String} {reads : String → String → Bool} {tabs views : List String} {T : String → Tables} {T' : Tables}
  {M : String → Meaning}

/-- 意味: 読み取りの名前 `ρ` が、取り違えを起こさないこと。`tabs` と `views` は、パイプラインの作るテーブルとビューの名前、`reads n m` は、文 `n` が（ビューを
通してでも）`m` を読むこと。`T'` は、どの読み取りの名前にも、その文が見つけた内容を置いたデータベース。 -/
structure ReadNames (ρ τ : String → String → String) (reads : String → String → Bool) (tabs views : List String) (T : String → Tables) (T' : Tables) : Prop where
  own : ∀ n, ∀ m ∈ tabs, ρ n m = m
  back : ∀ n m, reads n m = true → τ n (ρ n m) = m
  input : ∀ n m, reads n m = true → m ∉ tabs → ρ n m ∉ tabs
  view : ∀ n, ∀ v ∈ views, ρ n v ∉ tabs
  apart : ∀ n n' m, ∀ v ∈ views, reads n m = true → n ≠ n' → m ∉ tabs → ρ n m ≠ ρ n' v
  work : ∀ n, reads n Core.workName = true ∧ ρ n Core.workName = Core.workName
  workFree : Core.workName ∉ tabs ∧ Core.workName ∉ views
  holds : ∀ n m, reads n m = true → m ∉ tabs → m ∉ views → ∀ r, T n m r ↔ T' (ρ n m) r

theorem ReadNames.inj (hg : ReadNames ρ τ reads tabs views T T') {n m v : String} (hm : reads n m = true) (hv : reads n v = true) (h : m ≠ v) :
    ρ n m ≠ ρ n v := fun e => h (by rw [← hg.back n m hm, ← hg.back n v hv, e])

/-- 意味: `done` の名前のノードの後で、文 `n` が `m` を読んでよいこと。 -/
def mayRead (reads : String → String → Bool) (tabs views done : List String) (n m : String) : Bool :=
  reads n m && ((decide (m ∉ tabs) && decide (m ∉ views)) || done.contains m)

theorem mayRead_iff {done : List String} {n m : String} :
    mayRead reads tabs views done n m = true ↔ reads n m = true ∧ ((m ∉ tabs ∧ m ∉ views) ∨ m ∈ done) := by
  simp [mayRead]

/-- 意味: 変換がノードについて確かめること。名前は重ならず、どの問い合わせも、入力と、前のノードだけを読む。ビューの読むものは、そのビューを読む文の
読むものである。 -/
def ScopedNodes (reads : String → String → Bool) (tabs views : List String) : List String → List Node → Prop
  | _, [] => True
  | done, ⟨n, true, s⟩ :: rest => n ∉ done ∧
      (n ∈ views ∧ n ∉ tabs ∧ ∀ k, reads k n = true → s.scan.only (mayRead reads tabs views done k) = true) ∧ ScopedNodes reads tabs views (n :: done) rest
  | done, ⟨n, false, s⟩ :: rest => n ∉ done ∧ (n ∈ tabs ∧ s.scan.only (mayRead reads tabs views done n) = true) ∧ ScopedNodes reads tabs views (n :: done) rest

/-! ## The same results -/

namespace Split

/-- Every view in the run is over names that stand before it, for every reader. -/
def ViewsScoped (reads : String → String → Bool) (tabs views : List String) : List (String × Item) → Prop
  | [] => True
  | (k, .view s) :: its => k ∈ views ∧ k ∉ tabs ∧ (∀ n, reads n k = true → s.scan.only (mayRead reads tabs views (its.map (·.1)) n) = true) ∧
      ViewsScoped reads tabs views its
  | (k, .table _) :: its => k ∈ tabs ∧ ViewsScoped reads tabs views its

/-- The copies for the statement `n` as they stand in a run. -/
def copies (ρ : String → String → String) (reads : String → String → Bool) (n : String) (vs : ViewList) : List (String × Item) :=
  (copiesFor ρ reads n vs).map fun v => (v.1, .view v.2)

theorem copies_cons_of {n k : String} {s : Stmt} {vs : ViewList} (h : reads n k = true) :
    copies ρ reads n ((k, s) :: vs) = (ρ n k, .view (s.rename (ρ n))) :: copies ρ reads n vs := by
  simp only [copies, copiesFor, List.filter_cons, h, ↓reduceIte, List.map_cons]

theorem copies_cons_not {n k : String} {s : Stmt} {vs : ViewList} (h : reads n k = false) : copies ρ reads n ((k, s) :: vs) = copies ρ reads n vs := by
  simp only [copies, copiesFor, List.filter_cons, h, Bool.false_eq_true, ↓reduceIte]

theorem seen_table {T : Tables} {M : Meaning} {rows : List (List Value)} : ∀ {its : List (String × Item)} {m : String} {r},
    its.lookup m = some (.table rows) → (seen T M its m r ↔ r = .ok (rows.map store))
  | (k, i) :: its, m, r, h => by
    unfold seen
    by_cases e : m = k
    · subst e
      simp only [List.lookup_cons, BEq.rfl, Option.some.injEq] at h
      subst h; simp only [↓reduceIte]
    · simp only [List.lookup_cons, beq_eq_false_iff_ne.2 e] at h
      simp only [e, ↓reduceIte]; exact seen_table h

theorem seen_out {T : Tables} {M : Meaning} : ∀ {its : List (String × Item)} {m : String} {r}, (∀ i ∈ its, i.1 ≠ m) → (seen T M its m r ↔ T m r)
  | [], _, _, _ => Iff.rfl
  | (k, i) :: its, m, r, h => by
    unfold seen
    rw [ite_eq_right fun e => h (k, i) (.head _) e.symm]
    exact seen_out fun j hj => h j (.tail _ hj)

theorem seen_ne {T : Tables} {M : Meaning} {its : List (String × Item)} {k m : String} {i : Item} {r} (h : m ≠ k) :
    seen T M ((k, i) :: its) m r ↔ seen T M its m r := by
  conv => lhs; unfold seen
  rw [ite_eq_right h]

theorem seen_skip {T : Tables} {M : Meaning} {ys : List (String × Item)} : ∀ {xs : List (String × Item)} {m : String} {r}, (∀ i ∈ xs, i.1 ≠ m) →
    (seen T M (xs ++ ys) m r ↔ seen T M ys m r)
  | [], _, _, _ => Iff.rfl
  | (k, i) :: _, _, _, h => (seen_ne fun e => h (k, i) (.head _) e.symm).trans (seen_skip fun j hj => h j (.tail _ hj))

theorem lookup_skip {ys : List (String × Item)} : ∀ {xs : List (String × Item)} {m : String}, (∀ i ∈ xs, i.1 ≠ m) → (xs ++ ys).lookup m = ys.lookup m
  | [], _, _ => rfl
  | (k, i) :: xs, m, h => by
    rw [List.cons_append, List.lookup_cons, beq_eq_false_iff_ne.2 fun e => h (k, i) (.head _) e.symm]
    exact lookup_skip fun j hj => h j (.tail _ hj)

theorem viewsOf_names : ∀ {its : List (String × Item)}, ViewsScoped reads tabs views its → ∀ v ∈ viewsOf its, v.1 ∈ views
  | [], _, _, h => nomatch h
  | (_, .table _) :: _, h, v, hv => viewsOf_names h.2 v hv
  | (k, .view s) :: _, h, v, hv => by
    rcases List.mem_cons.1 hv with rfl | hv
    · exact h.1
    · exact viewsOf_names h.2.2.2 v hv

theorem tables_names : ∀ {its : List (String × Item)}, ViewsScoped reads tabs views its → ∀ m rows, (m, Item.table rows) ∈ its → m ∈ tabs
  | [], _, _, _, h => nomatch h
  | (_, .table _) :: _, h, m, rows, hm => by
    rcases List.mem_cons.1 hm with e | hm
    · cases e; exact h.1
    · exact tables_names h.2 m rows hm
  | (_, .view _) :: _, h, m, rows, hm => by
    rcases List.mem_cons.1 hm with e | hm
    · cases e
    · exact tables_names h.2.2.2 m rows hm

theorem copies_mem {n : String} {vs : ViewList} {i : String × Item} (hi : i ∈ copies ρ reads n vs) : ∃ v ∈ vs, i.1 = ρ n v.1 := by
  simp only [copies, copiesFor, List.map_map, List.mem_map, List.mem_filter, Function.comp_apply] at hi
  obtain ⟨v, ⟨hv, -⟩, rfl⟩ := hi
  exact ⟨v, hv, rfl⟩

theorem copies_names (hg : ReadNames ρ τ reads tabs views T T') {vs : ViewList} (hv : ∀ v ∈ vs, v.1 ∈ views) {n m : String} (hm : m ∈ tabs) :
    ∀ i ∈ copies ρ reads n vs, i.1 ≠ m := by
  intro i hi e
  obtain ⟨v, hv', h⟩ := copies_mem hi
  exact hg.view n v.1 (hv v hv') (by rw [← h, e]; exact hm)

/-- `its'` is the split run beside `its`. `old` are the statements that have run. -/
structure Beside (ρ : String → String → String) (tabs views old : List String) (its its' : List (String × Item)) : Prop where
  tables : ∀ m rows, (m, Item.table rows) ∈ its → its'.lookup m = some (.table rows)
  names : ∀ i ∈ its', i.1 ∈ tabs ∨ ∃ n ∈ old, ∃ v ∈ views, i.1 = ρ n v

/-- **What a statement sees is what it sees in the split run**, for every part of the run before it. -/
theorem seen_iff (hg : ReadNames ρ τ reads tabs views T T') {n : String} {old : List String} (ho : n ∉ old) {all its' : List (String × Item)}
    (hb : Beside ρ tabs views old all its') : ∀ {its : List (String × Item)}, (∀ x ∈ its, x ∈ all) → ViewsScoped reads tabs views its →
      ∀ m, mayRead reads tabs views (its.map (·.1)) n m = true →
        ∀ r, seen (T n) (M n) its m r ↔ seen T' (M n) (copies ρ reads n (viewsOf its) ++ its') (ρ n m) r
  | [], _, _, m, hm, r => by
    obtain ⟨h1, h2⟩ := mayRead_iff.1 hm
    obtain ⟨h2, h3⟩ : m ∉ tabs ∧ m ∉ views := h2.resolve_right (by simp)
    show T n m r ↔ seen T' (M n) its' (ρ n m) r
    rw [seen_out fun i hi e => ?_, hg.holds n m h1 h2 h3 r]
    rcases hb.names i hi with h | ⟨n', hn', v, hv, h⟩
    · exact hg.input n m h1 h2 (e ▸ h)
    · exact hg.apart n n' m v hv h1 (fun e => ho (e ▸ hn')) h2 (e.symm.trans h)
  | (k, .table rows) :: its, hs, hv, m, hm, r => by
    obtain ⟨hk, hv⟩ := hv
    by_cases e : m = k
    · subst e
      show _ ↔ seen T' (M n) (copies ρ reads n (viewsOf its) ++ its') (ρ n m) r
      rw [hg.own n m hk, seen_skip (copies_names hg (viewsOf_names hv) hk), seen_table (hb.tables m rows (hs _ (.head _)))]
      exact seen_table (by simp)
    · have hm' : mayRead reads tabs views (its.map (·.1)) n m = true := by
        obtain ⟨h1, h2⟩ := mayRead_iff.1 hm
        exact mayRead_iff.2 ⟨h1, h2.imp_right fun h => (List.mem_cons.1 h).resolve_left e⟩
      rw [seen_ne e]; exact seen_iff hg ho hb (fun x hx => hs x (.tail _ hx)) hv m hm' r
  | (k, .view s) :: its, hs, hv, m, hm, r => by
    obtain ⟨hk, hk', ho', hv⟩ := hv
    have ih := seen_iff hg ho hb (its := its) (fun x hx => hs x (.tail _ hx)) hv
    obtain ⟨h1, h2⟩ := mayRead_iff.1 hm
    by_cases e : m = k
    · subst e
      have same : SameTables (mayRead reads tabs views (its.map (·.1)) n) (ρ n) (seen (T n) (M n) its) (seen T' (M n) (copies ρ reads n (viewsOf its) ++ its')) :=
        ⟨ih, mayRead_iff.2 ⟨(hg.work n).1, .inl hg.workFree⟩, (hg.work n).2⟩
      show seen (T n) (M n) ((m, .view s) :: its) m r ↔ seen T' (M n) (copies ρ reads n ((m, s) :: viewsOf its) ++ its') (ρ n m) r
      rw [copies_cons_of h1, List.cons_append]
      unfold seen
      simp only [↓reduceIte]
      exact exists_congr fun res => and_congr_left fun _ =>
        Stmt.ev_rename (M := M n) (τ := τ n) same (fun m hm => hg.back n m (mayRead_iff.1 hm).1) (ho' n h1)
    · have hm' : mayRead reads tabs views (its.map (·.1)) n m = true := mayRead_iff.2 ⟨h1, h2.imp_right fun h => (List.mem_cons.1 h).resolve_left e⟩
      show seen (T n) (M n) ((k, .view s) :: its) m r ↔ seen T' (M n) (copies ρ reads n ((k, s) :: viewsOf its) ++ its') (ρ n m) r
      rw [seen_ne e]
      cases hr : reads n k with
      | true => rw [copies_cons_of hr, List.cons_append, seen_ne (hg.inj h1 hr e)]; exact ih m hm' r
      | false => rw [copies_cons_not hr]; exact ih m hm' r

/-- One statement, on what it sees. -/
theorem written_iff (hg : ReadNames ρ τ reads tabs views T T') {n : String} {old : List String} (ho : n ∉ old) {all its its' : List (String × Item)}
    (hb : Beside ρ tabs views old all its') (hs : ∀ x ∈ its, x ∈ all) (hv : ViewsScoped reads tabs views its) {s : Stmt}
    (h : s.scan.only (mayRead reads tabs views (its.map (·.1)) n) = true) (r) :
    Written (T n) (M n) its s r ↔ Written T' (M n) (copies ρ reads n (viewsOf its) ++ its') (s.rename (ρ n)) r := by
  have same : SameTables (mayRead reads tabs views (its.map (·.1)) n) (ρ n) (seen (T n) (M n) its) (seen T' (M n) (copies ρ reads n (viewsOf its) ++ its')) :=
    ⟨seen_iff hg ho hb hs hv, mayRead_iff.2 ⟨(hg.work n).1, .inl hg.workFree⟩, (hg.work n).2⟩
  have hw : (s.rename (ρ n)).written = s.written := rfl
  unfold Written; rw [hw]
  exact exists_congr fun res => and_congr_left fun _ =>
    Stmt.ev_rename (M := M n) (τ := τ n) same (fun m hm => hg.back n m (mayRead_iff.1 hm).1) h

/-- What the two runs have in common at the end. -/
structure After (ρ : String → String → String) (reads : String → String → Bool) (tabs views : List String) (vs : ViewList) (its its' : List (String × Item)) : Prop where
  beside : ∃ old, (∀ o ∈ old, o ∈ tabs) ∧ Beside ρ tabs views old its its'
  inOrder : ViewsScoped reads tabs views its
  views : viewsOf its = vs

/-- The same outcome: the same error, or the same rows in every table, with the same views. -/
def Same (ρ : String → String → String) (reads : String → String → Bool) (tabs views : List String) (vs : ViewList) :
    Except Err (List (String × Item)) → Except Err (List (String × Item)) → Prop
  | .error e, .error e' => e = e'
  | .ok its, .ok its' => After ρ reads tabs views vs its its'
  | _, _ => False

theorem copies_run {T : Tables} {rest : List Node} {res} {vs : ViewList} : ∀ {its : List (String × Item)},
    Nodes.Ev T M its ((vs.reverse.map fun v => ⟨v.1, true, v.2⟩) ++ rest) res ↔ Nodes.Ev T M (vs.map (fun v => (v.1, Item.view v.2)) ++ its) rest res := by
  have key : ∀ {ws : ViewList} {its : List (String × Item)}, Nodes.Ev T M its (ws.map (fun v => ⟨v.1, true, v.2⟩) ++ rest) res ↔
      Nodes.Ev T M ((ws.map fun v => (v.1, Item.view v.2)).reverse ++ its) rest res := by
    intro ws
    induction ws with
    | nil => exact Iff.rfl
    | cons v ws ih =>
      intro its
      simp only [List.map_cons, List.cons_append, List.reverse_cons, List.append_assoc, List.nil_append]
      rw [← ih]
      exact ⟨fun h => by cases h with | view h => exact h, .view⟩
  intro its
  simpa only [← List.map_reverse, List.reverse_reverse] using key (ws := vs.reverse) (its := its)

theorem nodes_same (hg : ReadNames ρ τ reads tabs views T T') : ∀ {nodes : List Node} {its its' : List (String × Item)} {old : List String},
    ScopedNodes reads tabs views (its.map (·.1)) nodes → ViewsScoped reads tabs views its → Beside ρ tabs views old its its' →
    (∀ o ∈ old, o ∈ its.map (·.1)) → (∀ o ∈ old, o ∈ tabs) →
    (∀ res, Nodes.EvAt T M its nodes res → ∃ res', Nodes.Ev T' M its' (split ρ reads (viewsOf its) nodes) res' ∧ Same ρ reads tabs views (viewsAfter (viewsOf its) nodes) res res') ∧
      (∀ res', Nodes.Ev T' M its' (split ρ reads (viewsOf its) nodes) res' → ∃ res, Nodes.EvAt T M its nodes res ∧ Same ρ reads tabs views (viewsAfter (viewsOf its) nodes) res res')
  | [], its, its', old, _, hv, hb, _, hot =>
    ⟨fun _ h => by cases h; exact ⟨_, .nil, ⟨old, hot, hb⟩, hv, rfl⟩, fun _ h => by cases h; exact ⟨_, .nil, ⟨old, hot, hb⟩, hv, rfl⟩⟩
  | ⟨n, true, s⟩ :: rest, its, its', old, hs, hv, hb, ho, hot => by
    obtain ⟨hn, ⟨h1, h2, h3⟩, hs⟩ := hs
    have hb' : Beside ρ tabs views old ((n, .view s) :: its) its' :=
      ⟨fun m rows hm => hb.tables m rows (by rcases List.mem_cons.1 hm with e | hm; cases e; exact hm), hb.names⟩
    have ih := nodes_same hg (nodes := rest) (its := (n, .view s) :: its) (its' := its') (old := old) hs ⟨h1, h2, h3, hv⟩ hb' (fun o h => .tail _ (ho o h)) hot
    refine ⟨fun res h => ?_, fun res' h => ?_⟩
    · cases h with | view h => exact ih.1 res h
    · obtain ⟨res, h, e⟩ := ih.2 res' h; exact ⟨res, .view h, e⟩
  | ⟨n, false, s⟩ :: rest, its, its', old, hs, hv, hb, ho, hot => by
    obtain ⟨hn, ⟨h1, h2⟩, hs⟩ := hs
    have hnames := viewsOf_names hv
    have hw := written_iff (M := M) hg (fun h => hn (ho n h)) hb (fun _ h => h) hv h2
    have next : ∀ rows, Beside ρ tabs views (n :: old) ((n, .table rows) :: its) ((n, .table rows) :: (copies ρ reads n (viewsOf its) ++ its')) := by
      intro rows
      refine ⟨fun m rows' hm => ?_, fun i hi => ?_⟩
      · rcases List.mem_cons.1 hm with e | hm
        · cases e; simp
        · have hne : m ≠ n := fun e => hn (e ▸ List.mem_map.2 ⟨_, hm, rfl⟩)
          rw [List.lookup_cons, beq_eq_false_iff_ne.2 hne]
          exact (lookup_skip (copies_names hg hnames (tables_names hv m rows' hm))).trans (hb.tables m rows' hm)
      · rcases List.mem_cons.1 hi with rfl | hi
        · exact .inl h1
        rcases List.mem_append.1 hi with hi | hi
        · obtain ⟨v, hv', e⟩ := copies_mem hi
          exact .inr ⟨n, .head _, v.1, hnames v hv', e⟩
        · exact (hb.names i hi).imp_right fun ⟨k, hk, x⟩ => ⟨k, .tail _ hk, x⟩
    have ih := fun rows => nodes_same hg (nodes := rest) (its := (n, .table rows) :: its) (old := n :: old) hs ⟨h1, hv⟩ (next rows)
      (fun o h => by rcases List.mem_cons.1 h with rfl | h; exact .head _; exact .tail _ (ho o h))
      (fun o h => by rcases List.mem_cons.1 h with rfl | h; exact h1; exact hot o h)
    refine ⟨fun res h => ?_, fun res' h => ?_⟩
    · cases h with
      | table h h' =>
        obtain ⟨res', h', e⟩ := (ih _).1 res h'
        exact ⟨res', copies_run.2 (.table ((hw _).1 h) h'), e⟩
      | fail h => exact ⟨_, copies_run.2 (.fail ((hw _).1 h)), rfl⟩
    · cases copies_run.1 h with
      | table h h' =>
        obtain ⟨res, h', e⟩ := (ih _).2 res' h'
        exact ⟨res, .table ((hw _).2 h) h', e⟩
      | fail h' => exact ⟨_, .fail ((hw _).2 h'), rfl⟩

/-! ### The target -/

theorem content_ne {T : Tables} {M : Meaning} {its : List (String × Item)} {k m : String} {i : Item} {r} (h : m ≠ k) :
    Content T M ((k, i) :: its) m r ↔ Content T M its m r := by
  conv => lhs; unfold Content
  rw [ite_eq_right h]

theorem content_table {T : Tables} {M : Meaning} {rows : List (List Value)} : ∀ {its : List (String × Item)} {m : String} {r},
    its.lookup m = some (.table rows) → (Content T M its m r ↔ r = .ok rows)
  | (k, i) :: its, m, r, h => by
    by_cases e : m = k
    · subst e
      simp only [List.lookup_cons, BEq.rfl, Option.some.injEq] at h
      subst h; unfold Content; simp only [↓reduceIte]
    · simp only [List.lookup_cons, beq_eq_false_iff_ne.2 e] at h
      rw [content_ne e]; exact content_table h

/-- A view that is read when the run is over. -/
theorem content_view (hg : ReadNames ρ τ reads tabs views T T') {n : String} {old : List String} (ho : n ∉ old) {all its' : List (String × Item)}
    (hb : Beside ρ tabs views old all its') {m : String} (hr : reads n m = true) (hm : m ∉ tabs) : ∀ {its : List (String × Item)}, (∀ x ∈ its, x ∈ all) →
      ViewsScoped reads tabs views its → m ∈ its.map (·.1) →
        ∀ r, Content (T n) (M n) its m r ↔ Content T' (M n) (copies ρ reads n (viewsOf its) ++ its') (ρ n m) r
  | [], _, _, h, _ => nomatch h
  | (k, .table rows) :: its, hs, hv, h, r => by
    have e : m ≠ k := fun e => hm (e ▸ hv.1)
    rw [content_ne e]
    exact content_view hg ho hb hr hm (fun x hx => hs x (.tail _ hx)) hv.2 ((List.mem_cons.1 h).resolve_left e) r
  | (k, .view s) :: its, hs, hv, h, r => by
    obtain ⟨hk, hk', ho', hv⟩ := hv
    have hs' : ∀ x ∈ its, x ∈ all := fun x hx => hs x (.tail _ hx)
    by_cases e : m = k
    · subst e
      show Content (T n) (M n) ((m, .view s) :: its) m r ↔ Content T' (M n) (copies ρ reads n ((m, s) :: viewsOf its) ++ its') (ρ n m) r
      rw [copies_cons_of hr, List.cons_append]
      unfold Content
      simp only [↓reduceIte]
      exact written_iff hg ho hb hs' hv (ho' n hr) r
    · have ih := content_view hg ho hb hr hm hs' hv ((List.mem_cons.1 h).resolve_left e) r
      show Content (T n) (M n) ((k, .view s) :: its) m r ↔ Content T' (M n) (copies ρ reads n ((k, s) :: viewsOf its) ++ its') (ρ n m) r
      rw [content_ne e, ih]
      cases hx : reads n k with
      | true => rw [copies_cons_of hx, List.cons_append, content_ne (hg.inj hr hx e)]
      | false => rw [copies_cons_not hx]

theorem evAt_names {nodes : List Node} {its : List (String × Item)} {res} (h : Nodes.EvAt T M its nodes res) :
    ∀ {out}, res = .ok out → ∀ n, n ∈ its.map (·.1) ∨ n ∈ nodes.map (·.name) → n ∈ out.map (·.1) := by
  induction h with
  | nil => rintro _ ⟨⟩ n (h | h); exact h; cases h
  | view _ ih | table _ _ ih =>
    intro out e n h
    refine ih e n ?_
    rcases h with h | h
    · exact .inl (.tail _ h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inl (.head _)
      · exact .inr h
  | fail _ => rintro _ ⟨⟩

theorem table_of_name : ∀ {its : List (String × Item)}, ViewsScoped reads tabs views its → ∀ {m}, m ∈ tabs → m ∈ its.map (·.1) → ∃ rows, its.lookup m = some (.table rows) ∧ (m, Item.table rows) ∈ its
  | [], _, _, _, h => nomatch h
  | (k, i) :: its, hv, m, ht, h => by
    by_cases e : m = k
    · subst e
      cases i with
      | table rows => exact ⟨rows, by simp, .head _⟩
      | view s => exact absurd ht hv.2.1
    · have hv' : ViewsScoped reads tabs views its := by cases i with | table => exact hv.2 | view => exact hv.2.2.2
      obtain ⟨rows, h1, h2⟩ := table_of_name hv' ht ((List.mem_cons.1 h).resolve_left e)
      exact ⟨rows, by rw [List.lookup_cons, beq_eq_false_iff_ne.2 e]; exact h1, .tail _ h2⟩

theorem viewsOf_mem : ∀ {its : List (String × Item)}, ViewsScoped reads tabs views its → ∀ {m}, m ∈ its.map (·.1) → ((viewsOf its).any (·.1 == m) = true ↔ m ∉ tabs)
  | [], _, _, h => nomatch h
  | (k, .table rows) :: its, hv, m, h => by
    by_cases e : m ∈ tabs
    · refine iff_of_false (fun h' => ?_) (fun h' => h' e)
      obtain ⟨v, h1, h2⟩ := List.any_eq_true.1 h'
      exact names_apart hv.2 v h1 (eq_of_beq h2 ▸ e)
    · exact viewsOf_mem hv.2 ((List.mem_cons.1 h).resolve_left fun e' => e (e' ▸ hv.1))
  | (k, .view s) :: its, hv, m, h => by
    by_cases e : m ∈ tabs
    · refine iff_of_false (fun h' => ?_) (fun h' => h' e)
      obtain ⟨v, h1, h2⟩ := List.any_eq_true.1 h'
      exact names_apart (its := (k, .view s) :: its) hv v h1 (eq_of_beq h2 ▸ e)
    · refine iff_of_true ?_ e
      show ((k, s) :: viewsOf its).any (·.1 == m) = true
      rw [List.any_cons]
      by_cases e' : m = k
      · simp [e']
      · rw [(viewsOf_mem hv.2.2.2 ((List.mem_cons.1 h).resolve_left e')).2 e, Bool.or_true]
where
  names_apart : ∀ {its : List (String × Item)}, ViewsScoped reads tabs views its → ∀ v ∈ viewsOf its, v.1 ∉ tabs
  | [], _, _, h => nomatch h
  | (_, .table _) :: _, h, v, hv => names_apart h.2 v hv
  | (k, .view s) :: _, h, v, hv => by
    rcases List.mem_cons.1 hv with rfl | hv
    · exact h.2.1
    · exact names_apart h.2.2.2 v hv

theorem ev_append {T : Tables} {ys : List Node} : ∀ {xs : List Node} {its : List (String × Item)} {res},
    Nodes.Ev T M its (xs ++ ys) res ↔ (∃ mid, Nodes.Ev T M its xs (.ok mid) ∧ Nodes.Ev T M mid ys res) ∨ ∃ e, res = .error e ∧ Nodes.Ev T M its xs (.error e)
  | [], its, res => by
    refine ⟨fun h => .inl ⟨its, .nil, h⟩, ?_⟩
    rintro (⟨_, h, h'⟩ | ⟨_, -, h⟩)
    · cases h; exact h'
    · cases h
  | ⟨n, true, s⟩ :: xs, its, res => by
    refine Iff.trans ⟨fun h => by cases h with | view h => exact h, .view⟩ (ev_append.trans (or_congr ?_ ?_))
    · exact exists_congr fun _ => and_congr_left fun _ => ⟨.view, fun h => by cases h with | view h => exact h⟩
    · exact exists_congr fun _ => and_congr_right fun _ => ⟨.view, fun h => by cases h with | view h => exact h⟩
  | ⟨n, false, s⟩ :: xs, its, res => by
    constructor
    · intro h
      cases h with
      | table h h' =>
        rcases ev_append.1 h' with ⟨mid, h1, h2⟩ | ⟨e, rfl, h1⟩
        · exact .inl ⟨mid, .table h h1, h2⟩
        · exact .inr ⟨e, rfl, .table h h1⟩
      | fail h => exact .inr ⟨_, rfl, .fail h⟩
    · rintro (⟨mid, h1, h2⟩ | ⟨e, rfl, h1⟩)
      · cases h1 with | table h h' => exact .table h (ev_append.2 (.inl ⟨mid, h', h2⟩))
      · cases h1 with
        | table h h' => exact .table h (ev_append.2 (.inr ⟨e, rfl, h'⟩))
        | fail h => exact .fail h

end Split

open Split

/-- 題名: 入力が文ごとに変わってよい実行と、読み取りごとに名前を分けた 1 つのデータベースの上の実行とでは、対象に許される結果が同じである

**Both directions.** No history of the inputs is lost, so what is proved over one database holds however the inputs change; and none is
invented, so a counterexample over one database is a history of the inputs.

変数:
* `nodes`、`target` — 依存の順に並んだノードと、対象の名前。対象は、テーブルでもビューでもよい
* `ρ` — 読み取りの名前。例: 文 `mart.b` の読む `raw.orders` は `raw.orders@mart.b`
* `hown` — 対象を読む文は、対象を、もとの名前で読むこと -/
theorem Pipeline.split_same (hg : ReadNames ρ τ reads tabs views T T') {nodes : List Node} {target : String} (hs : ScopedNodes reads tabs views [] nodes)
    (ht : target ∈ nodes.map (·.name)) (hown : ρ target target = target) (hr : reads target target = true) (r) :
    Pipeline.EvAt T M nodes target r ↔ Pipeline.Ev T' M (Pipeline.split ρ reads nodes target) target r := by
  have same := nodes_same (M := M) hg (nodes := nodes) (its := []) (its' := []) (old := []) hs trivial ⟨nofun, nofun⟩ nofun nofun
  have ends : ∀ {its its'}, Nodes.EvAt T M [] nodes (.ok its) → After ρ reads tabs views (viewsAfter [] nodes) its its' →
      ∃ last, Nodes.Ev T' M its' (if (viewsAfter [] nodes).any (·.1 == target) then
          (copiesFor ρ reads target (viewsAfter [] nodes)).reverse.map fun v => ⟨v.1, true, v.2⟩ else []) (.ok last) ∧
        (∀ last', Nodes.Ev T' M its' (if (viewsAfter [] nodes).any (·.1 == target) then
          (copiesFor ρ reads target (viewsAfter [] nodes)).reverse.map fun v => ⟨v.1, true, v.2⟩ else []) last' → last' = .ok last) ∧
        ∀ r, Content (T target) (M target) its target r ↔ Content T' (M target) last target r := by
    intro its its' he ⟨⟨old, hot, hb⟩, hv, hvs⟩
    have hm := evAt_names he rfl target (.inr ht)
    rw [← hvs]
    by_cases h : target ∈ tabs
    · have : (viewsOf its).any (·.1 == target) = false := Bool.eq_false_iff.2 fun h' => (viewsOf_mem hv hm).1 h' h
      simp only [this, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨rows, h1, h2⟩ := table_of_name hv h hm
      exact ⟨its', .nil, fun _ h => by cases h; rfl, fun r => (content_table h1).trans (content_table (hb.tables _ _ h2)).symm⟩
    · simp only [(viewsOf_mem hv hm).2 h, ↓reduceIte]
      have run : ∀ {res}, Nodes.Ev T' M its' ((copiesFor ρ reads target (viewsOf its)).reverse.map fun v => ⟨v.1, true, v.2⟩) res ↔
          Nodes.Ev T' M (copies ρ reads target (viewsOf its) ++ its') [] res := fun {res} => by
        simpa only [List.append_nil, copies] using copies_run (M := M) (T := T') (rest := []) (res := res) (vs := copiesFor ρ reads target (viewsOf its)) (its := its')
      refine ⟨_, run.2 .nil, fun _ h => by cases run.1 h; rfl, fun r => ?_⟩
      have := content_view (M := M) hg (fun h' => h (hot _ h')) hb hr h (fun _ h => h) hv hm r
      rwa [hown] at this
  constructor
  · intro h
    cases h with
    | content h hc =>
      obtain ⟨res', h', e⟩ := same.1 _ h
      cases res' with
      | error => exact e.elim
      | ok its' =>
        obtain ⟨last, h1, -, h2⟩ := ends h e
        exact .content (ev_append.2 (.inl ⟨its', h', h1⟩)) ((h2 r).1 hc)
    | fail h =>
      obtain ⟨res', h', e⟩ := same.1 _ h
      cases res' with
      | ok => exact e.elim
      | error => cases (show _ = _ from e); exact .fail (ev_append.2 (.inr ⟨_, rfl, h'⟩))
  · intro h
    have back : ∀ {its'}, Nodes.Ev T' M [] (Tree.split ρ reads [] nodes) (.ok its') → ∃ its, Nodes.EvAt T M [] nodes (.ok its) ∧ After ρ reads tabs views (viewsAfter [] nodes) its its' := by
      intro its' h
      obtain ⟨res, h', e⟩ := same.2 _ h
      cases res with
      | error => exact e.elim
      | ok its => exact ⟨its, h', e⟩
    cases h with
    | content h hc =>
      rcases ev_append.1 h with ⟨mid, h1, h2⟩ | ⟨_, e, -⟩
      · obtain ⟨its, h', e⟩ := back h1
        obtain ⟨last, -, h3, h4⟩ := ends h' e
        cases h3 _ h2
        exact .content h' ((h4 r).2 hc)
      · cases e
    | fail h =>
      rcases ev_append.1 h with ⟨mid, h1, h2⟩ | ⟨_, e, h1⟩
      · obtain ⟨its, h', e⟩ := back h1
        obtain ⟨last, -, h3, -⟩ := ends h' e
        cases h3 _ h2
      · cases e
        obtain ⟨res, h', e⟩ := same.2 _ h1
        cases res with
        | ok => exact e.elim
        | error => cases (show _ = _ from e); exact .fail h'

/-! ## Where nothing has to be named -/

namespace Split

theorem seen_once (hw : ∀ n, reads n Core.workName = true) (free : Core.workName ∉ tabs ∧ Core.workName ∉ views)
    (h : ∀ n m, reads n m = true → m ∉ tabs → m ∉ views → ∀ r, T n m r ↔ T' m r) {n : String} : ∀ {its : List (String × Item)}, ViewsScoped reads tabs views its →
      SameTables (mayRead reads tabs views (its.map (·.1)) n) id (seen (T n) (M n) its) (seen T' (M n) its)
  | [], _ => ⟨fun m hm r => by
      obtain ⟨h1, h2⟩ := mayRead_iff.1 hm
      obtain ⟨h2, h3⟩ := h2.resolve_right (by simp)
      exact h n m h1 h2 h3 r, mayRead_iff.2 ⟨hw n, .inl free⟩, rfl⟩
  | (k, i) :: its, hv => by
    refine ⟨fun m hm r => ?_, mayRead_iff.2 ⟨hw n, .inl free⟩, rfl⟩
    obtain ⟨h1, h2⟩ := mayRead_iff.1 hm
    show seen (T n) (M n) _ m r ↔ seen T' (M n) _ m r
    have hv' : ViewsScoped reads tabs views its := by cases i with | table => exact hv.2 | view => exact hv.2.2.2
    have ih := seen_once hw free h (n := n) hv'
    by_cases e : m = k
    · subst e
      unfold seen
      simp only [↓reduceIte]
      cases i with
      | table => exact Iff.rfl
      | view s =>
        refine exists_congr fun res => and_congr_left fun _ => ?_
        have := Stmt.ev_rename (M := M n) (τ := id) (res := res) ih (fun _ _ => rfl) (hv.2.2.1 n h1)
        rwa [rename_same] at this
    · rw [seen_ne e, seen_ne e]
      exact ih.1 m (mayRead_iff.2 ⟨h1, h2.imp_right fun h => (List.mem_cons.1 h).resolve_left e⟩) r
where
  rename_same {s : Stmt} : s.rename id = s := by
    have := Scan.rename_id s.scan
    simp only [Stmt.rename, this]

end Split

/-- 題名: どの入力も、それを読む文がどれも同じ内容を見つけるなら、名前を分けなくても、対象に許される結果は同じである

What each input is read by one statement only satisfies this, with the state that statement finds: the goals of such a pipeline need no names of
readings, and say nothing less for it. -/
theorem Pipeline.evAt_once (hw : ∀ n, reads n Core.workName = true) (free : Core.workName ∉ tabs ∧ Core.workName ∉ views)
    (h : ∀ n m, reads n m = true → m ∉ tabs → m ∉ views → ∀ r, T n m r ↔ T' m r) {nodes : List Node} {target : String}
    (hs : ScopedNodes reads tabs views [] nodes) (ht : reads target target = true) (r) :
    Pipeline.EvAt T M nodes target r ↔ Pipeline.Ev T' M nodes target r := by
  have written : ∀ {n its s r}, ViewsScoped reads tabs views its → s.scan.only (mayRead reads tabs views (its.map (·.1)) n) = true →
      (Written (T n) (M n) its s r ↔ Written T' (M n) its s r) := fun {n its s r} hv hs => by
    refine exists_congr fun res => and_congr_left fun _ => ?_
    have := Stmt.ev_rename (M := M n) (τ := id) (res := res) (seen_once (M := M) hw free h hv) (fun _ _ => rfl) hs
    rwa [seen_once.rename_same] at this
  have run : ∀ {nodes its}, ScopedNodes reads tabs views (its.map (·.1)) nodes → ViewsScoped reads tabs views its →
      ∀ res, (Nodes.EvAt T M its nodes res ↔ Nodes.Ev T' M its nodes res) ∧ ∀ out, res = .ok out → Nodes.EvAt T M its nodes res → ViewsScoped reads tabs views out := by
    intro nodes
    induction nodes with
    | nil => exact fun _ hv res => ⟨⟨fun h => by cases h; exact .nil, fun h => by cases h; exact .nil⟩, fun out e h => by subst e; cases h; exact hv⟩
    | cons x rest ih =>
      obtain ⟨n, b, s⟩ := x
      intro its hs hv res
      cases b with
      | true =>
        obtain ⟨-, ⟨h1, h2, h3⟩, hs⟩ := hs
        have := ih (its := (n, .view s) :: its) hs ⟨h1, h2, h3, hv⟩ res
        exact ⟨⟨fun h => by cases h with | view h => exact .view (this.1.1 h), fun h => by cases h with | view h => exact .view (this.1.2 h)⟩,
          fun out e h => by cases h with | view h => exact this.2 out e h⟩
      | false =>
        obtain ⟨-, ⟨h1, h2⟩, hs⟩ := hs
        have next := fun rows => ih (its := (n, .table rows) :: its) hs ⟨h1, hv⟩ res
        refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun out e h => ?_⟩
        · cases h with
          | table h h' => exact .table ((written hv h2).1 h) ((next _).1.1 h')
          | fail h => exact .fail ((written hv h2).1 h)
        · cases h with
          | table h h' => exact .table ((written hv h2).2 h) ((next _).1.2 h')
          | fail h => exact .fail ((written hv h2).2 h)
        · cases h with
          | table h h' => exact (next _).2 out e h'
          | fail h => cases e
  have content : ∀ {its}, ViewsScoped reads tabs views its → ∀ r, Content (T target) (M target) its target r ↔ Content T' (M target) its target r := by
    intro its
    induction its with
    | nil => exact fun _ _ => Iff.rfl
    | cons x its ih =>
      obtain ⟨k, i⟩ := x
      intro hv r
      by_cases e : target = k
      · subst e
        unfold Content
        simp only [↓reduceIte]
        cases i with
        | table => exact Iff.rfl
        | view s => exact written hv.2.2.2 (hv.2.2.1 _ ht)
      · rw [content_ne e, content_ne e]
        exact ih (by cases i with | table => exact hv.2 | view => exact hv.2.2.2) r
  have go := run (nodes := nodes) (its := []) hs trivial
  constructor
  · intro h'
    cases h' with
    | content h1 h2 => exact .content ((go _).1.1 h1) ((content ((go _).2 _ rfl h1) r).1 h2)
    | fail h1 => exact .fail ((go _).1.1 h1)
  · intro h'
    cases h' with
    | content h1 h2 => have h1 := (go _).1.2 h1; exact .content h1 ((content ((go _).2 _ rfl h1) r).2 h2)
    | fail h1 => exact .fail ((go _).1.2 h1)

end Flowtract.GoogleSql.Tree
