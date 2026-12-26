import Flowtract.GoogleSql.Tree.Script.Moved
import Flowtract.GoogleSql.Tree.Mentions

/-!
# Flowtract.GoogleSql.Tree.Reads — inputs that change while a pipeline runs

An external input table is written by others, at any time. So every statement finds its own state of the inputs. One statement finds one state,
wherever it refers to a table. A logical view is evaluated by the statement that reads it, on the inputs that statement finds.

* `Nodes.EvAt`, `Pipeline.EvAt`: the meaning, with a state `T n` of the inputs for every statement `n`.
* `Stages.split`: the same pipeline over one database, in which every reading has a name of its own (`Reader.name`). A view gets a copy for every
  statement that reads it.
* `Stages.split_same`: both permit the same results, in every case. So the goals, which speak about one database, lose no history of the inputs, and a
  counterexample is a history.
* `Readers.ok`: what is checked of the names. It is decidable, and the names may come from anywhere.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err)

/-! ## The meaning -/

/-- 意味: ノードを順に実行する。`T n` は、ノード `n` の文が見つける、外部の入力テーブルの内容。文ごとに違ってよい。ビューは、それを読む文が見つける
内容の上で評価される。 -/
inductive Nodes.EvAt (T : String → Tables) (M : String → Meaning) : List (String × Item) → List Node → Except Err (List (String × Item)) → Prop
  | nil {its} : Nodes.EvAt T M its [] (.ok its)
  | view {its n s rest res} : Nodes.EvAt T M ((n, .view s) :: its) rest res → Nodes.EvAt T M its (⟨n, true, s, none⟩ :: rest) res
  | table {its n s g rest rows res} : Ran (T n) (M n) its g s (.ok rows) → Nodes.EvAt T M ((n, .table rows) :: its) rest res →
      Nodes.EvAt T M its (⟨n, false, s, g⟩ :: rest) res
  | fail {its n s g rest e} : Ran (T n) (M n) its g s (.error e) → Nodes.EvAt T M its (⟨n, false, s, g⟩ :: rest) (.error e)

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

/-- 意味: ノードの並びで、文 `n` の読む名前 `m` を `ρ n m` に書き直し、ビュー `k` の後に、その写し `cp k` を加えたもの。もとのビューは残る。文を実行するかどうかを
決める条件は、そのまま残る。 -/
def splitBy (ρ : String → String → String) (cp : String → Stmt → List (String × Stmt)) : List Node → List Node
  | [] => []
  | ⟨n, true, s, g⟩ :: rest => ⟨n, true, s, g⟩ :: ((cp n s).map (fun v => ⟨v.1, true, v.2, none⟩) ++ splitBy ρ cp rest)
  | ⟨n, false, s, g⟩ :: rest => ⟨n, false, s.rename (ρ n), g⟩ :: splitBy ρ cp rest

theorem splitBy_append {ρ : String → String → String} {cp : String → Stmt → List (String × Stmt)} {ys : List Node} :
    ∀ {xs : List Node}, splitBy ρ cp (xs ++ ys) = splitBy ρ cp xs ++ splitBy ρ cp ys
  | [] => rfl
  | ⟨_, true, _, _⟩ :: xs => by simp only [List.cons_append, splitBy, splitBy_append (xs := xs), List.append_assoc]
  | ⟨_, false, _, _⟩ :: xs => by simp only [List.cons_append, splitBy, splitBy_append (xs := xs)]

namespace Split

variable {ρ τ : String → String → String} {cp : String → Stmt → List (String × Stmt)} {S : String → Prop} {reads : String → String → Bool}
  {tabs : List String} {T : String → Tables} {T' : Tables} {M : String → Meaning}

/-- 意味: 読み取りの名前 `ρ` と、2 つのデータベース。`S` は、実行する文の名前。`reads n m` は、文 `n` が、ビューを通してでも、`m` を読むこと。`T'` は、どの
読み取りの名前にも、その文が見つける内容を持つ。 -/
structure Names (ρ τ : String → String → String) (S : String → Prop) (reads : String → String → Bool) (T : String → Tables) (T' : Tables) : Prop where
  back : ∀ n, S n → ∀ m, reads n m = true → τ n (ρ n m) = m
  work : ∀ n, S n → reads n Core.workName = true ∧ ρ n Core.workName = Core.workName
  holds : ∀ n, S n → ∀ m, reads n m = true → ∀ r, T n m r ↔ T' (ρ n m) r

/-- 意味: ノード 1 つについて確かめること。

文 `k` は、`reads k` のものだけを読み、`k` の書くテーブルは、どの文にとっても、もとの名前のままである。ビューは自分を読まない。ビュー `k` を読むどの文についても、ビューの読むものは
その文の読むもので、その文の読む名前に書き直した写しが、その文の読む名前で在るか、書き直すものが無い。条件が読むもの、つまり条件の値と、
文の直前の版は、文の読むもので、もとの名前のままである。ビューには、条件が無い。 -/
structure Fine (ρ : String → String → String) (cp : String → Stmt → List (String × Stmt)) (S : String → Prop) (reads : String → String → Bool)
    (tabs : List String) (x : Node) : Prop where
  statement : x.isView = false → S x.name ∧ x.name ∈ tabs ∧ x.stmt.scan.only (reads x.name) = true ∧ ∀ n, S n → ∀ m, reads n m = true → (ρ n m = x.name ↔ m = x.name)
  gate : ∀ g, x.gate = some g → x.isView = false ∧ ∀ m ∈ g.reads, reads x.name m = true ∧ ρ x.name m = m
  view : x.isView = true → x.name ∉ tabs ∧ (∀ v ∈ cp x.name x.stmt, v.1 ≠ x.name ∧ v.1 ∉ tabs) ∧ ((cp x.name x.stmt).map (·.1)).Nodup ∧
    ∀ n, S n → (∀ m, reads n m = true → m ≠ x.name → ρ n m ≠ x.name ∧ ∀ v ∈ cp x.name x.stmt, ρ n m ≠ v.1) ∧
      (reads n x.name = true → (∃ q : String → Bool, x.stmt.scan.only q = true ∧ q Core.workName = true ∧ ∀ m, q m = true → reads n m = true ∧ m ≠ x.name) ∧
        ((ρ n x.name = x.name ∧ x.stmt.rename (ρ n) = x.stmt) ∨ (ρ n x.name, x.stmt.rename (ρ n)) ∈ cp x.name x.stmt))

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

theorem content_none {T : Tables} {M : Meaning} : ∀ {its : List (String × Item)} {m : String} {r}, its.lookup m = none → ¬ Content T M its m r
  | [], _, _, _, h => h
  | (k, i) :: its, m, r, h, hc => by
    by_cases e : m = k
    · subst e; simp at h
    · simp only [List.lookup_cons, beq_eq_false_iff_ne.2 e] at h
      exact content_none h ((content_ne e).1 hc)

/-- What the two runs have in common after every node: a statement sees the same under its own names, and the tables hold the same rows. -/
structure Beside (ρ : String → String → String) (S : String → Prop) (reads : String → String → Bool) (tabs : List String) (T : String → Tables) (T' : Tables)
    (M : String → Meaning) (its its' : List (String × Item)) : Prop where
  sees : ∀ n, S n → ∀ m, reads n m = true → ∀ r, seen (T n) (M n) its m r ↔ seen T' (M n) its' (ρ n m) r
  tables : ∀ m ∈ tabs, (its.lookup m = none ∧ its'.lookup m = none) ∨ ∃ rows, its.lookup m = some (.table rows) ∧ its'.lookup m = some (.table rows)

theorem Beside.same (hg : Names ρ τ S reads T T') {its its'} (h : Beside ρ S reads tabs T T' M its its') {n : String} (hn : S n) :
    SameTables (reads n) (ρ n) (seen (T n) (M n) its) (seen T' (M n) its') := ⟨h.sees n hn, (hg.work n hn).1, (hg.work n hn).2⟩

theorem Beside.written (hg : Names ρ τ S reads T T') {its its'} (h : Beside ρ S reads tabs T T' M its its') {n : String} (hn : S n) {s : Stmt}
    (hs : s.scan.only (reads n) = true) (r) : Written (T n) (M n) its s r ↔ Written T' (M n) its' (s.rename (ρ n)) r := by
  have hw : (s.rename (ρ n)).written = s.written := rfl
  unfold Written; rw [hw]
  exact exists_congr fun _ => and_congr_left fun _ => Stmt.ev_rename (M := M n) (τ := τ n) (h.same hg hn) (hg.back n hn) hs

/-- 意味: 条件のある文が得る内容は、読む名前を書き直しても同じである。 -/
theorem Beside.ran (hg : Names ρ τ S reads T T') {its its'} (h : Beside ρ S reads tabs T T' M its its') {n : String} (hn : S n) {s : Stmt} {g : Option Core.Gate}
    (hs : s.scan.only (reads n) = true) (hr : ∀ c, g = some c → ∀ m ∈ c.reads, reads n m = true ∧ ρ n m = m) (r) :
    Ran (T n) (M n) its g s r ↔ Ran T' (M n) its' g (s.rename (ρ n)) r := by
  cases g with
  | none => exact h.written hg hn hs r
  | some g =>
    have hr := hr g rfl
    obtain ⟨h1, h2⟩ := hr g.flag (.head _)
    unfold Ran
    refine exists_congr fun res => and_congr (by rw [h.sees n hn _ h1, h2]) ?_
    cases res with
    | error e => exact Iff.rfl
    | ok l =>
      refine or_congr (and_congr_right fun _ => h.written hg hn hs r) (and_congr_right fun _ => ?_)
      cases hb : g.before with
      | none => exact Iff.rfl
      | some b =>
        obtain ⟨h3, h4⟩ := hr b (by simp [Core.Gate.reads, hb])
        have := h.written hg hn (s := s.keeps b) h3 r
        rwa [show (s.keeps b).rename (ρ n) = (s.rename (ρ n)).keeps (ρ n b) from rfl, h4] at this

theorem Beside.table {its its'} (h : Beside ρ S reads tabs T T' M its its') {k : String} {s : Stmt} {g : Option Core.Gate} (hf : Fine ρ cp S reads tabs ⟨k, false, s, g⟩) (rows) :
    Beside ρ S reads tabs T T' M ((k, .table rows) :: its) ((k, .table rows) :: its') := by
  obtain ⟨-, -, -, hk⟩ := hf.statement rfl
  refine ⟨fun n hn m hm r => ?_, fun m hm => ?_⟩
  · by_cases e : m = k
    · subst e
      rw [(hk n hn m hm).2 rfl]
      unfold seen; simp only [↓reduceIte]
    · rw [seen_ne e, seen_ne fun e' => e ((hk n hn m hm).1 e')]
      exact h.sees n hn m hm r
  · by_cases e : m = k
    · subst e; exact .inr ⟨rows, by simp, by simp⟩
    · simp only [List.lookup_cons, beq_eq_false_iff_ne.2 e]; exact h.tables m hm

theorem Beside.view (hg : Names ρ τ S reads T T') {its its'} (h : Beside ρ S reads tabs T T' M its its') {k : String} {s : Stmt}
    (hf : Fine ρ cp S reads tabs ⟨k, true, s, none⟩) :
    Beside ρ S reads tabs T T' M ((k, .view s) :: its) (((cp k s).map fun v => (v.1, Item.view v.2)).reverse ++ (k, .view s) :: its') := by
  obtain ⟨hk, hc, hnd, hr⟩ := hf.view rfl
  have names : ∀ {vs : List (String × Stmt)}, (∀ v ∈ vs, v ∈ cp k s) → ∀ {i}, i ∈ (vs.map fun v => (v.1, Item.view v.2)).reverse → ∃ v ∈ cp k s, i.1 = v.1 := by
    intro vs hv i hi
    obtain ⟨v, h1, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hi)
    exact ⟨v, hv v h1, rfl⟩
  -- a name of a reader that is not the view is found where it was
  have other : ∀ {vs : List (String × Stmt)}, (∀ v ∈ vs, v ∈ cp k s) → ∀ n, S n → ∀ m, reads n m = true → m ≠ k → ∀ r,
      seen (T n) (M n) its m r ↔ seen T' (M n) ((vs.map fun v => (v.1, Item.view v.2)).reverse ++ (k, .view s) :: its') (ρ n m) r := by
    intro vs hv n hn m hm e r
    obtain ⟨h1, h2⟩ := (hr n hn).1 m hm e
    rw [seen_skip fun i hi => by obtain ⟨v, hv, e⟩ := names hv hi; rw [e]; exact fun e => h2 v hv e.symm, seen_ne h1]
    exact h.sees n hn m hm r
  refine ⟨fun n hn m hm r => ?_, fun m hm => ?_⟩
  · by_cases e : m = k
    · subst e
      obtain ⟨⟨q, ho, hwork, part⟩, hcase⟩ := (hr n hn).2 hm
      conv => lhs; unfold seen
      simp only [↓reduceIte]
      rcases hcase with ⟨e1, e2⟩ | hin
      · rw [e1, seen_skip fun i hi => by obtain ⟨v, hv, e⟩ := names (fun _ h => h) hi; rw [e]; exact (hc v hv).1]
        conv => rhs; unfold seen
        simp only [↓reduceIte]
        refine exists_congr fun res => and_congr_left fun _ => ?_
        have := Stmt.ev_rename (M := M n) (τ := τ n) (res := res) (T := seen (T n) (M n) its) (T' := seen T' (M n) its')
          ⟨fun m' hm' r => h.sees n hn m' (part m' hm').1 r, hwork, (hg.work n hn).2⟩ (fun m' hm' => hg.back n hn m' (part m' hm').1) ho
        rwa [show s.rename (ρ n) = s from e2] at this
      · obtain ⟨pre, post, hcp⟩ := List.append_of_mem hin
        rw [hcp, List.map_append, List.map_cons, List.nodup_append] at hnd
        have hpost : ∀ v ∈ post, v.1 ≠ ρ n m := fun v hv e => (List.nodup_cons.1 hnd.2.1).1 (List.mem_map.2 ⟨v, hv, e⟩)
        have hsub : ∀ v ∈ pre, v ∈ cp m s := fun v hv => by rw [hcp]; exact List.mem_append_left _ hv
        rw [hcp, List.map_append, List.reverse_append, List.map_cons, List.reverse_cons, List.append_assoc, List.append_assoc,
          seen_skip fun i hi => by obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hi); exact hpost v hv]
        conv => rhs; unfold seen
        simp only [List.cons_append, List.nil_append, ↓reduceIte]
        refine exists_congr fun res => and_congr_left fun _ => ?_
        exact Stmt.ev_rename (M := M n) (τ := τ n) (res := res)
          ⟨fun m' hm' r => other hsub n hn m' (part m' hm').1 (part m' hm').2 r, hwork, (hg.work n hn).2⟩ (fun m' hm' => hg.back n hn m' (part m' hm').1) ho
    · rw [seen_ne e]; exact other (fun _ h => h) n hn m hm e r
  · have e : m ≠ k := fun e => hk (e ▸ hm)
    rw [lookup_skip fun i hi => by obtain ⟨v, hv, e⟩ := names (fun _ h => h) hi; rw [e]; exact fun e => (hc v hv).2 (e ▸ hm)]
    simp only [List.lookup_cons, beq_eq_false_iff_ne.2 e]; exact h.tables m hm

/-! ### Runs -/

/-- 意味: 途中の `its` から残りのノードを実行した後の、対象の行の集まりか、エラー。入力は、文ごとに変わってよい。 -/
def EndsAt (T : String → Tables) (M : String → Meaning) (target : String) (its : List (String × Item)) (nodes : List Node) (r : Except Err (List (List Value))) : Prop :=
  (∃ out, Nodes.EvAt T M its nodes (.ok out) ∧ Content (T target) (M target) out target r) ∨ ∃ e, r = .error e ∧ Nodes.EvAt T M its nodes (.error e)

/-- 意味: `EndsAt` と同じことを、1 つのデータベースについて述べたもの。 -/
def Ends (T : Tables) (M : String → Meaning) (target : String) (its : List (String × Item)) (nodes : List Node) (r : Except Err (List (List Value))) : Prop :=
  (∃ out, Nodes.Ev T M its nodes (.ok out) ∧ Content T (M target) out target r) ∨ ∃ e, r = .error e ∧ Nodes.Ev T M its nodes (.error e)

theorem endsAt_iff {nodes : List Node} {target r} : Pipeline.EvAt T M nodes target r ↔ EndsAt T M target [] nodes r :=
  ⟨fun h => by cases h with | content a b => exact .inl ⟨_, a, b⟩ | fail a => exact .inr ⟨_, rfl, a⟩,
    fun h => by rcases h with ⟨_, a, b⟩ | ⟨_, rfl, a⟩; exact .content a b; exact .fail a⟩

theorem ends_iff {T : Tables} {nodes : List Node} {target r} : Pipeline.Ev T M nodes target r ↔ Ends T M target [] nodes r :=
  ⟨fun h => by cases h with | content a b => exact .inl ⟨_, a, b⟩ | fail a => exact .inr ⟨_, rfl, a⟩,
    fun h => by rcases h with ⟨_, a, b⟩ | ⟨_, rfl, a⟩; exact .content a b; exact .fail a⟩

theorem endsAt_view {its n s rest target r} : EndsAt T M target its (⟨n, true, s, none⟩ :: rest) r ↔ EndsAt T M target ((n, .view s) :: its) rest r := by
  have h : ∀ {res}, Nodes.EvAt T M its (⟨n, true, s, none⟩ :: rest) res ↔ Nodes.EvAt T M ((n, .view s) :: its) rest res :=
    ⟨fun h => by cases h with | view h => exact h, .view⟩
  simp only [EndsAt, h]

theorem ends_view {T : Tables} {its n s rest target r} : Ends T M target its (⟨n, true, s, none⟩ :: rest) r ↔ Ends T M target ((n, .view s) :: its) rest r := by
  have h : ∀ {res}, Nodes.Ev T M its (⟨n, true, s, none⟩ :: rest) res ↔ Nodes.Ev T M ((n, .view s) :: its) rest res :=
    ⟨fun h => by cases h with | view h => exact h, .view⟩
  simp only [Ends, h]

theorem ends_views {T : Tables} {rest target r} : ∀ {vs : List (String × Stmt)} {its : List (String × Item)},
    Ends T M target its (vs.map (fun v => ⟨v.1, true, v.2, none⟩) ++ rest) r ↔ Ends T M target ((vs.map fun v => (v.1, Item.view v.2)).reverse ++ its) rest r
  | [], _ => Iff.rfl
  | v :: vs, its => by
    simp only [List.map_cons, List.cons_append, List.reverse_cons, List.append_assoc, List.nil_append]
    exact ends_view.trans ends_views

theorem endsAt_table {its n s g rest target r} : EndsAt T M target its (⟨n, false, s, g⟩ :: rest) r ↔
    (∃ rows, Ran (T n) (M n) its g s (.ok rows) ∧ EndsAt T M target ((n, .table rows) :: its) rest r) ∨ ∃ e, r = .error e ∧ Ran (T n) (M n) its g s (.error e) := by
  constructor
  · rintro (⟨out, h, hc⟩ | ⟨e, rfl, h⟩)
    · cases h with
      | table a b => exact .inl ⟨_, a, .inl ⟨_, b, hc⟩⟩
    · cases h with
      | table a b => exact .inl ⟨_, a, .inr ⟨_, rfl, b⟩⟩
      | fail a => exact .inr ⟨_, rfl, a⟩
  · rintro (⟨rows, a, ⟨out, b, hc⟩ | ⟨e, rfl, b⟩⟩ | ⟨e, rfl, a⟩)
    · exact .inl ⟨out, .table a b, hc⟩
    · exact .inr ⟨e, rfl, .table a b⟩
    · exact .inr ⟨e, rfl, .fail a⟩

theorem ends_table {T : Tables} {its n s g rest target r} : Ends T M target its (⟨n, false, s, g⟩ :: rest) r ↔
    (∃ rows, Ran T (M n) its g s (.ok rows) ∧ Ends T M target ((n, .table rows) :: its) rest r) ∨ ∃ e, r = .error e ∧ Ran T (M n) its g s (.error e) := by
  constructor
  · rintro (⟨out, h, hc⟩ | ⟨e, rfl, h⟩)
    · cases h with
      | table a b => exact .inl ⟨_, a, .inl ⟨_, b, hc⟩⟩
    · cases h with
      | table a b => exact .inl ⟨_, a, .inr ⟨_, rfl, b⟩⟩
      | fail a => exact .inr ⟨_, rfl, a⟩
  · rintro (⟨rows, a, ⟨out, b, hc⟩ | ⟨e, rfl, b⟩⟩ | ⟨e, rfl, a⟩)
    · exact .inl ⟨out, .table a b, hc⟩
    · exact .inr ⟨e, rfl, .table a b⟩
    · exact .inr ⟨e, rfl, .fail a⟩

theorem ends_same (hg : Names ρ τ S reads T T') {target : String} (ht : target ∈ tabs) : ∀ {nodes : List Node} {its its' : List (String × Item)},
    (∀ x ∈ nodes, Fine ρ cp S reads tabs x) → Beside ρ S reads tabs T T' M its its' → ∀ r,
      EndsAt T M target its nodes r ↔ Ends T' M target its' (splitBy ρ cp nodes) r
  | [], its, its', _, hb, r => by
    have : Content (T target) (M target) its target r ↔ Content T' (M target) its' target r := by
      rcases hb.tables target ht with ⟨h1, h2⟩ | ⟨rows, h1, h2⟩
      · exact iff_of_false (content_none h1) (content_none h2)
      · exact (content_table h1).trans (content_table h2).symm
    constructor
    · rintro (⟨out, h, hc⟩ | ⟨e, rfl, h⟩) <;> cases h
      exact .inl ⟨_, .nil, this.1 hc⟩
    · rintro (⟨out, h, hc⟩ | ⟨e, rfl, h⟩) <;> cases h
      exact .inl ⟨_, .nil, this.2 hc⟩
  | ⟨n, true, s, some g⟩ :: rest, its, its', hf, hb, r => nomatch ((hf _ (.head _)).gate g rfl).1
  | ⟨n, true, s, none⟩ :: rest, its, its', hf, hb, r => by
    rw [endsAt_view, splitBy, ends_view, ends_views]
    exact ends_same hg ht (fun x hx => hf x (.tail _ hx)) (hb.view hg (hf _ (.head _))) r
  | ⟨n, false, s, g⟩ :: rest, its, its', hf, hb, r => by
    have h1 := hf _ (.head _)
    obtain ⟨hn, -, ho, -⟩ := h1.statement rfl
    rw [endsAt_table, splitBy, ends_table]
    refine or_congr (exists_congr fun rows => and_congr (hb.ran hg hn ho (fun c hc => (h1.gate c hc).2) _) ?_) (exists_congr fun e => and_congr_right fun _ => hb.ran hg hn ho (fun c hc => (h1.gate c hc).2) _)
    exact ends_same hg ht (fun x hx => hf x (.tail _ hx)) (hb.table h1 rows) r

end Split

/-- 題名: 入力が文ごとに変わってよい実行と、読み取りごとに名前を分けた 1 つのデータベースの上の実行とでは、対象に許される結果が同じである

**Both directions.** No history of the inputs is lost, so what is proved over one database holds however the inputs change; and none is
invented, so a counterexample over one database is a history of the inputs.

変数:
* `nodes`、`target` — 依存の順に並んだノードと、対象の名前。対象は、文が作るテーブル
* `ρ` — 読み取りの名前。例: 文 `mart.b` の読む `raw.orders` は `raw.orders@mart.b`
* `cp` — ビューの写し
* `S` — 実行する文の名前
* `tabs` — 文の作るテーブルの名前 -/
theorem Pipeline.split_same {ρ τ : String → String → String} {cp : String → Stmt → List (String × Stmt)} {S : String → Prop} {reads : String → String → Bool}
    {tabs : List String} {T : String → Tables} {T' : Tables} {M : String → Meaning} (hg : Split.Names ρ τ S reads T T') {nodes : List Node} {target : String}
    (hf : ∀ x ∈ nodes, Split.Fine ρ cp S reads tabs x) (ht : target ∈ tabs) (r) :
    Pipeline.EvAt T M nodes target r ↔ Pipeline.Ev T' M (splitBy ρ cp nodes) target r := by
  rw [Split.endsAt_iff, Split.ends_iff]
  exact Split.ends_same hg ht hf ⟨fun n hn m hm r => by unfold seen; exact hg.holds n hn m hm r, fun _ _ => .inl ⟨rfl, rfl⟩⟩ r

/-- 題名: どのノードも論理ビューなら、入力を読むのは対象を読む文だけなので、入力は 1 つのデータベースである -/
theorem Pipeline.evAt_views {T : String → Tables} {M : String → Meaning} {nodes : List Node} (h : ∀ x ∈ nodes, x.isView = true) {target : String} (r) :
    Pipeline.EvAt T M nodes target r ↔ Pipeline.Ev (T target) M nodes target r := by
  have key : ∀ {nodes : List Node} {its : List (String × Item)}, (∀ x ∈ nodes, x.isView = true) → (Split.EndsAt T M target its nodes r ↔ Split.Ends (T target) M target its nodes r) := by
    intro nodes
    induction nodes with
    | nil =>
      intro its _
      constructor <;> rintro (⟨out, h, hc⟩ | ⟨e, rfl, h⟩) <;> cases h <;> exact .inl ⟨_, .nil, hc⟩
    | cons x rest ih =>
      obtain ⟨n, b, s, g⟩ := x
      intro its hv
      obtain rfl : b = true := hv _ (.head _)
      cases g with
      | some g => constructor <;> rintro (⟨out, h, hc⟩ | ⟨e, rfl, h⟩) <;> cases h
      | none =>
      rw [Split.endsAt_view, Split.ends_view]
      exact ih fun x hx => hv x (.tail _ hx)
  rw [Split.endsAt_iff, Split.ends_iff]; exact key h

end Flowtract.GoogleSql.Tree
