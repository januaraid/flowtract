import Flowtract.GoogleSql.Core.Established

/-!
# Flowtract.GoogleSql.Core.Paths — a pipeline whose tables may have a state before the run

What a node does can depend on whether its table is there. An incremental table is created the first
time, updated afterwards, and created anew by a full refresh. A closure of `Core.Closure` is one
sequence of statements, so a pipeline with such nodes is a **family of closures**, one for every
combination of these cases (`Stages.closure`), and everything proved about closures holds for
each member.

* The state of a table before the run is in the input database, **under the name of the node**.
  What the node makes has the name `after n`, and later nodes read that name. So a statement that
  reads the table itself reads the state, and nothing is ever overwritten.
* A script of several statements is a `Segment`: every statement gives a new version of a table, under
  a name of its own; the last one is `after n`. That a failing statement ends the run, and that a later
  statement reads what an earlier one wrote, is the meaning of a closure.
* Which member of the family a run takes is decided by the input database (is the table there?)
  and by whether a full refresh is asked for. A property is required of every member, so the flag needs no place in the
  world of a run: a run with the flag and one without it are both runs the project permits.

`Stages.WellTyped` checks all members at once, without going through the combinations.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 自分のテーブルの状態に応じて処理が変わるノードについて、1 回の実行がどの場合にあたるか。実行の前にテーブルがあるかと、
全件更新が求められているか。 -/
structure Branch where
  present : Bool
  refresh : Bool
  deriving DecidableEq, Repr

/-- 意味: 1 つのノードの中で順に実行する文。どの文も、新しい名前のテーブルを作る。名前、問い合わせ、結果の列の型の並び。 -/
abbrev Segment := List (String × Rel × List SqlType)

def Segment.closure (s : Segment) : Closure := s.map fun x => (x.1, .table x.2.1 x.2.2)

/-- 意味: 自分のテーブルの、実行の前の状態に応じて処理が変わるノード。
* `cols` — テーブルの列の型。実行の前の状態も、実行の後の内容も、この列を持つ。
* `create` — テーブルがまだ無いときの処理。
* `update` — テーブルがあるときの処理。実行の前の内容を読んでよい。
* `refresh` — 全件更新のときの処理。全件更新が許されていなければ「なし」。 -/
structure Update where
  cols : List SqlType
  create : Segment
  update : Segment
  refresh : Option Segment

/-- 意味: パイプラインのノード。テーブル、論理ビュー、実行の前の状態に応じて処理が変わるテーブルのどれか。 -/
inductive Stage where
  | table (q : Rel) (cols : List SqlType)
  | view (q : Rel) (cols : List SqlType)
  | update (u : Update)

abbrev Stages := List (String × Stage)

/-- 意味: ノード `n` が作る、実行の後のテーブルの、モデルの中での名前。名前 `n` そのものは、実行の前の状態を指す。 -/
def after (n : String) : String := n ++ "@after"

/-- 意味: その場合に実行する文の並び。全件更新が求められても、許されていなければ、ふつうの実行をする。 -/
def Update.segment (u : Update) (b : Branch) : Segment :=
  let usual := if b.present then u.update else u.create
  if b.refresh then u.refresh.getD usual else usual

/-- 意味: 名前のノードが、実行の前の状態を持つノードなら、その定義。 -/
def Stage.state? : Stage → Option Update
  | .update u => some u
  | _ => none

def Stage.isView : Stage → Bool
  | .view .. => true
  | _ => false

/-- 意味: 1 つのノードの、その場合の処理。 -/
def Stage.closure (n : String) (b : Branch) : Stage → Closure
  | .table q cols => [(n, .table q cols)]
  | .view q cols => [(n, .view q cols)]
  | .update u => (u.segment b).closure

namespace Stages

/-- 意味: パイプラインの、1 つの場合の閉包。`p` は、ノードごとの場合。 -/
def closure (es : Stages) (p : String → Branch) : Closure := es.flatMap fun x => x.2.closure x.1 (p x.1)

/-- 意味: 実行の前の状態を持つノードの、名前と定義。 -/
def states (es : Stages) : List (String × Update) := es.filterMap fun x => x.2.state?.map (x.1, ·)

/-- 意味: 名前のノードの結果が、閉包の中で持つ名前。 -/
def final (es : Stages) (n : String) : String := if (es.states.lookup n).isSome then after n else n

/-- 意味: その場合に、入力に加わるテーブル。実行の前にあるテーブルの状態。 -/
def stateDecls (es : Stages) (p : String → Branch) (D : Decls) : Decls :=
  { D with tables := fun n => match es.states.lookup n with
      | some u => if (p n).present then some u.cols else none
      | none => D.tables n }

end Stages

/-! ## Types -/

/-- 意味: `D` にある表が、`D'` にも同じ列で在り、契約が同じであること。 -/
structure Decls.Within (D D' : Decls) : Prop where
  tables : ∀ n ts, D.tables n = some ts → D'.tables n = some ts
  contracts : D.contracts = D'.contracts

section
variable {D D' : Decls} (h : D.Within D')
include h

theorem Decls.Within.contract (f : Callee) : D.contract? f = D'.contract? f := by unfold Decls.contract?; rw [h.contracts]

theorem Decls.Within.agg (a : AggFn) (ts : List SqlType) : a.type? D ts = a.type? D' ts := by
  cases a <;> first | rfl | simp only [AggFn.type?, h.contract]

theorem Decls.Within.win (f : WinFn) (ts : List SqlType) : f.type? D ts = f.type? D' ts := by
  cases f <;> first | rfl | exact h.agg _ ts | simp only [WinFn.type?, h.contract]

theorem Decls.Within.aggs (os ts : List SqlType) : ∀ l, aggTypes? D os ts l = aggTypes? D' os ts l
  | [] => rfl
  | a :: l => by simp only [aggTypes?, Decls.Within.aggs os ts l, h.agg]

/-- 題名: 読める表が増えても、付いていた型は変わらない -/
theorem Decls.Within.type : ∀ (q : Rel) (os : List SqlType) {us : List SqlType}, q.type? D os = some us → q.type? D' os = some us
  | .scan n, _, _, e => h.tables n _ e
  | .values .., _, _, e => e
  | .filter p q, os, _, e | .project es q, os, _, e | .unnest e' o q, os, _, e | .distinct q, os, _, e | .limit o n q, os, _, e
  | .agg keys aggs q, os, _, e | .window part order f args q, os, _, e
  | .call f consts args q, os, _, e | .rowwise f consts is n q, os, _, e | .table f consts q, os, _, e => by
    simp only [Rel.type?] at e ⊢
    cases hq : q.type? D os with
    | none => simp [hq] at e
    | some ts =>
      rw [Decls.Within.type q os hq]
      first
        | simpa only [hq] using e
        | simpa only [hq, ← h.aggs] using e
        | (simp only [hq] at e; rw [← show f.type? D = f.type? D' from funext (h.win f)]; exact e)
        | (simp only [hq] at e; rw [← h.contract]; exact e)
  | .join k a b on l r, os, _, e | .union l r, os, _, e => by
    simp only [Rel.type?] at e ⊢
    cases hl : l.type? D os with
    | none => simp [hl] at e
    | some ts =>
      cases hr : r.type? D os with
      | none => simp [hl, hr] at e
      | some us => rw [Decls.Within.type l os hl, Decls.Within.type r os hr]; simpa only [hl, hr] using e
  | .apply k n sub q, os, us, e => by
    simp only [Rel.type?] at e ⊢
    cases hq : q.type? D os with
    | none => simp [hq] at e
    | some ts =>
      rw [Decls.Within.type q os hq]
      simp only [hq] at e ⊢
      split at e
      · rename_i hn
        rw [ite_eq_left hn]
        cases hs : sub.type? D ts with
        | none => simp [hs] at e
        | some vs => rw [Decls.Within.type sub ts hs]; simpa only [hs] using e
      · cases e

theorem Decls.Within.set (n : String) (cols : List SqlType) : (D.set n cols).Within (D'.set n cols) where
  tables m ts e := by
    simp only [Decls.set] at e ⊢
    split at e
    · rename_i hm; simpa [hm] using e
    · rename_i hm; simpa [hm] using h.tables m ts e
  contracts := h.contracts

end

theorem Closure.typed_within : ∀ (nodes : Closure) {D D' : Decls} {vs : Views}, D.Within D' → Closure.typed D vs nodes = true →
    Closure.typed D' vs nodes = true
  | [], _, _, _, _, _ => rfl
  | (n, .view q cols) :: rest, _, _, _, h, e => by
    simp only [Closure.typed, Bool.and_eq_true, decide_eq_true_eq] at e ⊢
    exact ⟨h.type _ _ e.1, typed_within rest h e.2⟩
  | (n, .table q cols) :: rest, _, _, _, h, e => by
    simp only [Closure.typed, Bool.and_eq_true, decide_eq_true_eq] at e ⊢
    exact ⟨h.type _ _ e.1, typed_within rest (h.set n cols) e.2⟩

/-! ## All cases at once -/

/-- 意味: 文の並びの後で読める表。 -/
def Segment.decls (D : Decls) (s : Segment) : Decls := s.foldl (fun D x => D.set x.1 x.2.2) D

/-- 意味: 文の並びの名前が互いに異なり、どの問い合わせにも型が付き、最後の文が、列 `cols` を持つ表 `out` を作ること。 -/
def Segment.ok (D : Decls) (vs : Views) (out : String) (cols : List SqlType) (s : Segment) : Bool :=
  Closure.typed D vs s.closure && decide (s.map (·.1)).Nodup && decide (s.getLast?.map (fun x => (x.1, x.2.2)) = some (out, cols))

/-- 意味: ノードが閉包の中で使う名前のすべて。実行の前の状態の名前も含む。 -/
def Stage.names (n : String) : Stage → List String
  | .table .. | .view .. => [n]
  | .update u => n :: ((u.create ++ u.update ++ u.refresh.getD []).map (·.1)).eraseDups

/-- 意味: ノードが書く列の型のすべて。 -/
def Stage.written : Stage → List SqlType
  | .table _ cols | .view _ cols => cols
  | .update u => u.cols ++ (u.create ++ u.update ++ u.refresh.getD []).flatMap (·.2.2)

namespace Stages

def names (es : Stages) : List String := es.flatMap fun x => x.2.names x.1

/-- 意味: どのノードの、どの場合の問い合わせにも型が付くこと。作成と全件更新の処理は、実行の前の状態を読めない。後のノードは、
ノードが作った表だけを読める。 -/
def typed (D : Decls) : Views → Stages → Bool
  | _, [] => true
  | vs, (n, .view q cols) :: rest => decide ((vs.plan q).type? D [] = some cols) && typed D ((n, vs.plan q) :: vs) rest
  | vs, (n, .table q cols) :: rest => decide ((vs.plan q).type? D [] = some cols) && typed (D.set n cols) vs rest
  | vs, (n, .update u) :: rest =>
    u.create.ok D vs (after n) u.cols && u.update.ok (D.set n u.cols) vs (after n) u.cols &&
      (u.refresh.all fun s => s.ok D vs (after n) u.cols) && typed (D.set (after n) u.cols) vs rest

/-- 意味: パイプラインの形が整っていること。どの場合の閉包も `Closure.WellTyped` である（`WellTyped.closure`）。 -/
structure WellTyped (D : Decls) (es : Stages) : Prop where
  names : es.names.Nodup
  inputs : ∀ n ∈ es.names, D.tables n = none
  types : typed D [] es = true
  columns : ∀ x ∈ es, x.2.written.all SqlType.exists = true

instance {D : Decls} {es : Stages} : Decidable (WellTyped D es) :=
  decidable_of_iff (es.names.Nodup ∧ (∀ n ∈ es.names, D.tables n = none) ∧ typed D [] es = true ∧
    ∀ x ∈ es, x.2.written.all SqlType.exists = true) ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩

end Stages

theorem Segment.closure_names (s : Segment) : s.closure.map (·.1) = s.map (·.1) := by simp [Segment.closure, Function.comp_def]

theorem Segment.typed_append : ∀ (s : Segment) {D : Decls} {vs : Views} {rest : Closure},
    Closure.typed D vs (s.closure ++ rest) = (Closure.typed D vs s.closure && Closure.typed (s.decls D) vs rest)
  | [], _, _, _ => rfl
  | x :: s, D, vs, rest => by
    have := Segment.typed_append s (D := D.set x.1 x.2.2) (vs := vs) (rest := rest)
    simp only [Segment.closure, Segment.decls, List.map_cons, List.cons_append, Closure.typed, List.foldl_cons, Bool.and_assoc] at this ⊢
    rw [this]

theorem Segment.decls_other : ∀ (s : Segment) {D : Decls} {m : String}, m ∉ s.map (·.1) → (s.decls D).tables m = D.tables m
  | [], _, _, _ => rfl
  | x :: s, D, m, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    exact (Segment.decls_other s (D := D.set x.1 x.2.2) h.2).trans (by simp [Decls.set, h.1])

theorem Segment.decls_contracts : ∀ (s : Segment) {D : Decls}, (s.decls D).contracts = D.contracts
  | [], _ => rfl
  | x :: s, D => Segment.decls_contracts s (D := D.set x.1 x.2.2)

theorem Segment.decls_last {s : Segment} {D : Decls} {out : String} {cols : List SqlType}
    (h : s.getLast?.map (fun x => (x.1, x.2.2)) = some (out, cols)) : (s.decls D).tables out = some cols := by
  obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.1 h
  cases he
  obtain ⟨s', rfl⟩ := List.getLast?_eq_some_iff.1 hx
  simp [Segment.decls, List.foldl_append, Decls.set]

theorem Update.segment_cases (u : Update) (b : Branch) :
    u.segment b = u.create ∨ (b.present = true ∧ u.segment b = u.update) ∨ ∃ s, u.refresh = some s ∧ u.segment b = s := by
  unfold Update.segment
  cases hr : u.refresh <;> cases b.present <;> cases b.refresh <;> simp

theorem Stage.closure_names (n : String) (b : Branch) (x : Stage) : ∀ m ∈ (x.closure n b).map (·.1),
    m ∈ x.names n ∧ (x.state?.isSome → m ∈ (x.names n).tail) := by
  cases x with
  | table q cols | view q cols => simp [Stage.closure, Stage.names, Stage.state?]
  | update u =>
    intro m hm
    rw [Stage.closure, Segment.closure_names] at hm
    have : m ∈ ((u.create ++ u.update ++ u.refresh.getD []).map (·.1)).eraseDups := by
      rw [List.mem_eraseDups]
      rcases u.segment_cases b with h | ⟨-, h⟩ | ⟨s, hs, h⟩ <;> rw [h] at hm <;> simp only [List.map_append, List.mem_append]
      · exact .inl (.inl hm)
      · exact .inl (.inr hm)
      · exact .inr (by simpa [hs] using hm)
    exact ⟨List.mem_cons_of_mem _ this, fun _ => this⟩

namespace Stages

variable {p : String → Branch}

theorem mem_states {es : Stages} {n : String} {u : Update} : (n, u) ∈ es.states ↔ (n, .update u) ∈ es := by
  simp only [states, List.mem_filterMap, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨m, x⟩, hx, v, hv, he⟩
    cases x <;> simp only [Stage.state?] at hv <;> cases hv
    cases he; exact hx
  · exact fun h => ⟨_, h, u, rfl, rfl⟩

theorem lookup_state {es : Stages} {n : String} {u : Update} (h : es.states.lookup n = some u) : (n, .update u) ∈ es := by
  refine mem_states.1 ?_
  generalize es.states = l at h
  induction l with
  | nil => cases h
  | cons a l ih =>
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; simp_all
    · exact List.mem_cons_of_mem _ (ih h)

theorem names_cons (x : String × Stage) (es : Stages) : names (x :: es) = x.2.names x.1 ++ names es := rfl

theorem closure_cons (x : String × Stage) (es : Stages) : closure (x :: es) p = x.2.closure x.1 (p x.1) ++ closure es p := rfl

theorem state_mem_names {es : Stages} {n : String} {u : Update} (h : (n, .update u) ∈ es) : n ∈ es.names :=
  List.mem_flatMap.2 ⟨_, h, List.mem_cons_self⟩

private theorem typed_closure : ∀ (es : Stages) {D D' : Decls} {vs : Views}, D.Within D' →
    (∀ n u, (n, .update u) ∈ es → (p n).present = true → D'.tables n = some u.cols) →
    es.names.Nodup → (∀ m ∈ es.names, D.tables m = none) → typed D vs es = true → Closure.typed D' vs (es.closure p) = true
  | [], _, _, _, _, _, _, _, _ => rfl
  | (n, .view q cols) :: rest, D, D', vs, hw, hs, hn, hf, h => by
    simp only [typed, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [closure_cons, Stage.closure, List.cons_append, List.nil_append, Closure.typed, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hw.type _ _ h.1, typed_closure rest hw (fun m u hm => hs m u (List.mem_cons_of_mem _ hm)) (List.nodup_append.1 hn).2.1
      (fun m hm => hf m (List.mem_append_right _ hm)) h.2⟩
  | (n, .table q cols) :: rest, D, D', vs, hw, hs, hn, hf, h => by
    simp only [typed, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [closure_cons, Stage.closure, List.cons_append, List.nil_append, Closure.typed, Bool.and_eq_true, decide_eq_true_eq]
    obtain ⟨-, h2, h3⟩ := List.nodup_append.1 hn
    have ne : ∀ m ∈ (names rest), m ≠ n := fun m hm e => h3 n (by simp [Stage.names]) m hm e.symm
    refine ⟨hw.type _ _ h.1, typed_closure rest (hw.set n cols) (fun m u hm hp => ?_) h2 (fun m hm => ?_) h.2⟩
    · simp only [Decls.set, ne m (state_mem_names hm), ↓reduceIte]
      exact hs m u (List.mem_cons_of_mem _ hm) hp
    · simp only [Decls.set, ne m hm, ↓reduceIte]
      exact hf m (List.mem_append_right _ hm)
  | (n, .update u) :: rest, D, D', vs, hw, hs, hn, hf, h => by
    rw [names_cons] at hn
    simp only [typed, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hc, hu⟩, hr⟩, ht⟩ := h
    obtain ⟨-, h2, h3⟩ := List.nodup_append.1 hn
    have hin : ∀ m ∈ (u.segment (p n)).map (·.1), m ∈ Stage.names n (.update u) := fun m hm =>
      (Stage.closure_names n (p n) (.update u) m (by rw [Stage.closure, Segment.closure_names]; exact hm)).1
    have ok : ∃ D₀ : Decls, D₀.Within D' ∧ (u.segment (p n)).ok D₀ vs (after n) u.cols = true := by
      rcases u.segment_cases (p n) with e | ⟨hp, e⟩ | ⟨s, hs', e⟩ <;> rw [e]
      · exact ⟨D, hw, hc⟩
      · refine ⟨D.set n u.cols, ⟨fun m ts hm => ?_, hw.contracts⟩, hu⟩
        simp only [Decls.set] at hm
        split at hm
        · rename_i e'; cases hm; rw [e']; exact hs n u List.mem_cons_self hp
        · exact hw.tables m ts hm
      · exact ⟨D, hw, by simpa [hs'] using hr⟩
    obtain ⟨D₀, h0, ok⟩ := ok
    simp only [Segment.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    have hl : after n ∈ (u.segment (p n)).map (·.1) := by
      obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.1 ok.2
      rw [show after n = x.1 from (congrArg Prod.fst he).symm]; exact List.mem_map_of_mem (List.mem_of_getLast? hx)
    have ne : ∀ m ∈ (names rest), m ∉ (u.segment (p n)).map (·.1) := fun m hm e => h3 m (hin m e) m hm rfl
    rw [closure_cons, Stage.closure, Segment.typed_append, Bool.and_eq_true]
    refine ⟨Closure.typed_within _ h0 ok.1.1, typed_closure rest ⟨fun m ts hm => ?_, ?_⟩ (fun m v hm hp => ?_) h2 (fun m hm => ?_) ht⟩
    · simp only [Decls.set] at hm
      split at hm
      · rename_i e; cases hm; rw [e]; exact Segment.decls_last ok.2
      · rw [Segment.decls_other _ fun e => by rw [hf m (List.mem_append_left _ (hin m e))] at hm; cases hm]
        exact hw.tables m ts hm
    · exact hw.contracts.trans (Segment.decls_contracts _).symm
    · rw [Segment.decls_other _ (ne m (state_mem_names hm))]
      exact hs m v (List.mem_cons_of_mem _ hm) hp
    · have : m ≠ after n := fun e => ne m hm (e ▸ hl)
      simp only [Decls.set, this, ↓reduceIte]
      exact hf m (List.mem_append_right _ hm)

private theorem closure_nodup : ∀ (es : Stages) {D : Decls} {vs : Views}, es.names.Nodup → typed D vs es = true →
    ((es.closure p).map (·.1)).Nodup
  | [], _, _, _, _ => List.nodup_nil
  | (n, x) :: rest, D, vs, hn, h => by
    rw [names_cons] at hn
    obtain ⟨-, h2, h3⟩ := List.nodup_append.1 hn
    have sub : ∀ m ∈ (closure rest p).map (·.1), m ∈ (names rest) := by
      intro m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm
      obtain ⟨z, hz, hy⟩ := List.mem_flatMap.1 hy
      exact List.mem_flatMap.2 ⟨z, hz, (Stage.closure_names z.1 (p z.1) z.2 _ (List.mem_map_of_mem hy)).1⟩
    rw [closure_cons, List.map_append]
    refine List.nodup_append.2 ⟨?_, ?_, fun a ha b hb => h3 a (Stage.closure_names n (p n) x a ha).1 b (sub b hb)⟩
    · cases x with
      | table | view => simp [Stage.closure]
      | update u =>
        simp only [typed, Bool.and_eq_true] at h
        rw [Stage.closure, Segment.closure_names]
        rcases u.segment_cases (p n) with e | ⟨-, e⟩ | ⟨s, hs', e⟩ <;> rw [e]
        · have := h.1.1.1; simp only [Segment.ok, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.2
        · have := h.1.1.2; simp only [Segment.ok, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.2
        · have := h.1.2; simp only [hs', Option.all_some, Segment.ok, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.2
    · cases x <;> simp only [typed, Bool.and_eq_true] at h <;> exact closure_nodup rest h2 h.2

private theorem same_of_mem {α β : Type} {f : α → List β} : ∀ {l : List α}, (l.flatMap f).Nodup → ∀ x ∈ l, ∀ y ∈ l, ∀ a,
    a ∈ f x → a ∈ f y → x = y
  | [], _, _, h, _, _, _, _, _ => nomatch h
  | z :: l, hn, x, hx, y, hy, a, ha, hb => by
    rw [List.flatMap_cons] at hn
    obtain ⟨-, h2, h3⟩ := List.nodup_append.1 hn
    rcases List.mem_cons.1 hx with ex | hx' <;> rcases List.mem_cons.1 hy with ey | hy'
    · rw [ex, ey]
    · exact absurd rfl (h3 a (ex ▸ ha) a (List.mem_flatMap.2 ⟨y, hy', hb⟩))
    · exact absurd rfl (h3 a (ey ▸ hb) a (List.mem_flatMap.2 ⟨x, hx', ha⟩))
    · exact same_of_mem h2 x hx' y hy' a ha hb

theorem lookup_isSome {es : Stages} {n : String} {u : Update} (h : (n, .update u) ∈ es) : ∃ v, es.states.lookup n = some v := by
  have := mem_states.2 h
  generalize es.states = l at this
  induction l with
  | nil => cases this
  | cons a l ih =>
    rw [List.lookup_cons]
    cases e : n == a.1 with
    | true => exact ⟨_, rfl⟩
    | false =>
      rcases List.mem_cons.1 this with rfl | h
      · simp at e
      · exact ih h

/-- A stage with a state is found under its name. -/
theorem lookup_of_mem {es : Stages} (hn : es.names.Nodup) {n : String} {u : Update} (h : (n, .update u) ∈ es) :
    es.states.lookup n = some u := by
  obtain ⟨v, hv⟩ := lookup_isSome h
  have := same_of_mem hn _ h _ (lookup_state hv) n List.mem_cons_self List.mem_cons_self
  simp only [Prod.mk.injEq, Stage.update.injEq, true_and] at this
  rw [hv, this]

/-- No name of a table the run makes is the name of a state. -/
theorem lookup_closure {es : Stages} (hn : es.names.Nodup) {m : String} (hm : m ∈ (closure es p).map (·.1)) :
    es.states.lookup m = none := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm
  obtain ⟨z, hz, hy⟩ := List.mem_flatMap.1 hy
  obtain ⟨h1, h2⟩ := Stage.closure_names z.1 (p z.1) z.2 _ (List.mem_map_of_mem hy)
  cases hl : es.states.lookup y.1 with
  | none => rfl
  | some u =>
    obtain rfl := same_of_mem hn _ hz _ (lookup_state hl) y.1 h1 List.mem_cons_self
    have h3 := (List.pairwise_flatMap.1 hn).1 _ hz
    exact absurd (h2 rfl) (List.nodup_cons.1 h3).1

/-- 題名: 形の整ったパイプラインでは、どのノードにテーブルがあり、どのノードに全件更新が求められたとしても、その場合の閉包は形が整っている

**One check covers every combination of the cases.** -/
theorem WellTyped.closure {D : Decls} {es : Stages} (h : WellTyped D es) (p : String → Branch) :
    Closure.WellTyped (es.stateDecls p D) (es.closure p) := by
  refine ⟨closure_nodup es h.names h.types, fun m hm => ?_, typed_closure es (D := D) ⟨fun n ts hn => ?_, rfl⟩ (fun n u hu hp => ?_) h.names h.inputs h.types, fun x hx => ?_⟩
  · simp only [stateDecls, lookup_closure h.names hm]
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm
    obtain ⟨z, hz, hy⟩ := List.mem_flatMap.1 hy
    exact h.inputs _ (List.mem_flatMap.2 ⟨z, hz, (Stage.closure_names z.1 (p z.1) z.2 _ (List.mem_map_of_mem hy)).1⟩)
  · simp only [stateDecls]
    cases hl : es.states.lookup n with
    | none => exact hn
    | some u => rw [h.inputs n (state_mem_names (lookup_state hl))] at hn; cases hn
  · simp [stateDecls, lookup_of_mem h.names hu, hp]
  · obtain ⟨⟨n, z⟩, hz, hx⟩ := List.mem_flatMap.1 hx
    have hc := h.columns _ hz
    cases z with
    | table q cols | view q cols => cases List.mem_singleton.1 hx; exact hc
    | update u =>
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have : y ∈ u.create ++ u.update ++ u.refresh.getD [] := by
        simp only [List.mem_append]
        rcases u.segment_cases (p n) with e | ⟨-, e⟩ | ⟨s, hs', e⟩ <;> rw [e] at hy
        · exact .inl (.inl hy)
        · exact .inl (.inr hy)
        · exact .inr (by simpa [hs'] using hy)
      refine List.all_eq_true.2 fun t ht => List.all_eq_true.1 hc t ?_
      exact List.mem_append_right _ (List.mem_flatMap.2 ⟨y, this, ht⟩)

end Stages

end Flowtract.GoogleSql.Core
