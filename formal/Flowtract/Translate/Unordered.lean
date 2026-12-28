import Flowtract.Translate.Parallel
import Flowtract.ParallelBegun

/-!
# Flowtract.Translate.Unordered — a delivered closure in which a table is read without a declared order

`step_parallel` speaks of a closure in which the declared dependencies order every reader of a table and its maker. Where the author accepts a read without an order (`Adapter.drawnNodes`), the delivered closure has
a node of its own for the contents the reader may find. That node is no part of the project: the real reader names the table, and nothing makes it wait for the maker. This file compares the real pipeline, run in parallel,
with the list of the nodes that the model evaluates one after another.

* `Delivered.Lines` says which statements stand for which node: those of the project for its nodes, the choice between two contents (`Parallel.drawStmt`) for the added one.
* `step_unordered`: every end of a parallel run is one of the model, and where the parallel run can fail, the model can fail.
* A `CREATE TABLE IF NOT EXISTS` before both the reader and the maker is no statement of the model: its table is there without rows from the beginning (`Parallel.begun_first`).
* `step_seen`: the query of the added node does make that choice, as a whole and without an error (`Core.drawn_sem`).
-/

namespace Flowtract.Translate

open Flowtract.Adapter (Earlier isSeenName isPastName pastName pastTable seenName)
open Flowtract.Parallel

/-- 意味: ノード `n` の文が、テーブル `t` を読むこと。自分の名前で挙げるか、挙げたビューの定義を開いて読む。順序の決まっていない読み取りが見る内容（`Adapter.seenName`）と、前までの実行が残した内容は、開かない。 -/
inductive Delivered.Looks (d : Delivered) (n : CoreNode) : String → Prop
  | reads {t} : t ∈ n.reads → d.Looks n t
  | through {v : CoreNode} {t} : v ∈ d.nodes → v.standIn = false → d.Looks n v.name → t ∈ v.reads → d.Looks n t

/-- 意味: スクリプト `j` のほかのノードの文が、どれも触れず、変換のノードの名前でも、見る内容の名前でもないテーブル。例: 一時テーブル。 -/
def Delivered.Aside {V : Type} (d : Delivered) (js : List (Parallel.Script V)) (j : Parallel.Script V) (t : String) : Prop :=
  Private (js.map Parallel.Script.job) j.job t ∧ t ∉ d.nodes.map (·.name) ∧ isSeenName t = false

/-- 意味: 参照で書いた文を持つスクリプト `j` が、変換のノード `n` の、プロジェクトで実際に送る文を表すこと。書くのは、自分のテーブルと、残すほかのテーブルと、ほかのノードが触れないテーブルだけである。
見る内容の名前（`Adapter.seenName`）を読む所では、もとのテーブルを、順序なしで読む。依存先に、見る内容の名前は無い。1 つのクエリでテーブルを作るノードは、文を 1 つ送る。 -/
structure Delivered.Acts {V : Type} (d : Delivered) (js : List (Parallel.Script V)) (n : CoreNode) (j : Parallel.Script V) : Prop where
  name : j.name = n.name
  deps : j.deps = n.dependencies.filter (!isSeenName ·)
  one : n.single = true → ∃ u, j.texts = [u]
  writes : ∀ u ∈ j.texts, ∀ t ∈ u.writes, (t = n.name ∨ t ∈ (n.source.others n.name).map (·.1)) ∨ d.Aside js j t
  loose : ∀ u ∈ j.texts, ∀ x ∈ u.refs, isSeenName x = true → x ∈ n.reads ∧ u.loose x = true ∧ u.table x = pastTable x
  tight : ∀ u ∈ j.texts, ∀ x ∈ u.refs, isSeenName x = false → u.loose x = false ∧ u.table x = x ∧ ((d.Looks n x ∨ x = n.name ∨ x ∈ (n.source.others n.name).map (·.1)) ∨ d.Aside js j x)

/-- 意味: 変換のノードの並びを、同じ順に並ぶスクリプト（`js`）と、モデルが 1 つずつ実行する文の並び（`is`）が表すこと。前までの実行が残した内容を表すノードには、文が無い。順序の決まっていない読み取りが見る内容を表すノードには、
2 つの内容の一方を選ぶ文が 1 つある。一方は、テーブルのいまの内容、もう一方は、`CoreNode.found` の内容である。`all` は、並行に動くもの全部。 -/
inductive Delivered.Lines {V : Type} (d : Delivered) (all : List (Parallel.Script V)) : List CoreNode → List (Parallel.Script V) → List (Item V) → Prop
  | nil : d.Lines all [] [] []
  | past {n ns js is} : isPastName n.name = true → isSeenName n.name = false → d.Lines all ns js is → d.Lines all (n :: ns) js is
  | seen {n ns js is} : isSeenName n.name = true → d.Lines all ns js is → d.Lines all (n :: ns) js (.draw n.name n.found (pastTable n.name) :: is)
  | node {n ns j js is} : n.standIn = false → d.Acts all n j → d.Lines all ns js is → d.Lines all (n :: ns) (j :: js) (j.texts.map .text ++ is)

/-- 意味: 名前 `x` のノードが、無ければ作るテーブル（`CoreNode.starts`）のうち、順序の決まっていない読み取りのあるもの。 -/
def Delivered.starting (d : Delivered) (x : String) : List String :=
  ((d.nodes.filter (·.name == x)).flatMap (·.starts)).filter fun t => d.nodes.any fun n => isSeenName n.name && pastTable n.name == t

theorem Delivered.mem_starting {d : Delivered} {x t : String} (h : t ∈ d.starting x) : (∃ m ∈ d.nodes, m.name = x ∧ t ∈ m.starts) ∧ ∃ n ∈ d.nodes, isSeenName n.name = true ∧ pastTable n.name = t := by
  obtain ⟨h1, h2⟩ := List.mem_filter.1 h
  obtain ⟨m, hm, ht⟩ := List.mem_flatMap.1 h1
  obtain ⟨hm, e⟩ := List.mem_filter.1 hm
  obtain ⟨n, hn, h3⟩ := List.any_eq_true.1 h2
  obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.1 h3
  exact ⟨⟨m, hm, beq_iff_eq.1 e, ht⟩, n, hn, h3, beq_iff_eq.1 h4⟩

theorem seenName_reader {t a b : String} (h : seenName t a = seenName t b) : a = b := by
  have := congrArg String.toList h
  simp only [seenName, String.toList_append, List.append_assoc, List.append_cancel_left_eq] at this
  exact String.toList_inj.1 (List.append_cancel_right this)

section
variable {V : Type} {d : Delivered} {all : List (Parallel.Script V)}

theorem texts_items (us : List (Text V)) (is : List (Item V)) : (us.map Item.text ++ is).filterMap Item.text? = us ++ is.filterMap Item.text? := by
  induction us with
  | nil => rfl
  | cons u us ih => simpa [Item.text?] using ih

theorem Delivered.Lines.texts {ns : List CoreNode} {js : List (Parallel.Script V)} {is : List (Item V)} (h : d.Lines all ns js is) : is.filterMap Item.text? = textsOf js := by
  induction h with
  | nil => rfl
  | past _ _ _ ih => exact ih
  | seen _ _ ih => exact ih
  | node _ _ _ ih => rw [texts_items, ih]; rfl

theorem Delivered.Lines.acts {ns : List CoreNode} {js : List (Parallel.Script V)} {is : List (Item V)} (h : d.Lines all ns js is) :
    (js.map (·.name)).Sublist (ns.map (·.name)) ∧ (∀ j ∈ js, ∃ n ∈ ns, n.standIn = false ∧ d.Acts all n j) ∧ ∀ n ∈ ns, n.standIn = false → ∃ j ∈ js, d.Acts all n j := by
  induction h with
  | nil => exact ⟨.slnil, fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | past h1 _ _ ih =>
    refine ⟨.cons _ ih.1, fun j hj => (ih.2.1 j hj).imp fun n h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩, fun n hn hs => ?_⟩
    rcases List.mem_cons.1 hn with rfl | hn
    · simp [CoreNode.standIn, h1] at hs
    · exact ih.2.2 n hn hs
  | seen h1 _ ih =>
    refine ⟨.cons _ ih.1, fun j hj => (ih.2.1 j hj).imp fun n h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩, fun n hn hs => ?_⟩
    rcases List.mem_cons.1 hn with rfl | hn
    · simp [CoreNode.standIn, h1] at hs
    · exact ih.2.2 n hn hs
  | node h1 h2 _ ih =>
    refine ⟨by rw [List.map_cons, List.map_cons, h2.name]; exact .cons_cons _ ih.1, fun j hj => ?_, fun n hn hs => ?_⟩
    · rcases List.mem_cons.1 hj with rfl | hj
      · exact ⟨_, List.mem_cons_self, h1, h2⟩
      · exact (ih.2.1 j hj).imp fun n h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩
    · rcases List.mem_cons.1 hn with rfl | hn
      · exact ⟨_, List.mem_cons_self, h2⟩
      · exact (ih.2.2 n hn hs).imp fun j h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩

/-- 意味: 見る内容 `a` を読むノードが、同じテーブルの見る内容 `b` を読むノードより、`es` の順序で必ず先であること。 -/
def SeenBefore (es : List (String × String)) (a b : String) : Prop := ∃ t q r, a = seenName t q ∧ b = seenName t r ∧ pastTable a = t ∧ pastTable b = t ∧ Earlier es q r

theorem SeenBefore.trans {es : List (String × String)} {a b c : String} (h : SeenBefore es a b) (h' : SeenBefore es b c) : SeenBefore es a c := by
  obtain ⟨t, q, r, e1, e2, e3, e4, h1⟩ := h
  obtain ⟨t', q', r', e5, e6, e7, e8, h2⟩ := h'
  obtain rfl : t = t' := e4.symm.trans e7
  obtain rfl := seenName_reader (e2.symm.trans e5)
  exact ⟨t, q, r', e1, e6, e3, e8, h1.trans h2⟩

theorem CoreNode.found_past {n : CoreNode} (h : isSeenName n.found = false) : n.found = pastName (pastTable n.name) := by
  unfold CoreNode.found at h ⊢
  cases e : n.dependencies.find? isSeenName with
  | none => rfl
  | some b =>
    have := List.find?_some e
    rw [e] at h
    simp only [Option.getD_some] at h
    rw [h] at this; cases this

theorem Delivered.Lines.draws {ns : List CoreNode} {js : List (Parallel.Script V)} {is : List (Item V)} (h : d.Lines all ns js is) {a b t : String} (hm : Item.draw a b t ∈ is) :
    ∃ n ∈ ns, isSeenName n.name = true ∧ a = n.name ∧ t = pastTable n.name ∧ b = n.found := by
  induction h with
  | nil => cases hm
  | past _ _ _ ih => exact (ih hm).imp fun n h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩
  | seen h1 _ ih =>
    rcases List.mem_cons.1 hm with e | hm
    · cases e; exact ⟨_, List.mem_cons_self, h1, rfl, rfl, rfl⟩
    · exact (ih hm).imp fun n h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩
  | node _ _ _ ih =>
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨_, -, e⟩ := List.mem_map.1 hm; cases e
    · exact (ih hm).imp fun n h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩

theorem laid_texts {Z : String → Bool} {plain : String → String} {made : List String} {is : List (Item V)} (h : Laid Z plain made is) :
    ∀ {us : List (Text V)}, (∀ u ∈ us, (∀ n ∈ u.refs, u.loose n = Z n ∧ u.table n = (if Z n then plain n else n) ∧ (Z n = true → n ∈ made)) ∧ ∀ t ∈ u.writes, Z t = false) →
      Laid Z plain made (us.map Item.text ++ is) := by
  intro us
  induction us with
  | nil => exact fun _ => h
  | cons u us ih => exact fun hu => ⟨(hu u List.mem_cons_self).1, (hu u List.mem_cons_self).2, ih fun v hv => hu v (List.mem_cons_of_mem _ hv)⟩

end

theorem sublist_before {l k : List String} (hn : k.Nodup) (hs : l.Sublist k) : l.Pairwise fun a b => k.idxOf a < k.idxOf b := by
  refine List.Pairwise.sublist hs (List.pairwise_iff_getElem.2 fun i j hi hj hij => ?_)
  rwa [hn.idxOf_getElem i hi, hn.idxOf_getElem j hj]

section
variable {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d)
include h

/-- What the delivered closure and its scripts have, so that `Parallel.seen_serial` and `Parallel.seen_fails` apply. -/
theorem lines_placed {V : Type} {js : List (Parallel.Script V)} {is : List (Item V)} (hl : d.Lines js d.nodes js is) {s : Contents V}
    (hs : ∀ n ∈ d.nodes, isSeenName n.name = true → s (pastName (pastTable n.name)) = s (pastTable n.name)) : Placed js ∧ Seen isSeenName pastTable (SeenBefore (waits (js.map Parallel.Script.job))) js s is ∧
      ∀ m ∈ js, ∀ t ∈ d.starting m.name, ∀ j ∈ js, ∀ u ∈ j.texts, t ∈ u.stmt.reads ∨ t ∈ u.writes → Earlier (waits (js.map Parallel.Script.job)) m.name j.name := by
  obtain ⟨_, _, _, _, hread⟩ := step_reads_declared h
  obtain ⟨-, before⟩ := step_needed h
  have hnd : (d.nodes.map (·.name)).Nodup := (step_apart h).1
  obtain ⟨stands, lone, names⟩ := (step_checked h).drawn
  obtain ⟨hsub, hplay, hback⟩ := hl.acts
  have hup := sublist_before hnd hsub
  have real {n : CoreNode} (hn : n.standIn = false) : isPastName n.name = false ∧ isSeenName n.name = false := by simpa [CoreNode.standIn] using hn
  have edge : ∀ {x t}, (x, t) ∈ waits (js.map Parallel.Script.job) → ∃ n ∈ d.nodes, n.standIn = false ∧ n.name = x ∧ t ∈ n.dependencies ∧ isSeenName t = false := by
    intro x t he
    obtain ⟨k, hk, rfl, ht⟩ := mem_waits.1 he
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hk
    obtain ⟨n, hn, hr, hp⟩ := hplay j hj
    have ht : t ∈ j.deps := ht
    rw [hp.deps] at ht
    obtain ⟨h1, h2⟩ := List.mem_filter.1 ht
    exact ⟨n, hn, hr, hp.name.symm, h1, by simpa using h2⟩
  have egde : ∀ {n t}, n ∈ d.nodes → n.standIn = false → t ∈ n.dependencies → isSeenName t = false → (n.name, t) ∈ waits (js.map Parallel.Script.job) := by
    intro n t hn hr ht hz
    obtain ⟨j, hj, hp⟩ := hback n hn hr
    exact mem_waits.2 ⟨j.job, List.mem_map_of_mem hj, hp.name, by show t ∈ j.deps; rw [hp.deps]; exact List.mem_filter.2 ⟨ht, by simp [hz]⟩⟩
  -- a chain of declared dependencies ends at a node of the project and goes up in the list
  have ends : ∀ {a b}, Earlier (waits (js.map Parallel.Script.job)) a b → ∃ n ∈ d.nodes, n.standIn = false ∧ n.name = b := by
    intro a b h
    cases h with
    | dep h1 => obtain ⟨n, h2, h3, h4, -⟩ := edge h1; exact ⟨n, h2, h3, h4⟩
    | step h1 _ => obtain ⟨n, h2, h3, h4, -⟩ := edge h1; exact ⟨n, h2, h3, h4⟩
  have up : ∀ {a b}, Earlier (waits (js.map Parallel.Script.job)) a b → a ∈ d.nodes.map (·.name) → (d.nodes.map (·.name)).idxOf a < (d.nodes.map (·.name)).idxOf b := by
    intro a b hab ha
    induction hab with
    | dep h1 =>
      obtain ⟨n, hn, -, rfl, ht, -⟩ := edge h1
      exact before n hn _ ht ha
    | step h1 h2 ih =>
      obtain ⟨n, hn, -, rfl, ht, -⟩ := edge h1
      obtain ⟨m, hm, -, rfl⟩ := ends h2
      exact Nat.lt_trans ih (before n hn _ ht (List.mem_map_of_mem hm))
  have dep : ∀ {n t}, n ∈ d.nodes → n.standIn = false → t ∈ n.reads → isSeenName t = false → Earlier (waits (js.map Parallel.Script.job)) t n.name := by
    intro n t hn hr ht hz
    obtain ⟨raw, -, -, e, h1, -⟩ := hread n hn
    exact .dep (egde hn hr (e ▸ (h1 t ht).1) hz)
  -- the edge that no tool keeps is in no chain
  have waited : ∀ {a b}, Waits (d.nodes.map fun m => (m.name, m.dependencies)) a b → a = b ∨ (isPastName a = true ∨ isSeenName a = true) ∨ Earlier (waits (js.map Parallel.Script.job)) a b := by
    intro a b hw
    induction hw with
    | self => exact .inl rfl
    | @step b ds a' h1 h2 _ ih =>
      obtain ⟨n, hn, e⟩ := List.mem_map.1 h1
      cases e
      have no : isPastName a' = true ∨ isSeenName a' = true → a = n.name ∨ (isPastName a = true ∨ isSeenName a = true) ∨ Earlier (waits (js.map Parallel.Script.job)) a n.name := by
        intro ha
        rcases ih with rfl | ih | ih
        · exact .inr (.inl ha)
        · exact .inr (.inl ih)
        · obtain ⟨m, -, hr, rfl⟩ := ends ih
          rw [(real hr).1, (real hr).2] at ha
          simp at ha
      cases hz : isSeenName n.name with
      | true =>
        have h2' := h2
        rw [Adapter.awaited, hz, Bool.true_or, ite_eq_left rfl] at h2
        obtain ⟨h3, h4⟩ := List.mem_filter.1 h2
        rcases (stands n hn hz).2.2.2.2.1.2 a' h3 with e | e
        · simp [e] at h4
        · cases hf : isSeenName n.found with
          | true => exact no (.inr (e ▸ hf))
          | false => exact no (.inl (by rw [e, CoreNode.found_past hf]; exact Adapter.pastName_isPast _))
      | false =>
        have h3 := Adapter.awaited_sub h2
        cases hp : isPastName n.name with
        | true =>
          rw [Adapter.awaited, hp, Bool.or_true, ite_eq_left rfl] at h2
          obtain ⟨h3, h4⟩ := List.mem_filter.1 h2
          simp [lone n hn hp a' h3] at h4
        | false =>
          cases ha : isSeenName a' with
          | true => exact no (.inr ha)
          | false =>
            have he := egde hn (by simp [CoreNode.standIn, hz, hp]) h3 ha
            rcases ih with rfl | ih | ih
            · exact .inr (.inr (.dep he))
            · exact .inr (.inl ih)
            · exact .inr (.inr (.step he ih))
  -- what a node leaves is before every node of the project that names it
  have left : ∀ {m n t}, m ∈ d.nodes → n ∈ d.nodes → m.standIn = false → n.standIn = false → t = m.name ∨ t ∈ (m.source.others m.name).map (·.1) → t ∈ n.reads →
      Earlier (waits (js.map Parallel.Script.job)) m.name n.name := by
    intro m n t hm hn hrm hrn hw ht
    rcases hw with rfl | hw
    · exact dep hn hrn ht (real hrm).2
    · obtain ⟨-, h2, -, h4, -⟩ := step_operations h m hm t hw
      obtain ⟨raw, -, -, e, hr, -⟩ := hread n hn
      rcases waited (h2 n hn (e ▸ (hr t ht).1)) with e | e | e
      · refine absurd ?_ h4
        rwa [GoogleSql.Tree.unique_of_nodup hnd hm hn e]
      · rw [(real hrm).1, (real hrm).2] at e; simp at e
      · exact e
  have finds : ∀ {n x}, n ∈ d.nodes → n.standIn = false → d.Looks n x → isSeenName x = false → x ∈ n.reads ∨
      ∃ v ∈ d.nodes, v.standIn = false ∧ Earlier (waits (js.map Parallel.Script.job)) v.name n.name ∧ x ∈ v.reads := by
    intro n x hn hr hx
    induction hx with
    | reads ht => exact fun _ => .inl ht
    | @through v t hv hz _ ht ih =>
      intro _
      have hrv := hz
      have hz := (real hz).2
      rcases ih hz with ih | ⟨w, hw, hrw, h1, h2⟩
      · exact .inr ⟨_, hv, hrv, dep hn hr ih hz, ht⟩
      · exact .inr ⟨_, hv, hrv, (dep hw hrw h2 hz).trans h1, ht⟩
  have once : ∀ {m n t}, m ∈ d.nodes → n ∈ d.nodes → t = m.name ∨ t ∈ (m.source.others m.name).map (·.1) → t = n.name ∨ t ∈ (n.source.others n.name).map (·.1) → m.name = n.name := by
    intro m n t hm hn h1 h2
    rcases h1 with rfl | h1 <;> rcases h2 with h2 | h2
    · exact h2
    · exact absurd rfl ((step_operations h n hn _ h2).1 m hm)
    · exact absurd h2.symm ((step_operations h m hm _ h1).1 n hn)
    · exact (step_operations h n hn _ h2).2.2.1 m hm h1
  -- a table that carries the name of a node is written by that node alone
  have maker : ∀ {n j u m}, n ∈ d.nodes → d.Acts js n j → u ∈ j.texts → m ∈ d.nodes → m.name ∈ u.writes → n.name = m.name := by
    intro n j u m hn hp hu hm ht
    rcases hp.writes u hu _ ht with hw | hw
    · exact once hn hm hw (.inl rfl)
    · exact absurd (List.mem_map_of_mem hm) hw.2.1
  have same : ∀ {n m : CoreNode}, n ∈ d.nodes → m ∈ d.nodes → n.name = m.name → n = m := fun hn hm e => GoogleSql.Tree.unique_of_nodup hnd hn hm e
  have reader : ∀ {n j u x}, n ∈ d.nodes → isSeenName n.name = false → d.Acts js n j → u ∈ j.texts → u.Loose x → ∃ m ∈ d.nodes, m.name = x ∧ isSeenName x = true ∧ x ∈ n.dependencies ∧ x = seenName (pastTable x) n.name ∧ n.single = true := by
    intro n j u x hn hr hp hu hx
    cases hz : isSeenName x with
    | false => have := (hp.tight u hu x hx.1 hz).1; rw [hx.2] at this; cases this
    | true =>
      have h1 := (hp.loose u hu x hx.1 hz).1
      obtain ⟨m, hm, e⟩ := List.mem_map.1 ((names n hn).2 x h1 hz)
      obtain ⟨raw, -, -, e', h2, -⟩ := hread n hn
      have h3 : x ∈ n.dependencies := e' ▸ (h2 x h1).1
      subst e
      obtain ⟨h4, h5, -⟩ := (stands m hm hz).2.2.2.2.2.1 n hn hr h3
      exact ⟨m, hm, rfl, rfl, h3, h4, h5⟩
  have hjobs : ∀ {a}, a ∈ js → a.job ∈ js.map Parallel.Script.job := fun ha => List.mem_map_of_mem ha
  have hnames : (js.map (·.name)).Nodup := hnd.sublist hsub
  have hup : js.Pairwise fun a b => (d.nodes.map (·.name)).idxOf a.name < (d.nodes.map (·.name)).idxOf b.name := by
    rw [List.pairwise_map] at hup; exact hup
  have placed : Placed js := by
    refine ⟨hnames, ?_, fun a ha b hb hne u hu v hv t ht hv' => ?_, ?_, ?_, fun a ha hd => ?_⟩
    · refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab hc => ?_) hup
      obtain ⟨n, hn, -, hp⟩ := hplay b hb
      have := up hc (hp.name ▸ List.mem_map_of_mem hn)
      omega
    · obtain ⟨m, hm, hrm, pm⟩ := hplay a ha
      obtain ⟨n, hn, hrn, pn⟩ := hplay b hb
      rcases pm.writes u hu t ht with hw | hw
      case inr =>
        have := hw.1 b.job (hjobs hb) (Ne.symm hne) v.stmt (List.mem_map_of_mem hv)
        rcases hv' with hv' | ⟨x, hx, -, rfl⟩
        · exact absurd hv' this.2
        · exact absurd (List.mem_map_of_mem hx) this.1
      have hne' : m.name ≠ n.name := by rw [← pm.name, ← pn.name]; exact hne
      rw [pm.name, pn.name]
      have own : ¬(t = n.name ∨ t ∈ (n.source.others n.name).map (·.1)) := fun h2 => hne' (once hm hn hw h2)
      rcases hv' with hv' | ⟨x, hx, hl', rfl⟩
      · rcases pn.writes v hv t hv' with h1 | h1
        · exact absurd h1 own
        · exact absurd ht (h1.1 a.job (hjobs ha) hne u.stmt (List.mem_map_of_mem hu)).2
      · have hz : isSeenName x = false := by
          cases hz : isSeenName x with
          | false => rfl
          | true => have := (pn.loose v hv x hx hz).2.1; rw [hl'] at this; cases this
        obtain ⟨-, e, h1⟩ := pn.tight v hv x hx hz
        rw [e] at ht hw own
        rcases h1 with (h1 | h1) | h1
        · rcases finds hn hrn h1 hz with h1 | ⟨w, hw', hrw, h1, h2⟩
          · exact .inl (left hm hn hrm hrn hw h1)
          · exact .inl ((left hm hw' hrm hrw hw h2).trans h1)
        · exact absurd h1 own
        · exact absurd ht (h1.1 a.job (hjobs ha) hne u.stmt (List.mem_map_of_mem hu)).2
    · refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab u hu x hx hl' v hv ht => ?_) hup
      obtain ⟨m, hm, hrm, pm⟩ := hplay a ha
      obtain ⟨n, hn, -, pn⟩ := hplay b hb
      obtain ⟨k, hk, rfl, hz, h3, -⟩ := reader hm (real hrm).2 pm hu ⟨hx, hl'⟩
      obtain ⟨-, -, -, ⟨t, ht', e, -⟩, ⟨⟨h4, -⟩, -⟩, -⟩ := stands k hk hz
      rw [(pm.loose u hu _ hx hz).2.2, ← e] at ht
      have h5 := maker hn pn hv ht' ht
      have h6 := before k hk _ h4 (e ▸ List.mem_map_of_mem ht')
      have h7 := before m hm _ h3 (List.mem_map_of_mem hk)
      rw [pm.name, pn.name, h5] at hab
      rw [← e] at h6
      omega
    · -- a drawn contents is read by one text
      refine List.pairwise_flatMap.2 ⟨fun j hj => ?_, List.Pairwise.imp_of_mem (fun {a b} ha hb hab u hu v hv x h1 h2 => ?_) hup⟩
      · obtain ⟨n, hn, hr, hp⟩ := hplay j hj
        cases hs' : n.single with
        | true => obtain ⟨u, e⟩ := hp.one hs'; rw [e]; exact List.pairwise_singleton _ _
        | false =>
          refine List.Pairwise.imp_of_mem (fun {u v} hu _ _ x h1 _ => ?_) (List.pairwise_of_forall (R := fun _ _ => True) fun _ _ => trivial)
          obtain ⟨-, -, -, -, -, -, h3⟩ := reader hn (real hr).2 hp hu h1
          rw [hs'] at h3; cases h3
      · obtain ⟨m, hm, hrm, pm⟩ := hplay a ha
        obtain ⟨n, hn, hrn, pn⟩ := hplay b hb
        obtain ⟨-, -, -, -, -, h3, -⟩ := reader hm (real hrm).2 pm hu h1
        obtain ⟨-, -, -, -, -, h4, -⟩ := reader hn (real hrn).2 pn hv h2
        have := seenName_reader (h3.symm.trans h4)
        rw [pm.name, pn.name, this] at hab
        omega
    · obtain ⟨n, hn, -, hp⟩ := hplay a ha
      have := up (.dep (mem_waits.2 ⟨a.job, hjobs ha, rfl, hd⟩)) (hp.name ▸ List.mem_map_of_mem hn)
      exact Nat.lt_irrefl _ this
  -- whoever reads or writes a table that is made where it is missing waits for the node that makes it so
  have first : ∀ m ∈ js, ∀ t ∈ d.starting m.name, ∀ j ∈ js, ∀ u ∈ j.texts, t ∈ u.stmt.reads ∨ t ∈ u.writes → Earlier (waits (js.map Parallel.Script.job)) m.name j.name := by
    intro a _ t ht j hj u hu hw
    obtain ⟨⟨m, hm, em, hs⟩, n, hn, hz, e⟩ := Delivered.mem_starting ht
    obtain ⟨k, hk, hrk, hp⟩ := hplay j hj
    subst e
    have starts : ∀ n' ∈ d.nodes, isSeenName n'.name = true → pastTable n'.name = pastTable n.name → d.First n' m := fun n' h1 h2 e => (stands n' h1 h2).2.2.2.2.2.2 m hm (e ▸ hs)
    obtain ⟨hrm, ⟨h1, h2⟩, -⟩ := starts n hn hz rfl
    obtain ⟨-, ⟨z1, z2, -⟩, -, ⟨o, ho, eo, -⟩, -⟩ := stands n hn hz
    have chain : ∀ {b}, b ≠ m.name → b ∈ waiters m.name (d.nodes.map fun k => (k.name, k.dependencies)) → Earlier (waits (js.map Parallel.Script.job)) m.name b := by
      intro b h1 h2
      rcases waited (waiters_waits _ h2) with e | e | e
      · exact absurd e.symm h1
      · rw [(real hrm).1, (real hrm).2] at e; simp at e
      · exact e
    have made := chain h1 h2
    have self : pastTable n.name = k.name ∨ pastTable n.name ∈ (k.source.others k.name).map (·.1) → Earlier (waits (js.map Parallel.Script.job)) m.name k.name := by
      rintro (e | e)
      · exact e ▸ made
      · exact absurd eo ((step_operations h k hk _ e).1 o ho)
    have known : pastTable n.name ∈ d.nodes.map (·.name) := eo ▸ List.mem_map_of_mem ho
    rw [← em, hp.name]
    rcases hw with hw | hw
    · obtain ⟨x, hx, ex⟩ := List.mem_map.1 (show pastTable n.name ∈ u.refs.map u.table from hw)
      cases hzx : isSeenName x with
      | true =>
        obtain ⟨-, a, b⟩ := hp.loose u hu x hx hzx
        obtain ⟨n', hn', rfl, -, h3, -⟩ := reader hk (real hrk).2 hp hu ⟨hx, a⟩
        obtain ⟨h4, h5⟩ := (starts n' hn' hzx (b.symm.trans ex)).2.2 k hk (real hrk).2 h3
        exact chain h4 h5
      | false =>
        obtain ⟨-, b, h3⟩ := hp.tight u hu x hx hzx
        rw [← b, ex] at h3
        rcases h3 with (h3 | h3) | h3
        · rcases finds hk hrk h3 z1 with h3 | ⟨v, hv, hrv, h3, h4⟩
          · exact made.trans (dep hk hrk h3 z1)
          · exact (made.trans (dep hv hrv h4 z1)).trans h3
        · exact self h3
        · exact absurd known h3.2.1
    · rcases hp.writes u hu _ hw with h3 | h3
      · exact self h3
      · exact absurd known h3.2.1
  refine ⟨placed, ⟨?_, ?_, ?_, SeenBefore.trans, ?_⟩, first⟩
  · -- the list of the model
    suffices key : ∀ {ns ks ls}, d.Lines js ns ks ls → ∀ (P : List CoreNode) (made : List String), d.nodes = P ++ ns → (∀ n ∈ P, isSeenName n.name = true → n.name ∈ made) → Laid isSeenName pastTable made ls from
      key hl [] [] rfl fun _ h => by cases h
    intro ns ks ls hl'
    have after : ∀ {P : List CoreNode} {n : CoreNode} {ns : List CoreNode}, d.nodes = P ++ n :: ns → ∀ m ∈ d.nodes, (d.nodes.map (·.name)).idxOf m.name < (d.nodes.map (·.name)).idxOf n.name → m ∈ P := by
      intro P n ns e m hm hlt
      have hu := sublist_before hnd (.refl _)
      rw [show (d.nodes.map (·.name)).Pairwise (fun a b => (d.nodes.map (·.name)).idxOf a < (d.nodes.map (·.name)).idxOf b) = ((P ++ n :: ns).map (·.name)).Pairwise (fun a b => (d.nodes.map (·.name)).idxOf a < (d.nodes.map (·.name)).idxOf b) by rw [← e],
        List.map_append, List.pairwise_append, List.map_cons, List.pairwise_cons] at hu
      rw [e] at hm
      rcases List.mem_append.1 hm with hm | hm
      · exact hm
      · rcases List.mem_cons.1 hm with rfl | hm
        · omega
        · have := hu.2.1.1 _ (List.mem_map_of_mem hm); omega
    induction hl' with
    | nil => exact fun _ _ _ _ => trivial
    | @past n ns ks ls h1 h2 _ ih =>
      intro P made e hP
      refine ih (P ++ [n]) made (by simp [e]) fun m hm hz => ?_
      rcases List.mem_append.1 hm with hm | hm
      · exact hP m hm hz
      · cases List.mem_singleton.1 hm; rw [h2] at hz; cases hz
    | @seen n ns ks ls h1 h2 ih =>
      intro P made e hP
      have hn : n ∈ d.nodes := e ▸ List.mem_append_right _ List.mem_cons_self
      obtain ⟨⟨-, hfol⟩, ⟨z1, -, -⟩, ⟨k, hk, ek⟩, ⟨m, hm, e1, -⟩, ⟨⟨h4, h4'⟩, -⟩, -⟩ := stands n hn h1
      refine ⟨h1, fun hb => ⟨ek ▸ hP k (after e k hk (ek ▸ before n hn _ h4' (ek ▸ List.mem_map_of_mem hk))) (ek ▸ hb), (hfol hb).1⟩, z1, rfl, fun u hu ht => ?_, ih (P ++ [n]) _ (by simp [e]) fun m hm hz => ?_⟩
      · rw [h2.texts] at hu
        obtain ⟨j, hj, hu⟩ := List.mem_flatMap.1 hu
        obtain ⟨k, hk, -, hp⟩ := h2.acts.2.1 j hj
        have hk' : k ∈ d.nodes := e ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hk)
        obtain rfl := same hk' hm (maker hk' hp hu hm (e1 ▸ ht))
        have h5 := before n hn _ h4 (e1 ▸ List.mem_map_of_mem hm)
        have h6 := after e k hm (by rw [e1]; exact h5)
        have h7 := hnd
        rw [e, List.map_append, List.map_cons, List.nodup_append] at h7
        exact h7.2.2 _ (List.mem_map_of_mem h6) _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hk)) rfl
      · rcases List.mem_append.1 hm with hm | hm
        · exact List.mem_cons_of_mem _ (hP m hm hz)
        · cases List.mem_singleton.1 hm; exact List.mem_cons_self
    | @node n ns j ks ls h1 h2 _ ih =>
      intro P made e hP
      have hn : n ∈ d.nodes := e ▸ List.mem_append_right _ List.mem_cons_self
      refine laid_texts (ih (P ++ [n]) made (by simp [e]) fun m hm hz => ?_) fun u hu => ⟨fun x hx => ?_, fun t ht => ?_⟩
      · rcases List.mem_append.1 hm with hm | hm
        · exact hP m hm hz
        · cases List.mem_singleton.1 hm; rw [(real h1).2] at hz; cases hz
      · cases hz : isSeenName x with
        | false => obtain ⟨a, b, -⟩ := h2.tight u hu x hx hz; exact ⟨a, by simpa using b, fun h => by cases h⟩
        | true =>
          obtain ⟨-, a, b⟩ := h2.loose u hu x hx hz
          refine ⟨a, by simpa using b, fun _ => ?_⟩
          obtain ⟨m, hm, rfl, -, h3, -⟩ := reader hn (real h1).2 h2 hu ⟨hx, a⟩
          exact hP m (after e m hm (before n hn _ h3 (List.mem_map_of_mem hm))) hz
      · rcases h2.writes u hu t ht with (rfl | hw) | hw
        · exact (real h1).2
        · exact (names n hn).1 t hw
        · exact hw.2.2
  · -- the table behind it is written by one text
    intro x b t hx
    obtain ⟨k, hk, hz, rfl, rfl, rfl⟩ := hl.draws hx
    obtain ⟨-, -, -, ⟨m, hm, e, h1⟩, -⟩ := stands k hk hz
    rw [← e, Single]
    refine List.pairwise_flatMap.2 ⟨fun j hj => ?_, List.Pairwise.imp_of_mem (fun {a b} ha hb hab u hu v hv h1 h2 => ?_) hup⟩
    · obtain ⟨n, hn, -, hp⟩ := hplay j hj
      by_cases he : n.name = m.name
      · obtain rfl := same hn hm he
        obtain ⟨u, e⟩ := hp.one h1; rw [e]; exact List.pairwise_singleton _ _
      · exact List.Pairwise.imp_of_mem (fun {u v} hu _ _ h2 => absurd (maker hn hp hu hm h2) he) (List.pairwise_of_forall (R := fun _ _ => True) fun _ _ => trivial)
    · obtain ⟨n, hn, -, pn⟩ := hplay a ha
      obtain ⟨n', hn', -, pn'⟩ := hplay b hb
      rw [pn.name, pn'.name, maker hn pn hu hm h1, maker hn' pn' hv hm h2] at hab
      omega
  · intro x b t hx
    obtain ⟨k, hk, hz, rfl, rfl, rfl⟩ := hl.draws hx
    obtain ⟨⟨-, hfol⟩, -, ⟨m, hm, e⟩, -⟩ := stands k hk hz
    split
    · rename_i hb
      obtain ⟨h1, q, hq, r, hr, e1, e2, hrq, hrr, hne, hw⟩ := hfol hb
      refine ⟨_, _, _, e1, e2, h1, rfl, ?_⟩
      rcases waited (waiters_waits _ hw) with h2 | h2 | h2
      · exact absurd h2 hne
      · rw [(real hrq).1, (real hrq).2] at h2; simp at h2
      · exact h2
    · rename_i hb
      have hf := CoreNode.found_past (Bool.eq_false_iff.2 hb)
      refine ⟨by rw [hf]; exact hs k hk hz, fun u hu ht => ?_⟩
      rw [hl.texts] at hu
      obtain ⟨j, hj, hu⟩ := List.mem_flatMap.1 hu
      obtain ⟨n, hn, hr, hp⟩ := hplay j hj
      have h1 := maker hn hp hu hm (e ▸ ht)
      have h2 := (real hr).1
      rw [h1, e, hf, Adapter.pastName_isPast] at h2
      cases h2
  · rintro n m ⟨t, q, r, rfl, rfl, h1, h2, h3⟩
    refine ⟨h1.trans h2.symm, fun a ha b hb u hu v hv hn hm => ?_⟩
    obtain ⟨x, hx, hrx, px⟩ := hplay a ha
    obtain ⟨y, hy, hry, py⟩ := hplay b hb
    obtain ⟨-, -, -, -, -, e1, -⟩ := reader hx (real hrx).2 px hu hn
    obtain ⟨-, -, -, -, -, e2, -⟩ := reader hy (real hry).2 py hv hm
    rw [h1] at e1
    rw [h2] at e2
    rw [px.name, py.name, ← seenName_reader e1, ← seenName_reader e2]
    exact h3

/-- **Nothing is lost where a table is read without a declared order.** What the reader finds is decided by the moment at which its statement begins, not by Flowtract.

題名: 順序の決まっていない読み取りがある変換でも、プロジェクトのノードを並行に実行した終わりの内容は、モデルの文を 1 つずつ実行して得られるもののどれかと、見る内容を表すノードのほかで同じであり、並行な実行が失敗しうるなら、モデルの文も失敗しうる

テーブルを無ければ作る文（`CoreNode.starts`）は、モデルには無い。モデルの実行は、そのテーブルが、始まりから、行の無いものとして在ったとする（`Parallel.readied`）。

前提とすること: 文は、始まった時点の内容を読み、書いたものは、終わったときに一度に現れる。`Adapter.pastName` の名前の内容は、もとのテーブルの、実行の前の内容であり、無ければ作る文があるなら、それが変えた後のものである。

述べていないこと: 文の計算が、変換の述べるとおりであること。無ければ作る文が、行の無いテーブルを作るだけのこと（`step_begun`）。順序の決まっていない読み取りの無いテーブルを、無ければ作る文（`past_untouched` が述べる）。プロジェクトの外の何かや、実行するもののすべては成果物から分からない要素が、テーブルに書かないこと（外部で確認する前提）。モデルの選ぶ内容のどれもが、実際に起こること。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `V` — テーブルの内容の型
* `js` — 変換のノードのうち、プロジェクトのものを、並びのとおりに表すスクリプト。無ければ作る文の所には、何もしない文がある
* `f` — 無ければ作る文の、内容の変え方。2 度変えても、1 度変えたのと同じ
* `g` — `js` のノードから、その文を送る実際のノードを得る関数
* `is` — モデルが 1 つずつ実行する文の並び
* `s` — 実行の前の内容
* `c` — 並行な実行のどこかの状態
* `x` — テーブル -/
theorem step_unordered {V : Type} {js : List (Parallel.Script V)} {is : List (Item V)} (hl : d.Lines js d.nodes js is) {f : String → V → V} (hf : ∀ t v, f t (f t v) = f t v)
    {g : Job V → Job V} (hg : ∀ j ∈ js, Eases f (d.starting j.name) (g j.job) j.job) {s : Contents V}
    (hs : ∀ n ∈ d.nodes, isSeenName n.name = true → s (pastName (pastTable n.name)) = readied f d.starting (js.map Parallel.Script.job) s (pastTable n.name))
    {c : State V} (hr : Reaches ((js.map Parallel.Script.job).map g) s c) :
    (c.complete ((js.map Parallel.Script.job).map g) → ∃ e, Serial (is.map Item.stmt) (readied f d.starting (js.map Parallel.Script.job) s) e ∧ ∀ x, isSeenName x = false → e x = c.now x) ∧
      (c.breaks ((js.map Parallel.Script.job).map g) → SerialFails (is.map Item.stmt) (readied f d.starting (js.map Parallel.Script.job) s)) := by
  have past : ∀ n ∈ d.nodes, isSeenName n.name = true → readied f d.starting (js.map Parallel.Script.job) s (pastName (pastTable n.name)) = readied f d.starting (js.map Parallel.Script.job) s (pastTable n.name) := by
    intro n hn hz
    rw [← hs n hn hz]
    refine ite_eq_right fun ⟨m, _, ht⟩ => ?_
    obtain ⟨-, k, hk, hzk, e⟩ := Delivered.mem_starting ht
    have h1 := ((step_checked h).drawn.1 k hk hzk).2.1.2.1
    rw [e, Adapter.pastName_isPast] at h1
    cases h1
  obtain ⟨h1, h2, h3⟩ := lines_placed h hl past
  have names : ((js.map Parallel.Script.job).map (·.name)).Nodup := by simpa [Function.comp_def, Parallel.Script.job] using h1.names
  obtain ⟨c', k1, k2, k3⟩ := begun_first names hf (fun j hj => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hj; exact hg a ha) (fun m hm t ht j hj u hu hw => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hj
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (show u ∈ b.texts.map Text.stmt from hu)
    exact h3 a ha t ht b hb v hv hw) hr
  refine ⟨fun hc => ?_, fun hb => seen_fails h1 h2 hl.texts k1 (k3 hb)⟩
  obtain ⟨k4, k5⟩ := k2 hc
  rw [← k5]
  exact seen_serial h1 h2 hl.texts k1 k4

/-- **The added node makes the choice that `step_unordered` speaks of.**

題名: 順序の決まっていない読み取りが見る内容を表すノードの問い合わせは、先の内容の行の全体か、テーブルを作るノードの結果の全体の、どちらか 1 つを結果とし、どちらも起こり、失敗しない

先の内容は、同じテーブルを順序なしで読むほかのノードが、宣言された順序で先にあれば、その見る内容（`CoreNode.found`）、無ければ、前までの実行が残した行である。行の並びの順は決まっていない。読むノードの文にある、そのテーブルへの参照は、どれも、この 1 つの結果を読む。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `n` — 見る内容を表すノード。例: `p.mart.a (seen by p.mart.r)`
* `w`、`db`、`m` — 時刻など、テーブルの内容、ノードの名前
* `A`、`B` — 先の内容の行と、テーブルを作るノードの結果
* `x` — 問い合わせの結果 -/
theorem step_seen {n : CoreNode} (hn : n ∈ d.nodes) (hz : isSeenName n.name = true) :
    ∃ q cols, n.stage = .table q cols ∧ ∀ (w : GoogleSql.Core.World) (db : GoogleSql.Core.Database) (m : String) (A B : GoogleSql.Core.Table),
      db (if isSeenName n.found then n.found else GoogleSql.Core.after n.found) = some A → db (pastTable n.name) = some B → (∀ r ∈ A, r.length = cols.length) → (∀ r ∈ B, r.length = cols.length) →
        ∀ x, q.Sem w db m x ↔ ∃ t, x = .success t ∧ (t.Perm A ∨ t.Perm B) := by
  have h1 := ((step_checked h).drawn.1 n hn hz).1.1
  unfold CoreNode.drawing? at h1
  split at h1
  · rename_i q cols e
    refine ⟨q, cols, e, fun w db m A B ha hb hA hB x => ?_⟩
    rw [GoogleSql.Core.Rel.drawn?_eq h1]
    exact GoogleSql.Core.drawn_sem ha hb hA hB x
  · cases h1

end

end Flowtract.Translate
