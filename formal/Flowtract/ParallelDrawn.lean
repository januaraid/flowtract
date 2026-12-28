import Flowtract.Parallel

/-!
# Flowtract.ParallelDrawn — reads without a declared order

`Flowtract.Parallel` needs an order between a node that writes a table and every node that reads it. Here a statement may also read a table whose maker has no declared order to it. What it then finds
depends on the moment: the contents from before the run (also that the table is missing), those after any statement of the maker, or the last ones.

* **What really happens** is the parallel run of `Flowtract.Parallel` (`Reaches`), unchanged: any node may take the next step, and a statement sees all its tables as they are at the moment it starts. No list
  of the nodes and no choice of Flowtract occurs in it.
* **What the model does** (`Runs`, `Fails`): the statements one after another; every reference without an order draws, for itself, one of the contents its table has had so far (`Text.Draws`).

`drawn_serial` and `drawn_fails` say that the model leaves nothing out. It permits more than really happens: two references of one statement draw apart, though they see one moment.
-/

namespace Flowtract.Parallel

variable {V : Type}

/-- A statement as it is written: it names what it reads by references, so that the same table can stand in it more than once. A table that is read through a view has a reference for every place at which the opened
definitions name it.

意味: 参照で書いた文。`table` は、参照が指すテーブル。`loose` は、テーブルに書くノードとの順序が宣言されていない参照であること。`run r o` は、参照 `n` の内容が `r n` のとき、`o` を書いて終わりうること、`fails r` は、失敗しうること。 -/
structure Text (V : Type) where
  refs : List String
  table : String → String
  loose : String → Bool
  writes : List String
  run : Contents V → Contents V → Prop
  fails : Contents V → Prop
  run_refs : ∀ {r r' o}, (∀ n ∈ refs, r n = r' n) → run r o → run r' o
  fails_refs : ∀ {r r'}, (∀ n ∈ refs, r n = r' n) → fails r → fails r'
  ends : ∀ r, fails r ∨ ∃ o, run r o

/-- 意味: 書かれた文を実行する、1 つの文。どの参照も、文が始まった同じ時点の、テーブルの内容を読む。 -/
def Text.stmt (u : Text V) : Stmt V where
  reads := u.refs.map u.table
  writes := u.writes
  run s o := u.run (fun n => s (u.table n)) o
  fails s := u.fails (fun n => s (u.table n))
  run_reads h := u.run_refs fun _ hn => h _ (List.mem_map_of_mem hn)
  fails_reads h := u.fails_refs fun _ hn => h _ (List.mem_map_of_mem hn)
  ends _ := u.ends _

/-- 意味: 参照で書いた文を順に送るノード。 -/
structure Script (V : Type) where
  name : String
  deps : List String
  texts : List (Text V)
  nonempty : texts ≠ []

/-- 意味: スクリプトを実行するノード。 -/
def Script.job (j : Script V) : Job V := ⟨j.name, j.deps, j.texts.map Text.stmt, by simpa using j.nonempty⟩

/-! ## One after another, with drawn contents -/

/-- 意味: いまの内容と、テーブルごとに、実行の前からいままでに持ったことのある内容。 -/
@[ext] structure Past (V : Type) where
  now : Contents V
  had : String → V → Prop

/-- 意味: 実行の始まり。どのテーブルも、始まりの内容だけを持ったことがある。 -/
def Past.start (s : Contents V) : Past V := ⟨s, fun t v => v = s t⟩

/-- 意味: 文が `o` を書いて終わった後。書いたテーブルが持ったことのある内容に、書いたものが加わる。 -/
def Past.write (h : Past V) (u : Text V) (o : Contents V) : Past V := ⟨u.stmt.write h.now o, fun t v => h.had t v ∨ (t ∈ u.writes ∧ v = o t)⟩

/-- 意味: 文の参照が読む内容の選び方。順序の宣言された参照は、いまの内容を読む。順序の無い参照は、1 つずつ別々に、テーブルが持ったことのある内容のどれか 1 つを読む。 -/
def Text.Draws (u : Text V) (h : Past V) (r : Contents V) : Prop :=
  ∀ n ∈ u.refs, (u.loose n = false → r n = h.now (u.table n)) ∧ (u.loose n = true → h.had (u.table n) (r n))

/-- 意味: 文を 1 つずつ、並びのとおりに実行して、`h` から `h'` になること。順序の無い参照は、内容を選ぶ。 -/
inductive Runs : List (Text V) → Past V → Past V → Prop
  | nil {h} : Runs [] h h
  | cons {u us h r o h'} : u.Draws h r → u.run r o → Runs us (h.write u o) h' → Runs (u :: us) h h'

/-- 意味: 文を 1 つずつ、並びのとおりに実行するとき、内容の選び方によっては、どれかが失敗しうること。 -/
inductive Fails : List (Text V) → Past V → Prop
  | here {u us h r} : u.Draws h r → u.fails r → Fails (u :: us) h
  | later {u us h r o} : u.Draws h r → u.run r o → Fails us (h.write u o) → Fails (u :: us) h

/-- 意味: スクリプトの並びの文を、並びのとおりにつないだもの。 -/
def textsOf (js : List (Script V)) : List (Text V) := js.flatMap (·.texts)

/-- **The condition on a pipeline.** Where no order is declared, only a reading may meet a writing, its reference is marked, and the writer stands before the reader in the list.

意味: スクリプトの並びが宣言された順序を守り、名前が互いに異なること。一方の書くテーブルに他方も書くか、順序の無い印の付いていない参照で読むどの 2 つにも、宣言された順序があること。順序の無い参照で読むテーブルに書くものは、並びの中で、読むものより
後に無いこと。 -/
structure Placed (js : List (Script V)) : Prop where
  names : (js.map (·.name)).Nodup
  listed : js.Pairwise fun a b => ¬Flowtract.Adapter.Earlier (waits (js.map Script.job)) b.name a.name
  ordered : ∀ a ∈ js, ∀ b ∈ js, a.name ≠ b.name → ∀ u ∈ a.texts, ∀ v ∈ b.texts, ∀ t ∈ u.writes, (t ∈ v.writes ∨ ∃ n ∈ v.refs, v.loose n = false ∧ v.table n = t) →
    Flowtract.Adapter.Earlier (waits (js.map Script.job)) a.name b.name ∨ Flowtract.Adapter.Earlier (waits (js.map Script.job)) b.name a.name
  makers : js.Pairwise fun a b => ∀ u ∈ a.texts, ∀ n ∈ u.refs, u.loose n = true → ∀ v ∈ b.texts, u.table n ∉ v.writes

/-! ## The proof -/

theorem Runs.append {us vs : List (Text V)} {a b c : Past V} (h : Runs us a b) (h' : Runs vs b c) : Runs (us ++ vs) a c := by
  induction h with
  | nil => exact h'
  | cons h1 h2 _ ih => exact .cons h1 h2 (ih h')

theorem Fails.after {us vs : List (Text V)} {a b : Past V} (h : Runs us a b) (h' : Fails vs b) : Fails (us ++ vs) a := by
  induction h with
  | nil => exact h'
  | cons h1 h2 _ ih => exact .later h1 h2 (ih h')

theorem Fails.more {us vs : List (Text V)} {a : Past V} (h : Fails us a) : Fails (us ++ vs) a := by
  induction h with
  | here h1 h2 => exact .here h1 h2
  | later h1 h2 _ ih => exact .later h1 h2 ih

theorem Runs.had {us : List (Text V)} {a b : Past V} (h : Runs us a b) {t : String} {v : V} (hv : a.had t v) : b.had t v := by
  induction h with
  | nil => exact hv
  | cons _ _ _ ih => exact ih (.inl hv)

/-- `u` can be put before `v`, which has run already: neither writes what the other one writes, `v` reads what `u` writes at most without an order, and `v` writes nothing that `u` reads.

意味: 先に終わった `v` の前に、`u` を移せること。 -/
def Text.Clear (u v : Text V) : Prop :=
  (∀ t ∈ u.writes, t ∉ v.writes ∧ ∀ n ∈ v.refs, v.loose n = false → v.table n ≠ t) ∧ ∀ n ∈ u.refs, u.table n ∉ v.writes

theorem Past.write_now {h : Past V} {u : Text V} {o : Contents V} {t : String} (ht : t ∉ u.writes) : (h.write u o).now t = h.now t := write_other (u := u.stmt) ht

theorem Text.Draws.back {u v : Text V} {h : Past V} {o r : Contents V} (hd : u.Draws (h.write v o) r) (hc : ∀ n ∈ u.refs, u.table n ∉ v.writes) : u.Draws h r := fun n hn =>
  ⟨fun hl => ((hd n hn).1 hl).trans (Past.write_now (hc n hn)), fun hl => ((hd n hn).2 hl).resolve_right fun h => hc n hn h.1⟩

theorem Text.Draws.on {u v : Text V} {h : Past V} {o r : Contents V} (hd : v.Draws h r) (hc : ∀ n ∈ v.refs, v.loose n = false → v.table n ∉ u.writes) : v.Draws (h.write u o) r := fun n hn =>
  ⟨fun hl => ((hd n hn).1 hl).trans (Past.write_now (hc n hn hl)).symm, fun hl => .inl ((hd n hn).2 hl)⟩

theorem Runs.moved {u : Text V} {o : Contents V} {vs : List (Text V)} {a b : Past V} (h : Runs vs a b) (hs : ∀ v ∈ vs, u.Clear v) :
    Runs vs (a.write u o) (b.write u o) ∧ ∀ r, u.Draws b r → u.Draws a r := by
  induction h with
  | nil => exact ⟨.nil, fun _ h => h⟩
  | @cons v vs a q p b h1 h2 _ ih =>
    obtain ⟨h3, h4⟩ := hs v List.mem_cons_self
    obtain ⟨i1, i2⟩ := ih fun w hw => hs w (List.mem_cons_of_mem _ hw)
    have e : (a.write u o).write v p = (a.write v p).write u o := by
      ext t x
      · by_cases hu : t ∈ u.writes
        · simp [Past.write, Stmt.write, Text.stmt, hu, (h3 t hu).1]
        · simp [Past.write, Stmt.write, Text.stmt, hu]
      · simp only [Past.write, or_assoc, or_comm (a := t ∈ u.writes ∧ x = o t)]
    exact ⟨.cons (h1.on fun n hn hl hw => (h3 _ hw).2 n hn hl rfl) h2 (e ▸ i1), fun r hr => (i2 r hr).back h4⟩

/-- 意味: スクリプトの並びの順に、どれも、終わった数だけの文を実行して、`h` から `h'` になること。 -/
inductive Done (ended : String → Nat) : List (Script V) → Past V → Past V → Prop
  | nil {h} : Done ended [] h h
  | cons {j js a m b} : Runs (j.texts.take (ended j.name)) a m → Done ended js m b → Done ended (j :: js) a b

theorem Done.runs {ended : String → Nat} {js : List (Script V)} {a b : Past V} (h : Done ended js a b) : Runs (js.flatMap fun j => j.texts.take (ended j.name)) a b := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact h1.append ih

theorem Done.congr {e e' : String → Nat} {js : List (Script V)} {a b : Past V} (h : Done e js a b) (he : ∀ j ∈ js, e' j.name = e j.name) : Done e' js a b := by
  induction h with
  | nil => exact .nil
  | @cons j js _ _ _ h1 _ ih => exact .cons (by rw [he j List.mem_cons_self]; exact h1) (ih fun x hx => he x (List.mem_cons_of_mem _ hx))

theorem Done.moved {ended : String → Nat} {u : Text V} {o : Contents V} {js : List (Script V)} {a b : Past V} (h : Done ended js a b)
    (hs : ∀ j ∈ js, 0 < ended j.name → ∀ v ∈ j.texts, u.Clear v) : Done ended js (a.write u o) (b.write u o) ∧ ∀ r, u.Draws b r → u.Draws a r := by
  induction h with
  | nil => exact ⟨.nil, fun _ h => h⟩
  | @cons j js a m b h1 _ ih =>
    obtain ⟨i1, i2⟩ := ih fun x hx => hs x (List.mem_cons_of_mem _ hx)
    obtain ⟨k1, k2⟩ := h1.moved (u := u) (o := o) fun v hv => by
      by_cases h0 : 0 < ended j.name
      · exact hs j List.mem_cons_self h0 v (List.mem_of_mem_take hv)
      · rw [show ended j.name = 0 by omega] at hv; cases hv
    exact ⟨.cons k1 i1, fun r hr => k2 r (i2 r hr)⟩

theorem Done.next {e : String → Nat} {j : Script V} {u : Text V} {r o : Contents V} (hu : j.texts[e j.name]? = some u) (hr : u.run r o) :
    ∀ {js : List (Script V)} {a b : Past V}, Done e js a b → (js.map (·.name)).Nodup → j ∈ js → u.Draws b r →
      js.Pairwise (fun x y => x.name = j.name → 0 < e y.name → ∀ v ∈ y.texts, u.Clear v) → Done (put e j.name (e j.name + 1)) js a (b.write u o) := by
  intro js a b h
  induction h with
  | nil => intro _ h; cases h
  | @cons i js a m b h1 h2 ih =>
    intro hn hj hb hp
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.pairwise_cons] at hp
    by_cases hi : i.name = j.name
    · obtain rfl : j = i := by
        rcases List.mem_cons.1 hj with h | h
        · exact h
        · exact absurd (List.mem_map.2 ⟨j, h, hi.symm⟩) hn.1
      obtain ⟨k1, k2⟩ := h2.moved (u := u) (o := o) fun y hy h0 => hp.1 y hy rfl h0
      refine .cons (m := m.write u o) ?_ (k1.congr fun y hy => ?_)
      · have : (put e j.name (e j.name + 1)) j.name = e j.name + 1 := by simp [put]
        rw [this, List.take_add_one, hu]
        exact h1.append (.cons (k2 r hb) hr .nil)
      · have : y.name ≠ j.name := fun h => hn.1 (List.mem_map.2 ⟨y, hy, h⟩)
        simp [put, this]
    · have hj' : j ∈ js := (List.mem_cons.1 hj).resolve_left fun h => hi (h ▸ rfl)
      refine .cons ?_ (ih hn.2 hj' hb hp.2)
      have : (put e j.name (e j.name + 1)) i.name = e i.name := by simp [put, hi]
      rw [this]; exact h1

/-- 意味: 並行な実行のどの状態でも成り立つこと。`h` は、1 つずつの実行の、同じ所の内容。 -/
structure Kept (js : List (Script V)) (s : Contents V) (c : State V) (h : Past V) : Prop where
  now : h.now = c.now
  had : ∀ t, h.had t (h.now t)
  closed : ∀ j ∈ js.map Script.job, c.begun j.name → ∀ m ∈ js.map Script.job, m.name ∈ j.deps → c.ended m.name = m.stmts.length
  fresh : ∀ j ∈ js, ∀ r, c.running j.name = some r → ∃ u, j.texts[c.ended j.name]? = some u ∧ u.Draws h (fun n => r (u.table n))
  done : Done c.ended js (.start s) h

theorem script_unique {js : List (Script V)} (h : (js.map (·.name)).Nodup) {a b : Script V} (ha : a ∈ js) (hb : b ∈ js) (e : a.name = b.name) : a = b := by
  induction js with
  | nil => cases ha
  | cons j js ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 ha with ha' | ha <;> rcases List.mem_cons.1 hb with hb' | hb
    · exact ha'.trans hb'.symm
    · exact absurd (List.mem_map.2 ⟨b, hb, e.symm.trans (congrArg _ ha')⟩) h.1
    · exact absurd (List.mem_map.2 ⟨a, ha, e.trans (congrArg _ hb')⟩) h.1
    · exact ih h.2 ha hb

theorem clear_of {js : List (Script V)} (hs : Placed js) {c : State V}
    (hc : ∀ j ∈ js.map Script.job, c.begun j.name → ∀ m ∈ js.map Script.job, m.name ∈ j.deps → c.ended m.name = m.stmts.length) :
    js.Pairwise fun a b => c.ended a.name ≠ a.texts.length → c.begun b.name → ∀ u ∈ a.texts, ∀ v ∈ b.texts, u.Clear v := by
  refine Flowtract.Parallel.pairwise_mem ((hs.listed.and hs.makers).and (List.pairwise_map.1 hs.names)) fun a ha b hb hab h1 h2 u hu v hv => ?_
  obtain ⟨⟨hl, hm⟩, hne⟩ := hab
  have no : ¬Flowtract.Adapter.Earlier (waits (js.map Script.job)) a.name b.name := fun h => h1 (by
    simpa [Script.job] using closed_chain hc h h2 a.job (List.mem_map_of_mem ha) rfl)
  refine ⟨fun t ht => ⟨fun h => ?_, fun n hn hl' e => ?_⟩, fun n hn h => ?_⟩
  · exact (hs.ordered a ha b hb hne u hu v hv t ht (.inl h)).elim no hl
  · exact (hs.ordered a ha b hb hne u hu v hv t ht (.inr ⟨n, hn, hl', e⟩)).elim no hl
  · cases hx : u.loose n with
    | false => exact (hs.ordered b hb a ha (Ne.symm hne) v hv u hu _ h (.inr ⟨n, hn, hx, rfl⟩)).elim hl no
    | true => exact hm u hu n hn hx v hv h

theorem Reaches.kept {js : List (Script V)} (hs : Placed js) {s : Contents V} {c : State V} (h : Reaches (js.map Script.job) s c) : ∃ h, Kept js s c h := by
  induction h with
  | start =>
    refine ⟨.start s, rfl, fun _ => rfl, fun j _ hb => ?_, fun j _ r hr => ?_, ?_⟩
    · rcases hb with hb | hb <;> simp [State.start] at hb
    · simp [State.start] at hr
    · have : ∀ js : List (Script V), Done (fun _ => 0) js (.start s) (.start s) := by
        intro js
        induction js with
        | nil => exact .nil
        | cons j js ih => exact .cons .nil ih
      exact this js
  | @step c c' _ hstep ih =>
    obtain ⟨h, ih⟩ := ih
    cases hstep with
    | @begins i hi hr hlt hd =>
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
      refine ⟨h, ih.now, ih.had, fun x hx hb => ?_, fun x hx r hrun => ?_, ih.done⟩
      · by_cases e : x.name = j.name
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          obtain rfl := script_unique hs.names hy hj e
          exact hd
        · refine ih.closed x hx (hb.imp id fun h => ?_)
          simpa [put, Script.job, e] using h
      · by_cases e : x.name = j.name
        · obtain rfl := script_unique hs.names hx hj e
          simp only [put, Script.job, ite_true, Option.some.injEq] at hrun
          subst hrun
          have hlt' : c.ended x.name < x.texts.length := by simpa [Script.job] using hlt
          exact ⟨x.texts[c.ended x.name], List.getElem?_eq_getElem hlt', fun n _ => ⟨fun _ => by rw [ih.now], fun _ => ih.now ▸ ih.had _⟩⟩
        · exact ih.fresh x hx r (by simpa [put, Script.job, e] using hrun)
    | @finishes i r o u' hi hr hu hrun =>
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
      obtain ⟨u, hu', hdraw⟩ := ih.fresh j hj r hr
      obtain rfl : u.stmt = u' := by
        have : (j.texts.map Text.stmt)[c.ended j.name]? = some u' := hu
        rw [List.getElem?_map, hu'] at this
        exact Option.some.inj this
      have hbegun : c.begun j.name := .inr (by rw [show c.running j.name = some r from hr]; rfl)
      have hlt : c.ended j.name < j.texts.length := (List.getElem?_eq_some_iff.1 hu').1
      have hmem : u ∈ j.texts := List.mem_of_getElem? hu'
      have hclear := clear_of hs ih.closed
      refine ⟨h.write u o, ?_, fun t => ?_, fun x hx hb m hm hd => ?_, fun x hx r' hrun' => ?_, ?_⟩
      · show u.stmt.write h.now o = _; rw [ih.now]
      · by_cases ht : t ∈ u.writes
        · exact .inr ⟨ht, by simp [Past.write, Stmt.write, Text.stmt, ht]⟩
        · rw [Past.write_now ht]; exact .inl (ih.had t)
      · have hx' : c.begun x.name := by
          by_cases e : x.name = j.name
          · rw [e]; exact hbegun
          · simpa [State.begun, put, Script.job, e] using hb
        have hm' := ih.closed x hx hx' m hm hd
        have e : m.name ≠ j.name := fun e => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm
          obtain rfl := script_unique hs.names hy hj e
          simp [Script.job] at hm'; omega
        simpa [put, Script.job, e] using hm'
      · have e : x.name ≠ j.name := fun e => by simp [put, Script.job, e] at hrun'
        have hrx : c.running x.name = some r' := by simpa [put, Script.job, e] using hrun'
        obtain ⟨v, hv, hv'⟩ := ih.fresh x hx r' hrx
        refine ⟨v, by simpa [put, Script.job, e] using hv, hv'.on fun n hn hl hw => ?_⟩
        have hlt' : c.ended x.name < x.texts.length := (List.getElem?_eq_some_iff.1 hv).1
        have hbx : c.begun x.name := .inr (by rw [hrx]; rfl)
        rcases hs.ordered j hj x hx (Ne.symm e) u hmem v (List.mem_of_getElem? hv) _ hw (.inr ⟨n, hn, hl, rfl⟩) with h | h
        · have := closed_chain ih.closed h hbx j.job (List.mem_map_of_mem hj) rfl
          simp [Script.job] at this; omega
        · have := closed_chain ih.closed h hbegun x.job (List.mem_map_of_mem hx) rfl
          simp [Script.job] at this; omega
      · refine ih.done.next hu' hrun hs.names hj hdraw (pairwise_mem hclear fun a ha b _ hab hname h0 => ?_)
        obtain rfl := script_unique hs.names ha hj hname
        exact hab (by omega) (.inl h0) u hmem

/-- **Every parallel run is a run one after another in which every reference without an order draws its contents.**

題名: 順序の宣言されていない読み取りがあっても、並行に動く実行がすべて終わったときの内容は、ノードを並びのとおりに 1 つずつ実行し、その読み取りの 1 つずつが、テーブルの持ったことのある内容のどれかを読むことでも得られる

変数:
* `js` — ノードの並び。順序の無い読み取りのテーブルを作るノードは、読むノードより前に並ぶ
* `s` — 実行の前の内容。テーブルが無いことも表す
* `c` — 実行の終わりの状態 -/
theorem drawn_serial {js : List (Script V)} (hs : Placed js) {s : Contents V} {c : State V} (h : Reaches (js.map Script.job) s c) (hc : c.complete (js.map Script.job)) :
    ∃ h, Runs (textsOf js) (.start s) h ∧ h.now = c.now := by
  obtain ⟨h, hk⟩ := h.kept hs
  refine ⟨h, ?_, hk.now⟩
  have := hk.done.runs
  have e : (js.flatMap fun j => j.texts.take (c.ended j.name)) = textsOf js := by
    unfold textsOf
    rw [List.flatMap_def, List.flatMap_def]
    exact congrArg _ (List.map_congr_left fun j hj => by
      have := hc j.job (List.mem_map_of_mem hj)
      rw [show c.ended j.name = j.texts.length by simpa [Script.job] using this, List.take_length])
  rwa [e] at this

/-- The rest of a node either fails or ends, and what a later statement could draw it can still draw. -/
theorem finish_script {e : String → Nat} {js : List (Script V)} {w : Text V} {r : Contents V} : ∀ (us : List (Text V)) {a b : Past V}, Done e js a b → w.Draws b r →
    (∀ u ∈ us, (∀ j ∈ js, 0 < e j.name → ∀ v ∈ j.texts, u.Clear v) ∧ u.Clear w) → (∀ t, a.had t (a.now t)) →
      Fails us a ∨ ∃ a' b', Runs us a a' ∧ Done e js a' b' ∧ w.Draws b' r ∧ ∀ t, a'.had t (a'.now t) := by
  intro us
  induction us with
  | nil => intro a b h hw _ ha; exact .inr ⟨a, b, .nil, h, hw, ha⟩
  | cons u us ih =>
    intro a b h hw hu ha
    have hd : u.Draws a fun n => a.now (u.table n) := fun n _ => ⟨fun _ => rfl, fun _ => ha _⟩
    rcases u.ends (fun n => a.now (u.table n)) with hf | ⟨o, ho⟩
    · exact .inl (.here hd hf)
    · obtain ⟨h1, h2⟩ := hu u List.mem_cons_self
      rcases ih (h.moved (u := u) (o := o) h1).1 (hw.on fun n hn hl ht => (h2.1 _ ht).2 n hn hl rfl) (fun v hv => hu v (List.mem_cons_of_mem _ hv)) (fun t => by
          by_cases ht : t ∈ u.writes
          · exact .inr ⟨ht, by simp [Past.write, Stmt.write, Text.stmt, ht]⟩
          · rw [Past.write_now ht]; exact .inl (ha t)) with hf | ⟨a', b', k1, k2, k3⟩
      · exact .inl (.later hd ho hf)
      · exact .inr ⟨a', b', .cons hd ho k1, k2, k3⟩

theorem Runs.holds {us : List (Text V)} {a b : Past V} (h : Runs us a b) (ha : ∀ t, a.had t (a.now t)) : ∀ t, b.had t (b.now t) := by
  induction h with
  | nil => exact ha
  | @cons u _ _ _ _ _ _ _ _ ih =>
    refine ih fun t => ?_
    by_cases ht : t ∈ u.writes
    · exact .inr ⟨ht, by simp [Past.write, Stmt.write, Text.stmt, ht]⟩
    · rw [Past.write_now ht]; exact .inl (ha t)

theorem Done.fails {e : String → Nat} {j : Script V} {u : Text V} {r : Contents V} (hu : j.texts[e j.name]? = some u) (hr : u.fails r) :
    ∀ {js : List (Script V)} {a b : Past V}, Done e js a b → (js.map (·.name)).Nodup → j ∈ js → u.Draws b r → (∀ t, a.had t (a.now t)) →
      js.Pairwise (fun x y => e x.name ≠ x.texts.length → (0 < e y.name ∨ y.name = j.name) → ∀ v ∈ x.texts, ∀ w ∈ y.texts, v.Clear w) → Fails (textsOf js) a := by
  intro js
  induction js with
  | nil => intro _ _ _ _ h; cases h
  | cons i js ih =>
    intro a b h hn hj hb ha hp
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.pairwise_cons] at hp
    cases h with
    | @cons _ _ _ m _ h1 h2 =>
    have hmem : u ∈ j.texts := List.mem_of_getElem? hu
    have hlt : e j.name < j.texts.length := (List.getElem?_eq_some_iff.1 hu).1
    show Fails (i.texts ++ textsOf js) a
    by_cases hi : i.name = j.name
    · obtain rfl : j = i := by
        rcases List.mem_cons.1 hj with h | h
        · exact h
        · exact absurd (List.mem_map.2 ⟨j, h, hi.symm⟩) hn.1
      have k2 := (h2.moved (u := u) (o := r) fun y hy h0 => hp.1 y hy (by omega) (.inl h0) u hmem).2 r hb
      have hsplit : j.texts = j.texts.take (e j.name) ++ u :: j.texts.drop (e j.name + 1) := by
        obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hu
        rw [← List.drop_eq_getElem_cons hl, List.take_append_drop]
      rw [hsplit]
      exact .more (.after h1 (.here k2 hr))
    · have hj' : j ∈ js := (List.mem_cons.1 hj).resolve_left fun h => hi (h ▸ rfl)
      by_cases hd : e i.name = i.texts.length
      · rw [hd, List.take_length] at h1
        exact .after h1 (ih h2 hn.2 hj' hb (h1.holds ha) hp.2)
      · rcases finish_script (i.texts.drop (e i.name)) h2 hb (fun v hv => ⟨fun y hy h0 => hp.1 y hy hd (.inl h0) v (List.mem_of_mem_drop hv),
            hp.1 j hj' hd (.inr rfl) v (List.mem_of_mem_drop hv) u hmem⟩) (h1.holds ha) with hf | ⟨a', b', k1, k2, k3, k4⟩
        · refine .more ?_
          have := Fails.after h1 hf
          rwa [List.take_append_drop] at this
        · have h3 := h1.append k1
          rw [List.take_append_drop] at h3
          exact .after h3 (ih k2 hn.2 hj' k3 k4 hp.2)

/-- **Where a parallel run can fail, a run one after another can fail**, for some choice of the contents drawn.

題名: 順序の宣言されていない読み取りがあっても、並行に動く実行のどこかで文が失敗しうるなら、ノードを並びのとおりに 1 つずつ実行し、その読み取りの 1 つずつが、テーブルの持ったことのある内容のどれかを読むときにも、失敗しうる

変数:
* `js` — ノードの並び。順序の無い読み取りのテーブルを作るノードは、読むノードより前に並ぶ
* `s` — 実行の前の内容。テーブルが無いことも表す
* `c` — 失敗しうる状態 -/
theorem drawn_fails {js : List (Script V)} (hs : Placed js) {s : Contents V} {c : State V} (h : Reaches (js.map Script.job) s c) (hf : c.breaks (js.map Script.job)) :
    Fails (textsOf js) (.start s) := by
  obtain ⟨i, hi, r, u', hr, hu, hfail⟩ := hf
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
  obtain ⟨h, hk⟩ := h.kept hs
  obtain ⟨u, hu', hdraw⟩ := hk.fresh j hj r hr
  obtain rfl : u.stmt = u' := by
    have : (j.texts.map Text.stmt)[c.ended j.name]? = some u' := hu
    rw [List.getElem?_map, hu'] at this
    exact Option.some.inj this
  refine hk.done.fails hu' hfail hs.names hj hdraw (fun _ => rfl) ((clear_of hs hk.closed).imp fun h h1 h2 => h h1 (h2.imp id fun e => ?_))
  rw [e, show c.running j.name = some r from hr]; rfl

/-! ## Where every read has an order -/

/-- 意味: 文を、読むテーブルの 1 つずつを、順序の宣言された参照で読む、書かれた文とみたもの。 -/
def Stmt.text (u : Stmt V) : Text V := ⟨u.reads, id, fun _ => false, u.writes, u.run, u.fails, u.run_reads, u.fails_reads, u.ends⟩

theorem Stmt.text_stmt (u : Stmt V) : u.text.stmt = u := by
  obtain ⟨r, w, run, fails, h1, h2, h3⟩ := u
  simp [Stmt.text, Text.stmt]

/-- 意味: ノードを、書かれた文を送るスクリプトとみたもの。 -/
def Job.script (j : Job V) : Script V := ⟨j.name, j.deps, j.stmts.map Stmt.text, by simpa using j.nonempty⟩

theorem Job.script_job (j : Job V) : j.script.job = j := by
  obtain ⟨n, d, us, h⟩ := j
  simp [Job.script, Script.job, Function.comp_def, Stmt.text_stmt]

theorem scripts_jobs (js : List (Job V)) : (js.map Job.script).map Script.job = js := by simp [Function.comp_def, Job.script_job]

theorem Settled.placed {js : List (Job V)} (hs : Settled js) : Placed (js.map Job.script) where
  names := by simpa [Function.comp_def, Job.script] using hs.names
  listed := by rw [scripts_jobs]; exact List.pairwise_map.2 hs.listed
  ordered a ha b hb hne u hu v hv t ht hr := by
    rw [scripts_jobs]
    obtain ⟨a, ha', rfl⟩ := List.mem_map.1 ha
    obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hb
    obtain ⟨u, hu', rfl⟩ := List.mem_map.1 hu
    obtain ⟨v, hv', rfl⟩ := List.mem_map.1 hv
    refine hs.ordered a ha' b hb' hne u hu' v hv' t ht (hr.symm.imp ?_ id)
    rintro ⟨n, hn, -, rfl⟩
    exact hn
  makers := List.pairwise_map.2 (List.pairwise_of_forall fun a _ u hu n _ hl => by
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 hu
    cases hl)

theorem Stmt.text_draws {u : Stmt V} {h : Past V} {r : Contents V} (hd : u.text.Draws h r) : ∀ t ∈ u.reads, r t = h.now t := fun t ht => (hd t ht).1 rfl

theorem Stmt.text_write (u : Stmt V) (h : Past V) (o : Contents V) : (h.write u.text o).now = u.write h.now o := rfl

theorem Runs.serial {us : List (Stmt V)} {a b : Past V} (h : Runs (us.map Stmt.text) a b) : Serial us a.now b.now := by
  induction us generalizing a with
  | nil => cases h; exact .nil
  | cons u us ih =>
    cases h with
    | cons h1 h2 h3 => exact .cons (u.run_reads (Stmt.text_draws h1) h2) (ih h3)

theorem Fails.serial {us : List (Stmt V)} {a : Past V} (h : Fails (us.map Stmt.text) a) : SerialFails us a.now := by
  induction us generalizing a with
  | nil => cases h
  | cons u us ih =>
    cases h with
    | here h1 h2 => exact .here (u.fails_reads (Stmt.text_draws h1) h2)
    | later h1 h2 h3 => exact .later (u.run_reads (Stmt.text_draws h1) h2) (ih h3)

theorem textsOf_scripts (js : List (Job V)) : textsOf (js.map Job.script) = (inTurn js).map Stmt.text := by
  simp [textsOf, inTurn, List.flatMap_map, List.map_flatMap, Job.script]

/-- **Every parallel run is a run one after another.**

題名: 書き込みと読み書きの重なるノードに宣言された順序があれば、並行に動く実行がすべて終わったときの内容は、ノードを並びのとおりに 1 つずつ実行しても得られる

変数:
* `js` — ノードの並び
* `s` — 実行の前の内容
* `c` — 実行の終わりの状態 -/
theorem parallel_serial {js : List (Job V)} (hs : Settled js) {s : Contents V} {c : State V} (h : Reaches js s c) (hc : c.complete js) : Serial (inTurn js) s c.now := by
  obtain ⟨b, h1, h2⟩ := drawn_serial hs.placed (s := s) (c := c) (by rwa [scripts_jobs]) (by rwa [scripts_jobs])
  rw [textsOf_scripts] at h1
  exact h2 ▸ h1.serial

/-- **Where a parallel run can fail, a run one after another can fail.**

題名: 書き込みと読み書きの重なるノードに宣言された順序があれば、並行に動く実行のどこかで文が失敗しうるなら、ノードを並びのとおりに 1 つずつ実行しても、失敗しうる

変数:
* `js` — ノードの並び
* `s` — 実行の前の内容
* `c` — 失敗しうる状態 -/
theorem parallel_fails {js : List (Job V)} (hs : Settled js) {s : Contents V} {c : State V} (h : Reaches js s c) (hf : c.breaks js) : SerialFails (inTurn js) s := by
  have := drawn_fails hs.placed (s := s) (c := c) (by rwa [scripts_jobs]) (by rwa [scripts_jobs])
  rw [textsOf_scripts] at this
  exact this.serial

end Flowtract.Parallel
