import Flowtract.Parallel

/-!
# Flowtract.ParallelDrawn — reads without a declared order

`Flowtract.Parallel` needs an order between a node that writes a table and every node that reads it. Here a statement may also read a table whose maker has no declared order to it. What it then finds
depends on the moment: the contents from before the run (also that the table is missing), those after any statement of the maker, or the last ones.

* **What really happens** is the parallel run of `Flowtract.Parallel` (`Reaches`), unchanged: any node may take the next step, and a statement sees all its tables as they are at the moment it starts. No list
  of the nodes and no choice of Flowtract occurs in it.
* **What the model does** (`Runs`, `FailsAt`): the statements one after another; every reference without an order reads one of the contents its table has had so far (`Text.Draws`). One assignment `D` says for the whole run
  which one, and the choices of one run fit together (`Fits`): what a node finds in a table is not older than what a node declared before it found there.

`drawn_serial` and `drawn_fails` say that the model leaves nothing out. It permits more than really happens: two references of one statement are not tied, though they see one moment, and neither are the readings of two
tables.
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

/-- 意味: 文 `u` が、順序の無い参照 `n` を持つこと。 -/
def Text.Loose (u : Text V) (n : String) : Prop := n ∈ u.refs ∧ u.loose n = true

/-- 意味: 文の参照が読む内容。順序の宣言された参照は、いまの内容を読む。順序の無い参照 `n` は、`D n` を読み、それは、テーブルが持ったことのある内容のどれか 1 つである。`D` は、実行の全体で 1 つの、参照ごとの内容。 -/
def Text.Draws (D : Contents V) (u : Text V) (h : Past V) (r : Contents V) : Prop :=
  ∀ n ∈ u.refs, (u.loose n = false → r n = h.now (u.table n)) ∧ (u.loose n = true → r n = D n ∧ h.had (u.table n) (D n))

/-- 意味: 文を 1 つずつ、並びのとおりに実行して、`h` から `h'` になること。順序の無い参照 `n` は、`D n` を読む。 -/
inductive Runs (D : Contents V) : List (Text V) → Past V → Past V → Prop
  | nil {h} : Runs D [] h h
  | cons {u us h r o h'} : u.Draws D h r → u.run r o → Runs D us (h.write u o) h' → Runs D (u :: us) h h'

/-- 意味: 文を 1 つずつ、並びのとおりに実行し、並びを `xs`、`u`、残りに分けたとき、`xs` が終わって内容が `q` になり、`u` が、読んだ内容 `r` から失敗しうること。 -/
structure FailsAt (D : Contents V) (us : List (Text V)) (a : Past V) (xs : List (Text V)) (u : Text V) (q : Past V) (r : Contents V) : Prop where
  split : ∃ ys, us = xs ++ u :: ys
  runs : Runs D xs a q
  draws : u.Draws D q r
  fails : u.fails r

/-- 意味: スクリプトの並びの文を、並びのとおりにつないだもの。 -/
def textsOf (js : List (Script V)) : List (Text V) := js.flatMap (·.texts)

/-- 意味: テーブル `t` に書く文が、多くても 1 つであること。 -/
def Single (js : List (Script V)) (t : String) : Prop := (textsOf js).Pairwise fun u v => t ∈ u.writes → t ∉ v.writes

/-- **The choices of one run fit together.** A reading that comes after another one by the declared order finds no older contents.

意味: 参照ごとの内容 `D` が、1 つの実行のものであること。スクリプト `a` が、宣言された順序で `b` より先なら、同じテーブルを順序なしに読む `a` の参照 `n` と `b` の参照 `m` について、`n` が実行の前の内容を見たのでなければ、`m` も `n` と同じ内容を見る。
テーブルに書く文が 1 つだけのときに限る。`S` は、比べる文の範囲。 -/
def Fits (js : List (Script V)) (s D : Contents V) (S : Text V → Prop) : Prop :=
  ∀ a ∈ js, ∀ b ∈ js, Flowtract.Adapter.Earlier (waits (js.map Script.job)) a.name b.name → ∀ v ∈ a.texts, ∀ w ∈ b.texts, S v → S w →
    ∀ n m, v.Loose n → w.Loose m → v.table n = w.table m → Single js (v.table n) → D n = s (v.table n) ∨ D m = D n

/-- **The condition on a pipeline.** Where no order is declared, only a reading may meet a writing, its reference is marked, and the writer stands before the reader in the list.

意味: スクリプトの並びが宣言された順序を守り、名前が互いに異なること。一方の書くテーブルに他方も書くか、順序の無い印の付いていない参照で読むどの 2 つにも、宣言された順序があること。順序の無い参照で読むテーブルに書くものは、並びの中で、読むものより
後に無いこと。順序の無い参照の名前は、1 つの文にだけ現れること（名前は、文ごとに付け直せる）。自分自身を依存先に挙げるものは無いこと。 -/
structure Placed (js : List (Script V)) : Prop where
  names : (js.map (·.name)).Nodup
  listed : js.Pairwise fun a b => ¬Flowtract.Adapter.Earlier (waits (js.map Script.job)) b.name a.name
  ordered : ∀ a ∈ js, ∀ b ∈ js, a.name ≠ b.name → ∀ u ∈ a.texts, ∀ v ∈ b.texts, ∀ t ∈ u.writes, (t ∈ v.writes ∨ ∃ n ∈ v.refs, v.loose n = false ∧ v.table n = t) →
    Flowtract.Adapter.Earlier (waits (js.map Script.job)) a.name b.name ∨ Flowtract.Adapter.Earlier (waits (js.map Script.job)) b.name a.name
  makers : js.Pairwise fun a b => ∀ u ∈ a.texts, ∀ n ∈ u.refs, u.loose n = true → ∀ v ∈ b.texts, u.table n ∉ v.writes
  once : (textsOf js).Pairwise fun u v => ∀ n, u.Loose n → ¬v.Loose n
  own : ∀ j ∈ js, j.name ∉ j.deps

/-! ## The proof -/

variable {D E : Contents V}

theorem Runs.append {us vs : List (Text V)} {a b c : Past V} (h : Runs D us a b) (h' : Runs D vs b c) : Runs D (us ++ vs) a c := by
  induction h with
  | nil => exact h'
  | cons h1 h2 _ ih => exact .cons h1 h2 (ih h')

theorem Text.Draws.congr {u : Text V} {h : Past V} {r : Contents V} (hd : u.Draws D h r) (he : ∀ n, u.Loose n → E n = D n) : u.Draws E h r := fun n hn =>
  ⟨(hd n hn).1, fun hl => by rw [he n ⟨hn, hl⟩]; exact (hd n hn).2 hl⟩

theorem Runs.congr {us : List (Text V)} {a b : Past V} (h : Runs D us a b) (he : ∀ u ∈ us, ∀ n, u.Loose n → E n = D n) : Runs E us a b := by
  induction h with
  | nil => exact .nil
  | cons h1 h2 _ ih => exact .cons (h1.congr (he _ List.mem_cons_self)) h2 (ih fun u hu => he u (List.mem_cons_of_mem _ hu))

theorem Runs.had {us : List (Text V)} {a b : Past V} (h : Runs D us a b) {t : String} {v : V} (hv : a.had t v) : b.had t v := by
  induction h with
  | nil => exact hv
  | cons _ _ _ ih => exact ih (.inl hv)

theorem Runs.drew {us : List (Text V)} {a b : Past V} (h : Runs D us a b) {u : Text V} (hu : u ∈ us) {n : String} (hn : u.Loose n) : b.had (u.table n) (D n) := by
  induction h with
  | nil => cases hu
  | cons h1 _ h3 ih =>
    rcases List.mem_cons.1 hu with rfl | hu
    · exact h3.had (.inl ((h1 n hn.1).2 hn.2).2)
    · exact ih hu

/-- `u` can be put before `v`, which has run already: neither writes what the other one writes, `v` reads what `u` writes at most without an order, and `v` writes nothing that `u` reads.

意味: 先に終わった `v` の前に、`u` を移せること。 -/
def Text.Clear (u v : Text V) : Prop :=
  (∀ t ∈ u.writes, t ∉ v.writes ∧ ∀ n ∈ v.refs, v.loose n = false → v.table n ≠ t) ∧ ∀ n ∈ u.refs, u.table n ∉ v.writes

theorem Past.write_now {h : Past V} {u : Text V} {o : Contents V} {t : String} (ht : t ∉ u.writes) : (h.write u o).now t = h.now t := write_other (u := u.stmt) ht

theorem Text.Draws.back {u v : Text V} {h : Past V} {o r : Contents V} (hd : u.Draws D (h.write v o) r) (hc : ∀ n ∈ u.refs, u.table n ∉ v.writes) : u.Draws D h r := fun n hn =>
  ⟨fun hl => ((hd n hn).1 hl).trans (Past.write_now (hc n hn)), fun hl => ⟨((hd n hn).2 hl).1, ((hd n hn).2 hl).2.resolve_right fun h => hc n hn h.1⟩⟩

theorem Text.Draws.on {u v : Text V} {h : Past V} {o r : Contents V} (hd : v.Draws D h r) (hc : ∀ n ∈ v.refs, v.loose n = false → v.table n ∉ u.writes) : v.Draws D (h.write u o) r := fun n hn =>
  ⟨fun hl => ((hd n hn).1 hl).trans (Past.write_now (hc n hn hl)).symm, fun hl => ⟨((hd n hn).2 hl).1, .inl ((hd n hn).2 hl).2⟩⟩

theorem Runs.moved {u : Text V} {o : Contents V} {vs : List (Text V)} {a b : Past V} (h : Runs D vs a b) (hs : ∀ v ∈ vs, u.Clear v) :
    Runs D vs (a.write u o) (b.write u o) ∧ ∀ r, u.Draws D b r → u.Draws D a r := by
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
inductive Done (D : Contents V) (ended : String → Nat) : List (Script V) → Past V → Past V → Prop
  | nil {h} : Done D ended [] h h
  | cons {j js a m b} : Runs D (j.texts.take (ended j.name)) a m → Done D ended js m b → Done D ended (j :: js) a b

theorem Done.runs {ended : String → Nat} {js : List (Script V)} {a b : Past V} (h : Done D ended js a b) : Runs D (js.flatMap fun j => j.texts.take (ended j.name)) a b := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact h1.append ih

theorem Done.congr {e e' : String → Nat} {js : List (Script V)} {a b : Past V} (h : Done D e js a b) (he : ∀ j ∈ js, e' j.name = e j.name)
    (hd : ∀ j ∈ js, ∀ u ∈ j.texts.take (e j.name), ∀ n, u.Loose n → E n = D n) : Done E e' js a b := by
  induction h with
  | nil => exact .nil
  | @cons j js _ _ _ h1 _ ih =>
    exact .cons (by rw [he j List.mem_cons_self]; exact h1.congr (hd j List.mem_cons_self)) (ih (fun x hx => he x (List.mem_cons_of_mem _ hx)) fun x hx => hd x (List.mem_cons_of_mem _ hx))

theorem Done.moved {ended : String → Nat} {u : Text V} {o : Contents V} {js : List (Script V)} {a b : Past V} (h : Done D ended js a b)
    (hs : ∀ j ∈ js, 0 < ended j.name → ∀ v ∈ j.texts, u.Clear v) : Done D ended js (a.write u o) (b.write u o) ∧ ∀ r, u.Draws D b r → u.Draws D a r := by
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
    ∀ {js : List (Script V)} {a b : Past V}, Done D e js a b → (js.map (·.name)).Nodup → j ∈ js → u.Draws D b r →
      js.Pairwise (fun x y => x.name = j.name → 0 < e y.name → ∀ v ∈ y.texts, u.Clear v) → Done D (put e j.name (e j.name + 1)) js a (b.write u o) := by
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
      refine .cons (m := m.write u o) ?_ (k1.congr (fun y hy => ?_) fun _ _ _ _ _ _ => rfl)
      · have : (put e j.name (e j.name + 1)) j.name = e j.name + 1 := by simp [put]
        rw [this, List.take_add_one, hu]
        exact h1.append (.cons (k2 r hb) hr .nil)
      · have : y.name ≠ j.name := fun h => hn.1 (List.mem_map.2 ⟨y, hy, h⟩)
        simp [put, this]
    · have hj' : j ∈ js := (List.mem_cons.1 hj).resolve_left fun h => hi (h ▸ rfl)
      refine .cons ?_ (ih hn.2 hj' hb hp.2)
      have : (put e j.name (e j.name + 1)) i.name = e i.name := by simp [put, hi]
      rw [this]; exact h1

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

/-- Two places of the pipeline with a property that only one text has are one place. -/
theorem one_place {js : List (Script V)} {P : Text V → Prop} (hp : (textsOf js).Pairwise fun u v => P u → ¬P v)
    {a b : Script V} (ha : a ∈ js) (hb : b ∈ js) {i k : Nat} {u v : Text V} (hu : a.texts[i]? = some u) (hv : b.texts[k]? = some v) (h1 : P u) (h2 : P v) : a = b ∧ i = k := by
  obtain ⟨p1, p2⟩ := List.pairwise_flatMap.1 hp
  have e : a = b := by
    induction js with
    | nil => cases ha
    | cons j js ih =>
      rw [List.pairwise_cons] at p2
      have hp' : (textsOf js).Pairwise fun u v => P u → ¬P v := hp.sublist (List.sublist_append_right _ _)
      rcases List.mem_cons.1 ha with ha' | ha <;> rcases List.mem_cons.1 hb with hb' | hb
      · exact ha'.trans hb'.symm
      · exact absurd h2 (p2.1 b hb u (ha' ▸ List.mem_of_getElem? hu) v (List.mem_of_getElem? hv) h1)
      · exact absurd h1 (p2.1 a ha v (hb' ▸ List.mem_of_getElem? hv) u (List.mem_of_getElem? hu) h2)
      · exact ih hp' ha hb (fun x hx => p1 x (List.mem_cons_of_mem _ hx)) p2.2
  subst e
  refine ⟨rfl, ?_⟩
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hu
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hv
  have h := List.pairwise_iff_getElem.1 (p1 a ha)
  rcases Nat.lt_trichotomy i k with hlt | e | hlt
  · exact absurd h2 (h i k hi hk hlt h1)
  · exact e
  · exact absurd h1 (h k i hk hi hlt h2)

/-- 意味: スクリプト `j` の `i` 番目の文が、もう始まっていること。 -/
def State.hasBegun (c : State V) (x : String) (i : Nat) : Prop := i < c.ended x ∨ (i = c.ended x ∧ (c.running x).isSome)

/-- 意味: まだ終わっていない文に、テーブル `t` に書くものが無いこと。 -/
def Shut (js : List (Script V)) (c : State V) (t : String) : Prop := ∀ j ∈ js, ∀ i u, c.ended j.name ≤ i → j.texts[i]? = some u → t ∉ u.writes

/-- 意味: 並行な実行のどの状態でも成り立つこと。`h` は、1 つずつの実行の、同じ所の内容、`D` は、始まった文の、順序の無い参照が見た内容。 -/
structure Kept (js : List (Script V)) (s : Contents V) (c : State V) (h : Past V) (D : Contents V) : Prop where
  now : h.now = c.now
  had : ∀ t, h.had t (h.now t)
  closed : ∀ j ∈ js.map Script.job, c.begun j.name → ∀ m ∈ js.map Script.job, m.name ∈ j.deps → c.ended m.name = m.stmts.length
  fresh : ∀ j ∈ js, ∀ r, c.running j.name = some r → ∃ u, j.texts[c.ended j.name]? = some u ∧ u.Draws D h (fun n => r (u.table n))
  done : Done D c.ended js (.start s) h
  shut : ∀ t, Single js t → c.now t = s t ∨ Shut js c t
  saw : ∀ j ∈ js, ∀ i u, j.texts[i]? = some u → c.hasBegun j.name i → ∀ n, u.Loose n → Single js (u.table n) → D n = s (u.table n) ∨ (D n = c.now (u.table n) ∧ Shut js c (u.table n))
  fits : Fits js s D fun u => ∃ j ∈ js, ∃ i, j.texts[i]? = some u ∧ c.hasBegun j.name i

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

theorem Reaches.kept {js : List (Script V)} (hs : Placed js) {s : Contents V} {c : State V} (h : Reaches (js.map Script.job) s c) : ∃ h D, Kept js s c h D := by
  classical
  induction h with
  | start =>
    have no : ∀ x i, ¬(State.start s).hasBegun x i := fun x i h => by rcases h with h | h <;> simp [State.start] at h
    refine ⟨.start s, s, rfl, fun _ => rfl, fun j _ hb => ?_, fun j _ r hr => ?_, ?_, fun _ _ => .inl rfl, fun j _ i u _ hb => absurd hb (no _ _), ?_⟩
    · rcases hb with hb | hb <;> simp [State.start] at hb
    · simp [State.start] at hr
    · have : ∀ js : List (Script V), Done s (fun _ => 0) js (.start s) (.start s) := by
        intro js
        induction js with
        | nil => exact .nil
        | cons j js ih => exact .cons .nil ih
      exact this js
    · rintro _ _ _ _ _ _ _ _ _ ⟨_, _, i, _, hb⟩
      exact absurd hb (no _ _)
  | @step c c' _ hstep ih =>
    obtain ⟨h, D, ih⟩ := ih
    cases hstep with
    | @begins i hi hr hlt hd =>
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
      have hr : c.running j.name = none := hr
      have hlt' : c.ended j.name < j.texts.length := by simpa [Script.job] using hlt
      have hat : j.texts[c.ended j.name]? = some j.texts[c.ended j.name] := List.getElem?_eq_getElem hlt'
      generalize j.texts[c.ended j.name] = u at hat
      -- the reading that begins sees the contents of this moment
      let D' : Contents V := fun n => if u.Loose n then c.now (u.table n) else D n
      have new : ∀ n, u.Loose n → D' n = c.now (u.table n) := fun n hn => by simp [D', hn]
      have old : ∀ x ∈ js, ∀ i v, x.texts[i]? = some v → c.hasBegun x.name i → ∀ n, v.Loose n → D' n = D n := by
        intro x hx i v hv hb n hn
        have : ¬u.Loose n := fun hn' => by
          obtain ⟨rfl, rfl⟩ := one_place (P := fun w => w.Loose n) (hs.once.imp fun h => h n) hx hj hv hat hn hn'
          rcases hb with hb | hb
          · omega
          · rw [hr] at hb; cases hb.2
        simp [D', this]
      have begun' : ∀ x ∈ js, ∀ i v, x.texts[i]? = some v → State.hasBegun { c with running := put c.running j.job.name (some c.now) } x.name i → c.hasBegun x.name i ∨ (x = j ∧ v = u) := by
        intro x hx i v hv hb
        by_cases e : x.name = j.name
        · obtain rfl := script_unique hs.names hx hj e
          rcases hb with hb | hb
          · exact .inl (.inl hb)
          · have h1 : i = c.ended x.name := hb.1
            subst h1
            exact .inr ⟨rfl, Option.some.inj (hv.symm.trans hat)⟩
        · refine .inl (hb.imp id fun h => ⟨h.1, ?_⟩)
          simpa [put, Script.job, e] using h.2
      have now' : ∀ n, u.Loose n → Single js (u.table n) → D' n = s (u.table n) ∨ (D' n = c.now (u.table n) ∧ Shut js c (u.table n)) := fun n hn h1 => by
        rw [new n hn]; exact (ih.shut _ h1).imp id fun h => ⟨rfl, h⟩
      refine ⟨h, D', ih.now, ih.had, fun x hx hb => ?_, fun x hx r hrun => ?_, ?_, ih.shut, fun x hx i v hv hb n hn h1 => ?_, ?_⟩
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
          exact ⟨u, hat, fun n hn => ⟨fun _ => by rw [ih.now], fun hl => by rw [new n ⟨hn, hl⟩]; exact ⟨rfl, ih.now ▸ ih.had _⟩⟩⟩
        · have hrx : c.running x.name = some r := by simpa [put, Script.job, e] using hrun
          obtain ⟨v, hv, hv'⟩ := ih.fresh x hx r hrx
          exact ⟨v, hv, hv'.congr (old x hx _ v hv (.inr ⟨rfl, by rw [hrx]; rfl⟩))⟩
      · refine ih.done.congr (fun _ _ => rfl) fun x hx v hv n hn => ?_
        obtain ⟨i, hi, e⟩ := List.getElem_of_mem hv
        rw [List.length_take] at hi
        rw [List.getElem_take] at e
        exact old x hx i v (by rw [List.getElem?_eq_getElem (by omega), e]) (.inl (by omega)) n hn
      · rcases begun' x hx i v hv hb with hb | ⟨rfl, rfl⟩
        · rw [old x hx i v hv hb n hn]; exact ih.saw x hx i v hv hb n hn h1
        · exact now' n hn h1
      · rintro a ha b hb hab v hv w hw ⟨xa, hxa, ia, hia, hba⟩ ⟨xb, hxb, ib, hib, hbb⟩ n m hn hm ht h1
        have ea : xa = a := by
          obtain ⟨k, hk⟩ := List.getElem?_of_mem hv
          exact (one_place (P := fun w => w.Loose n) (hs.once.imp fun h => h n) hxa ha hia hk hn hn).1
        have eb : xb = b := by
          obtain ⟨k, hk⟩ := List.getElem?_of_mem hw
          exact (one_place (P := fun w => w.Loose m) (hs.once.imp fun h => h m) hxb hb hib hk hm hm).1
        subst ea; subst eb
        -- the earlier node has ended, so its reading is not the one that begins
        have hbg : xb = j ∨ c.begun xb.name := by
          rcases begun' xb hb ib w hib hbb with h | h
          · exact .inr (h.imp (fun h => by omega) (·.2))
          · exact .inl h.1
        have hend : c.ended xa.name = xa.texts.length := by
          rcases hbg with rfl | hbg
          · -- everything declared before the node that begins has ended
            have key : ∀ {x y}, Flowtract.Adapter.Earlier (waits (js.map Script.job)) x y → y = xb.name → ∀ m ∈ js.map Script.job, m.name = x → c.ended m.name = m.stmts.length := by
              intro x y hxy
              cases hxy with
              | dep h1 =>
                intro ey m hm em
                obtain ⟨q, hq, h2, h3⟩ := mem_waits.1 h1
                obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hq
                obtain rfl := script_unique hs.names hy hj (h2.trans ey)
                exact hd m hm (em ▸ h3)
              | @step _ k h1 h4 =>
                intro ey m hm em
                obtain ⟨q, hq, h2, h3⟩ := mem_waits.1 h1
                obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hq
                obtain rfl := script_unique hs.names hy hj (h2.trans ey)
                have : ∃ d, (k, d) ∈ waits (js.map Script.job) := by cases h4 with | dep h => exact ⟨_, h⟩ | step h _ => exact ⟨_, h⟩
                obtain ⟨_, h5⟩ := this
                obtain ⟨p, hp, rfl, -⟩ := mem_waits.1 h5
                exact closed_chain ih.closed h4 (.inl (by rw [hd p hp h3]; exact List.length_pos_iff.2 p.nonempty)) m hm em
            simpa [Script.job] using key hab rfl xa.job (List.mem_map_of_mem ha) rfl
          · simpa [Script.job] using closed_chain ih.closed hab hbg xa.job (List.mem_map_of_mem ha) rfl
        have hba' : c.hasBegun xa.name ia := .inl (hend ▸ (List.getElem?_eq_some_iff.1 hia).1)
        rw [old xa ha ia v hia hba' n hn]
        rcases begun' xb hb ib w hib hbb with h | ⟨rfl, rfl⟩
        · rw [old xb hb ib w hib h m hm]
          exact ih.fits xa ha xb hb hab v hv w hw ⟨xa, ha, ia, hia, hba'⟩ ⟨xb, hb, ib, hib, h⟩ n m hn hm ht h1
        · rw [new m hm, ← ht]
          exact (ih.saw xa ha ia v hia hba' n hn h1).imp id fun h => h.1.symm
    | @finishes i r o u' hi hr hu hrun =>
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
      obtain ⟨u, hu', hdraw⟩ := ih.fresh j hj r hr
      obtain rfl : u.stmt = u' := by
        have : (j.texts.map Text.stmt)[c.ended j.name]? = some u' := hu
        rw [List.getElem?_map, hu'] at this
        exact Option.some.inj this
      have hrs : (c.running j.name).isSome = true := by rw [show c.running j.name = some r from hr]; rfl
      have hbegun : c.begun j.name := .inr hrs
      have hlt : c.ended j.name < j.texts.length := (List.getElem?_eq_some_iff.1 hu').1
      have hmem : u ∈ j.texts := List.mem_of_getElem? hu'
      have hclear := clear_of hs ih.closed
      let c' : State V := ⟨u.stmt.write c.now o, put c.ended j.job.name (c.ended j.job.name + 1), put c.running j.job.name none⟩
      have ended' : ∀ x, c.ended x ≤ c'.ended x := fun x => by
        show c.ended x ≤ put c.ended j.name (c.ended j.name + 1) x
        unfold put; split
        · rename_i e; subst e; omega
        · exact Nat.le_refl _
      have back : ∀ x i, c'.hasBegun x i → c.hasBegun x i := by
        intro x i hb
        by_cases e : x = j.name
        · subst e
          rcases hb with hb | hb
          · have hb : i < put c.ended j.name (c.ended j.name + 1) j.name := hb
            simp only [put, ite_true] at hb
            rcases Nat.lt_succ_iff_lt_or_eq.1 hb with h | h
            · exact .inl h
            · exact .inr ⟨h, hrs⟩
          · have := hb.2; simp [c', put, Script.job] at this
        · simpa [State.hasBegun, c', put, Script.job, e] using hb
      -- once the only writer has ended, the table stays
      have shut' : ∀ t, Single js t → (c'.now t = c.now t ∧ (Shut js c t → Shut js c' t)) ∨ (t ∈ u.writes ∧ Shut js c' t ∧ ¬Shut js c t) := by
        intro t h1
        by_cases ht : t ∈ u.writes
        · refine .inr ⟨ht, fun x hx i v hi hv hw => ?_, fun h => h j hj _ u (Nat.le_refl _) hu' ht⟩
          obtain ⟨rfl, rfl⟩ := one_place (P := fun w => t ∈ w.writes) h1 hx hj hv hu' hw ht
          have : put c.ended x.name (c.ended x.name + 1) x.name ≤ c.ended x.name := hi
          simp only [put, ite_true] at this
          omega
        · exact .inl ⟨write_other (u := u.stmt) ht, fun h x hx i v hi hv => h x hx i v (Nat.le_trans (ended' _) hi) hv⟩
      refine ⟨h.write u o, D, ?_, fun t => ?_, fun x hx hb m hm hd => ?_, fun x hx r' hrun' => ?_, ?_, fun t h1 => ?_, fun x hx i v hv hb n hn h1 => ?_, ?_⟩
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
      · rcases shut' t h1 with ⟨e, h2⟩ | h2
        · exact (ih.shut t h1).imp e.trans h2
        · exact .inr h2.2.1
      · rcases ih.saw x hx i v hv (back _ _ hb) n hn h1 with h2 | ⟨h2, h3⟩
        · exact .inl h2
        · rcases shut' _ h1 with ⟨e, h4⟩ | h4
          · exact .inr ⟨h2.trans e.symm, h4 h3⟩
          · exact absurd h3 h4.2.2
      · rintro a ha b hb hab v hv w hw ⟨xa, hxa, ia, hia, hba⟩ ⟨xb, hxb, ib, hib, hbb⟩
        exact ih.fits a ha b hb hab v hv w hw ⟨xa, hxa, ia, hia, back _ _ hba⟩ ⟨xb, hxb, ib, hib, back _ _ hbb⟩

/-- **Every parallel run is a run one after another in which every reference without an order reads what it found.**

題名: 順序の宣言されていない読み取りがあっても、並行に動く実行がすべて終わったときの内容は、ノードを並びのとおりに 1 つずつ実行し、その読み取りの 1 つずつが、テーブルの持ったことのある内容のどれかを読むことでも得られる。その内容は、宣言された順序で後の読み取りほど、古くはならない

変数:
* `js` — ノードの並び。順序の無い読み取りのテーブルを作るノードは、読むノードより前に並ぶ
* `s` — 実行の前の内容。テーブルが無いことも表す
* `c` — 実行の終わりの状態 -/
theorem drawn_serial {js : List (Script V)} (hs : Placed js) {s : Contents V} {c : State V} (h : Reaches (js.map Script.job) s c) (hc : c.complete (js.map Script.job)) :
    ∃ D h, Runs D (textsOf js) (.start s) h ∧ h.now = c.now ∧ Fits js s D fun _ => True := by
  obtain ⟨h, D, hk⟩ := h.kept hs
  have full : ∀ j ∈ js, c.ended j.name = j.texts.length := fun j hj => by simpa [Script.job] using hc j.job (List.mem_map_of_mem hj)
  refine ⟨D, h, ?_, hk.now, fun a ha b hb hab v hv w hw _ _ => hk.fits a ha b hb hab v hv w hw ?_ ?_⟩
  · have := hk.done.runs
    have e : (js.flatMap fun j => j.texts.take (c.ended j.name)) = textsOf js := by
      unfold textsOf
      rw [List.flatMap_def, List.flatMap_def]
      exact congrArg _ (List.map_congr_left fun j hj => by rw [full j hj, List.take_length])
    rwa [e] at this
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hv
    exact ⟨a, ha, i, hi, .inl (full a ha ▸ (List.getElem?_eq_some_iff.1 hi).1)⟩
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hw
    exact ⟨b, hb, i, hi, .inl (full b hb ▸ (List.getElem?_eq_some_iff.1 hi).1)⟩

/-! ### A run that can fail

What stands before the failing node in the list does not wait for it, so it can go on until it has ended or fails itself. -/

/-- 意味: スクリプト `j` の動いている文が、失敗しうること。 -/
def State.failing (c : State V) (j : Script V) : Prop := ∃ r u, c.running j.name = some r ∧ j.texts[c.ended j.name]? = some u ∧ u.fails fun n => r (u.table n)

/-- 意味: `js` の、あるノードが失敗しうる状態に着き、並びでその前にあるノードが、どれも終わっていること。 -/
def FirstFailure (js : List (Script V)) (s : Contents V) : Prop :=
  ∃ c P j R, js = P ++ j :: R ∧ Reaches (js.map Script.job) s c ∧ c.failing j ∧ ∀ x ∈ P, c.ended x.name = x.texts.length

theorem Reaches.ended_le {js : List (Script V)} (hn : (js.map (·.name)).Nodup) {s : Contents V} {c : State V} (h : Reaches (js.map Script.job) s c) : ∀ x ∈ js, c.ended x.name ≤ x.texts.length := by
  induction h with
  | start => exact fun _ _ => Nat.zero_le _
  | step _ hstep ih =>
    cases hstep with
    | begins => exact ih
    | @finishes i r o u hi hr hu _ =>
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
      intro x hx
      show put _ j.name _ x.name ≤ _
      unfold put; split
      · rename_i e
        obtain rfl := script_unique hn hx hj e
        have : _ < (x.texts.map Text.stmt).length := (List.getElem?_eq_some_iff.1 hu).1
        rw [List.length_map] at this
        exact this
      · exact ih x hx

/-- One node goes on to its end, or fails on the way. -/
theorem go_on {js : List (Script V)} (hs : Placed js) {s : Contents V} {P R : List (Script V)} {x j : Script V} (e : js = P ++ x :: R) (hne : j.name ≠ x.name) :
    ∀ (k : Nat) {c : State V}, x.texts.length - c.ended x.name ≤ k → Reaches (js.map Script.job) s c → c.failing j → (∀ y ∈ P, c.ended y.name = y.texts.length) →
      FirstFailure js s ∨ ∃ c', Reaches (js.map Script.job) s c' ∧ c'.failing j ∧ ∀ y ∈ P ++ [x], c'.ended y.name = y.texts.length := by
  have hx : x ∈ js := e ▸ List.mem_append_right _ List.mem_cons_self
  have apart : ∀ y ∈ P, y.name ≠ x.name := fun y hy => by
    have := hs.names
    rw [e, List.map_append, List.nodup_append] at this
    exact this.2.2 _ (List.mem_map_of_mem hy) _ (by simp)
  have free : ∀ m ∈ js, m.name ∈ x.deps → m ∈ P := by
    intro m hm hd
    have hl := hs.listed
    have hw : Flowtract.Adapter.Earlier (waits (js.map Script.job)) m.name x.name := .dep (mem_waits.2 ⟨x.job, List.mem_map_of_mem hx, rfl, hd⟩)
    generalize waits (js.map Script.job) = es at hl hw
    rw [e, List.pairwise_append, List.pairwise_cons] at hl
    rw [e] at hm
    rcases List.mem_append.1 hm with hm | hm
    · exact hm
    · rcases List.mem_cons.1 hm with rfl | hm
      · exact absurd hd (hs.own _ hx)
      · exact absurd hw (hl.2.1.1 m hm)
  intro k
  induction k with
  | zero =>
    intro c hk hr hf hP
    refine .inr ⟨c, hr, hf, fun y hy => ?_⟩
    rcases List.mem_append.1 hy with hy | hy
    · exact hP y hy
    · cases List.mem_singleton.1 hy
      have := hr.ended_le hs.names x hx; omega
  | succ k ih =>
    have run : ∀ {c : State V} {r : Contents V}, x.texts.length - c.ended x.name ≤ k + 1 → Reaches (js.map Script.job) s c → c.failing j → (∀ y ∈ P, c.ended y.name = y.texts.length) →
        c.running x.name = some r → c.ended x.name < x.texts.length → FirstFailure js s ∨ ∃ c', Reaches (js.map Script.job) s c' ∧ c'.failing j ∧ ∀ y ∈ P ++ [x], c'.ended y.name = y.texts.length := by
      intro c r hk hr hf hP hrx hlt
      have hat : x.texts[c.ended x.name]? = some x.texts[c.ended x.name] := List.getElem?_eq_getElem hlt
      generalize x.texts[c.ended x.name] = u at hat
      rcases u.ends fun n => r (u.table n) with h | ⟨o, ho⟩
      · exact .inl ⟨c, P, x, R, e, hr, ⟨r, u, hrx, hat, h⟩, hP⟩
      · have hstep : Step (js.map Script.job) c ⟨u.stmt.write c.now o, put c.ended x.job.name (c.ended x.job.name + 1), put c.running x.job.name none⟩ :=
          .finishes (List.mem_map_of_mem hx) hrx (by show (x.texts.map Text.stmt)[c.ended x.name]? = _; rw [List.getElem?_map, hat]; rfl) ho
        refine ih ?_ (hr.step hstep) ?_ fun y hy => ?_
        · show x.texts.length - put c.ended x.name (c.ended x.name + 1) x.name ≤ k
          simp only [put, ite_true]; omega
        · obtain ⟨r', u', h1, h2, h3⟩ := hf
          exact ⟨r', u', by simpa [put, Script.job, hne] using h1, by simpa [put, Script.job, hne] using h2, h3⟩
        · have := hP y hy
          simpa [put, Script.job, apart y hy] using this
    intro c hk hr hf hP
    by_cases hlt : c.ended x.name < x.texts.length
    · cases hrx : c.running x.name with
      | some r => exact run hk hr hf hP hrx hlt
      | none =>
        have hstep : Step (js.map Script.job) c { c with running := put c.running x.job.name (some c.now) } :=
          .begins (List.mem_map_of_mem hx) hrx (by simpa [Script.job] using hlt) fun m hm hd => by
            obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm
            simpa [Script.job] using hP y (free y hy hd)
        refine run (c := { c with running := put c.running x.job.name (some c.now) }) (r := c.now) hk (hr.step hstep) ?_ hP (by simp [put, Script.job]) hlt
        obtain ⟨r', u', h1, h2, h3⟩ := hf
        exact ⟨r', u', by simpa [put, Script.job, hne] using h1, h2, h3⟩
    · refine .inr ⟨c, hr, hf, fun y hy => ?_⟩
      rcases List.mem_append.1 hy with hy | hy
      · exact hP y hy
      · cases List.mem_singleton.1 hy
        have := hr.ended_le hs.names x hx; omega

theorem first_failure {js : List (Script V)} (hs : Placed js) {s : Contents V} {c : State V} (h : Reaches (js.map Script.job) s c) (hf : c.breaks (js.map Script.job)) : FirstFailure js s := by
  obtain ⟨i, hi, r, u', hr, hu, hfail⟩ := hf
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
  have hf : c.failing j := by
    have hu : (j.texts.map Text.stmt)[c.ended j.name]? = some u' := hu
    rw [List.getElem?_map] at hu
    obtain ⟨u, h1, rfl⟩ := Option.map_eq_some_iff.1 hu
    exact ⟨r, u, hr, h1, hfail⟩
  obtain ⟨P, R, e⟩ := List.append_of_mem hj
  have key : ∀ n, FirstFailure js s ∨ ∃ c', Reaches (js.map Script.job) s c' ∧ c'.failing j ∧ ∀ y ∈ P.take n, c'.ended y.name = y.texts.length := by
    intro n
    induction n with
    | zero => exact .inr ⟨c, h, hf, fun y hy => by simp at hy⟩
    | succ n ih =>
      rcases ih with ih | ⟨c', h1, h2, h3⟩
      · exact .inl ih
      · by_cases hn : n < P.length
        · have hne : j.name ≠ P[n].name := fun h' => by
            have := hs.names
            rw [e, List.map_append, List.nodup_append] at this
            exact this.2.2 _ (List.mem_map_of_mem (List.getElem_mem hn)) j.name (by simp) h'.symm
          have e' : js = P.take n ++ P[n] :: (P.drop (n + 1) ++ j :: R) := by
            rw [e, ← List.cons_append, ← List.append_assoc, ← List.drop_eq_getElem_cons hn, List.take_append_drop]
          rcases go_on hs e' hne _ (Nat.le_refl _) h1 h2 h3 with h4 | h4
          · exact .inl h4
          · rw [List.take_add_one, List.getElem?_eq_getElem hn]; exact .inr h4
        · rw [List.take_of_length_le (by omega)] at h3 ⊢; exact .inr ⟨c', h1, h2, h3⟩
  rcases key P.length with h1 | ⟨c', h1, h2, h3⟩
  · exact h1
  · exact ⟨c', P, j, R, e, h1, h2, by simpa using h3⟩

theorem Done.split {e : String → Nat} {P Q : List (Script V)} : ∀ {a b : Past V}, Done D e (P ++ Q) a b → ∃ m, Done D e P a m ∧ Done D e Q m b := by
  induction P with
  | nil => exact fun h => ⟨_, .nil, h⟩
  | cons j P ih =>
    intro a b h
    cases h with
    | cons h1 h2 => obtain ⟨m, k1, k2⟩ := ih h2; exact ⟨m, .cons h1 k1, k2⟩

/-- **Where a parallel run can fail, a run one after another can fail**, with the contents its readings found.

題名: 順序の宣言されていない読み取りがあっても、並行に動く実行のどこかで文が失敗しうるなら、ノードを並びのとおりに 1 つずつ実行し、その読み取りの 1 つずつが、テーブルの持ったことのある内容のどれかを読むときにも、失敗しうる。その内容は、宣言された順序で後の読み取りほど、古くはならない

変数:
* `js` — ノードの並び。順序の無い読み取りのテーブルを作るノードは、読むノードより前に並ぶ
* `s` — 実行の前の内容。テーブルが無いことも表す
* `c` — 失敗しうる状態 -/
theorem drawn_fails {js : List (Script V)} (hs : Placed js) {s : Contents V} {c : State V} (h : Reaches (js.map Script.job) s c) (hf : c.breaks (js.map Script.job)) :
    ∃ D xs u q r, FailsAt D (textsOf js) (.start s) xs u q r ∧ Fits js s D fun v => v ∈ xs ∨ v = u := by
  obtain ⟨c, P, j, R, e, h, ⟨r, u, hr, hu, hfail⟩, hP⟩ := first_failure hs h hf
  obtain ⟨p, D, hk⟩ := h.kept hs
  have hjs : j ∈ js := e ▸ List.mem_append_right _ List.mem_cons_self
  obtain ⟨u', hu', hd⟩ := hk.fresh j hjs r hr
  obtain rfl := Option.some.inj (hu'.symm.trans hu)
  have hdone := hk.done
  rw [show Done D c.ended js = Done D c.ended (P ++ j :: R) by rw [← e]] at hdone
  obtain ⟨m, k1, k2⟩ := hdone.split
  cases k2 with
  | @cons _ _ _ q _ k2 k3 =>
  have hlt := (List.getElem?_eq_some_iff.1 hu).1
  have hrun : (c.running j.name).isSome = true := by rw [hr]; rfl
  have hc := clear_of hs hk.closed
  generalize hw : waits (js.map Script.job) = es at hc
  rw [e, List.pairwise_append, List.pairwise_cons] at hc
  have hd := (k3.moved (u := u') (o := r) fun y hy h0 => hc.2.1.1 y hy (by omega) (.inl h0) u' (List.mem_of_getElem? hu)).2 _ hd
  have full : (P.flatMap fun j => j.texts.take (c.ended j.name)) = textsOf P := by
    unfold textsOf
    rw [List.flatMap_def, List.flatMap_def]
    exact congrArg _ (List.map_congr_left fun j hj => by rw [hP j hj, List.take_length])
  refine ⟨D, textsOf P ++ j.texts.take (c.ended j.name), u', q, _, ⟨⟨j.texts.drop (c.ended j.name + 1) ++ textsOf R, ?_⟩, full ▸ k1.runs.append k2, hd, hfail⟩, ?_⟩
  · obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hu
    rw [e]
    show textsOf (P ++ ([j] ++ R)) = _
    unfold textsOf
    rw [List.flatMap_append, List.flatMap_append, List.flatMap_singleton, List.append_assoc, ← List.cons_append, ← List.append_assoc (j.texts.take _), ← List.drop_eq_getElem_cons hl, List.take_append_drop]
  · have begun : ∀ v, v ∈ textsOf P ++ j.texts.take (c.ended j.name) ∨ v = u' → ∃ x ∈ js, ∃ i, x.texts[i]? = some v ∧ c.hasBegun x.name i := by
      rintro v (hv | rfl)
      · rcases List.mem_append.1 hv with hv | hv
        · obtain ⟨x, hx, hv⟩ := List.mem_flatMap.1 hv
          obtain ⟨i, hi⟩ := List.getElem?_of_mem hv
          exact ⟨x, e ▸ List.mem_append_left _ hx, i, hi, .inl (hP x hx ▸ (List.getElem?_eq_some_iff.1 hi).1)⟩
        · obtain ⟨i, hi, e'⟩ := List.getElem_of_mem hv
          rw [List.length_take] at hi
          rw [List.getElem_take] at e'
          exact ⟨j, hjs, i, by rw [List.getElem?_eq_getElem (by omega), e'], .inl (by omega)⟩
      · exact ⟨j, hjs, _, hu, .inr ⟨rfl, hrun⟩⟩
    exact fun a ha b hb hab v hv w hw h1 h2 => hk.fits a ha b hb hab v hv w hw (begun v h1) (begun w h2)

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
  once := List.pairwise_of_forall_mem_list fun u hu _ _ n hn => by
    obtain ⟨j, hj, hu⟩ := List.mem_flatMap.1 hu
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hj
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 hu
    cases hn.2
  own j hj := by obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj; exact hs.own i hi

theorem Stmt.text_draws {u : Stmt V} {h : Past V} {r : Contents V} (hd : u.text.Draws D h r) : ∀ t ∈ u.reads, r t = h.now t := fun t ht => (hd t ht).1 rfl

theorem Stmt.text_write (u : Stmt V) (h : Past V) (o : Contents V) : (h.write u.text o).now = u.write h.now o := rfl

theorem Runs.serial {us : List (Stmt V)} {a b : Past V} (h : Runs D (us.map Stmt.text) a b) : Serial us a.now b.now := by
  induction us generalizing a with
  | nil => cases h; exact .nil
  | cons u us ih =>
    cases h with
    | cons h1 h2 h3 => exact .cons (u.run_reads (Stmt.text_draws h1) h2) (ih h3)

theorem FailsAt.serial {us : List (Stmt V)} {a q : Past V} {xs : List (Text V)} {u : Text V} {r : Contents V} (h : FailsAt D (us.map Stmt.text) a xs u q r) : SerialFails us a.now := by
  obtain ⟨⟨ys, e⟩, h1, h2, h3⟩ := h
  obtain ⟨vs, ws, rfl, rfl, e'⟩ := List.map_eq_append_iff.1 e
  obtain ⟨w, ws, rfl, rfl, -⟩ := List.map_eq_cons_iff.1 e'
  clear e
  replace h1 := h1.serial
  generalize a.now = s at h1 ⊢
  generalize hb : q.now = b at h1
  induction h1 with
  | nil => exact .here (w.fails_reads (fun t ht => by rw [← hb]; exact Stmt.text_draws h2 t ht) h3)
  | cons k1 _ ih => exact .later k1 (ih hb)

theorem textsOf_scripts (js : List (Job V)) : textsOf (js.map Job.script) = (inTurn js).map Stmt.text := by
  simp [textsOf, inTurn, List.flatMap_map, List.map_flatMap, Job.script]

/-- **Every parallel run is a run one after another.**

題名: 書き込みと読み書きの重なるノードに宣言された順序があれば、並行に動く実行がすべて終わったときの内容は、ノードを並びのとおりに 1 つずつ実行しても得られる

変数:
* `js` — ノードの並び
* `s` — 実行の前の内容
* `c` — 実行の終わりの状態 -/
theorem parallel_serial {js : List (Job V)} (hs : Settled js) {s : Contents V} {c : State V} (h : Reaches js s c) (hc : c.complete js) : Serial (inTurn js) s c.now := by
  obtain ⟨_, b, h1, h2, -⟩ := drawn_serial hs.placed (s := s) (c := c) (by rwa [scripts_jobs]) (by rwa [scripts_jobs])
  rw [textsOf_scripts] at h1
  exact h2 ▸ h1.serial

/-- **Where a parallel run can fail, a run one after another can fail.**

題名: 書き込みと読み書きの重なるノードに宣言された順序があれば、並行に動く実行のどこかで文が失敗しうるなら、ノードを並びのとおりに 1 つずつ実行しても、失敗しうる

変数:
* `js` — ノードの並び
* `s` — 実行の前の内容
* `c` — 失敗しうる状態 -/
theorem parallel_fails {js : List (Job V)} (hs : Settled js) {s : Contents V} {c : State V} (h : Reaches js s c) (hf : c.breaks js) : SerialFails (inTurn js) s := by
  obtain ⟨_, _, _, _, _, this, -⟩ := drawn_fails hs.placed (s := s) (c := c) (by rwa [scripts_jobs]) (by rwa [scripts_jobs])
  rw [textsOf_scripts] at this
  exact this.serial

end Flowtract.Parallel
