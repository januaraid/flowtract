import Flowtract.GoogleSql.Core.Lemmas

/-!
# Flowtract.GoogleSql.Core.Order — nothing permitted depends on the order in which rows are given

A table is a bag. The model keeps it as a list, so a proof must not be able to use the place of
a row in that list. Three facts say so:

* `Rel.den_bag`, `Rel.holds_bag`, `Closure.holds_bag` — the tables may be listed in any order:
  the same rows, errors and early rows are computed for other choices of the engine. This holds
  for every operator and every contract;
* `AggFn.run_bag`, `tableRun_bag`, `Den.sorted_bag` — the functions that see a whole group,
  partition or input see it in any order (a partition: in any order its keys permit);
* `World.Conforms.renumber`, `calls_bag`, `rowwise_bag` — the numbers that tell the calls of a
  row-by-row function apart mean nothing: rows given in another order with their outcomes are
  permitted in another world of the same contracts.

A contract speaks about its arguments as a list. For an aggregate or a table function every
order of the list occurs, so a clause that looks at the order has to hold for all of them. An
ORDER BY inside the call of an aggregate function of the model is part of the function
(`AggFn.arrayAggBy`, `AggFn.stringAgg`, `AggMods.order`); what it fixes is `orderedCol_fixed`
below. A call of an external aggregate with ORDER BY is refused by the conversion.
-/

namespace Flowtract.GoogleSql.Core

/-! ## Choices -/

/-- A shuffle that treats `l'` as `sh` treats `l`. -/
theorem Shuffle.exists_like {α : Type} (sh : Shuffle α) {l l' : List α} (h : l.Perm l') :
    ∃ sh' : Shuffle α, sh'.run l' = sh.run l ∧ sh'.free = sh.free := by
  classical
  refine ⟨⟨fun x => if x = l' then sh.run l else sh.run x, fun x => ?_, sh.free, sh.each⟩, by simp⟩
  split
  · rename_i e; subst e; exact (sh.perm l).trans h
  · exact sh.perm x

/-- **Two contents of the tables that differ in the order of rows only.**

意味: テーブルの行の並べ方だけが違う 2 つの内容。 -/
def Database.BagEq (db db' : Database) : Prop :=
  ∀ n, match db n, db' n with
    | some t, some t' => t.Perm t'
    | none, none => True
    | _, _ => False

theorem Database.BagEq.symm {db db' : Database} (h : db.BagEq db') : db'.BagEq db := fun n => by
  have := h n
  cases e : db n <;> cases e' : db' n <;> rw [e, e'] at this
  · trivial
  · exact this
  · exact this
  · exact List.Perm.symm this

theorem Database.BagEq.set {db db' : Database} (h : db.BagEq db') (n : String) (t : Table) :
    (db.set n t).BagEq (db'.set n t) := fun m => by
  have := h m
  unfold Database.set
  by_cases e : m = n
  · simp only [e, ↓reduceIte]; exact .refl _
  · simpa only [e, ↓reduceIte] using this

section
variable {w : World} {db db' : Database}

/-- Two families of tables that list the same rows, each table in one order throughout the family.

意味: 2 つのテーブルの内容の族が、どのテーブルについても、族のどの要素でも同じ内容か、族の全体で同じ 1 つの並べ替えの関係にあること。 -/
def Database.Alike {ι : Type} (A A' : ι → Database) : Prop :=
  ∀ n, (∀ x, A x n = A' x n) ∨ ∃ t t' : Table, t.Perm t' ∧ ∀ x, A x n = some t ∧ A' x n = some t'

/-- `Rel.den_bag` for a family of tables, with one and the same choice of the engine for all of them. A recursion needs it: which rows an
iteration finds in the working table is not known before. -/
private theorem Rel.den_family_hollow (w : World) : ∀ (q : Rel) {ι : Type} {A A' : ι → Database}, Database.Alike A A' → ∀ ch : Choice,
    ∃ ch', (∀ (x : ι) (s : Site) (out : Cells), q.den w (A' x) ch' s out = q.den w (A x) ch s out) ∧
      ∀ (s : Site) (out : Cells), q.hollow w ch' s out = q.hollow w ch s out := by
  classical
  -- one input
  have one : ∀ {q : Rel} {ι : Type} {A A' : ι → Database} {ch : Choice},
      (∃ c, (∀ x s out, q.den w (A' x) c s out = q.den w (A x) (ch.kid 0) s out) ∧ ∀ s out, q.hollow w c s out = q.hollow w (ch.kid 0) s out) →
      ∃ ch' : Choice, ch'.here = ch.here ∧ (∀ x s out, q.den w (A' x) (ch'.kid 0) s out = q.den w (A x) (ch.kid 0) s out) ∧
        ∀ s out, q.hollow w (ch'.kid 0) s out = q.hollow w (ch.kid 0) s out :=
    fun {_ _ _ _ ch} ⟨c, hc, hv⟩ => ⟨.node ch.here fun _ => c, rfl, hc, hv⟩
  intro q
  induction q with
  | scan n =>
    intro ι A A' h ch
    rcases h n with he | ⟨t, t', hp, he⟩
    · exact ⟨ch, fun x s out => by unfold Rel.den; rw [he x], fun _ _ => rfl⟩
    · obtain ⟨sh, hs, -⟩ := (ch.here.order 0).exists_like hp
      refine ⟨.node { ch.here with order := fun _ => sh } ch.kid, fun x s out => ?_, fun _ _ => by simp only [Rel.hollow]⟩
      unfold Rel.den; rw [(he x).1, (he x).2]
      simp only [Choice.here] at hs ⊢; rw [hs]
  | values ts rows => exact fun _ ch => ⟨ch, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | filter p q ih =>
    intro ι A A' h ch; obtain ⟨c, hh, hc, hv⟩ := one (ih h (ch.kid 0))
    exact ⟨c, fun x s out => by simp only [Rel.den, hh, hc], fun s out => by simp only [Rel.hollow, hv]⟩
  | project es q ih =>
    intro ι A A' h ch; obtain ⟨c, hh, hc, hv⟩ := one (ih h (ch.kid 0))
    exact ⟨c, fun x s out => by simp only [Rel.den, hh, hc], fun s out => by simp only [Rel.hollow, hv]⟩
  | agg keys aggs q ih =>
    intro ι A A' h ch; obtain ⟨c, hh, hc, hv⟩ := one (ih h (ch.kid 0))
    exact ⟨c, fun x s out => by simp only [Rel.den, aggSpec, hh, hc], fun s out => by
      cases keys <;> simp only [Rel.hollow, aggSpec, hh, hv]⟩
  | window part order f args q ih =>
    intro ι A A' h ch; obtain ⟨c, hh, hc, hv⟩ := one (ih h (ch.kid 0))
    refine ⟨c, fun x s out => ?_, fun _ _ => by simp only [Rel.hollow]⟩
    have : winRun w f c s = winRun w f ch s := by unfold winRun; rw [hh]
    simp only [Rel.den, this, hh, hc]
  | unnest e o q ih =>
    intro ι A A' h ch; obtain ⟨c, hh, hc, hv⟩ := one (ih h (ch.kid 0))
    exact ⟨c, fun x s out => by simp only [Rel.den, hh, hc], fun s out => by simp only [Rel.hollow]⟩
  | distinct q ih =>
    intro ι A A' h ch; obtain ⟨c, hh, hc, hv⟩ := one (ih h (ch.kid 0))
    exact ⟨c, fun x s out => by simp only [Rel.den, hh, hc], fun s out => by simp only [Rel.hollow, hv]⟩
  | limit order n q ih =>
    intro ι A A' h ch; obtain ⟨c, hh, hc, hv⟩ := one (ih h (ch.kid 0))
    exact ⟨c, fun x s out => by simp only [Rel.den, hh, hc], fun s out => by simp only [Rel.hollow, hv]⟩
  | call f consts args q ih =>
    intro ι A A' h ch; obtain ⟨c, hh, hc, hv⟩ := one (ih h (ch.kid 0))
    exact ⟨c, fun x s out => by simp only [Rel.den, hh, hc], fun s out => by simp only [Rel.hollow]⟩
  | rowwise f consts is n q ih =>
    intro ι A A' h ch; obtain ⟨c, hh, hc, hv⟩ := one (ih h (ch.kid 0))
    exact ⟨c, fun x s out => by simp only [Rel.den, hh, hc], fun s out => by simp only [Rel.hollow]⟩
  | table f consts q ih =>
    intro ι A A' h ch; obtain ⟨c, hh, hc, hv⟩ := one (ih h (ch.kid 0))
    refine ⟨c, fun x s out => ?_, fun _ _ => by simp only [Rel.hollow]⟩
    have : tableRun w f consts c s = tableRun w f consts ch s := by unfold tableRun; rw [hh]
    simp only [Rel.den, this, hh, hc]
  | join k wl wr on l r ihl ihr =>
    intro ι A A' h ch
    obtain ⟨c, hc, -⟩ := ihl h (ch.kid 0)
    obtain ⟨c', hc', -⟩ := ihr h (ch.kid 1)
    exact ⟨.node ch.here fun i => if i = 0 then c else c', fun x s out => by
      simp only [Rel.den, Choice.here, Choice.kid, ↓reduceIte, Nat.one_ne_zero, hc, hc'], fun s out => by simp only [Rel.hollow]⟩
  | union l r ihl ihr =>
    intro ι A A' h ch
    obtain ⟨c, hc, hv⟩ := ihl h (ch.kid 0)
    obtain ⟨c', hc', hv'⟩ := ihr h (ch.kid 1)
    exact ⟨.node ch.here fun i => if i = 0 then c else c', fun x s out => by
      simp only [Rel.den, Choice.kid, ↓reduceIte, Nat.one_ne_zero, hc, hc'], fun s out => by simp only [Rel.hollow, Choice.kid, ↓reduceIte, Nat.one_ne_zero, hv, hv']⟩
  | apply k n sub q ihs ih =>
    intro ι A A' h ch
    obtain ⟨c, hc, -⟩ := ih h (ch.kid 0)
    obtain ⟨f, hf⟩ : ∃ f : Nat → Choice, ∀ i, (∀ x s out, sub.den w (A' x) (f i) s out = sub.den w (A x) (ch.kid i) s out) ∧
        ∀ s out, sub.hollow w (f i) s out = sub.hollow w (ch.kid i) s out :=
      ⟨fun i => (ihs h (ch.kid i)).choose, fun i => (ihs h (ch.kid i)).choose_spec⟩
    refine ⟨.node ch.here fun i => if i = 0 then c else f i, fun x s out => ?_, fun _ _ => by simp only [Rel.hollow]⟩
    simp only [Rel.den, subGone, Choice.here, Choice.kid, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, hc, (hf _).1, (hf _).2]
  | recur d b st ihb ihs =>
    intro ι A A' h ch
    obtain ⟨c, hc, -⟩ := ihb h (ch.kid 0)
    -- the same choices serve an iteration for every content of the working table
    have hw : Database.Alike (fun x : ι × List Row => (A x.1).set workName x.2) (fun x => (A' x.1).set workName x.2) := by
      intro n
      by_cases e : n = workName
      · exact .inl fun x => by simp only [Database.set, e, ↓reduceIte]
      · rcases h n with he | ⟨t, t', hp, he⟩
        · exact .inl fun x => by simpa only [Database.set, e, ↓reduceIte] using he x.1
        · exact .inr ⟨t, t', hp, fun x => by simpa only [Database.set, e, ↓reduceIte] using he x.1⟩
    obtain ⟨f, hf⟩ : ∃ f : Nat → Choice, ∀ i (x : ι × List Row) s out, st.den w ((A' x.1).set workName x.2) (f i) s out =
        st.den w ((A x.1).set workName x.2) (ch.kid (i + 1)) s out :=
      ⟨fun i => (ihs hw (ch.kid (i + 1))).choose, fun i => (ihs hw (ch.kid (i + 1))).choose_spec.1⟩
    refine ⟨.node ch.here fun i => match i with | 0 => c | i + 1 => f i, fun x s out => ?_, fun _ _ => by simp only [Rel.hollow]⟩
    simp only [Rel.den, Choice.kid, hc]
    exact congrArg _ (funext fun i => funext fun t => hf i (x, t) _ _)

theorem Rel.den_family (w : World) (q : Rel) {ι : Type} {A A' : ι → Database} (h : Database.Alike A A') (ch : Choice) :
    ∃ ch', ∀ (x : ι) (s : Site) (out : Cells), q.den w (A' x) ch' s out = q.den w (A x) ch s out :=
  let ⟨c, hc, _⟩ := q.den_family_hollow w h ch; ⟨c, hc⟩

/-- **The order in which the tables are listed does not matter**: whatever a query computes for
one listing, it computes exactly for the other, for other choices of the engine.

**テーブルの行をどの順序で並べて与えても、問い合わせに許される計算（行、エラー、早く計算される行）は同じである。** -/
theorem Rel.den_bag (h : db.BagEq db') (q : Rel) (ch : Choice) :
    ∃ ch', ∀ (s : Site) (out : Cells), q.den w db' ch' s out = q.den w db ch s out := by
  have ha : Database.Alike (fun _ : Unit => db) fun _ => db' := by
    intro n
    have := h n
    cases e : db n <;> cases e' : db' n <;> rw [e, e'] at this
    · exact .inl fun _ => by simp [e, e']
    · exact this.elim
    · exact this.elim
    · exact .inr ⟨_, _, this, fun _ => by simp [e, e']⟩
  obtain ⟨ch', hc⟩ := Rel.den_family w q ha ch
  exact ⟨ch', hc ()⟩

/-- **The permitted outcomes of a query depend on the tables as bags.**

**問い合わせに許される結果は、成功も失敗も、テーブルの行の並べ方によらない。** -/
theorem Rel.sem_bag (h : db.BagEq db') (q : Rel) (node : String) (o : Outcome) : q.Sem w db node o ↔ q.Sem w db' node o := by
  have go : ∀ {db db' : Database}, db.BagEq db' → q.Sem w db node o → q.Sem w db' node o := by
    intro db db' h hs
    cases o <;> obtain ⟨ch, hc⟩ := hs <;> obtain ⟨ch', he⟩ := Rel.den_bag (w := w) h (q.push []) ch <;>
      exact ⟨ch', by simpa only [Rel.run, he] using hc⟩
  exact ⟨go h, go h.symm⟩

/-- A verification that holds for one listing of the tables holds for every other. A premise
about the order in which a table is listed therefore restricts nothing. -/
theorem Rel.holds_bag (h : db.BagEq db') {q : Rel} {post : Table → Prop} {node : String} :
    Core.Holds w q db post node ↔ Core.Holds w q db' post node :=
  ⟨fun ⟨a, b, c⟩ => ⟨a.imp fun _ => (Rel.sem_bag h q node _).1, fun x => b ((Rel.sem_bag h q node _).2 x),
      fun t x => c t ((Rel.sem_bag h q node _).2 x)⟩,
    fun ⟨a, b, c⟩ => ⟨a.imp fun _ => (Rel.sem_bag h q node _).2, fun x => b ((Rel.sem_bag h q node _).1 x),
      fun t x => c t ((Rel.sem_bag h q node _).1 x)⟩⟩

end

/-- The order of the rows decides no condition. -/
theorem Gate.open_bag {db db' : Database} (h : db.BagEq db') (g : Gate) : g.open db = g.open db' := by
  have := h g.flag
  unfold Gate.open
  cases e : db g.flag <;> cases e' : db' g.flag <;> simp only [e, e'] at this <;> try exact this.elim
  · rfl
  · rename_i t t'
    refine decide_eq_decide.2 ⟨fun x => ?_, fun x => ?_⟩ <;> cases x
    · exact congrArg some (List.singleton_perm.1 this).symm
    · exact congrArg some (List.singleton_perm.1 this.symm).symm

theorem Delivery.pick_bag {db db' : Database} (h : db.BagEq db') (d : Delivery) (q : Rel) : d.pick db q = d.pick db' q := by
  unfold Delivery.pick
  split
  · rfl
  · rw [Gate.open_bag h]

namespace Closure
variable {E : RunWorld}

theorem runNodes_bag : ∀ (nodes : Closure) (vs : Views) (st : Nat → Step) {db db' : Database}, db.BagEq db' →
    ∃ st', (runNodes E vs nodes st' db').ok = (runNodes E vs nodes st db).ok ∧
      (runNodes E vs nodes st' db').errs = (runNodes E vs nodes st db).errs ∧
      (runNodes E vs nodes st db).db.BagEq (runNodes E vs nodes st' db').db
  | [], _, st, _, _, h => ⟨st, rfl, rfl, h⟩
  | (n, .view q _) :: rest, vs, st, db, db', h => by
    obtain ⟨st', h1⟩ := runNodes_bag rest ((n, vs.plan q) :: vs) (fun i => st (i + 1)) h
    exact ⟨fun i => st' (i - 1), h1⟩
  | (n, .result q cols) :: rest, vs, st, db, db', h => by
    obtain ⟨ch, hc⟩ := Rel.den_bag (w := E.at n) h ((cols.pick db (vs.plan q)).push []) (st 0).choice
    have hr : (cols.pick db' (vs.plan q)).answer cols (E.at n) db' ch n = (cols.pick db (vs.plan q)).answer cols (E.at n) db (st 0).choice n :=
      Delivery.pick_bag h cols _ ▸ Rel.answer_congr (hc _ _)
    obtain ⟨st', h1, h2, h3⟩ := runNodes_bag rest vs (fun i => st (i + 1))
      (h.set n ((st 0).stored.run ((cols.pick db (vs.plan q)).answer cols (E.at n) db (st 0).choice n).rows))
    refine ⟨fun i => match i with | 0 => ⟨ch, (st 0).stored⟩ | i + 1 => st' i, ?_⟩
    simp only [runNodes, hr]
    split
    · exact ⟨h1, by rw [h2], h3⟩
    · exact ⟨rfl, rfl, h⟩

/-- **A verification of a pipeline does not depend on how the input tables are listed.**

**パイプラインの検証の成否は、入力テーブルの行の並べ方によらない。** -/
theorem holds_bag {nodes : Closure} {target : String} {db db' : Database} {post : Table → Prop} (h : db.BagEq db')
    (hb : BagInvariant post) : Holds E nodes target db post ↔ Holds E nodes target db' post := by
  have go : ∀ {db db' : Database}, db.BagEq db' → Holds E nodes target db' post → Holds E nodes target db post := by
    intro db db' h
    rw [holds_iff, holds_iff]
    intro hs st
    suffices ∃ st', (run E nodes target st' db').errs = (run E nodes target st db).errs ∧
        (run E nodes target st' db').rows.Perm (run E nodes target st db).rows by
      obtain ⟨st', he, hp⟩ := this
      exact ⟨he ▸ (hs st').1, hb _ _ hp (hs st').2⟩
    unfold run
    split
    · split
      · rename_i q _
        obtain ⟨ch, hc⟩ := Rel.den_bag (w := E.at target) h (q.push []) (st 0).choice
        refine ⟨fun _ => ⟨ch, (st 0).stored⟩, ?_⟩
        have hr : q.answer (nodes.deliveryOf target) (E.at target) db' ch target =
            q.answer (nodes.deliveryOf target) (E.at target) db (st 0).choice target := Rel.answer_congr (hc _ _)
        simp only [hr]; exact ⟨trivial, .refl _⟩
      · exact ⟨st, rfl, .refl _⟩
    · split
      · obtain ⟨st', -, h2, h3⟩ := runNodes_bag (E := E) nodes [] st h
        refine ⟨st', ?_⟩
        have := h3 target
        cases e : (runNodes E [] nodes st db).db target <;> cases e' : (runNodes E [] nodes st' db').db target <;>
          simp only [e, e'] at this ⊢
        · exact ⟨by rw [h2], .refl _⟩
        · exact ⟨h2, this.symm⟩
      · exact ⟨st, rfl, .refl _⟩
  exact ⟨go h.symm, go h⟩

end Closure

/-! ## Functions of a group, a partition, a whole input -/

section
variable {w : World} {s : Site} {rows rows' : List Row}

theorem firstCol_perm (h : rows.Perm rows') : (firstCol rows).Perm (firstCol rows') := h.map _

theorem eraseDups_perm_length {α : Type} [BEq α] [LawfulBEq α] {xs ys : List α} (h : xs.Perm ys) :
    xs.eraseDups.length = ys.eraseDups.length := by
  refine List.Perm.length_eq ((List.perm_ext_iff_of_nodup ?_ ?_).2 fun a => ?_)
  · exact nodup_eraseDups _ _ (Nat.le_refl _)
  · exact nodup_eraseDups _ _ (Nat.le_refl _)
  · rw [List.mem_eraseDups, List.mem_eraseDups]; exact h.mem_iff

theorem sumDen_perm {vs vs' : List Value} (h : vs.Perm vs') : sumDen vs = sumDen vs' := by
  have hn : (nonNull vs).Perm (nonNull vs') := h.filter _
  unfold sumDen
  simp only [sumInt, posSum, negSum, sum_perm (hn.map intOf), sum_perm (hn.map fun v => max (intOf v) 0),
    sum_perm (hn.map fun v => min (intOf v) 0), hn.any_eq, hn.isEmpty_eq]
  rfl

/-- **An aggregate sees the rows of its group in any order**: what it may give does not depend
on the order in which the group is listed. For an external aggregate this holds whatever its
contract says.

**集計関数に許される値は、外部の集計も含めて、グループの行の並べ方によらない。** -/
theorem AggFn.run_bag (h : rows.Perm rows') (a : AggFn) (ord : Shuffle Row) :
    ∃ ord', a.run w s ord' rows' = a.run w s ord rows := by
  obtain ⟨ord', ho, hf⟩ := ord.exists_like h
  refine ⟨ord', ?_⟩
  cases a <;> simp only [AggFn.run, ho, hf, Shuffle.still]
  case countStar => rw [h.length_eq]
  case count => exact congrArg _ ((firstCol_perm h).filter _).length_eq.symm
  case countDistinct => exact congrArg _ (eraseDups_perm_length (((firstCol_perm h).filter _).map _)).symm
  case sum => exact (sumDen_perm (firstCol_perm h)).symm
  case arrayAgg | arrayAggBy => rw [h.isEmpty_eq]

/-- **An ORDER BY inside an aggregate fixes the result** as far as its keys do: if no two rows
of the group are equal in the keys, the array or the text is the same for every order in which
the engine reads the rows. With equal keys nothing fixes it, as for a window.

**集計の中の ORDER BY は、キーが同じ行が無ければ、結果を 1 つに決める。** キーが同じ行があるときは、その行どうしの
順序は決まらない。 -/
theorem orderedCol_fixed {dirs : List Dir} {limit : Option Nat} (h : rows.Perm rows')
    (hl : ∀ r ∈ rows, r.tail.length = dirs.length)
    (hk : ∀ a ∈ rows, ∀ b ∈ rows, keysLe dirs a.tail b.tail = true → keysLe dirs b.tail a.tail = true → a = b) :
    orderedCol dirs limit rows = orderedCol dirs limit rows' := by
  have sorted : ∀ {l : List Row}, (∀ r ∈ l, r.tail.length = dirs.length) →
      (sortBy (fun a b => keysLe dirs a.tail b.tail) l).Pairwise fun a b => keysLe dirs a.tail b.tail = true := fun hl =>
    sortBy_sorted (le := fun a b : Row => keysLe dirs a.tail b.tail) (fun r => r.tail.length = dirs.length)
      (fun _ _ => keysLe_total dirs _ _) (fun _ _ _ ha hb hc => keysLe_trans ha hb hc) hl
  have : sortBy (fun a b : Row => keysLe dirs a.tail b.tail) rows = sortBy (fun a b => keysLe dirs a.tail b.tail) rows' :=
    List.Perm.eq_of_pairwise (le := fun a b : Row => keysLe dirs a.tail b.tail = true)
      (fun a b ha hb => hk a ((sortBy_perm _ _).mem_iff.1 ha) b (h.mem_iff.2 ((sortBy_perm _ _).mem_iff.1 hb)))
      (sorted hl) (sorted fun r hr => hl r (h.mem_iff.2 hr))
      ((sortBy_perm _ _).trans (h.trans (sortBy_perm _ _).symm))
  simp only [orderedCol, this]

/-- **A table function sees its input in any order.**

**入力全体を読む外部の表関数に許される結果は、入力の行の並べ方によらない。** -/
theorem tableRun_bag (h : rows.Perm rows') (f : Callee) (consts : Row) (ch : Choice) (i : Nat) :
    ∃ ch', tableRun w f consts ch' s i rows' = tableRun w f consts ch s i rows := by
  obtain ⟨sh, hs, -⟩ := (ch.here.order i).exists_like h
  exact ⟨.node { order := fun _ => sh } ch.kid, by unfold tableRun; simp only [Choice.here] at hs ⊢; rw [hs]⟩

/-- A window function, and LIMIT, see their rows in any order the order keys permit. -/
theorem Den.sorted_bag {α : Type} {g g' : List α} (h : g.Perm g') (order : α → Row) (dirs : List Dir) (sh : Shuffle α) :
    ∃ sh', Den.sorted order dirs sh' g' = Den.sorted order dirs sh g :=
  let ⟨sh', hs, _⟩ := sh.exists_like h
  ⟨sh', by unfold Den.sorted; rw [hs]⟩

end

/-! ## The numbers of calls -/

/-- The world in which the call at `s` gets the outcome of the call at `ρ s`. -/
def World.renumber (w : World) (ρ : Site → Site) : World := { w with ext := fun s => w.ext (ρ s) }

/-- **Numbers mean nothing to a contract**: with the calls of a statement numbered otherwise,
a world still conforms.

**契約は、呼び出しの番号について何も言わない。同じ文の中で番号を付け替えた世界も、契約に従う。** -/
theorem World.Conforms.renumber {w : World} {cs : List Contract} (h : w.Conforms cs) {ρ : Site → Site}
    (hρ : ∀ s, (ρ s).node = s.node) : (w.renumber ρ).Conforms cs := by
  intro c hc
  refine ⟨fun s a ha => (h c hc).permits (ρ s) a ha, fun k hk s s' a b t u hs ha hb hab ht hu => ?_, (h c hc).known⟩
  exact (h c hc).same k hk (ρ s) (ρ s') a b t u (hs.of_node (hρ s) (hρ s')) ha hb hab ht hu

/-- Another numbering of the calls of one operator. -/
theorem World.Conforms.extRun {w : World} {cs : List Contract} (h : w.Conforms cs) (s : Site) (ρ : Nat → Nat) :
    ∃ w' : World, w'.env = w.env ∧ w'.Conforms cs ∧
      ∀ f consts i rows, Core.extRun w' f consts s i rows = Core.extRun w f consts s (ρ i) rows := by
  refine ⟨w.renumber fun t => match t.place with
    | i :: p => if p = 1 :: s.place then { t with place := ρ i :: p } else t
    | [] => t, rfl, h.renumber fun t => ?_, fun f consts i rows => ?_⟩
  · split
    · split <;> rfl
    · rfl
  · simp [Core.extRun, World.renumber, Site.at]

/-- A list in another order is the list numbered otherwise. -/
theorem numbering_perm {α : Type} : ∀ {xs ys : List α}, xs.Perm ys →
    ∃ ρ : Nat → Nat, (ys.zipIdx.map fun y => (y.1, ρ y.2)).Perm xs.zipIdx := by
  intro xs ys h
  have shift : ∀ (l : List α) (ρ : Nat → Nat), (l.zipIdx 1).map (fun y => (y.1, (fun i => match i with
      | 0 => 0 | i + 1 => ρ i + 1) y.2)) = (l.zipIdx.map fun y => (y.1, ρ y.2)).map fun y => (y.1, y.2 + 1) := by
    intro l ρ
    rw [List.zipIdx_eq_map_add (i := 1), List.map_map, List.map_map]
    refine List.map_congr_left fun x _ => ?_
    simp [Nat.add_comm 1]
  induction h with
  | nil => exact ⟨id, .refl _⟩
  | @cons x xs ys _ ih =>
    obtain ⟨ρ, hρ⟩ := ih
    refine ⟨fun i => match i with | 0 => 0 | i + 1 => ρ i + 1, ?_⟩
    rw [List.zipIdx_cons, List.zipIdx_cons, List.map_cons, shift]
    refine .cons _ ?_
    rw [List.zipIdx_eq_map_add (l := xs) (i := 1)]
    refine (hρ.map _).trans (.of_eq (List.map_congr_left fun x _ => by simp [Nat.add_comm 1]))
  | swap x y l =>
    refine ⟨fun i => match i with | 0 => 1 | 1 => 0 | i => i, ?_⟩
    simp only [List.zipIdx_cons, List.map_cons]
    refine (List.Perm.swap _ _ _).trans (.cons _ (.cons _ (.of_eq ?_)))
    refine (List.map_congr_left (g := id) fun z hz => ?_).trans (List.map_id _)
    have := List.le_snd_of_mem_zipIdx hz
    obtain ⟨a, i⟩ := z
    match i, this with
    | i + 2, _ => rfl
  | trans _ _ ih ih' =>
    obtain ⟨ρ, hρ⟩ := ih
    obtain ⟨ρ', hρ'⟩ := ih'
    refine ⟨fun i => ρ (ρ' i), ?_⟩
    have := hρ'.map fun y => (y.1, ρ y.2)
    rw [List.map_map] at this
    exact this.trans hρ

section
variable {w : World} {cs : List Contract} {rows rows' : List Row}

/-- **An external function computed row by row does not know where a row stands.** If the rows
come in another order, each may still get the outcome it had: in another world of the same
contracts. So no proof can tie an outcome to the number of a row.

**行ごとに計算する外部の関数の結果を、行の並びの中の位置に結び付けることはできない。並べ替えた行に、同じ結果を
返す世界も、同じ契約に従う。** -/
theorem calls_bag (hw : w.Conforms cs) (h : rows.Perm rows') (f : Callee) (consts : Row) (args : List CellFn) (s : Site) :
    ∃ w' : World, w'.env = w.env ∧ w'.Conforms cs ∧
      (rows'.zipIdx.map fun x => (x.1, callAt w' f consts args s x.2 x.1.full)).Perm
        (rows.zipIdx.map fun x => (x.1, callAt w f consts args s x.2 x.1.full)) := by
  obtain ⟨ρ, hρ⟩ := numbering_perm h
  obtain ⟨w', he, hc, hr⟩ := hw.extRun s ρ
  refine ⟨w', he, hc, .trans (.of_eq ?_) (hρ.map _)⟩
  rw [List.map_map]
  exact List.map_congr_left fun x _ => by simp only [Function.comp_apply, callAt, hr]

/-- The same for a table function computed row by row. -/
theorem rowwise_bag (hw : w.Conforms cs) (h : rows.Perm rows') (f : Callee) (consts : Row) (s : Site) :
    ∃ w' : World, w'.env = w.env ∧ w'.Conforms cs ∧
      (rows'.zipIdx.map fun x => (x.1, extRun w' f consts s x.2 [x.1])).Perm
        (rows.zipIdx.map fun x => (x.1, extRun w f consts s x.2 [x.1])) := by
  obtain ⟨ρ, hρ⟩ := numbering_perm h
  obtain ⟨w', he, hc, hr⟩ := hw.extRun s ρ
  refine ⟨w', he, hc, .trans (.of_eq ?_) (hρ.map _)⟩
  rw [List.map_map]
  exact List.map_congr_left fun x _ => by simp only [Function.comp_apply, hr]

end

end Flowtract.GoogleSql.Core
