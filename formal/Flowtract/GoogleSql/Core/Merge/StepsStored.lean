import Flowtract.GoogleSql.Core.Merge.Steps
import Flowtract.GoogleSql.Core.Nodes

/-!
# Flowtract.GoogleSql.Core.Merge.StepsStored — `Merge.steps` for tables whose rows storing changes

Storing a FLOAT64 changes -0.0 to 0.0, storing a NULL array makes it empty, and an array with a NULL element cannot be stored. `Merge.steps_stored` and
`Merge.steps_fixed_stored` are `Merge.steps` and `Merge.steps_fixed` for a table with such a column; the lemmas on one key (`Merge.unique_key_arrays`, …) rest on the first.
-/

namespace Flowtract.GoogleSql.Core

theorem filterMap_same {f : Row → Option Row} : ∀ {l : Table}, (∀ r ∈ l, f r = some r) → l.filterMap f = l
  | [], _ => rfl
  | r :: l, h => by rw [List.filterMap_cons_some (h r List.mem_cons_self), filterMap_same fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem filterMap_of {α β : Type} {f : α → Option β} {g : α → β} : ∀ {l : List α}, (∀ r ∈ l, f r = some (g r)) → l.filterMap f = l.map g
  | [], _ => rfl
  | r :: l, h => by rw [List.filterMap_cons_some (h r List.mem_cons_self), filterMap_of fun x hx => h x (List.mem_cons_of_mem _ hx), List.map_cons]

/-- The row numbers of a MERGE and other columns after the last one are not touched. -/
private theorem Row.write_snoc : ∀ {ts : List SqlType} {r r' : Row} (v : Value), r.length = ts.length → r.write ts = some r' →
    Row.write (r ++ [v]) (ts ++ [.int64]) = some (r' ++ [v])
  | [], [], _, _, _, h => by
    obtain rfl := Option.some.inj (h.symm.trans (Row.write_asIs rfl [])); exact Row.write_asIs rfl _
  | [], _ :: _, _, _, hl, _ | _ :: _, [], _, _, hl, _ => by simp at hl
  | t :: ts, none :: r, _, v, hl, h => by
    unfold Row.write Datum.writeFields at h
    obtain ⟨r₁, h₁, rfl⟩ := Option.map_eq_some_iff.1 h
    have := Row.write_snoc v (by simpa using hl) h₁
    unfold Row.write at this ⊢
    rw [List.cons_append, List.cons_append, Datum.writeFields, this]; rfl
  | t :: ts, some d :: r, _, v, hl, h => by
    unfold Row.write Datum.writeFields at h
    split at h
    · rename_i d' r₁ h₁ h₂
      cases h
      have := Row.write_snoc v (by simpa using hl) h₂
      unfold Row.write at this ⊢
      rw [List.cons_append, List.cons_append, Datum.writeFields, h₁, this]; rfl
    · cases h

namespace Merge

/-- 意味: MERGE の規則 `M` の書く行を、保存された形（`Row.kept`）にしたもの。`ts` はテーブルの列の型。対応の条件と、当てはまる句は変わらない。 -/
def Rules.storing (M : Rules) (ts : List SqlType) : Rules :=
  { M with
    both := fun a b => ((M.both a b).1, (M.both a b).2.kept ts)
    target := fun a => ((M.target a).1, (M.target a).2.kept ts)
    source := fun b => ((M.source b).1, (M.source b).2.kept ts) }

private theorem lines_storing {ts : List SqlType} {M : Rules} {L : List (Row × Int)} {src : Table} :
    lines (M.storing ts) L src = (lines M L src).map fun y => (y.1, y.2.1, y.2.2.kept ts) := by
  have acts : ∀ a, (M.storing ts).acts src a = (M.acts src a).map fun x => (x.1, x.2.kept ts) := by
    intro a
    unfold Rules.acts
    show (if (src.filter (M.on a)).isEmpty = true then _ else _) = _
    split <;> simp [Rules.storing]
  unfold lines
  simp only [acts, List.map_append, List.map_flatMap, List.map_map]
  rfl

/-- The common part of the lemmas below and of `steps_checked_stored`; `pairs` as in `steps_of`. -/
theorem stored_of {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {q₁ q₂ q₃ : Rel} {c₁ c₂ c₃ : List SqlType}
    {rest : Closure} {db : Database} {T O A N : String} {old : Table} (x : Shape) (SRC : Rel) (vs : Row) (S : Table → Prop)
    (ts : List SqlType) (hT : db T = some old) (typed : ∀ a ∈ old, a.Stored ts)
    (hv : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → x.vars.map db' = vs.map fun v => some [[v]])
    {P : Rel} (pairs : ∀ t ch, (∃ ch s, ((oldPlan T).den (E.at O) db ch s (Row.full [])).errs = [] ∧ t.Perm ((oldPlan T).den (E.at O) db ch s (Row.full [])).rows) →
      P.Risks (D.set O c₁) (E.at A) (db.set O t) ch (.top A) (Row.full []) ∧
      ((P.den (E.at A) (db.set O t) ch (.top A) (Row.full [])).errs = [] → ∃ ch' s', ((x.actsPlan O SRC).den (E.at A) (db.set O t) ch' s' (Row.full [])).errs = [] ∧
        (P.den (E.at A) (db.set O t) ch (.top A) (Row.full [])).rows = ((x.actsPlan O SRC).den (E.at A) (db.set O t) ch' s' (Row.full [])).rows))
    (hsrc : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → ∀ ch s,
      ((SRC.den (E.at A) db' ch s (Row.full [])).errs = [] →
        (∀ b ∈ (SRC.den (E.at A) db' ch s (Row.full [])).rows, b.length = x.m) ∧ S (SRC.den (E.at A) db' ch s (Row.full [])).rows))
    (one : ∀ src, S src → (x.rules (E.at A).env vs).Single old src)
    (fits : ∀ src, S src → ∀ b ∈ src, b.length = x.m → ((x.rules (E.at A).env vs).source b).2.write ts ≠ none ∧
      ∀ a ∈ old, a.length = x.n → (x.rules (E.at A).env vs).on a b = true → ((x.rules (E.at A).env vs).both a b).2.write ts ≠ none)
    (rest₀ : ∀ a : Row, a.length = x.n → ((x.rules (E.at A).env vs).target a).2.write ts ≠ none)
    (next : ∀ src t t₁ t₂, S src → (∀ b ∈ src, b.length = x.m) → (∀ a ∈ old, a.length = x.n) → t.Perm (((x.rules (E.at A).env vs).storing ts).result old src) →
      Closure.StoredSteps E inv (((D.set O c₁).set A c₂).set N c₃) views rest (((db.set O t₁).set A t₂).set N t))
    (formed : x.formed = true) (len : ts.length = x.n) (hAO : O ≠ A)
    (e₁ : c₁ = ts ++ [.int64]) (e₂ : c₂ = .int64 :: .int64 :: ts) (e₃ : c₃ = ts)
    (h₁ : (views.plan q₁).push [] = oldPlan T)
    (h₂ : (views.plan q₂).push [] = P)
    (h₃ : (views.plan q₃).push [] = x.afterPlan O A) :
    Closure.StoredSteps E inv D views ((O, .table q₁ c₁) :: (A, .table q₂ c₂) :: (N, .table q₃ c₃) :: rest) db := by
  have wid : ∀ a ∈ old, a.length = x.n := fun a ha => (typed a ha).typed.length.trans len
  subst e₁ e₂ e₃
  -- the numbered rows of the table
  refine Closure.StoredSteps.table (oldPlan T) (fun ch => ⟨old_risks, fun he => ?_⟩) h₁
  obtain ⟨L, pL, nL, rL⟩ := old_rows (o := []) hT he
  have wL : ∀ r ∈ L.map numbered, r.write (c₃ ++ [.int64]) = some r := by
    intro r hr
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
    have hm := typed y.1 (pL.subset (List.mem_map_of_mem hy))
    exact Row.write_snoc _ hm.typed.length hm.asIs
  have own : ∀ t₁, (L.map numbered).Perm t₁ → ∃ ch s, ((oldPlan T).den (E.at O) db ch s (Row.full [])).errs = [] ∧ t₁.Perm ((oldPlan T).den (E.at O) db ch s (Row.full [])).rows := fun t₁ p => ⟨_, _, he, rL ▸ p.symm⟩
  rw [rL]
  refine ⟨fun r hr => by rw [wL r hr]; exact Option.some_ne_none _, fun t₁ p₁ => ?_⟩
  rw [filterMap_same wL] at p₁
  have own := own t₁ p₁
  obtain ⟨L₁, pL₁, rfl⟩ := perm_map_inv p₁ L rfl
  have nL₁ : (L₁.map (·.2)).Nodup := (pL₁.map _).nodup_iff.2 nL
  have oL₁ : (L₁.map (·.1)).Perm old := (pL₁.map _).trans pL
  have wL₁ : ∀ y ∈ L₁, y.1.length = x.n := fun y hy => wid _ (oL₁.subset (List.mem_map_of_mem hy))
  have other : ∀ m, m ≠ O → (db.set O (L₁.map numbered)) m = db m := fun m hm => by simp [Database.set, hm]
  -- the pairs
  refine Closure.StoredSteps.table P (fun ch₂ => ⟨(pairs _ ch₂ own).1, fun he₂ => ?_⟩) h₂
  obtain ⟨ch₀, s₀, he₀, r₀⟩ := (pairs _ ch₂ own).2 he₂
  rw [r₀]
  obtain ⟨ch', s', L₂, pL₂, heS, rA⟩ := acts_rows (ch := ch₀) (s := s₀) formed (by simp [Database.set]) (hv _ other) wL₁ (Rel.den_good _ _ _ _ _ [] he₀)
  obtain ⟨widS, hS⟩ := hsrc _ other ch' s' (heS he₀)
  replace rA := rA widS
  generalize (SRC.den (E.at A) (db.set O (L₁.map numbered)) ch' s' (Row.full [])).rows = src at widS hS rA
  let M := x.rules (E.at A).env vs
  -- every row of the pairs can be stored
  have can : ∀ y ∈ lines M L₂ src, y.2.2.write c₃ ≠ none := by
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨z, hz, hy⟩ := List.mem_flatMap.1 hy
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hy
      have ha : z.1 ∈ old := oL₁.subset ((pL₂.map _).subset (List.mem_map_of_mem hz))
      unfold Rules.acts at hw
      split at hw
      · obtain rfl := List.mem_singleton.1 hw; exact rest₀ _ (wid _ ha)
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hw
        obtain ⟨hb, h⟩ := List.mem_filter.1 hb
        exact (fits src hS b hb (widS b hb)).2 _ ha (wid _ ha) h
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
      have hb := (List.mem_filter.1 hb).1
      exact (fits src hS b hb (widS b hb)).1
  have cut : ∀ y ∈ lines M L₂ src, (line y).write (.int64 :: .int64 :: c₃) = some (line (y.1, y.2.1, y.2.2.kept c₃)) := fun y hy =>
    Row.write_cons_asIs rfl (Row.write_cons_asIs rfl (Row.write_kept_of (can y hy)))
  rw [rA, show lines (x.rules (E.at A).env vs) L₂ src = lines M L₂ src from rfl]
  refine ⟨fun r hr => ?_, fun t₂ p₂ => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
    rw [cut y hy]; exact Option.some_ne_none _
  rw [List.filterMap_map, filterMap_of (g := line ∘ fun y => (y.1, y.2.1, y.2.2.kept c₃)) cut, ← List.map_map, ← lines_storing] at p₂
  obtain ⟨X, pX, rfl⟩ := perm_map_inv p₂ _ rfl
  have single : (M.storing c₃).Single (L₁.map (·.1)) src := fun a ha => one src hS a (oL₁.subset ha)
  have pX₁ : X.Perm (lines (M.storing c₃) L₁ src) := pX.trans (lines_perm pL₂)
  have dA : ((db.set O (L₁.map numbered)).set A (X.map line)) A = some (X.map line) := by simp [Database.set]
  have widX : ∀ y ∈ X, y.2.2.length = x.n := by
    intro y hy
    have := pX₁.subset hy
    rw [lines_storing] at this
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 this
    exact (Row.write_length (Row.write_kept_of (can z ((lines_perm pL₂).mem_iff.2 hz)))).trans (Shape.rules_width formed z hz)
  -- the table
  refine Closure.StoredSteps.table (x.afterPlan O A) (fun ch₃ => ⟨after_risks dA ((lines_alone nL₁ single).perm pX₁), fun he₃ => ?_⟩) h₃
  have rows := (after_rows (o := []) (by simp [Database.set, hAO]) dA pX₁ nL₁ wL₁ widX (fun _ => rfl) he₃).trans (Rules.result_perm oL₁)
  have again : ∀ (r : Row), r.write c₃ ≠ none → (r.kept c₃).write c₃ = some (r.kept c₃) := fun r h => Row.write_again (Row.write_kept_of h)
  have asIs : ∀ r ∈ ((x.afterPlan O A).den (E.at N) ((db.set O (L₁.map numbered)).set A (X.map line)) ch₃ (.top N) (Row.full [])).rows,
      r.write c₃ = some r := fun r hr => by
    rcases List.mem_append.1 (rows.subset hr) with h | h
    · obtain ⟨a, ha, h⟩ := List.mem_flatMap.1 h
      rcases List.mem_append.1 h with h | h
      · split at h
        · obtain rfl := List.mem_singleton.1 h; exact (typed _ ha).asIs
        · cases h
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
        have hy := (List.mem_filter.1 hy).1
        unfold Rules.acts at hy
        split at hy
        · obtain rfl := List.mem_singleton.1 hy; exact again _ (rest₀ a (wid a ha))
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
          obtain ⟨hb, h⟩ := List.mem_filter.1 hb
          exact again _ ((fits src hS b hb (widS b hb)).2 a ha (wid a ha) h)
    · obtain ⟨b, hb, h⟩ := List.mem_flatMap.1 h
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
      obtain rfl := List.mem_singleton.1 (List.mem_filter.1 hy).1
      have hb := (List.mem_filter.1 hb).1
      exact again _ (fits src hS b hb (widS b hb)).1
  refine ⟨fun r hr => by rw [asIs r hr]; exact Option.some_ne_none _, fun t p₃ => ?_⟩
  rw [filterMap_same asIs] at p₃
  exact next src t _ _ hS widS wid (p₃.symm.trans rows)

/-- 題名: FLOAT64 や配列の列を持つテーブルへの MERGE も、ソースが失敗せず、対応する行が 1 つに決まり、書く行が保存できるなら失敗せず、できるテーブルの行は、保存された形で規則のとおりである

**`Merge.steps` for a table whose rows storing changes** (FLOAT64, arrays, STRUCTs that contain them), whose goal is a `Closure.StoredSteps`. The rows afterwards are
those of `Rules.storing`: what the clauses write, as it is stored. The lemmas about `Merge.Rules` hold for these rules too, for example `Rules.upsert_rows` with
`sel := Row.kept ts`.

変数: `Merge.steps` と同じ。違うのは次のとおり。
* `ts` — テーブルの列の型
* `typed` — テーブルの前からの行が、列の型を持ち、書き込まれた行であること。`Closure.Goal.storedTables` の `D.Fits db` から分かる
* `fits`、`rest₀` — 句の書く行と、相手の無いテーブルの行に MERGE の計算が当てる値が、保存できること。配列を含む列が無ければ、どちらも `Row.write_always` で済む -/
theorem steps_stored {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {q₁ q₂ q₃ : Rel} {c₁ c₂ c₃ : List SqlType}
    {rest : Closure} {db : Database} {T O A N : String} {old : Table} (x : Shape) (SRC : Rel) (vs : Row) (S : Table → Prop)
    (ts : List SqlType) (hT : db T = some old) (typed : ∀ a ∈ old, a.Stored ts)
    (hv : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → x.vars.map db' = vs.map fun v => some [[v]])
    (hsrc : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → ∀ ch s, SRC.Risks (D.set O c₁) (E.at A) db' ch s (Row.full []) ∧
      ((SRC.den (E.at A) db' ch s (Row.full [])).errs = [] →
        (∀ b ∈ (SRC.den (E.at A) db' ch s (Row.full [])).rows, b.length = x.m) ∧ S (SRC.den (E.at A) db' ch s (Row.full [])).rows))
    (one : ∀ src, S src → (x.rules (E.at A).env vs).Single old src)
    (fits : ∀ src, S src → ∀ b ∈ src, b.length = x.m → ((x.rules (E.at A).env vs).source b).2.write ts ≠ none ∧
      ∀ a ∈ old, a.length = x.n → (x.rules (E.at A).env vs).on a b = true → ((x.rules (E.at A).env vs).both a b).2.write ts ≠ none)
    (rest₀ : ∀ a : Row, a.length = x.n → ((x.rules (E.at A).env vs).target a).2.write ts ≠ none)
    (next : ∀ src t t₁ t₂, S src → (∀ b ∈ src, b.length = x.m) → (∀ a ∈ old, a.length = x.n) → t.Perm (((x.rules (E.at A).env vs).storing ts).result old src) →
      Closure.StoredSteps E inv (((D.set O c₁).set A c₂).set N c₃) views rest (((db.set O t₁).set A t₂).set N t))
    (ok : (x.formed && x.calm && ts.length == x.n) = true := by decide) (hAO : O ≠ A := by decide)
    (e₁ : c₁ = ts ++ [.int64] := by rfl) (e₂ : c₂ = .int64 :: .int64 :: ts := by rfl) (e₃ : c₃ = ts := by rfl)
    (h₁ : (views.plan q₁).push [] = oldPlan T := by rfl)
    (h₂ : (views.plan q₂).push [] = x.actsPlan O SRC := by rfl)
    (h₃ : (views.plan q₃).push [] = x.afterPlan O A := by rfl) :
    Closure.StoredSteps E inv D views ((O, .table q₁ c₁) :: (A, .table q₂ c₂) :: (N, .table q₃ c₃) :: rest) db := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  have same : ∀ (t : Table) m, m ≠ O → db.set O t m = db m := fun t m hm => by simp [Database.set, hm]
  exact stored_of x SRC vs S ts hT typed hv (fun t ch _ => ⟨acts_risks ok.1.2 (hv _ (same t)) fun ch s => (hsrc _ (same t) ch s).1, fun he => ⟨ch, _, he, rfl⟩⟩)
    (fun db' h ch s => (hsrc db' h ch s).2) one fits rest₀ next
    ok.1.1 ok.2 hAO e₁ e₂ e₃ h₁ h₂ h₃

/-- 題名: 失敗しうる式が列を読まない MERGE も、その式が失敗しなければ、`Merge.steps_stored` と同じように進める

**`Merge.steps_fixed` for a table whose rows storing changes** (FLOAT64, arrays, STRUCTs that contain them): the usual case is a table with an amount of type
FLOAT64 and Dataform's `updatePartitionFilter: "d >= DATE_SUB(CURRENT_DATE(), INTERVAL 7 DAY)"`.

述べていないこと: `Merge.steps_fixed` と同じ。条件の外にある前からの行は対応しないので、同じキーのソースの行が、もう 1 行として追加される。

変数: `Merge.steps_fixed` と `Merge.steps_stored` と同じ。 -/
theorem steps_fixed_stored {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {q₁ q₂ q₃ : Rel} {c₁ c₂ c₃ : List SqlType}
    {rest : Closure} {db : Database} {T O A N : String} {old : Table} (x : Shape) (SRC : Rel) (vs : Row) (S : Table → Prop)
    (ts : List SqlType) (hT : db T = some old) (typed : ∀ a ∈ old, a.Stored ts)
    (hE : E.Conforms D.contracts) (hg : D.Given db) (fixed : ∀ k ∈ x.fixed, (k.eval (E.at A).env [] []).errs = [])
    (hv : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → x.vars.map db' = vs.map fun v => some [[v]])
    (hsrc : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → ∀ ch s, SRC.Risks (D.set O c₁) (E.at A) db' ch s (Row.full []) ∧
      ((SRC.den (E.at A) db' ch s (Row.full [])).errs = [] →
        (∀ b ∈ (SRC.den (E.at A) db' ch s (Row.full [])).rows, b.length = x.m) ∧ S (SRC.den (E.at A) db' ch s (Row.full [])).rows))
    (one : ∀ src, S src → (x.rules (E.at A).env vs).Single old src)
    (fits : ∀ src, S src → ∀ b ∈ src, b.length = x.m → ((x.rules (E.at A).env vs).source b).2.write ts ≠ none ∧
      ∀ a ∈ old, a.length = x.n → (x.rules (E.at A).env vs).on a b = true → ((x.rules (E.at A).env vs).both a b).2.write ts ≠ none)
    (rest₀ : ∀ a : Row, a.length = x.n → ((x.rules (E.at A).env vs).target a).2.write ts ≠ none)
    (next : ∀ src t t₁ t₂, S src → (∀ b ∈ src, b.length = x.m) → (∀ a ∈ old, a.length = x.n) → t.Perm (((x.rules (E.at A).env vs).storing ts).result old src) →
      Closure.StoredSteps E inv (((D.set O c₁).set A c₂).set N c₃) views rest (((db.set O t₁).set A t₂).set N t))
    (ok : (x.formed && x.mild && ts.length == x.n) = true := by decide) (hAO : O ≠ A := by decide)
    (g₁ : (oldPlan T).type? D [] = some c₁ := by rfl) (g₂ : (x.actsPlan O SRC).type? (D.set O c₁) [] = some c₂ := by rfl)
    (e₁ : c₁ = ts ++ [.int64] := by rfl) (e₂ : c₂ = .int64 :: .int64 :: ts := by rfl) (e₃ : c₃ = ts := by rfl)
    (h₁ : (views.plan q₁).push [] = oldPlan T := by rfl)
    (h₂ : (views.plan q₂).push [] = x.actsPlan O SRC := by rfl)
    (h₃ : (views.plan q₃).push [] = x.afterPlan O A := by rfl) :
    Closure.StoredSteps E inv D views ((O, .table q₁ c₁) :: (A, .table q₂ c₂) :: (N, .table q₃ c₃) :: rest) db := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  have same : ∀ (t : Table) m, m ≠ O → db.set O t m = db m := fun t m hm => by simp [Database.set, hm]
  exact stored_of x SRC vs S ts hT typed hv (fun t ch own => ⟨acts_risks_typed x SRC vs hE hg fixed ok.1.2 g₁ g₂ (hv _ (same t)) (fun ch s => (hsrc _ (same t) ch s).1) own,
    fun he => ⟨ch, _, he, rfl⟩⟩) (fun db' h ch s => (hsrc db' h ch s).2) one fits rest₀ next ok.1.1 ok.2 hAO e₁ e₂ e₃ h₁ h₂ h₃

end Merge

end Flowtract.GoogleSql.Core
