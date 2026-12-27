import Flowtract.GoogleSql.Core.Merge.UniqueKey
import Flowtract.GoogleSql.Core.Nodes

/-!
# Flowtract.GoogleSql.Core.Merge.UniqueStored — MERGE on one key, and INSERT, for tables whose rows storing changes

`Merge.unique_key` and `Merge.append_step` are about tables that hold the rows of their queries as they are. Storing a FLOAT64 changes -0.0 to 0.0, and storing a
NULL array makes it empty, so a table with such a column holds `Row.kept` of them. `Merge.unique_key_arrays` and `Merge.append_arrays` say the same in these terms;
`Merge.unique_key_stored` and `Merge.append_stored` are the shorter form without arrays, where every row can be stored. `Merge.unique_key_columns_arrays` and
`Merge.unique_key_columns_stored` are the two for an UPDATE that sets only some of the columns.
-/

namespace Flowtract.GoogleSql.Core

private theorem filterMap_same {f : Row → Option Row} : ∀ {l : Table}, (∀ r ∈ l, f r = some r) → l.filterMap f = l
  | [], _ => rfl
  | r :: l, h => by rw [List.filterMap_cons_some (h r List.mem_cons_self), filterMap_same fun x hx => h x (List.mem_cons_of_mem _ hx)]

private theorem filterMap_of {α β : Type} {f : α → Option β} {g : α → β} : ∀ {l : List α}, (∀ r ∈ l, f r = some (g r)) → l.filterMap f = l.map g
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

/-- The rules of a MERGE that hand over the rows as they are stored. -/
private def storing (ts : List SqlType) (M : Rules) : Rules :=
  { M with
    both := fun a b => ((M.both a b).1, (M.both a b).2.kept ts)
    target := fun a => ((M.target a).1, (M.target a).2.kept ts)
    source := fun b => ((M.source b).1, (M.source b).2.kept ts) }

private theorem lines_storing {ts : List SqlType} {M : Rules} {L : List (Row × Int)} {src : Table} :
    lines (storing ts M) L src = (lines M L src).map fun y => (y.1, y.2.1, y.2.2.kept ts) := by
  have acts : ∀ a, (storing ts M).acts src a = (M.acts src a).map fun x => (x.1, x.2.kept ts) := by
    intro a
    unfold Rules.acts
    show (if (src.filter (M.on a)).isEmpty = true then _ else _) = _
    split <;> simp [storing]
  unfold lines
  simp only [acts, List.map_append, List.map_flatMap, List.map_map]
  rfl

/-- **The rows of a MERGE on one key, where every row it writes can be stored**, whatever the clauses write: the common part of the lemmas below. -/
private theorem key_steps {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {q₁ q₂ q₃ : Rel} {c₁ c₂ c₃ : List SqlType}
    {rest : Closure} {db : Database} {T O A N : String} {old : Table} {x : Shape} {SRC : Rel}
    (i j : Nat) (S : Table → Prop) (ts : List SqlType) (hT : db T = some old) (typed : ∀ a ∈ old, a.Stored ts)
    (hsrc : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → ∀ ch s, SRC.Risks (D.set O c₁) (E.at A) db' ch s (Row.full []) ∧
      ((SRC.den (E.at A) db' ch s (Row.full [])).errs = [] →
        (∀ b ∈ (SRC.den (E.at A) db' ch s (Row.full [])).rows, b.length = x.m) ∧ S (SRC.den (E.at A) db' ch s (Row.full [])).rows))
    (ks : ∀ src, S src → KeyedAt j src)
    (fits : ∀ src, S src → ∀ b ∈ src, b.length = x.m → ((x.rules (E.at A).env).source b).2.write ts ≠ none ∧
      ∀ a ∈ old, a.length = x.n → a[i]? = b[j]? → ((x.rules (E.at A).env).both a b).2.write ts ≠ none)
    (rest₀ : ∀ a : Row, a.length = x.n → ((x.rules (E.at A).env).target a).2.write ts ≠ none)
    (next : ∀ src t t₁ t₂, S src → (∀ b ∈ src, b.length = x.m) → (∀ a ∈ old, a.length = x.n) →
      (∀ a ∈ old, ∀ b ∈ src, (x.rules (E.at A).env).on a b = true ↔ a[i]? = b[j]?) → (x.rules (E.at A).env).writes 0 = false →
      t.Perm ((storing ts (x.rules (E.at A).env)).result old src) →
      Closure.StoredSteps E inv (((D.set O c₁).set A c₂).set N c₃) views rest (((db.set O t₁).set A t₂).set N t))
    (ok : (x.formed && x.calm && x.onUnique i j && x.vars.isEmpty && ts.length == x.n && (ts[i]?).any SqlType.plain) = true)
    (hAO : O ≠ A)
    (e₁ : c₁ = ts ++ [.int64]) (e₂ : c₂ = .int64 :: .int64 :: ts) (e₃ : c₃ = ts)
    (h₁ : (views.plan q₁).push [] = oldPlan T)
    (h₂ : (views.plan q₂).push [] = x.actsPlan O SRC)
    (h₃ : (views.plan q₃).push [] = x.afterPlan O A) :
    Closure.StoredSteps E inv D views ((O, .table q₁ c₁) :: (A, .table q₂ c₂) :: (N, .table q₃ c₃) :: rest) db := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨formed, calm⟩, uniq⟩, novars⟩, len⟩, key⟩ := ok
  have vars : ∀ db' : Database, x.vars.map db' = ([] : Row).map fun v => some [[v]] := fun _ => by simp [List.isEmpty_iff.1 novars]
  obtain ⟨k, hk, plain⟩ : ∃ k, ts[i]? = some k ∧ k.plain = true := by
    cases hk : ts[i]? with
    | none => simp [hk] at key
    | some k => exact ⟨k, rfl, by simpa [hk] using key⟩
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
  rw [rL]
  refine ⟨fun r hr => by rw [wL r hr]; exact Option.some_ne_none _, fun t₁ p₁ => ?_⟩
  rw [filterMap_same wL] at p₁
  obtain ⟨L₁, pL₁, rfl⟩ := perm_map_inv p₁ L rfl
  have nL₁ : (L₁.map (·.2)).Nodup := (pL₁.map _).nodup_iff.2 nL
  have oL₁ : (L₁.map (·.1)).Perm old := (pL₁.map _).trans pL
  have wL₁ : ∀ y ∈ L₁, y.1.length = x.n := fun y hy => wid _ (oL₁.subset (List.mem_map_of_mem hy))
  have other : ∀ m, m ≠ O → (db.set O (L₁.map numbered)) m = db m := fun m hm => by simp [Database.set, hm]
  -- the pairs
  refine Closure.StoredSteps.table (x.actsPlan O SRC) (fun ch₂ => ⟨acts_risks calm (vars _) fun ch s => (hsrc _ other ch s).1, fun he₂ => ?_⟩) h₂
  obtain ⟨ch', s', L₂, pL₂, heS, rA⟩ := acts_rows formed (by simp [Database.set]) (vars _) wL₁ (Rel.den_good _ _ _ _ _ [] he₂)
  obtain ⟨widS, hS⟩ := (hsrc _ other ch' s').2 (heS he₂)
  replace rA := rA widS
  generalize (SRC.den (E.at A) (db.set O (L₁.map numbered)) ch' s' (Row.full [])).rows = src at widS hS rA
  let M := x.rules (E.at A).env
  have keyed := ks src hS
  have on : ∀ a ∈ old, ∀ b ∈ src, M.on a b = true ↔ a[i]? = b[j]? := fun a ha b hb =>
    on_unique uniq (wid a ha) (let ⟨v, hv, ty⟩ := (typed a ha).typed.get hk; ⟨v, hv, Value.plain_of_type plain ty⟩) (keyed.1 b hb)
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
        exact (fits src hS b hb (widS b hb)).2 _ ha (wid _ ha) ((on _ ha b hb).1 h)
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
      have hb := (List.mem_filter.1 hb).1
      exact (fits src hS b hb (widS b hb)).1
  have cut : ∀ y ∈ lines M L₂ src, (line y).write (.int64 :: .int64 :: c₃) = some (line (y.1, y.2.1, y.2.2.kept c₃)) := fun y hy =>
    Row.write_cons_asIs rfl (Row.write_cons_asIs rfl (Row.write_kept_of (can y hy)))
  rw [rA, show lines (x.rules (E.at A).env) L₂ src = lines M L₂ src from rfl]
  refine ⟨fun r hr => ?_, fun t₂ p₂ => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
    rw [cut y hy]; exact Option.some_ne_none _
  rw [List.filterMap_map, filterMap_of (g := line ∘ fun y => (y.1, y.2.1, y.2.2.kept c₃)) cut, ← List.map_map, ← lines_storing] at p₂
  obtain ⟨X, pX, rfl⟩ := perm_map_inv p₂ _ rfl
  have single : (storing c₃ M).Single (L₁.map (·.1)) src := fun a ha => .inl <|
    Rules.one_of_key (M := storing c₃ M) (k := (·[i]?)) (k' := (·[j]?)) keyed.2 (fun a ha b hb h => (on a (oL₁.subset ha) b hb).1 h) a ha
  have pX₁ : X.Perm (lines (storing c₃ M) L₁ src) := pX.trans (lines_perm pL₂)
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
          exact again _ ((fits src hS b hb (widS b hb)).2 a ha (wid a ha) ((on a ha b hb).1 h))
    · obtain ⟨b, hb, h⟩ := List.mem_flatMap.1 h
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
      obtain rfl := List.mem_singleton.1 (List.mem_filter.1 hy).1
      have hb := (List.mem_filter.1 hb).1
      exact again _ (fits src hS b hb (widS b hb)).1
  refine ⟨fun r hr => by rw [asIs r hr]; exact Option.some_ne_none _, fun t p₃ => ?_⟩
  rw [filterMap_same asIs] at p₃
  have w0 : x.ws.contains 0 = false := by
    simp only [Shape.formed, Bool.and_eq_true] at formed
    simpa using formed.1.1.1.1.2
  exact next src t _ _ hS widS wid on w0 (p₃.symm.trans rows)

/-- 題名: 配列の列を持つテーブルでも、書く行が保存できれば、1 つの列のキーで対応づける、更新と追加の MERGE は、ソースのキーが NULL でなく重複しなければ失敗しない

**`Merge.unique_key` for a table with columns of any type**, whose goal is a `Closure.StoredSteps`: arrays, FLOAT64, and STRUCTs that contain them. The rows the MERGE
writes are `(sel b).kept ts`, the row of the source as it is stored: a NULL array has become an empty one, and -0.0 is 0.0. An array with a NULL element cannot be stored, so that
the written rows have none is to be shown (`fits`). `Row.write_get` says that the columns of the other types keep their values.

変数: `Merge.unique_key` と同じ。違うのは次の 4 つである。
* `typed` — テーブルの前からの行が、列の型を持ち、書き込まれた行であること。`Closure.Goal.storedTables` の `D.Fits db` から分かる
* `ts` — テーブルの列の型
* `fits` — ソースの行から書く行が保存できること。`Row.write_cons_asIs`、`Datum.write_array` で、列ごとに示す
* `rest₀` — 相手の無いテーブルの行に、MERGE の計算が当てる値（どの句も当てはまらないので、書かれない）が保存できること。ふつうは NULL だけなので、`Merge.each (n := 5) fun _ _ _ _ _ => Option.some_ne_none _`（5 列のとき）で済む -/
theorem unique_key_arrays {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {q₁ q₂ q₃ : Rel} {c₁ c₂ c₃ : List SqlType}
    {rest : Closure} {db : Database} {T O A N : String} {old : Table} {x : Shape} {SRC : Rel}
    (_hx : Shape.read ((views.plan q₂).push []) ((views.plan q₃).push []) = (x, SRC)) (i j : Nat) (sel : Row → Row) (S : Table → Prop)
    (ts : List SqlType) (hT : db T = some old) (typed : ∀ a ∈ old, a.Stored ts)
    (hsrc : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → ∀ ch s, SRC.Risks (D.set O c₁) (E.at A) db' ch s (Row.full []) ∧
      ((SRC.den (E.at A) db' ch s (Row.full [])).errs = [] →
        (∀ b ∈ (SRC.den (E.at A) db' ch s (Row.full [])).rows, b.length = x.m) ∧ S (SRC.den (E.at A) db' ch s (Row.full [])).rows))
    (ks : ∀ src, S src → KeyedAt j src) (fits : ∀ src, S src → ∀ b ∈ src, (sel b).write ts ≠ none)
    (rest₀ : ∀ a : Row, a.length = x.n → ((x.rules (E.at A).env).target a).2.write ts ≠ none)
    (cells : ∀ b : Row, b.length = x.m → (x.rules (E.at A).env).source b = (2, sel b) ∧ (sel b)[i]? = b[j]? ∧
      ∀ a : Row, a.length = x.n → a[i]? = b[j]? → (x.rules (E.at A).env).both a b = (1, sel b))
    (free : ∀ a : Row, a.length = x.n → ((x.rules (E.at A).env).target a).1 = 0)
    (next : ∀ src t t₁ t₂, S src → Upserted i j (fun b => (sel b).kept ts) old src t →
      Closure.StoredSteps E inv (((D.set O c₁).set A c₂).set N c₃) views rest (((db.set O t₁).set A t₂).set N t))
    (ok : (x.formed && x.calm && x.onUnique i j && x.vars.isEmpty && x.ws.contains 1 && x.ws.contains 2 && ts.length == x.n &&
      (ts[i]?).any SqlType.plain) = true := by decide)
    (hAO : O ≠ A := by decide)
    (e₁ : c₁ = ts ++ [.int64] := by rfl) (e₂ : c₂ = .int64 :: .int64 :: ts := by rfl) (e₃ : c₃ = ts := by rfl)
    (h₁ : (views.plan q₁).push [] = oldPlan T := by rfl)
    (h₂ : (views.plan q₂).push [] = x.actsPlan O SRC := by rfl)
    (h₃ : (views.plan q₃).push [] = x.afterPlan O A := by rfl) :
    Closure.StoredSteps E inv D views ((O, .table q₁ c₁) :: (A, .table q₂ c₂) :: (N, .table q₃ c₃) :: rest) db := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨formed, calm⟩, uniq⟩, novars⟩, w1⟩, w2⟩, len⟩, key⟩ := ok
  obtain ⟨k, hk, plain⟩ : ∃ k, ts[i]? = some k ∧ k.storedAsIs = true := by
    cases hk : ts[i]? with
    | none => simp [hk] at key
    | some k => exact ⟨k, rfl, by rw [hk] at key; cases k <;> first | rfl | cases key⟩
  refine key_steps i j S ts hT typed hsrc ks (fun src hS b hb hl => ⟨?_, fun a _ wa h => ?_⟩) rest₀ (fun src t t₁ t₂ hS widS wid on w0 ht => ?_)
    (by simp only [formed, calm, uniq, novars, len, key, beq_self_eq_true, Bool.and_self]) hAO e₁ e₂ e₃ h₁ h₂ h₃
  · rw [(cells b hl).1]; exact fits src hS b hb
  · rw [(cells b hl).2.2 a wa h]; exact fits src hS b hb
  · refine next src t t₁ t₂ hS (Rules.upserted (M := storing ts (x.rules (E.at A).env)) on (ks src hS).2 (fun a ha b hb h => ?_) (fun a ha => free a (wid a ha))
      (fun b hb => ?_) (fun b hb => (Row.write_get hk plain (Row.write_kept_of (fits src hS b hb))).trans (cells b (widS b hb)).2.1) w0 w1 w2 ht)
    · show (((x.rules (E.at A).env).both a b).1, ((x.rules (E.at A).env).both a b).2.kept ts) = _
      rw [(cells b (widS b hb)).2.2 a (wid a ha) h]
    · show (((x.rules (E.at A).env).source b).1, ((x.rules (E.at A).env).source b).2.kept ts) = _
      rw [(cells b (widS b hb)).1]

/-- 題名: FLOAT64 の列を持つテーブルでも、1 つの列のキーで対応づける、更新と追加の MERGE は、ソースのキーが NULL でなく重複しなければ失敗しない

**`Merge.unique_key` for a table with a FLOAT64 column**, whose goal is a `Closure.StoredSteps`. What it says is the same; the rows the MERGE writes are
`(sel b).kept ts`, the row of the source as it is stored. `Row.kept_get` reads the columns that storing does not change, `Row.kept_typed` gives the types.

述べていないこと: 配列の列を持つテーブル。書き込みに失敗しうるので、`Merge.unique_key_arrays` を使う。

変数: `Merge.unique_key` と同じ。違うのは次の 2 つである。
* `typed` — テーブルの前からの行が、列の型を持ち、書き込まれた行であること。`Closure.Goal.storedTables` の `D.Fits db` から分かる
* `ts` — テーブルの列の型。配列を含まない -/
theorem unique_key_stored {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {q₁ q₂ q₃ : Rel} {c₁ c₂ c₃ : List SqlType}
    {rest : Closure} {db : Database} {T O A N : String} {old : Table} {x : Shape} {SRC : Rel}
    (_hx : Shape.read ((views.plan q₂).push []) ((views.plan q₃).push []) = (x, SRC)) (i j : Nat) (sel : Row → Row) (S : Table → Prop)
    (ts : List SqlType) (hT : db T = some old) (typed : ∀ a ∈ old, a.Stored ts)
    (hsrc : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → ∀ ch s, SRC.Risks (D.set O c₁) (E.at A) db' ch s (Row.full []) ∧
      ((SRC.den (E.at A) db' ch s (Row.full [])).errs = [] →
        (∀ b ∈ (SRC.den (E.at A) db' ch s (Row.full [])).rows, b.length = x.m) ∧ S (SRC.den (E.at A) db' ch s (Row.full [])).rows))
    (ks : ∀ src, S src → KeyedAt j src)
    (cells : ∀ b : Row, b.length = x.m → (x.rules (E.at A).env).source b = (2, sel b) ∧ (sel b)[i]? = b[j]? ∧
      ∀ a : Row, a.length = x.n → a[i]? = b[j]? → (x.rules (E.at A).env).both a b = (1, sel b))
    (free : ∀ a : Row, a.length = x.n → ((x.rules (E.at A).env).target a).1 = 0)
    (next : ∀ src t t₁ t₂, S src → Upserted i j (fun b => (sel b).kept ts) old src t →
      Closure.StoredSteps E inv (((D.set O c₁).set A c₂).set N c₃) views rest (((db.set O t₁).set A t₂).set N t))
    (ok : (x.formed && x.calm && x.onUnique i j && x.vars.isEmpty && x.ws.contains 1 && x.ws.contains 2 && ts.length == x.n &&
      (ts[i]?).any SqlType.plain && ts.all SqlType.alwaysStored) = true := by decide)
    (hAO : O ≠ A := by decide)
    (e₁ : c₁ = ts ++ [.int64] := by rfl) (e₂ : c₂ = .int64 :: .int64 :: ts := by rfl) (e₃ : c₃ = ts := by rfl)
    (h₁ : (views.plan q₁).push [] = oldPlan T := by rfl)
    (h₂ : (views.plan q₂).push [] = x.actsPlan O SRC := by rfl)
    (h₃ : (views.plan q₃).push [] = x.afterPlan O A := by rfl) :
    Closure.StoredSteps E inv D views ((O, .table q₁ c₁) :: (A, .table q₂ c₂) :: (N, .table q₃ c₃) :: rest) db := by
  simp only [Bool.and_eq_true] at ok
  have can := fun r => Row.write_always (r := r) ok.2
  exact unique_key_arrays _hx i j sel S ts hT typed hsrc ks (fun _ _ _ _ => can _) (fun _ _ => can _) cells free next (by simpa only [Bool.and_eq_true] using ok.1) hAO e₁ e₂ e₃ h₁ h₂ h₃

/-- 題名: 配列の列を持つテーブルでも、書く行が保存できれば、一部の列だけを更新する、1 つの列のキーの MERGE は、ソースのキーが NULL でなく重複しなければ失敗しない

**`Merge.unique_key_columns` for a table with columns of any type**, whose goal is a `Closure.StoredSteps`. The rows the MERGE writes are `(upd a b).kept ts` and
`(sel b).kept ts`, the rows as they are stored. For `Patched.keyed`, `Row.write_get` with `Row.write_kept_of` says that storing leaves the key as it is.

変数: `Merge.unique_key_columns` と同じ。違うのは次のとおり。
* `typed`、`ts`、`rest₀` — `Merge.unique_key_arrays` と同じ
* `fits` — 追加する行 `sel b` と、キーの等しい前からの行 `a` を更新した行 `upd a b` が、保存できること。`a` から残る列の値は、`typed` から、保存できると分かる -/
theorem unique_key_columns_arrays {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {q₁ q₂ q₃ : Rel} {c₁ c₂ c₃ : List SqlType}
    {rest : Closure} {db : Database} {T O A N : String} {old : Table} {x : Shape} {SRC : Rel}
    (_hx : Shape.read ((views.plan q₂).push []) ((views.plan q₃).push []) = (x, SRC)) (i j : Nat) (upd : Row → Row → Row) (sel : Row → Row)
    (S : Table → Prop) (ts : List SqlType) (hT : db T = some old) (typed : ∀ a ∈ old, a.Stored ts)
    (hsrc : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → ∀ ch s, SRC.Risks (D.set O c₁) (E.at A) db' ch s (Row.full []) ∧
      ((SRC.den (E.at A) db' ch s (Row.full [])).errs = [] →
        (∀ b ∈ (SRC.den (E.at A) db' ch s (Row.full [])).rows, b.length = x.m) ∧ S (SRC.den (E.at A) db' ch s (Row.full [])).rows))
    (ks : ∀ src, S src → KeyedAt j src)
    (fits : ∀ src, S src → ∀ b ∈ src, (sel b).write ts ≠ none ∧ ∀ a ∈ old, a[i]? = b[j]? → (upd a b).write ts ≠ none)
    (rest₀ : ∀ a : Row, a.length = x.n → ((x.rules (E.at A).env).target a).2.write ts ≠ none)
    (cells : ∀ b : Row, b.length = x.m → (x.rules (E.at A).env).source b = (2, sel b) ∧
      ∀ a : Row, a.length = x.n → (x.rules (E.at A).env).both a b = (1, upd a b))
    (free : ∀ a : Row, a.length = x.n → ((x.rules (E.at A).env).target a).1 = 0)
    (next : ∀ src t t₁ t₂, S src → Patched i j (fun a b => (upd a b).kept ts) (fun b => (sel b).kept ts) old src t →
      Closure.StoredSteps E inv (((D.set O c₁).set A c₂).set N c₃) views rest (((db.set O t₁).set A t₂).set N t))
    (ok : (x.formed && x.calm && x.onUnique i j && x.vars.isEmpty && x.ws.contains 1 && x.ws.contains 2 && ts.length == x.n &&
      (ts[i]?).any SqlType.plain) = true := by decide)
    (hAO : O ≠ A := by decide)
    (e₁ : c₁ = ts ++ [.int64] := by rfl) (e₂ : c₂ = .int64 :: .int64 :: ts := by rfl) (e₃ : c₃ = ts := by rfl)
    (h₁ : (views.plan q₁).push [] = oldPlan T := by rfl)
    (h₂ : (views.plan q₂).push [] = x.actsPlan O SRC := by rfl)
    (h₃ : (views.plan q₃).push [] = x.afterPlan O A := by rfl) :
    Closure.StoredSteps E inv D views ((O, .table q₁ c₁) :: (A, .table q₂ c₂) :: (N, .table q₃ c₃) :: rest) db := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨formed, calm⟩, uniq⟩, novars⟩, w1⟩, w2⟩, len⟩, key⟩ := ok
  refine key_steps i j S ts hT typed hsrc ks (fun src hS b hb hl => ⟨?_, fun a ha wa h => ?_⟩) rest₀ (fun src t t₁ t₂ hS widS wid on w0 ht => ?_)
    (by simp only [formed, calm, uniq, novars, len, key, beq_self_eq_true, Bool.and_self]) hAO e₁ e₂ e₃ h₁ h₂ h₃
  · rw [(cells b hl).1]; exact (fits src hS b hb).1
  · rw [(cells b hl).2 a wa]; exact (fits src hS b hb).2 a ha h
  · refine next src t t₁ t₂ hS (Rules.patched (M := storing ts (x.rules (E.at A).env)) on (ks src hS).2 (fun a ha b hb => ?_) (fun a ha => free a (wid a ha))
      (fun b hb => ?_) w0 w1 w2 ht)
    · show (((x.rules (E.at A).env).both a b).1, ((x.rules (E.at A).env).both a b).2.kept ts) = _
      rw [(cells b (widS b hb)).2 a (wid a ha)]
    · show (((x.rules (E.at A).env).source b).1, ((x.rules (E.at A).env).source b).2.kept ts) = _
      rw [(cells b (widS b hb)).1]

/-- 題名: FLOAT64 の列を持つテーブルでも、一部の列だけを更新する、1 つの列のキーの MERGE は、ソースのキーが NULL でなく重複しなければ失敗しない

**`Merge.unique_key_columns` for a table with a FLOAT64 column**, whose goal is a `Closure.StoredSteps`. What it says is the same; the rows the MERGE writes are
`(upd a b).kept ts` and `(sel b).kept ts`, the rows as they are stored. `Row.kept_get` reads the columns that storing does not change, the key among them.

述べていないこと: 配列の列を持つテーブル。`Merge.unique_key_columns_arrays` を使う。

変数: `Merge.unique_key_columns` と同じ。違うのは `typed` と `ts` で、`Merge.unique_key_stored` と同じ。 -/
theorem unique_key_columns_stored {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {q₁ q₂ q₃ : Rel} {c₁ c₂ c₃ : List SqlType}
    {rest : Closure} {db : Database} {T O A N : String} {old : Table} {x : Shape} {SRC : Rel}
    (_hx : Shape.read ((views.plan q₂).push []) ((views.plan q₃).push []) = (x, SRC)) (i j : Nat) (upd : Row → Row → Row) (sel : Row → Row)
    (S : Table → Prop) (ts : List SqlType) (hT : db T = some old) (typed : ∀ a ∈ old, a.Stored ts)
    (hsrc : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → ∀ ch s, SRC.Risks (D.set O c₁) (E.at A) db' ch s (Row.full []) ∧
      ((SRC.den (E.at A) db' ch s (Row.full [])).errs = [] →
        (∀ b ∈ (SRC.den (E.at A) db' ch s (Row.full [])).rows, b.length = x.m) ∧ S (SRC.den (E.at A) db' ch s (Row.full [])).rows))
    (ks : ∀ src, S src → KeyedAt j src)
    (cells : ∀ b : Row, b.length = x.m → (x.rules (E.at A).env).source b = (2, sel b) ∧
      ∀ a : Row, a.length = x.n → (x.rules (E.at A).env).both a b = (1, upd a b))
    (free : ∀ a : Row, a.length = x.n → ((x.rules (E.at A).env).target a).1 = 0)
    (next : ∀ src t t₁ t₂, S src → Patched i j (fun a b => (upd a b).kept ts) (fun b => (sel b).kept ts) old src t →
      Closure.StoredSteps E inv (((D.set O c₁).set A c₂).set N c₃) views rest (((db.set O t₁).set A t₂).set N t))
    (ok : (x.formed && x.calm && x.onUnique i j && x.vars.isEmpty && x.ws.contains 1 && x.ws.contains 2 && ts.length == x.n &&
      (ts[i]?).any SqlType.plain && ts.all SqlType.alwaysStored) = true := by decide)
    (hAO : O ≠ A := by decide)
    (e₁ : c₁ = ts ++ [.int64] := by rfl) (e₂ : c₂ = .int64 :: .int64 :: ts := by rfl) (e₃ : c₃ = ts := by rfl)
    (h₁ : (views.plan q₁).push [] = oldPlan T := by rfl)
    (h₂ : (views.plan q₂).push [] = x.actsPlan O SRC := by rfl)
    (h₃ : (views.plan q₃).push [] = x.afterPlan O A := by rfl) :
    Closure.StoredSteps E inv D views ((O, .table q₁ c₁) :: (A, .table q₂ c₂) :: (N, .table q₃ c₃) :: rest) db := by
  simp only [Bool.and_eq_true] at ok
  have can := fun r => Row.write_always (r := r) ok.2
  exact unique_key_columns_arrays _hx i j upd sel S ts hT typed hsrc ks (fun _ _ _ _ => ⟨can _, fun _ _ _ => can _⟩) (fun _ _ => can _) cells free next (by simpa only [Bool.and_eq_true] using ok.1) hAO e₁ e₂ e₃ h₁ h₂ h₃

/-- 題名: 配列の列を持つテーブルへの INSERT の後の行は、保存できる行を足すとき、前の行に、足した行を書き込んだものを加えたものである

`Merge.append_step` for a table with columns of any type. `S` says that every inserted row can be stored (`fits`); the table gets `Row.kept` of them. -/
theorem append_arrays {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {q : Rel} {c : List SqlType} {rest : Closure}
    {db : Database} {T N : String} {old : Table} (B : Rel) (S : Table → Prop) (hT : db T = some old) (typed : ∀ a ∈ old, a.Stored c)
    (hB : ∀ ch s, B.Risks D (E.at N) db ch s (Row.full []) ∧ ((B.den (E.at N) db ch s (Row.full [])).errs = [] →
      S (B.den (E.at N) db ch s (Row.full [])).rows))
    (fits : ∀ new, S new → ∀ r ∈ new, r.write c ≠ none)
    (next : ∀ new t, S new → t.Perm (old ++ new.map (Row.kept c)) → Closure.StoredSteps E inv (D.set N c) views rest (db.set N t))
    (hp : (views.plan q).push [] = .union (.scan T) B := by rfl) :
    Closure.StoredSteps E inv D views ((N, .table q c) :: rest) db := by
  refine Closure.StoredSteps.table (.union (.scan T) B) (fun ch => ⟨⟨trivial, (hB _ _).1⟩, fun he => ?_⟩) hp
  obtain ⟨-, h2, h3⟩ := Rel.union_rows (o := []) he
  have hS := (hB _ _).2 h2
  have mine := Rel.scan_rows (w := E.at N) (ch := ch.kid 0) (s := (Site.top N).at 0) (out := Row.full []) hT
  rw [h3]
  refine ⟨fun r hr => ?_, fun t ht => next _ t hS ?_⟩
  · rcases List.mem_append.1 hr with h | h
    · rw [(typed r (mine.subset h)).asIs]; exact Option.some_ne_none _
    · exact fits _ hS r h
  · rw [List.filterMap_append, filterMap_of (g := Row.kept c) fun r h => Row.write_kept_of (fits _ hS r h)] at ht
    exact ht.symm.trans (((mine.filterMap _).trans (.of_eq (filterMap_same fun a ha => (typed a ha).asIs))).append_right _)

/-- 題名: FLOAT64 の列を持つテーブルへの INSERT の後の行は、前の行に、追加した問い合わせの行を書き込んだものを足したものである

`Merge.append_step` for a table with a FLOAT64 column. `B` is the query whose rows are inserted; the table gets `Row.kept` of them. -/
theorem append_stored {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {q : Rel} {c : List SqlType} {rest : Closure}
    {db : Database} {T N : String} {old : Table} (B : Rel) (S : Table → Prop) (hT : db T = some old) (typed : ∀ a ∈ old, a.Stored c)
    (hB : ∀ ch s, B.Risks D (E.at N) db ch s (Row.full []) ∧ ((B.den (E.at N) db ch s (Row.full [])).errs = [] →
      S (B.den (E.at N) db ch s (Row.full [])).rows))
    (next : ∀ new t, S new → t.Perm (old ++ new.map (Row.kept c)) → Closure.StoredSteps E inv (D.set N c) views rest (db.set N t))
    (hc : c.all SqlType.alwaysStored = true := by decide)
    (hp : (views.plan q).push [] = .union (.scan T) B := by rfl) :
    Closure.StoredSteps E inv D views ((N, .table q c) :: rest) db := by
  refine Closure.StoredSteps.floats (.union (.scan T) B) (fun ch => ⟨⟨trivial, (hB _ _).1⟩, fun he t ht => ?_⟩) hc hp
  obtain ⟨-, h2, h3⟩ := Rel.union_rows (o := []) he
  rw [h3, List.map_append] at ht
  have same : old.map (Row.kept c) = old := (List.map_congr_left fun a ha => Row.kept_asIs (typed a ha).asIs).trans (List.map_id _)
  exact next _ t ((hB _ _).2 h2) (ht.symm.trans (((Rel.scan_rows hT).map _ |>.trans (.of_eq same)).append_right _))

end Merge

end Flowtract.GoogleSql.Core
