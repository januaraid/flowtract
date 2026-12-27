import Flowtract.GoogleSql.Core.Merge.UniqueStored

/-!
# Flowtract.GoogleSql.Core.Merge.UniqueFixed — MERGE on a key whose ON has another condition, the usual case being a date

Dataform's `updatePartitionFilter: "d >= DATE_SUB(CURRENT_DATE(), INTERVAL 7 DAY)"` and dbt's `incremental_predicates` add a condition about the row of the table to the ON.
A row outside it matches nothing (`Rules.split`): it stays, and the rest of the MERGE is one on the key over the other rows, about which `Merge.Upserted` says what
`Merge.unique_key` says.
-/

namespace Flowtract.GoogleSql.Core

namespace Merge

/-- Rows of the table that no row of the source matches stay; the others go through the MERGE as if they were the whole table. -/
theorem Rules.split {M : Rules} {old src : Table} (F : Row → Bool) (away : ∀ a ∈ old, F a = false → ∀ b ∈ src, M.on a b = false)
    (free : ∀ a ∈ old, (M.target a).1 = 0) (w0 : M.writes 0 = false) :
    (M.result old src).Perm (old.filter (!F ·) ++ M.result (old.filter F) src) := by
  have stay : (old.filter (!F ·)).flatMap (M.fate src) = old.filter (!F ·) := by
    rw [flatMap_one (g := id), List.map_id]
    intro a ha
    obtain ⟨ha, hF⟩ := List.mem_filter.1 ha
    exact fate_free (List.filter_eq_nil_iff.2 fun b hb => by rw [away a ha (by simpa using hF) b hb]; exact Bool.false_ne_true) (free a ha) w0
  have left : M.unmatched old src = M.unmatched (old.filter F) src := by
    refine List.filter_congr fun b hb => ?_
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    refine ⟨fun h a ha => h a (List.mem_filter.1 ha).1, fun h a ha => ?_⟩
    cases hF : F a with
    | true => exact h a (List.mem_filter.2 ⟨ha, hF⟩)
    | false => rw [away a ha hF b hb]; rfl
  unfold result
  rw [left]
  refine (((List.filter_append_perm F old).symm.flatMap_right _).append_right _).trans ?_
  rw [List.flatMap_append, stay, ← List.append_assoc]
  exact List.perm_append_comm.append_right _

variable {ι κ : Type} [KeyCols ι κ] [DecidableEq κ]

/-- 題名: ON の別の条件の外にある行のキーがソースに無ければ、キーの重複は生じない

After `Merge.unique_key_fixed`: a row outside the condition is not replaced, so that a row of the source with its key would be there as a second one. `apart` excludes this and is a
premise about the data, for example that the date of a row never changes.

変数:
* `apart` — 前からの行のうち条件の外にあるもの（`F a = false`）と同じキーの行が、ソースに無いこと
* `key` — ソースの行から書く行が、同じキーを持つこと -/
theorem Upserted.keyed_split {i j : ι} {F : Row → Bool} {sel : Row → Row} {old src t t' : Table} (h : Upserted i j sel (old.filter F) src t')
    (ht : t.Perm (old.filter (!F ·) ++ t')) (ko : (old.map (KeyCols.key i)).Nodup) (apart : ∀ a ∈ old, F a = false → ∀ b ∈ src, KeyCols.key i a ≠ KeyCols.key j b)
    (key : ∀ b ∈ src, KeyCols.key i (sel b) = KeyCols.key j b) : (t.map (KeyCols.key i)).Nodup := by
  refine (ht.map _).nodup_iff.2 ?_
  rw [List.map_append]
  refine List.nodup_append.2 ⟨(List.filter_sublist.map _).nodup ko, h.keyed ((List.filter_sublist.map _).nodup ko), ?_⟩
  rintro x hx y hy rfl
  obtain ⟨a, ha, e⟩ := List.mem_map.1 hx
  obtain ⟨r, hr, e'⟩ := List.mem_map.1 hy
  obtain ⟨ha, hF⟩ := List.mem_filter.1 ha
  rcases h.mem r hr with hr | ⟨b, hb, rfl⟩
  · obtain ⟨hr, hF'⟩ := List.mem_filter.1 hr
    cases eq_of_key ko ha hr (e.trans e'.symm)
    simp [hF'] at hF
  · exact apart a ha (by simpa using hF) b hb (e.trans (e'.symm.trans (key b hb)))

omit [DecidableEq κ] in
/-- What the condition beside the key makes of the rows of the table. -/
theorem on_inside {x : Shape} {env : Env} {i j : ι} {ts : List SqlType} {F : Row → Bool} {a b : Row} (on : x.onWith i j = true) (plain : plainKey ts i = true)
    (inside : ∀ a : Row, a.Typed ts → ∀ b : Row, b.length = x.m → ((x.others i j).all fun p => (p.eval env [] (pair a b).full).is (some (.bool true))) = F a)
    (wa : a.length = x.n) (ta : a.Typed ts) (wb : b.length = x.m) (kb : KeyCols.Here j b) :
    (x.rules env).on a b = true ↔ KeyCols.key i a = KeyCols.key j b ∧ F a = true := by
  rw [on_with on plain wa ta kb, ← inside a ta b wb, List.all_eq_true]

/-- 題名: キーのほかに、テーブルの行についての条件が ON にある、更新と追加の MERGE は、その条件が失敗せず、ソースのキーのどの列も NULL でなく、キーが重複しなければ失敗しない

**`Merge.unique_key` with a condition such as a date beside the key**: `updatePartitionFilter` of Dataform and `incremental_predicates` of dbt. The rows of the table outside the condition
(`F a = false`) stay as they are, and what `Merge.unique_key` says holds of the others.

述べていないこと: 条件の外にある前からの行と同じキーのソースの行は、置き換えではなく、もう 1 行として加わる。キーが重複しないことには、データについての前提が要る（`Upserted.keyed_split`）。ソースの行を読む
条件（`F` を決められない）と、列を読む式が失敗しうる条件には使えない。FLOAT64 や配列の列を持つテーブルには `Merge.unique_key_fixed_stored` を使う。

変数: `Merge.unique_key` と `Merge.steps_fixed` と同じ。違うのは次のとおり。
* `F` — ON の、キーのほかの条件が、テーブルの行 `a` について TRUE であること。例: `fun a => decide (…)`
* `inside` — それが `F` のとおりであること。`x.others i j` は、キーのほかの条件の一覧。行を列に分けて計算する
* `next` — `t` は MERGE の後のテーブルの行で、条件の外にある前からの行と、`Merge.Upserted` が成り立つ `t'` からなる -/
theorem unique_key_fixed {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {q₁ q₂ q₃ : Rel} {c₁ c₂ c₃ : List SqlType}
    {rest : Closure} {db : Database} {T O A N : String} {old : Table} {x : Shape} {SRC : Rel}
    (_hx : Shape.read ((views.plan q₂).push []) ((views.plan q₃).push []) = (x, SRC)) (i j : ι) (sel : Row → Row) (F : Row → Bool) (S : Table → Prop)
    (ts : List SqlType) (hT : db T = some old) (typed : ∀ a ∈ old, a.Typed ts)
    (hE : E.Conforms D.contracts) (hg : D.Given db) (fixed : ∀ k ∈ x.fixed, (k.eval (E.at A).env [] []).errs = [])
    (inside : ∀ a : Row, a.Typed ts → ∀ b : Row, b.length = x.m → ((x.others i j).all fun p => (p.eval (E.at A).env [] (pair a b).full).is (some (.bool true))) = F a)
    (hsrc : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → ∀ ch s, SRC.Risks (D.set O c₁) (E.at A) db' ch s (Row.full []) ∧
      ((SRC.den (E.at A) db' ch s (Row.full [])).errs = [] →
        (∀ b ∈ (SRC.den (E.at A) db' ch s (Row.full [])).rows, b.length = x.m) ∧ S (SRC.den (E.at A) db' ch s (Row.full [])).rows))
    (ks : ∀ src, S src → KeyCols.Unique j src)
    (cells : ∀ b : Row, b.length = x.m → (x.rules (E.at A).env).source b = (2, sel b) ∧ KeyCols.key i (sel b) = KeyCols.key j b ∧
      ∀ a : Row, a.length = x.n → KeyCols.key i a = KeyCols.key j b → (x.rules (E.at A).env).both a b = (1, sel b))
    (free : ∀ a : Row, a.length = x.n → ((x.rules (E.at A).env).target a).1 = 0)
    (next : ∀ src t t' t₁ t₂, S src → Upserted i j sel (old.filter F) src t' → t.Perm (old.filter (!F ·) ++ t') →
      Closure.Steps E inv (((D.set O c₁).set A c₂).set N c₃) views rest (((db.set O t₁).set A t₂).set N t))
    (ok : (x.formed && x.mild && x.onWith i j && x.vars.isEmpty && x.ws.contains 1 && x.ws.contains 2 && ts.length == x.n && plainKey ts i) = true := by decide)
    (hAO : O ≠ A := by decide)
    (g₁ : (oldPlan T).type? D [] = some c₁ := by rfl) (g₂ : (x.actsPlan O SRC).type? (D.set O c₁) [] = some c₂ := by rfl)
    (h₁ : (views.plan q₁).push [] = oldPlan T := by rfl)
    (h₂ : (views.plan q₂).push [] = x.actsPlan O SRC := by rfl)
    (h₃ : (views.plan q₃).push [] = x.afterPlan O A := by rfl) :
    Closure.Steps E inv D views ((O, .table q₁ c₁) :: (A, .table q₂ c₂) :: (N, .table q₃ c₃) :: rest) db := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨formed, mild⟩, onk⟩, novars⟩, w1⟩, w2⟩, len⟩, plain⟩ := ok
  have w0 : x.ws.contains 0 = false := by
    have h := formed
    simp only [Shape.formed, Bool.and_eq_true] at h
    simpa using h.1.1.1.1.2
  have wid : ∀ a ∈ old, a.length = x.n := fun a ha => (typed a ha).length.trans len
  have on : ∀ src, (∀ b ∈ src, b.length = x.m) → S src → ∀ a ∈ old, ∀ b ∈ src, (x.rules (E.at A).env).on a b = true ↔ KeyCols.key i a = KeyCols.key j b ∧ F a = true :=
    fun src hl hS a ha b hb => on_inside onk plain inside (wid a ha) (typed a ha) (hl b hb) ((KeyCols.unique_iff.1 (ks src hS)).1 b hb)
  refine steps_fixed x SRC [] (fun src => (∀ b ∈ src, b.length = x.m) ∧ S src) hT wid hE hg fixed (fun _ _ => by simp [List.isEmpty_iff.1 novars])
    (fun db' h ch s => ⟨(hsrc db' h ch s).1, fun he => ⟨((hsrc db' h ch s).2 he).1, (hsrc db' h ch s).2 he⟩⟩)
    (fun src hS a ha => .inl (Rules.one_of_key (k := KeyCols.key i) (k' := KeyCols.key j) (KeyCols.unique_iff.1 (ks src hS.2)).2
      (fun a ha b hb h => ((on src hS.1 hS.2 a ha b hb).1 h).1) a ha))
    (fun src t t₁ t₂ hS ht => ?_) (by simp [formed, mild]) hAO g₁ g₂ h₁ h₂ h₃
  obtain ⟨hl, hS⟩ := hS
  have mine : ∀ a ∈ old.filter F, a ∈ old ∧ F a = true := fun a ha => List.mem_filter.1 ha
  exact next src t _ t₁ t₂ hS (Rules.upserted (fun a ha b hb => (on src hl hS a (mine a ha).1 b hb).trans (and_iff_left (mine a ha).2)) (KeyCols.unique_iff.1 (ks src hS)).2
      (fun a ha b hb h => (cells b (hl b hb)).2.2 a (wid a (mine a ha).1) h) (fun a ha => free a (wid a (mine a ha).1)) (fun b hb => (cells b (hl b hb)).1)
      (fun b hb => (cells b (hl b hb)).2.1) w0 w1 w2 (.refl _))
    (ht.trans (Rules.split F (fun a ha hF b hb => Bool.eq_false_iff.2 fun h => by simp [((on src hl hS a ha b hb).1 h).2] at hF) (fun a ha => free a (wid a ha)) w0))

/-- 題名: FLOAT64 や配列の列を持つテーブルでも、キーのほかに、テーブルの行についての条件が ON にある、更新と追加の MERGE は、書く行が保存できれば、`Merge.unique_key_fixed` と同じように進める

**`Merge.unique_key_fixed` for a table with columns of any type**, whose goal is a `Closure.StoredSteps`. The rows the MERGE writes are `(sel b).kept ts`, the rows as they are stored.

変数: `Merge.unique_key_fixed` と同じで、`typed`、`fits`、`rest₀` は `Merge.unique_key_arrays` と同じ。配列を含む列が無ければ、`fits` と `rest₀` は
`fun _ _ _ _ => Row.write_always (by decide) _` と `fun _ _ => Row.write_always (by decide) _` で済む。 -/
theorem unique_key_fixed_stored {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {q₁ q₂ q₃ : Rel} {c₁ c₂ c₃ : List SqlType}
    {rest : Closure} {db : Database} {T O A N : String} {old : Table} {x : Shape} {SRC : Rel}
    (_hx : Shape.read ((views.plan q₂).push []) ((views.plan q₃).push []) = (x, SRC)) (i j : ι) (sel : Row → Row) (F : Row → Bool) (S : Table → Prop)
    (ts : List SqlType) (hT : db T = some old) (typed : ∀ a ∈ old, a.Stored ts)
    (hE : E.Conforms D.contracts) (hg : D.Given db) (fixed : ∀ k ∈ x.fixed, (k.eval (E.at A).env [] []).errs = [])
    (inside : ∀ a : Row, a.Typed ts → ∀ b : Row, b.length = x.m → ((x.others i j).all fun p => (p.eval (E.at A).env [] (pair a b).full).is (some (.bool true))) = F a)
    (hsrc : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → ∀ ch s, SRC.Risks (D.set O c₁) (E.at A) db' ch s (Row.full []) ∧
      ((SRC.den (E.at A) db' ch s (Row.full [])).errs = [] →
        (∀ b ∈ (SRC.den (E.at A) db' ch s (Row.full [])).rows, b.length = x.m) ∧ S (SRC.den (E.at A) db' ch s (Row.full [])).rows))
    (ks : ∀ src, S src → KeyCols.Unique j src) (fits : ∀ src, S src → ∀ b ∈ src, (sel b).write ts ≠ none)
    (rest₀ : ∀ a : Row, a.length = x.n → ((x.rules (E.at A).env).target a).2.write ts ≠ none)
    (cells : ∀ b : Row, b.length = x.m → (x.rules (E.at A).env).source b = (2, sel b) ∧ KeyCols.key i (sel b) = KeyCols.key j b ∧
      ∀ a : Row, a.length = x.n → KeyCols.key i a = KeyCols.key j b → (x.rules (E.at A).env).both a b = (1, sel b))
    (free : ∀ a : Row, a.length = x.n → ((x.rules (E.at A).env).target a).1 = 0)
    (next : ∀ src t t' t₁ t₂, S src → Upserted i j (fun b => (sel b).kept ts) (old.filter F) src t' → t.Perm (old.filter (!F ·) ++ t') →
      Closure.StoredSteps E inv (((D.set O c₁).set A c₂).set N c₃) views rest (((db.set O t₁).set A t₂).set N t))
    (ok : (x.formed && x.mild && x.onWith i j && x.vars.isEmpty && x.ws.contains 1 && x.ws.contains 2 && ts.length == x.n && plainKey ts i) = true := by decide)
    (hAO : O ≠ A := by decide)
    (g₁ : (oldPlan T).type? D [] = some c₁ := by rfl) (g₂ : (x.actsPlan O SRC).type? (D.set O c₁) [] = some c₂ := by rfl)
    (e₁ : c₁ = ts ++ [.int64] := by rfl) (e₂ : c₂ = .int64 :: .int64 :: ts := by rfl) (e₃ : c₃ = ts := by rfl)
    (h₁ : (views.plan q₁).push [] = oldPlan T := by rfl)
    (h₂ : (views.plan q₂).push [] = x.actsPlan O SRC := by rfl)
    (h₃ : (views.plan q₃).push [] = x.afterPlan O A := by rfl) :
    Closure.StoredSteps E inv D views ((O, .table q₁ c₁) :: (A, .table q₂ c₂) :: (N, .table q₃ c₃) :: rest) db := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨formed, mild⟩, onk⟩, novars⟩, w1⟩, w2⟩, len⟩, plain⟩ := ok
  have w0 : x.ws.contains 0 = false := by
    have h := formed
    simp only [Shape.formed, Bool.and_eq_true] at h
    simpa using h.1.1.1.1.2
  have wid : ∀ a ∈ old, a.length = x.n := fun a ha => (typed a ha).typed.length.trans len
  have on : ∀ src, (∀ b ∈ src, b.length = x.m) → S src → ∀ a ∈ old, ∀ b ∈ src, (x.rules (E.at A).env).on a b = true ↔ KeyCols.key i a = KeyCols.key j b ∧ F a = true :=
    fun src hl hS a ha b hb => on_inside onk plain inside (wid a ha) (typed a ha).typed (hl b hb) ((KeyCols.unique_iff.1 (ks src hS)).1 b hb)
  refine steps_fixed_stored x SRC [] (fun src => (∀ b ∈ src, b.length = x.m) ∧ S src) ts hT typed hE hg fixed (fun _ _ => by simp [List.isEmpty_iff.1 novars])
    (fun db' h ch s => ⟨(hsrc db' h ch s).1, fun he => ⟨((hsrc db' h ch s).2 he).1, (hsrc db' h ch s).2 he⟩⟩)
    (fun src hS a ha => .inl (Rules.one_of_key (k := KeyCols.key i) (k' := KeyCols.key j) (KeyCols.unique_iff.1 (ks src hS.2)).2
      (fun a ha b hb h => ((on src hS.1 hS.2 a ha b hb).1 h).1) a ha))
    (fun src hS b hb hl => ⟨by rw [(cells b hl).1]; exact fits src hS.2 b hb, fun a ha wa h => by
      rw [(cells b hl).2.2 a wa ((on src hS.1 hS.2 a ha b hb).1 h).1]; exact fits src hS.2 b hb⟩) rest₀
    (fun src t t₁ t₂ hS _ _ ht => ?_) (by simp [formed, mild, len]) hAO g₁ g₂ e₁ e₂ e₃ h₁ h₂ h₃
  obtain ⟨hl, hS⟩ := hS
  have mine : ∀ a ∈ old.filter F, a ∈ old ∧ F a = true := fun a ha => List.mem_filter.1 ha
  refine next src t _ t₁ t₂ hS (Rules.upserted (M := (x.rules (E.at A).env).storing ts) (fun a ha b hb => (on src hl hS a (mine a ha).1 b hb).trans (and_iff_left (mine a ha).2))
      (KeyCols.unique_iff.1 (ks src hS)).2 (fun a ha b hb h => ?_) (fun a ha => free a (wid a (mine a ha).1)) (fun b hb => ?_)
      (fun b hb => (key_kept plain (fits src hS b hb)).trans (cells b (hl b hb)).2.1) w0 w1 w2 (.refl _))
    (ht.trans (Rules.split F (fun a ha hF b hb => Bool.eq_false_iff.2 fun h => by simp [((on src hl hS a ha b hb).1 h).2] at hF) (fun a ha => free a (wid a ha)) w0))
  · show (((x.rules (E.at A).env).both a b).1, ((x.rules (E.at A).env).both a b).2.kept ts) = _
    rw [(cells b (hl b hb)).2.2 a (wid a (mine a ha).1) h]
  · show (((x.rules (E.at A).env).source b).1, ((x.rules (E.at A).env).source b).2.kept ts) = _
    rw [(cells b (hl b hb)).1]

end Merge

end Flowtract.GoogleSql.Core
