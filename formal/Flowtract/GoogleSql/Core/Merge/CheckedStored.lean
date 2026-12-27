import Flowtract.GoogleSql.Core.Merge.Checked
import Flowtract.GoogleSql.Core.Merge.UniqueStored

/-!
# Flowtract.GoogleSql.Core.Merge.CheckedStored — tables with limits on their columns whose rows storing changes

`Closure.Steps.checked`, `Merge.steps_checked` and `Merge.unique_key_checked` for a table that has a FLOAT64 or ARRAY column too, whose goal is a `Closure.StoredSteps`.
The check reads the rows as they are written, before they are stored.
-/

namespace Flowtract.GoogleSql.Core

/-- 題名: FLOAT64 や配列の列を持つテーブルでも、列の制約を検査して作る 2 つのノードは、問い合わせが失敗せず、その行がどれも制約に反せず、保存できれば失敗しない

**`Closure.Steps.checked` for a table with columns of any type**: the table holds `Row.kept` of the rows of the query.

変数: `Closure.Steps.checked` と同じ。違うのは次のとおり。
* `hq` — 2 つ目に、結果の行が保存できることが加わる。配列を含む列が無ければ、`Row.write_always (by decide) _` で済む
* `next` — `t` は、問い合わせの結果の行 `rows` を保存した形（`Row.kept`）の並べ替え -/
theorem Closure.StoredSteps.checked {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {N₀ N₁ : String} {q₀ q₁ q : Rel} {c₀ c₁ : List SqlType}
    {rest : Closure} {db : Database} {n : Nat} {bad : Expr} {m : String} {cs cs₀ : List Expr}
    (_hc : (match (views.plan q₁).push [] with | .union _ c => c.readCheck | c => c.readCheck) = (n, bad, m, q, cs)) (S : Table → Prop)
    (hq : ∀ db' : Database, (∀ k, k ≠ N₀ → db' k = db k) → ∀ ch s, q.Risks (D.set N₀ c₀) (E.at N₁) db' ch s (Row.full []) ∧
      (∀ r ∈ (q.den (E.at N₁) db' ch s (Row.full [])).rows, r.length = n ∧ (bad.eval (E.at N₁).env [] r.full).val = some (.bool false) ∧ r.write c₁ ≠ none) ∧
      ((q.den (E.at N₁) db' ch s (Row.full [])).errs = [] → S (q.den (E.at N₁) db' ch s (Row.full [])).rows))
    (next : ∀ rows t, S rows → (rows.map (·.kept c₁)).Perm t → Closure.StoredSteps E inv ((D.set N₀ c₀).set N₁ c₁) views rest ((db.set N₀ []).set N₁ t))
    (h₀ : (views.plan q₀).push [] = .filter (.conn false [.lit .bool (some (.bool false))]) (.project cs₀ (.values [] [[]])) := by rfl)
    (h₁ : (views.plan q₁).push [] = .union (.scan N₀) (Rel.checked n bad m (List.range n) q cs) := by rfl)
    (ok : (Expr.allLit cs && Expr.allLit cs₀ && bad.static) = true := by decide) :
    Closure.StoredSteps E inv D views ((N₀, .table q₀ c₀) :: (N₁, .table q₁ c₁) :: rest) db := by
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨hl, hl₀⟩, hb⟩ := ok
  refine Closure.StoredSteps.table (.filter (.conn false [.lit .bool (some (.bool false))]) (.project cs₀ (.values [] [[]])))
    (fun ch => ⟨Rel.none_risks hl₀, fun _ => ?_⟩) h₀
  rw [(Rel.settled_step hl₀).1]
  refine ⟨nofun, fun t₀ h => ?_⟩
  obtain rfl := h.symm.eq_nil
  have same : ∀ k, k ≠ N₀ → db.set N₀ [] k = db k := fun k hk => by simp [Database.set, hk]
  refine Closure.StoredSteps.table (.union (.scan N₀) (Rel.checked n bad m (List.range n) q cs)) (fun ch => ?_) h₁
  obtain ⟨risk, rows⟩ := Rel.checked_union (N₁ := N₁) hl hb (hq _ same _ _).1 fun r hr => ⟨((hq _ same _ _).2.1 r hr).1, ((hq _ same _ _).2.1 r hr).2.1⟩
  refine ⟨risk, fun he => ?_⟩
  obtain ⟨h4, h5⟩ := rows he
  rw [h5]
  refine ⟨fun r hr => ((hq _ same _ _).2.1 r hr).2.2, fun t ht => next _ t ((hq _ same _ _).2.2 h4) ?_⟩
  rwa [filterMap_of (g := (·.kept c₁)) fun r hr => Row.write_kept_of ((hq _ same _ _).2.1 r hr).2.2] at ht

namespace Merge

/-- 題名: FLOAT64 や配列の列を持ち、列に制約のあるテーブルへの MERGE も、句の書く行がどれも制約に反せず、保存できれば、`Merge.steps_stored` と同じように進める

**`Merge.steps_checked` for a table whose rows storing changes.** The usual MERGE on one key is `Merge.unique_key_checked_arrays`.

述べていないこと: 失敗しうる式を含む MERGE（`Shape.calm` が偽になる）。`Merge.steps_fixed_checked_stored` を使う。

変数: `Merge.steps_stored` と同じで、`bad`、`limits` は `Merge.steps_checked` の `bad`、`fits` と同じ。 -/
theorem steps_checked_stored {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {q₁ q₂ q₃ : Rel} {c₁ c₂ c₃ : List SqlType}
    {rest : Closure} {db : Database} {T O A N : String} {old : Table} (x : Shape) (SRC : Rel) (bad : Expr) (m : String) (cs : List Expr) (vs : Row) (S : Table → Prop)
    (ts : List SqlType) (hT : db T = some old) (typed : ∀ a ∈ old, a.Stored ts)
    (hv : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → x.vars.map db' = vs.map fun v => some [[v]])
    (hsrc : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → ∀ ch s, SRC.Risks (D.set O c₁) (E.at A) db' ch s (Row.full []) ∧
      ((SRC.den (E.at A) db' ch s (Row.full [])).errs = [] → S (SRC.den (E.at A) db' ch s (Row.full [])).rows))
    (limits : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → ∀ ch s, (∀ b ∈ (SRC.den (E.at A) db' ch s (Row.full [])).rows, b.length = x.m) ∧
      ∀ r, (x.rules (E.at A).env vs).Writes old (SRC.den (E.at A) db' ch s (Row.full [])).rows r →
        ∀ i k, (bad.eval (E.at A).env [] (line (i, k, r)).full).val = some (.bool false))
    (one : ∀ src, S src → (x.rules (E.at A).env vs).Single old src)
    (fits : ∀ src, S src → ∀ b ∈ src, b.length = x.m → ((x.rules (E.at A).env vs).source b).2.write ts ≠ none ∧
      ∀ a ∈ old, a.length = x.n → (x.rules (E.at A).env vs).on a b = true → ((x.rules (E.at A).env vs).both a b).2.write ts ≠ none)
    (rest₀ : ∀ a : Row, a.length = x.n → ((x.rules (E.at A).env vs).target a).2.write ts ≠ none)
    (next : ∀ src t t₁ t₂, S src → (∀ b ∈ src, b.length = x.m) → (∀ a ∈ old, a.length = x.n) → t.Perm (((x.rules (E.at A).env vs).storing ts).result old src) →
      Closure.StoredSteps E inv (((D.set O c₁).set A c₂).set N c₃) views rest (((db.set O t₁).set A t₂).set N t))
    (ok : (x.formed && x.calm && ts.length == x.n && (bad.static && Expr.allLit cs)) = true := by decide) (hAO : O ≠ A := by decide)
    (e₁ : c₁ = ts ++ [.int64] := by rfl) (e₂ : c₂ = .int64 :: .int64 :: ts := by rfl) (e₃ : c₃ = ts := by rfl)
    (h₁ : (views.plan q₁).push [] = oldPlan T := by rfl)
    (h₂ : (views.plan q₂).push [] = x.checkedPlan O SRC bad m cs := by rfl)
    (h₃ : (views.plan q₃).push [] = x.afterPlan O A := by rfl) :
    Closure.StoredSteps E inv D views ((O, .table q₁ c₁) :: (A, .table q₂ c₂) :: (N, .table q₃ c₃) :: rest) db := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨ok1, ok2⟩, len⟩, hb, hl⟩ := ok
  have same : ∀ (t : Table) m, m ≠ O → db.set O t m = db m := fun t m hm => by simp [Database.set, hm]
  exact stored_of x SRC vs S ts hT typed hv
    (checked_pairs hT (fun a ha => (typed a ha).typed.length.trans len) hv (fun t _ _ _ => acts_risks ok2 (hv _ (same t)) fun ch s => (hsrc _ (same t) ch s).1) limits ok1 hb hl)
    (fun db' h ch s he => ⟨(limits db' h ch s).1, (hsrc db' h ch s).2 he⟩) one fits rest₀ next ok1 len hAO e₁ e₂ e₃ h₁ h₂ h₃

/-- 題名: FLOAT64 や配列の列を持ち、列に制約のあるテーブルへの、失敗しうる式が列を読まない MERGE も、その式が失敗しなければ、`Merge.steps_checked_stored` と同じように進める

**`Merge.steps_fixed_checked` for a table whose rows storing changes.**

変数: `Merge.steps_checked_stored` と `Merge.steps_fixed` と同じ。 -/
theorem steps_fixed_checked_stored {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {q₁ q₂ q₃ : Rel} {c₁ c₂ c₃ c₄ : List SqlType}
    {rest : Closure} {db : Database} {T O A N : String} {old : Table} (x : Shape) (SRC : Rel) (bad : Expr) (m : String) (cs : List Expr) (vs : Row) (S : Table → Prop)
    (ts : List SqlType) (hT : db T = some old) (typed : ∀ a ∈ old, a.Stored ts)
    (hE : E.Conforms D.contracts) (hg : D.Given db) (fixed : ∀ k ∈ x.fixed, (k.eval (E.at A).env [] []).errs = [])
    (hv : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → x.vars.map db' = vs.map fun v => some [[v]])
    (hsrc : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → ∀ ch s, SRC.Risks (D.set O c₁) (E.at A) db' ch s (Row.full []) ∧
      ((SRC.den (E.at A) db' ch s (Row.full [])).errs = [] → S (SRC.den (E.at A) db' ch s (Row.full [])).rows))
    (limits : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → ∀ ch s, (∀ b ∈ (SRC.den (E.at A) db' ch s (Row.full [])).rows, b.length = x.m) ∧
      ∀ r, (x.rules (E.at A).env vs).Writes old (SRC.den (E.at A) db' ch s (Row.full [])).rows r →
        ∀ i k, (bad.eval (E.at A).env [] (line (i, k, r)).full).val = some (.bool false))
    (one : ∀ src, S src → (x.rules (E.at A).env vs).Single old src)
    (fits : ∀ src, S src → ∀ b ∈ src, b.length = x.m → ((x.rules (E.at A).env vs).source b).2.write ts ≠ none ∧
      ∀ a ∈ old, a.length = x.n → (x.rules (E.at A).env vs).on a b = true → ((x.rules (E.at A).env vs).both a b).2.write ts ≠ none)
    (rest₀ : ∀ a : Row, a.length = x.n → ((x.rules (E.at A).env vs).target a).2.write ts ≠ none)
    (next : ∀ src t t₁ t₂, S src → (∀ b ∈ src, b.length = x.m) → (∀ a ∈ old, a.length = x.n) → t.Perm (((x.rules (E.at A).env vs).storing ts).result old src) →
      Closure.StoredSteps E inv (((D.set O c₁).set A c₂).set N c₃) views rest (((db.set O t₁).set A t₂).set N t))
    (ok : (x.formed && x.mild && ts.length == x.n && (bad.static && Expr.allLit cs)) = true := by decide) (hAO : O ≠ A := by decide)
    (g₁ : (oldPlan T).type? D [] = some c₁ := by rfl) (g₂ : (x.actsPlan O SRC).type? (D.set O c₁) [] = some c₄ := by rfl)
    (e₁ : c₁ = ts ++ [.int64] := by rfl) (e₂ : c₂ = .int64 :: .int64 :: ts := by rfl) (e₃ : c₃ = ts := by rfl)
    (h₁ : (views.plan q₁).push [] = oldPlan T := by rfl)
    (h₂ : (views.plan q₂).push [] = x.checkedPlan O SRC bad m cs := by rfl)
    (h₃ : (views.plan q₃).push [] = x.afterPlan O A := by rfl) :
    Closure.StoredSteps E inv D views ((O, .table q₁ c₁) :: (A, .table q₂ c₂) :: (N, .table q₃ c₃) :: rest) db := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨ok1, ok2⟩, len⟩, hb, hl⟩ := ok
  have same : ∀ (t : Table) m, m ≠ O → db.set O t m = db m := fun t m hm => by simp [Database.set, hm]
  exact stored_of x SRC vs S ts hT typed hv
    (checked_pairs hT (fun a ha => (typed a ha).typed.length.trans len) hv (fun t own _ _ => acts_risks_typed x SRC vs hE hg fixed ok2 g₁ g₂ (hv _ (same t)) (fun ch s => (hsrc _ (same t) ch s).1) own) limits ok1 hb hl)
    (fun db' h ch s he => ⟨(limits db' h ch s).1, (hsrc db' h ch s).2 he⟩) one fits rest₀ next ok1 len hAO e₁ e₂ e₃ h₁ h₂ h₃

/-- 題名: FLOAT64 や配列の列を持ち、列に制約のあるテーブルへの、1 つの列のキーで対応づける更新と追加の MERGE は、ソースのキーが NULL でなく重複せず、書く行が制約に反せず、保存できれば失敗しない

**`Merge.unique_key_checked` for a table with columns of any type**: a dbt incremental model with `unique_key` and an enforced contract that has a FLOAT64 or ARRAY column.
Nothing is asked about the rows before the MERGE.

変数: `Merge.unique_key_checked` と同じで、`typed`、`fits`、`rest₀` は `Merge.unique_key_arrays` と同じ。配列を含む列が無ければ、`fits` と `rest₀` は
`fun _ _ _ _ => Row.write_always (by decide) _` と `fun _ _ => Row.write_always (by decide) _` で済む。 -/
theorem unique_key_checked_arrays {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {q₁ q₂ q₃ : Rel} {c₁ c₂ c₃ : List SqlType}
    {rest : Closure} {db : Database} {T O A N : String} {old : Table} {x : Shape} {SRC : Rel} {bad : Expr} {m : String} {cs : List Expr}
    (_hx : Shape.readChecked ((views.plan q₂).push []) ((views.plan q₃).push []) = (x, SRC, bad, m, cs)) (i j : Nat) (sel : Row → Row) (S : Table → Prop)
    (ts : List SqlType) (hT : db T = some old) (typed : ∀ a ∈ old, a.Stored ts)
    (hsrc : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → ∀ ch s, SRC.Risks (D.set O c₁) (E.at A) db' ch s (Row.full []) ∧
      (∀ b ∈ (SRC.den (E.at A) db' ch s (Row.full [])).rows, b.length = x.m ∧ (∃ v, b[j]? = some v ∧ v.plain = true) ∧
        ∀ p k, (bad.eval (E.at A).env [] (line (p, k, sel b)).full).val = some (.bool false)) ∧
      ((SRC.den (E.at A) db' ch s (Row.full [])).errs = [] → S (SRC.den (E.at A) db' ch s (Row.full [])).rows))
    (ks : ∀ src, S src → KeyedAt j src) (fits : ∀ src, S src → ∀ b ∈ src, (sel b).write ts ≠ none)
    (rest₀ : ∀ a : Row, a.length = x.n → ((x.rules (E.at A).env).target a).2.write ts ≠ none)
    (cells : ∀ b : Row, b.length = x.m → (x.rules (E.at A).env).source b = (2, sel b) ∧ (sel b)[i]? = b[j]? ∧
      ∀ a : Row, a.length = x.n → a[i]? = b[j]? → (x.rules (E.at A).env).both a b = (1, sel b))
    (free : ∀ a : Row, a.length = x.n → ((x.rules (E.at A).env).target a).1 = 0)
    (next : ∀ src t t₁ t₂, S src → Upserted i j (fun b => (sel b).kept ts) old src t →
      Closure.StoredSteps E inv (((D.set O c₁).set A c₂).set N c₃) views rest (((db.set O t₁).set A t₂).set N t))
    (ok : (x.formed && x.onUnique i j && x.vars.isEmpty && x.ws.contains 1 && x.ws.contains 2 && ts.length == x.n &&
      (ts[i]?).any SqlType.plain && (x.calm && bad.static && Expr.allLit cs)) = true := by decide)
    (hAO : O ≠ A := by decide)
    (e₁ : c₁ = ts ++ [.int64] := by rfl) (e₂ : c₂ = .int64 :: .int64 :: ts := by rfl) (e₃ : c₃ = ts := by rfl)
    (h₁ : (views.plan q₁).push [] = oldPlan T := by rfl)
    (h₂ : (views.plan q₂).push [] = x.checkedPlan O SRC bad m cs := by rfl)
    (h₃ : (views.plan q₃).push [] = x.afterPlan O A := by rfl) :
    Closure.StoredSteps E inv D views ((O, .table q₁ c₁) :: (A, .table q₂ c₂) :: (N, .table q₃ c₃) :: rest) db := by
  obtain ⟨shape, more⟩ := (Bool.and_eq_true ..).mp ok
  obtain ⟨more, hl⟩ := (Bool.and_eq_true ..).mp more
  obtain ⟨calm, hb⟩ := (Bool.and_eq_true ..).mp more
  have all := shape
  simp only [Bool.and_eq_true, beq_iff_eq] at all
  obtain ⟨⟨⟨⟨⟨⟨formed, uniq⟩, novars⟩, -⟩, -⟩, len⟩, key⟩ := all
  have w0 : x.ws.contains 0 = false := by
    have h := formed
    simp only [Shape.formed, Bool.and_eq_true] at h
    simpa using h.1.1.1.1.2
  have wid : ∀ a ∈ old, a.length = x.n := fun a ha => (typed a ha).typed.length.trans len
  obtain ⟨k, hk, plain⟩ : ∃ k, ts[i]? = some k ∧ k.plain = true := by
    cases hk : ts[i]? with
    | none => simp [hk] at key
    | some k => exact ⟨k, rfl, by simpa [hk] using key⟩
  have on : ∀ a ∈ old, ∀ b : Row, (∃ v, b[j]? = some v ∧ v.plain = true) → ((x.rules (E.at A).env).on a b = true ↔ a[i]? = b[j]?) := fun a ha b kb =>
    on_unique uniq (wid a ha) (let ⟨v, hv, ht⟩ := (typed a ha).typed.get hk; ⟨v, hv, Value.plain_of_type plain ht⟩) kb
  refine key_arrays i j sel S ts hT typed (checked_pairs (vs := []) hT wid (fun _ _ => by simp [List.isEmpty_iff.1 novars])
      (fun t _ _ _ => acts_risks (vs := []) calm (by simp [List.isEmpty_iff.1 novars]) fun ch s => (hsrc _ (fun m hm => by simp [Database.set, hm]) ch s).1)
      (fun db' h ch s => ⟨fun b hb => ((hsrc db' h ch s).2.1 b hb).1, fun r hr => ?_⟩) formed hb hl)
    (fun db' h ch s he => ⟨fun b hb => ((hsrc db' h ch s).2.1 b hb).1, (hsrc db' h ch s).2.2 he⟩) ks fits rest₀ cells free next shape hAO e₁ e₂ e₃ h₁ h₂ h₃
  obtain ⟨b, hb, rfl⟩ := writes_sel wid on (fun b hb => ((hsrc db' h ch s).2.1 b hb).1) (fun b hb => ((hsrc db' h ch s).2.1 b hb).2.1) cells free w0 hr
  exact ((hsrc db' h ch s).2.1 b hb).2.2

end Merge

end Flowtract.GoogleSql.Core
