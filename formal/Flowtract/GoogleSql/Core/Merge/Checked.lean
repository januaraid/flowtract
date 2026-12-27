import Flowtract.GoogleSql.Core.Checked
import Flowtract.GoogleSql.Core.Merge.UniqueKey

/-!
# Flowtract.GoogleSql.Core.Merge.Checked — a MERGE into a table with limits on its columns

Where a column is declared with NOT NULL, a length or a precision, the second node of the MERGE checks the rows its clauses write (`Rel.checked`): the usual case is a
dbt incremental model with an enforced contract. `Merge.steps_checked` is `Merge.steps` for such a MERGE, `Merge.unique_key_checked` is `Merge.unique_key`. What is
new to show is that no row a clause writes breaks a limit. The rows that stay in the table are not checked, and nothing is asked about them.
-/

namespace Flowtract.GoogleSql.Core.Merge

/-- 意味: 規則 `M` の句が書く行。対応する組、相手の無いテーブルの行、相手の無いソースの行のどれかについて、行を書く句が当てはまり、その句が書くのが `r` であること。 -/
def Rules.Writes (M : Rules) (old src : Table) (r : Row) : Prop :=
  (∃ a ∈ old, ∃ b ∈ src, M.on a b = true ∧ M.writes (M.both a b).1 = true ∧ r = (M.both a b).2) ∨
    (∃ a ∈ old, M.writes (M.target a).1 = true ∧ r = (M.target a).2) ∨ ∃ b ∈ src, M.writes (M.source b).1 = true ∧ r = (M.source b).2

theorem lines_writes {M : Rules} {L : List (Row × Int)} {src old : Table} (hp : ∀ y ∈ L, y.1 ∈ old) :
    ∀ y ∈ lines M L src, M.writes y.2.1 = true → M.Writes old src y.2.2 := by
  intro y hy hw
  rcases List.mem_append.1 hy with hy | hy
  · obtain ⟨a, ha, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    unfold Rules.acts at hz
    split at hz
    · obtain rfl := List.mem_singleton.1 hz; exact .inr (.inl ⟨_, hp a ha, hw, rfl⟩)
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz
      obtain ⟨hb, h⟩ := List.mem_filter.1 hb
      exact .inl ⟨_, hp a ha, b, hb, h, hw, rfl⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    exact .inr (.inr ⟨b, (List.mem_filter.1 hb).1, hw, rfl⟩)

/-- 意味: MERGE の 2 番目の問い合わせに付く検査の式。行を書く句の行についてだけ、`bad` を計算する。 -/
def Shape.badE (x : Shape) (bad : Expr) : Expr := .ite (writesE x.ws) bad no

/-- 意味: 検査を付けた、組ごとの行番号、句の番号、句の書く値（`Shape.actsPlan`）。 -/
abbrev Shape.checkedPlan (x : Shape) (O : String) (SRC : Rel) (bad : Expr) (m : String) (cs : List Expr) : Rel :=
  Rel.checked (x.n + 2) (x.badE bad) m (List.range (x.n + 2)) (x.actsPlan O SRC) cs

/-- 意味: 列に制約のあるテーブルへの MERGE の 2 番目と 3 番目の問い合わせから読み取った、形、ソースの問い合わせ、制約に反することを表す式、エラーの文、列ごとの NULL。
読み取ったものが問い合わせと一致することは、`Merge.steps_checked` の仮定が求める。 -/
def Shape.readChecked (q₂ q₃ : Rel) : Shape × Rel × Expr × String × List Expr :=
  let (_, b, m, q, cs) := q₂.readCheck
  let (x, SRC) := Shape.read q q₃
  (x, SRC, match b with | .ite _ bad _ => bad | b => b, m, cs)

theorem badE_val {x : Shape} {bad : Expr} {env : Env} {y : Option Int × Int × Row}
    (h : x.ws.contains y.2.1 = true → (bad.eval env [] (line y).full).val = some (.bool false)) :
    ((x.badE bad).eval env [] (line y).full).val = some (.bool false) := by
  have e : (writesE x.ws).eval env [] (line y).full = ⟨some (.bool (x.ws.contains y.2.1)), true, []⟩ := by simpa using writes_val x.ws (y := y) (l := [])
  rw [Shape.badE, Expr.eval, e]
  cases hc : x.ws.contains y.2.1 with
  | true => simpa [EDen.ite, Value.isTrue, Value.isBoolish] using h hc
  | false => rfl

/-- The query of the pairs with its check, for `steps_of` and `stored_of`: it does not fail on the numbered rows and gives the pairs. -/
theorem checked_pairs {E : RunWorld} {D : Decls} {c₁ : List SqlType} {db : Database} {T O A : String} {old : Table} {x : Shape} {SRC : Rel} {bad : Expr} {m : String}
    {cs : List Expr} {vs : Row} (hT : db T = some old) (wid : ∀ a ∈ old, a.length = x.n)
    (hv : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → x.vars.map db' = vs.map fun v => some [[v]])
    (risks : ∀ t, (∃ ch s, ((oldPlan T).den (E.at O) db ch s (Row.full [])).errs = [] ∧ t.Perm ((oldPlan T).den (E.at O) db ch s (Row.full [])).rows) →
      ∀ ch s, (x.actsPlan O SRC).Risks (D.set O c₁) (E.at A) (db.set O t) ch s (Row.full []))
    (fits : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → ∀ ch s, (∀ b ∈ (SRC.den (E.at A) db' ch s (Row.full [])).rows, b.length = x.m) ∧
      ∀ r, (x.rules (E.at A).env vs).Writes old (SRC.den (E.at A) db' ch s (Row.full [])).rows r →
        ∀ i k, (bad.eval (E.at A).env [] (line (i, k, r)).full).val = some (.bool false))
    (ok1 : x.formed = true) (hb : bad.static = true) (hl : Expr.allLit cs = true) (t : Table) (ch : Choice)
    (ht : ∃ ch s, ((oldPlan T).den (E.at O) db ch s (Row.full [])).errs = [] ∧ t.Perm ((oldPlan T).den (E.at O) db ch s (Row.full [])).rows) :
    (x.checkedPlan O SRC bad m cs).Risks (D.set O c₁) (E.at A) (db.set O t) ch (.top A) (Row.full []) ∧
      (((x.checkedPlan O SRC bad m cs).den (E.at A) (db.set O t) ch (.top A) (Row.full [])).errs = [] →
        ∃ ch' s', ((x.actsPlan O SRC).den (E.at A) (db.set O t) ch' s' (Row.full [])).errs = [] ∧
          ((x.checkedPlan O SRC bad m cs).den (E.at A) (db.set O t) ch (.top A) (Row.full [])).rows = ((x.actsPlan O SRC).den (E.at A) (db.set O t) ch' s' (Row.full [])).rows) := by
  have same : ∀ (t : Table) m, m ≠ O → db.set O t m = db m := fun t m hm => by simp [Database.set, hm]
  have hb' : (x.badE bad).static = true := by simp only [Shape.badE, Expr.static, writesE_static, hb]; rfl
  -- the numbered rows
  have risk := risks t ht
  obtain ⟨ch₁, s₁, he, ht⟩ := ht
  obtain ⟨L₀, hL₀, -, r₁⟩ := old_rows (o := []) hT he
  rw [r₁] at ht
  obtain ⟨L, hL, rfl⟩ := perm_map_inv ht.symm L₀ rfl
  replace hL := (hL.map (·.1)).trans hL₀
  have hO : (db.set O (L.map numbered)) O = some (L.map numbered) := by simp [Database.set]
  have widL : ∀ y ∈ L, y.1.length = x.n := fun y hy => wid _ (hL.mem_iff.1 (List.mem_map_of_mem hy))
  have good : ∀ ch s, ∀ r ∈ ((x.actsPlan O SRC).den (E.at A) (db.set O (L.map numbered)) ch s (Row.full [])).rows,
      r.length = x.n + 2 ∧ ((x.badE bad).eval (E.at A).env (Row.full []) r.full).val = some (.bool false) := by
    intro ch s r hr
    obtain ⟨ch', s', L', hL', -, e⟩ := acts_rows (vs := vs) ok1 hO (hv _ (same _)) widL (Rel.project_mem_ok (o := []) hr)
    obtain ⟨wS, fit⟩ := fits _ (same (L.map numbered)) ch' s'
    rw [e wS] at hr
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
    refine ⟨by simp [line, Shape.rules_width ok1 y hy], badE_val fun hw => ?_⟩
    exact fit _ (lines_writes (fun z hz => hL.mem_iff.1 (List.mem_map_of_mem (hL'.mem_iff.1 hz))) y hy hw) _ _
  refine ⟨Rel.checked_risks (o := []) hl hb' (risk _ _) (good _ _), fun he => ?_⟩
  obtain ⟨h4, h5⟩ := Rel.checked_rows (o := []) hl (fun r hr => (good _ _ r hr).1) (fun i hi => List.mem_range.1 hi) he
  refine ⟨_, _, h4, ?_⟩
  rw [h5, List.map_congr_left (g := id) fun r hr => by rw [← (good _ _ r hr).1]; exact range_getD, List.map_id]

/-- 題名: 列に制約のあるテーブルへの MERGE の 3 つのノードは、句の書く行がどれも制約に反しなければ、`Merge.steps` と同じように進める

**`Merge.steps` for a table with NOT NULL or another limit on its columns.** The clauses may be any. For the usual MERGE on a key `Merge.unique_key_checked` asks for less.

述べていないこと: 失敗しうる式を含む MERGE（`Shape.calm` が偽になる。例: `incremental_predicates` の `DATE_SUB(CURRENT_DATE(), INTERVAL 7 DAY)`）と、FLOAT64 や
配列の列を持つテーブル。前者には `Merge.steps_fixed_checked`、後者には `Merge.steps_checked_stored` を使う。

変数: `Merge.steps` と同じ。違うのは次のとおり。
* `fits` — ソースの行が `m` 列で、句が書く行（`Rules.Writes`）のどれについても、検査の式 `bad` が FALSE であること。`bad` が読む列の位置は、0 が行番号 `i`、1 が句の
  番号 `k`、2 からがテーブルの列である。ソースにエラーが無いことを仮定せずに示す -/
theorem steps_checked {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {q₁ q₂ q₃ : Rel} {c₁ c₂ c₃ : List SqlType}
    {rest : Closure} {db : Database} {T O A N : String} {old : Table} (x : Shape) (SRC : Rel) (bad : Expr) (m : String) (cs : List Expr) (vs : Row) (S : Table → Prop)
    (hT : db T = some old) (wid : ∀ a ∈ old, a.length = x.n)
    (hv : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → x.vars.map db' = vs.map fun v => some [[v]])
    (hsrc : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → ∀ ch s, SRC.Risks (D.set O c₁) (E.at A) db' ch s (Row.full []) ∧
      ((SRC.den (E.at A) db' ch s (Row.full [])).errs = [] → S (SRC.den (E.at A) db' ch s (Row.full [])).rows))
    (fits : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → ∀ ch s, (∀ b ∈ (SRC.den (E.at A) db' ch s (Row.full [])).rows, b.length = x.m) ∧
      ∀ r, (x.rules (E.at A).env vs).Writes old (SRC.den (E.at A) db' ch s (Row.full [])).rows r →
        ∀ i k, (bad.eval (E.at A).env [] (line (i, k, r)).full).val = some (.bool false))
    (one : ∀ src, (∀ b ∈ src, b.length = x.m) → S src → (x.rules (E.at A).env vs).Single old src)
    (next : ∀ src t t₁ t₂, (∀ b ∈ src, b.length = x.m) → S src → t.Perm ((x.rules (E.at A).env vs).result old src) →
      Closure.Steps E inv (((D.set O c₁).set A c₂).set N c₃) views rest (((db.set O t₁).set A t₂).set N t))
    (ok : (x.formed && x.calm && bad.static && Expr.allLit cs) = true := by decide) (hAO : O ≠ A := by decide)
    (h₁ : (views.plan q₁).push [] = oldPlan T := by rfl)
    (h₂ : (views.plan q₂).push [] = x.checkedPlan O SRC bad m cs := by rfl)
    (h₃ : (views.plan q₃).push [] = x.afterPlan O A := by rfl) :
    Closure.Steps E inv D views ((O, .table q₁ c₁) :: (A, .table q₂ c₂) :: (N, .table q₃ c₃) :: rest) db := by
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨ok1, ok2⟩, hb⟩, hl⟩ := ok
  have same : ∀ (t : Table) m, m ≠ O → db.set O t m = db m := fun t m hm => by simp [Database.set, hm]
  exact steps_of x SRC vs (fun src => (∀ b ∈ src, b.length = x.m) ∧ S src) hT wid hv (checked_pairs hT wid hv (fun t _ ch s => acts_risks ok2 (hv _ (same t)) fun ch s => (hsrc _ (same t) ch s).1) fits ok1 hb hl)
    (fun t ch s he => ⟨(fits _ (same t) ch s).1, (fits _ (same t) ch s).1, (hsrc _ (same t) ch s).2 he⟩) (fun src h => one src h.1 h.2)
    (fun src t t₁ t₂ h => next src t t₁ t₂ h.1 h.2) ok1 hAO h₁ h₂ h₃

/-- 題名: 列に制約のあるテーブルへの、失敗しうる式が列を読まない MERGE は、その式が失敗しなければ、`Merge.steps_checked` と同じように進める

**`Merge.steps_fixed` for a table with NOT NULL or another limit on its columns**: a dbt incremental model with an enforced contract and `incremental_predicates` such as
`d >= DATE_SUB(CURRENT_DATE(), INTERVAL 7 DAY)`.

述べていないこと: `Merge.steps_fixed` と同じ。FLOAT64 や配列の列を持つテーブルには `Merge.steps_fixed_checked_stored` を使う。

変数: `Merge.steps_fixed` と `Merge.steps_checked` と同じ。 -/
theorem steps_fixed_checked {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {q₁ q₂ q₃ : Rel} {c₁ c₂ c₃ c₄ : List SqlType}
    {rest : Closure} {db : Database} {T O A N : String} {old : Table} (x : Shape) (SRC : Rel) (bad : Expr) (m : String) (cs : List Expr) (vs : Row) (S : Table → Prop)
    (hT : db T = some old) (wid : ∀ a ∈ old, a.length = x.n)
    (hE : E.Conforms D.contracts) (hg : D.Given db) (fixed : ∀ k ∈ x.fixed, (k.eval (E.at A).env [] []).errs = [])
    (hv : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → x.vars.map db' = vs.map fun v => some [[v]])
    (hsrc : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → ∀ ch s, SRC.Risks (D.set O c₁) (E.at A) db' ch s (Row.full []) ∧
      ((SRC.den (E.at A) db' ch s (Row.full [])).errs = [] → S (SRC.den (E.at A) db' ch s (Row.full [])).rows))
    (fits : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → ∀ ch s, (∀ b ∈ (SRC.den (E.at A) db' ch s (Row.full [])).rows, b.length = x.m) ∧
      ∀ r, (x.rules (E.at A).env vs).Writes old (SRC.den (E.at A) db' ch s (Row.full [])).rows r →
        ∀ i k, (bad.eval (E.at A).env [] (line (i, k, r)).full).val = some (.bool false))
    (one : ∀ src, (∀ b ∈ src, b.length = x.m) → S src → (x.rules (E.at A).env vs).Single old src)
    (next : ∀ src t t₁ t₂, (∀ b ∈ src, b.length = x.m) → S src → t.Perm ((x.rules (E.at A).env vs).result old src) →
      Closure.Steps E inv (((D.set O c₁).set A c₂).set N c₃) views rest (((db.set O t₁).set A t₂).set N t))
    (ok : (x.formed && x.mild && bad.static && Expr.allLit cs) = true := by decide) (hAO : O ≠ A := by decide)
    (g₁ : (oldPlan T).type? D [] = some c₁ := by rfl) (g₂ : (x.actsPlan O SRC).type? (D.set O c₁) [] = some c₄ := by rfl)
    (h₁ : (views.plan q₁).push [] = oldPlan T := by rfl)
    (h₂ : (views.plan q₂).push [] = x.checkedPlan O SRC bad m cs := by rfl)
    (h₃ : (views.plan q₃).push [] = x.afterPlan O A := by rfl) :
    Closure.Steps E inv D views ((O, .table q₁ c₁) :: (A, .table q₂ c₂) :: (N, .table q₃ c₃) :: rest) db := by
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨ok1, ok2⟩, hb⟩, hl⟩ := ok
  have same : ∀ (t : Table) m, m ≠ O → db.set O t m = db m := fun t m hm => by simp [Database.set, hm]
  exact steps_of x SRC vs (fun src => (∀ b ∈ src, b.length = x.m) ∧ S src) hT wid hv (checked_pairs hT wid hv (fun t own _ _ => acts_risks_typed x SRC vs hE hg fixed ok2 g₁ g₂ (hv _ (same t)) (fun ch s => (hsrc _ (same t) ch s).1) own) fits ok1 hb hl)
    (fun t ch s he => ⟨(fits _ (same t) ch s).1, (fits _ (same t) ch s).1, (hsrc _ (same t) ch s).2 he⟩) (fun src h => one src h.1 h.2)
    (fun src t t₁ t₂ h => next src t t₁ t₂ h.1 h.2) ok1 hAO h₁ h₂ h₃

variable {ι κ : Type} [KeyCols ι κ]

/-- What a clause of an UPDATE and INSERT on a key writes is `sel b` for a row `b` of the source. -/
theorem writes_sel {x : Shape} {env : Env} {i j : ι} {sel : Row → Row} {old src : Table} {r : Row} (wid : ∀ a ∈ old, a.length = x.n)
    (on : ∀ a ∈ old, ∀ b : Row, KeyCols.Here j b → ((x.rules env).on a b = true ↔ KeyCols.key i a = KeyCols.key j b))
    (wS : ∀ b ∈ src, b.length = x.m) (keys : ∀ b ∈ src, KeyCols.Here j b)
    (cells : ∀ b : Row, b.length = x.m → (x.rules env).source b = (2, sel b) ∧ KeyCols.key i (sel b) = KeyCols.key j b ∧
      ∀ a : Row, a.length = x.n → KeyCols.key i a = KeyCols.key j b → (x.rules env).both a b = (1, sel b))
    (free : ∀ a : Row, a.length = x.n → ((x.rules env).target a).1 = 0) (w0 : x.ws.contains 0 = false) (hr : (x.rules env).Writes old src r) : ∃ b ∈ src, r = sel b := by
  rcases hr with ⟨a, ha, b, hb, h1, -, rfl⟩ | ⟨a, ha, h1, -⟩ | ⟨b, hb, -, rfl⟩
  · exact ⟨b, hb, by rw [(cells b (wS b hb)).2.2 a (wid a ha) ((on a ha b (keys b hb)).1 h1)]⟩
  · rw [free a (wid a ha)] at h1; exact absurd (w0.symm.trans h1) nofun
  · exact ⟨b, hb, by rw [(cells b (wS b hb)).1]⟩

variable [DecidableEq κ]

/-- 題名: 列に制約のあるテーブルへの、キーで対応づける更新と追加の MERGE は、ソースのキーのどの列も NULL でなく、キーが重複せず、書く行が制約に反しなければ失敗しない

**`Merge.unique_key` for a table with NOT NULL or another limit on its columns**: a dbt incremental model with `unique_key` and an enforced contract. Nothing is asked about
the rows before the MERGE.

述べていないこと: 別の条件が ON にある MERGE（dbt が `require_partition_filter` のあるテーブルについて ON に加える、いつも TRUE の `c IS NULL OR c IS NOT NULL` は除く。これがあっても使える）と、
一部の列だけを更新する MERGE。これらには `Merge.steps_checked` を使う。
失敗しうる式を含む MERGE には `Merge.steps_fixed_checked` を、FLOAT64 や配列の列を持つテーブルには `Merge.unique_key_checked_arrays` を使う。

変数: `Merge.unique_key` と同じ。違うのは次のとおり。
* `_hx` — 計画から読み取った、MERGE の条件と書く値、ソースの問い合わせ、検査（`Shape.readChecked`）。具体的な計画では `rfl`
* `hsrc` — 順に、ソースの問い合わせに残る危険が無いこと。ソースの行が `m` 列で、キーのどの列も NULL でなく、その行から書く行 `sel b` について検査の式 `bad` が FALSE であること。
  エラーが無ければ `S` が成り立つこと。2 つ目は、エラーが無いことを仮定せずに示す。`bad` が読む列の位置は、0 が行番号 `p`、1 が句の番号 `k`、2 からがテーブルの列である。
  NOT NULL だけなら、`b` を列に分けて `rfl` で済む -/
theorem unique_key_checked {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {q₁ q₂ q₃ : Rel} {c₁ c₂ c₃ : List SqlType}
    {rest : Closure} {db : Database} {T O A N : String} {old : Table} {x : Shape} {SRC : Rel} {bad : Expr} {m : String} {cs : List Expr}
    (_hx : Shape.readChecked ((views.plan q₂).push []) ((views.plan q₃).push []) = (x, SRC, bad, m, cs)) (i j : ι) (sel : Row → Row) (S : Table → Prop)
    (ts : List SqlType) (hT : db T = some old) (typed : ∀ a ∈ old, a.Typed ts)
    (hsrc : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → ∀ ch s, SRC.Risks (D.set O c₁) (E.at A) db' ch s (Row.full []) ∧
      (∀ b ∈ (SRC.den (E.at A) db' ch s (Row.full [])).rows, b.length = x.m ∧ KeyCols.Here j b ∧
        ∀ p k, (bad.eval (E.at A).env [] (line (p, k, sel b)).full).val = some (.bool false)) ∧
      ((SRC.den (E.at A) db' ch s (Row.full [])).errs = [] → S (SRC.den (E.at A) db' ch s (Row.full [])).rows))
    (ks : ∀ src, S src → KeyCols.Unique j src)
    (cells : ∀ b : Row, b.length = x.m → (x.rules (E.at A).env).source b = (2, sel b) ∧ KeyCols.key i (sel b) = KeyCols.key j b ∧
      ∀ a : Row, a.length = x.n → KeyCols.key i a = KeyCols.key j b → (x.rules (E.at A).env).both a b = (1, sel b))
    (free : ∀ a : Row, a.length = x.n → ((x.rules (E.at A).env).target a).1 = 0)
    (next : ∀ src t t₁ t₂, S src → Upserted i j sel old src t →
      Closure.Steps E inv (((D.set O c₁).set A c₂).set N c₃) views rest (((db.set O t₁).set A t₂).set N t))
    (ok : (x.formed && x.calm && x.onUnique i j && x.vars.isEmpty && x.ws.contains 1 && x.ws.contains 2 && ts.length == x.n &&
      plainKey ts i && (bad.static && Expr.allLit cs)) = true := by decide)
    (hAO : O ≠ A := by decide)
    (h₁ : (views.plan q₁).push [] = oldPlan T := by rfl)
    (h₂ : (views.plan q₂).push [] = x.checkedPlan O SRC bad m cs := by rfl)
    (h₃ : (views.plan q₃).push [] = x.afterPlan O A := by rfl) :
    Closure.Steps E inv D views ((O, .table q₁ c₁) :: (A, .table q₂ c₂) :: (N, .table q₃ c₃) :: rest) db := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ok1, ok2⟩, ok3⟩, ok4⟩, w1⟩, w2⟩, hn⟩, hp⟩, hb, hl⟩ := ok
  have w0 : x.ws.contains 0 = false := by
    simp only [Shape.formed, Bool.and_eq_true] at ok1
    simpa using ok1.1.1.1.1.2
  have wid : ∀ a ∈ old, a.length = x.n := fun a ha => (typed a ha).length.trans hn
  have on : ∀ a ∈ old, ∀ b : Row, KeyCols.Here j b → ((x.rules (E.at A).env).on a b = true ↔ KeyCols.key i a = KeyCols.key j b) := fun a ha b kb =>
    on_unique ok3 hp (wid a ha) (typed a ha) kb
  have hon : ∀ src, S src → ∀ a ∈ old, ∀ b ∈ src, (x.rules (E.at A).env).on a b = true ↔ KeyCols.key i a = KeyCols.key j b := fun src hS a ha b hb => on a ha b ((KeyCols.unique_iff.1 (ks src hS)).1 b hb)
  refine steps_checked x SRC bad m cs [] S hT wid (fun _ _ => by simp [List.isEmpty_iff.1 ok4])
    (fun db' h ch s => ⟨(hsrc db' h ch s).1, (hsrc db' h ch s).2.2⟩)
    (fun db' h ch s => ⟨fun b hb => ((hsrc db' h ch s).2.1 b hb).1, fun r hr => ?_⟩)
    (fun src _ hS a ha => .inl (Rules.one_of_key (k := (KeyCols.key i)) (k' := (KeyCols.key j)) (KeyCols.unique_iff.1 (ks src hS)).2 (fun a ha b hb h => (hon src hS a ha b hb).1 h) a ha))
    (fun src t t₁ t₂ hl hS ht => next src t t₁ t₂ hS (Rules.upserted (hon src hS) (KeyCols.unique_iff.1 (ks src hS)).2 (fun a ha b hb h => (cells b (hl b hb)).2.2 a (wid a ha) h)
      (fun a ha => free a (wid a ha)) (fun b hb => (cells b (hl b hb)).1) (fun b hb => (cells b (hl b hb)).2.1) w0 w1 w2 ht))
    (by simp [ok1, ok2, hb, hl]) hAO h₁ h₂ h₃
  obtain ⟨b, hb, rfl⟩ := writes_sel wid on (fun b hb => ((hsrc db' h ch s).2.1 b hb).1) (fun b hb => ((hsrc db' h ch s).2.1 b hb).2.1) cells free w0 hr
  exact ((hsrc db' h ch s).2.1 b hb).2.2

end Flowtract.GoogleSql.Core.Merge
