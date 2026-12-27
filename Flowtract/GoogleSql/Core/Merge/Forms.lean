import Flowtract.GoogleSql.Core.Merge.Steps
import Flowtract.GoogleSql.Core.Keeps

/-!
# Flowtract.GoogleSql.Core.Merge.Forms — the usual updates of an incremental table

* `upsert`, `upsert_key` — MERGE on a key with UPDATE and INSERT: the row of the source replaces the row with its key (`upsert_key` also where the
  UPDATE leaves the key column out);
* `by_key` — MERGE on a key with any clauses;
* `append_step` — INSERT: the new rows are added;
* `replace` — MERGE ON FALSE: the rows of a part of the table are removed, those of the source are added (`insert_overwrite`; without a DELETE
  it is how dbt appends);
* `keyed_append`, `Merge.overwrite_keyed` — when a key stays unique without a MERGE on it.

A MERGE of another form (INSERT only or UPDATE only, on a condition) uses `Merge.steps` with `Rules.insertOnly_rows` or
`Rules.updateOnly_rows`, and `Rules.result_keyed` for its key.
-/

namespace Flowtract.GoogleSql.Core

/-! ## Keys -/

/-- 意味: SQL の `=` が TRUE になることと、同じ値であることが一致する型の、NULL でない値。FLOAT64（NaN と、0 と -0）、INTERVAL、ARRAY、STRUCT などは
含まない。 -/
def Value.plain : Value → Bool
  | some (.int _) | some (.str _) | some (.date _) | some (.timestamp _) | some (.numeric _) | some (.bignumeric _) | some (.bytes _)
  | some (.bool _) | some (.time _) | some (.datetime _) => true
  | _ => false

theorem equal?_plain {u v : Value} (hu : u.plain = true) (hv : v.plain = true) : equal? u v = some true ↔ u = v := by
  rcases u with _ | u
  · simp [Value.plain] at hu
  rcases v with _ | v
  · simp [Value.plain] at hv
  cases u <;> simp only [Value.plain, Bool.false_eq_true] at hu <;> cases v <;> simp only [Value.plain, Bool.false_eq_true] at hv <;>
    simp [equal?, equal, cmp, strict2, eqD]

/-- 意味: どの行の列 `i` にも、比べられる値があり、同じ値の行が 2 つ無いこと。 -/
def KeyedAt (i : Nat) (t : Table) : Prop := (∀ r ∈ t, ∃ v, r[i]? = some v ∧ v.plain = true) ∧ (t.map (·[i]?)).Nodup

/-- 意味: テーブル `t` の列 `ks` が、主キーになること。どの行でも値があって NULL でなく、並びとして重ならない。 -/
def KeyHolds (ks : List Nat) (t : Table) : Prop :=
  (∀ r ∈ t, ∀ k ∈ ks, ∃ v, r[k]? = some v ∧ v.plain = true) ∧ (t.map fun r => ks.map (r[·]?)).Nodup

theorem KeyedAt.perm {i : Nat} {t t' : Table} (h : KeyedAt i t) (p : t'.Perm t) : KeyedAt i t' :=
  ⟨fun r hr => h.1 r (p.mem_iff.1 hr), (p.map _).nodup_iff.2 h.2⟩

/-- `=` between two columns, both with a value for which it means the same value. -/
theorem eq_cols {env : Env} {out : Cells} {i j : Nat} {r : Row} {u v : Value} (hi : r[i]? = some u) (hj : r[j]? = some v)
    (hu : u.plain = true) (hv : v.plain = true) : ((Expr.call .eq [.col i, .col j]).eval env out r.full).val.isTrue = true ↔ u = v := by
  rw [← equal?_plain hu hv]
  simp only [Expr.eval, Expr.evalList, cellAt_full hi, cellAt_full hj, EDen.pure, EDen.call, EDen.ofRes, List.all_cons, List.all_nil,
    Bool.and_self, ↓reduceIte, List.map_cons, List.map_nil, show Fn.app env .eq [u, v] = equal [u, v] from rfl, equal?]
  cases equal [u, v] with
  | error e => simp [Value.isTrue]
  | ok x => rcases x with _ | ⟨b⟩ | _ <;> first | (cases b <;> simp [Value.isTrue]; done) | simp [Value.isTrue]

namespace Merge

theorem pair_left {a b : Row} {i : Nat} (h : i < a.length) : (pair a b)[i]? = a[i]? := by
  simp only [pair, List.append_assoc]; exact List.getElem?_append_left h

theorem pair_right {a b : Row} {j : Nat} (h : j < b.length) : (pair a b)[a.length + 2 + j]? = b[j]? := by
  rw [pair, List.getElem?_append_right (by simp), show a.length + 2 + j - (a ++ [none, tt]).length = j from by simp]
  exact List.getElem?_append_left h

/-- 意味: ON の条件が、テーブルの列 `i` とソースの列 `j` の等しさであること。どちらを左に書いてもよい。 -/
def Shape.onKey (x : Shape) (i j : Nat) : Bool :=
  match x.on with
  | .call .eq [.col a, .col b] => (a == i && b == x.n + 2 + j) || (a == x.n + 2 + j && b == i)
  | _ => false

theorem on_key {x : Shape} {env : Env} {vs : Row} {i j : Nat} (hx : x.onKey i j = true) {a b : Row} (ha : a.length = x.n)
    (ka : ∃ v, a[i]? = some v ∧ v.plain = true) (kb : ∃ v, b[j]? = some v ∧ v.plain = true) :
    (x.rules env vs).on a b = true ↔ a[i]? = b[j]? := by
  obtain ⟨u, hu, pu⟩ := ka
  obtain ⟨v, hv, pv⟩ := kb
  have h1 : (pair a b)[i]? = some u := by rw [pair_left (List.getElem?_eq_some_iff.1 hu).1, hu]
  have h2 : (pair a b)[x.n + 2 + j]? = some v := by rw [← ha, pair_right (List.getElem?_eq_some_iff.1 hv).1, hv]
  rw [hu, hv, Option.some.injEq]
  unfold Shape.onKey at hx
  split at hx
  · rename_i a' b' e
    show (x.on.eval env [] (pair a b).full).val.isTrue = true ↔ _
    rw [e]
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hx
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact eq_cols h1 h2 pu pv
    · exact (eq_cols h2 h1 pv pu).trans eq_comm
  · cases hx

/-- 題名: キーで対応づける、更新と追加の MERGE は、失敗せず、キーの同じ行をソースの行で置き換え、残りのソースの行を足す

**MERGE on one key, UPDATE and INSERT.** `cells` says what the clauses write; for a concrete statement it is computed: `each` splits the rows into
their columns, the rest is `rfl`. A row that is updated has the key of the row of the source; so an UPDATE that leaves the key column out writes the same row
as one that sets it.

述べていないこと: キーが複数の列からなる MERGE、ON に別の条件のある MERGE。これらには `Merge.steps` を使う。

変数:
* `_hx` — 生成された計画から、MERGE の条件と書く値（`x`）と、ソースの問い合わせ（`SRC`）を読んだ結果。具体的な計画では `rfl`
* `i`、`j` — キーの列の位置。`i` はテーブル、`j` はソースの列。例: 0 と 0
* `sel` — ソースの行から、テーブルに書く行を作る関数
* `hsrc` — ソースの問い合わせが失敗せず、その行について `S` が成り立つこと。`db'` は、`db` に、MERGE の途中の表 `O` を足したもの
* `S` — ソースの行について示すこと
* `next` — 残りのノードについて示すこと。`t` は MERGE の後のテーブルの行で、キーは重複しない -/
theorem upsert_key {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {q₁ q₂ q₃ : Rel} {c₁ c₂ c₃ : List SqlType}
    {rest : Closure} {db : Database} {T O A N : String} {old : Table} {x : Shape} {SRC : Rel}
    (_hx : Shape.read ((views.plan q₂).push []) ((views.plan q₃).push []) = (x, SRC)) (i j : Nat) (sel : Row → Row) (S : Table → Prop)
    (hT : db T = some old) (wid : ∀ a ∈ old, a.length = x.n)
    (hsrc : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → ∀ ch s, SRC.Risks (D.set O c₁) (E.at A) db' ch s (Row.full []) ∧
      ((SRC.den (E.at A) db' ch s (Row.full [])).errs = [] →
        (∀ b ∈ (SRC.den (E.at A) db' ch s (Row.full [])).rows, b.length = x.m) ∧ S (SRC.den (E.at A) db' ch s (Row.full [])).rows))
    (ko : KeyedAt i old) (ks : ∀ src, S src → KeyedAt j src)
    (cells : ∀ b : Row, b.length = x.m → (x.rules (E.at A).env).source b = (2, sel b) ∧ (sel b)[i]? = b[j]? ∧
      ∀ a : Row, a.length = x.n → a[i]? = b[j]? → (x.rules (E.at A).env).both a b = (1, sel b))
    (free : ∀ a : Row, a.length = x.n → ((x.rules (E.at A).env).target a).1 = 0)
    (next : ∀ src t t₁ t₂, S src → t.Perm ((old.filter fun a => !src.any fun b => decide (a[i]? = b[j]?)) ++ src.map sel) → KeyedAt i t →
      Closure.Steps E inv (((D.set O c₁).set A c₂).set N c₃) views rest (((db.set O t₁).set A t₂).set N t))
    (ok : (x.formed && x.calm && x.onKey i j && x.vars.isEmpty && x.ws.contains 1 && x.ws.contains 2) = true := by decide)
    (hAO : O ≠ A := by decide)
    (h₁ : (views.plan q₁).push [] = oldPlan T := by rfl)
    (h₂ : (views.plan q₂).push [] = x.actsPlan O SRC := by rfl)
    (h₃ : (views.plan q₃).push [] = x.afterPlan O A := by rfl) :
    Closure.Steps E inv D views ((O, .table q₁ c₁) :: (A, .table q₂ c₂) :: (N, .table q₃ c₃) :: rest) db := by
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨ok1, ok2⟩, ok3⟩, ok4⟩, w1⟩, w2⟩ := ok
  have w0 : x.ws.contains 0 = false := by
    simp only [Shape.formed, Bool.and_eq_true] at ok1
    simpa using ok1.1.1.1.1.2
  have hon : ∀ src, S src → ∀ a ∈ old, ∀ b ∈ src, (x.rules (E.at A).env).on a b = true ↔ a[i]? = b[j]? := fun src hS a ha b hb =>
    on_key ok3 (wid a ha) (ko.1 a ha) ((ks src hS).1 b hb)
  refine steps x SRC [] (fun src => (∀ b ∈ src, b.length = x.m) ∧ S src) hT wid (fun _ _ => by simp [List.isEmpty_iff.1 ok4])
    (fun db' h ch s => ⟨(hsrc db' h ch s).1, fun he => ⟨((hsrc db' h ch s).2 he).1, (hsrc db' h ch s).2 he⟩⟩)
    (fun src hS a ha => .inl (Rules.one_of_key (k := (·[i]?)) (k' := (·[j]?)) (ks src hS.2).2
      (fun a ha b hb h => (hon src hS.2 a ha b hb).1 h) a ha))
    (fun src t t₁ t₂ hS ht => ?_) (by simp [ok1, ok2]) hAO h₁ h₂ h₃
  obtain ⟨hl, hS⟩ := hS
  have rows := Rules.upsert_rows (M := x.rules (E.at A).env) (old := old) (src := src) (sel := sel)
    (fun a ha b hb h => (cells b (hl b hb)).2.2 a (wid a ha) ((hon src hS a ha b hb).1 h)) (fun a ha => free a (wid a ha)) (fun b hb => (cells b (hl b hb)).1) w0 w1 w2
    (Rules.one_of_key (k := (·[i]?)) (k' := (·[j]?)) (ks src hS).2 fun a ha b hb h => (hon src hS a ha b hb).1 h)
    (Rules.once_of_key (k := (·[i]?)) (k' := (·[j]?)) ko.2 fun a ha b hb h => (hon src hS a ha b hb).1 h)
  have e : (old.filter fun a => !src.any ((x.rules (E.at A).env).on a)) = old.filter fun a => !src.any fun b => decide (a[i]? = b[j]?) := by
    refine List.filter_congr fun a ha => congrArg _ ?_
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    exact exists_congr fun b => and_congr_right fun hb => by rw [hon src hS a ha b hb, decide_eq_true_eq]
  rw [e] at rows
  refine next src t t₁ t₂ hS (ht.trans rows) (KeyedAt.perm ⟨?_, ?_⟩ (ht.trans rows))
  · intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · exact ko.1 r (List.mem_filter.1 hr).1
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hr
      rw [(cells b (hl b hb)).2.1]; exact (ks src hS).1 b hb
  · rw [List.map_append]
    refine List.nodup_append.2 ⟨(List.filter_sublist.map _).nodup ko.2, ?_, ?_⟩
    · rw [List.map_map]
      exact (List.map_congr_left (f := (·[i]?) ∘ sel) (g := (·[j]?)) fun b hb => (cells b (hl b hb)).2.1) ▸ (ks src hS).2
    · rintro u hu v hv rfl
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hu
      obtain ⟨c, hc, h⟩ := List.mem_map.1 hv
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
      rw [(cells b (hl b hb)).2.1] at h
      have := (List.mem_filter.1 ha).2
      rw [Bool.not_eq_true', List.any_eq_false] at this
      exact this b hb (decide_eq_true h.symm)

/-- 題名: キーの列も含めて、ソースの行をそのまま書く更新と追加の MERGE について、`upsert_key` と同じこと

`upsert_key` with cells that do not ask for the key: the UPDATE writes every column from the source.

変数:
* `i`、`j` — キーの列の位置。`i` はテーブル、`j` はソースの列。例: 0 と 0
* `sel` — ソースの行から、テーブルに書く行を作る関数
* `S` — ソースの行について示すこと -/
theorem upsert {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {q₁ q₂ q₃ : Rel} {c₁ c₂ c₃ : List SqlType}
    {rest : Closure} {db : Database} {T O A N : String} {old : Table} {x : Shape} {SRC : Rel}
    (_hx : Shape.read ((views.plan q₂).push []) ((views.plan q₃).push []) = (x, SRC)) (i j : Nat) (sel : Row → Row) (S : Table → Prop)
    (hT : db T = some old) (wid : ∀ a ∈ old, a.length = x.n)
    (hsrc : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → ∀ ch s, SRC.Risks (D.set O c₁) (E.at A) db' ch s (Row.full []) ∧
      ((SRC.den (E.at A) db' ch s (Row.full [])).errs = [] →
        (∀ b ∈ (SRC.den (E.at A) db' ch s (Row.full [])).rows, b.length = x.m) ∧ S (SRC.den (E.at A) db' ch s (Row.full [])).rows))
    (ko : KeyedAt i old) (ks : ∀ src, S src → KeyedAt j src)
    (cells : ∀ b : Row, b.length = x.m → (x.rules (E.at A).env).source b = (2, sel b) ∧ (sel b)[i]? = b[j]? ∧
      ∀ a : Row, a.length = x.n → (x.rules (E.at A).env).both a b = (1, sel b))
    (free : ∀ a : Row, a.length = x.n → ((x.rules (E.at A).env).target a).1 = 0)
    (next : ∀ src t t₁ t₂, S src → t.Perm ((old.filter fun a => !src.any fun b => decide (a[i]? = b[j]?)) ++ src.map sel) → KeyedAt i t →
      Closure.Steps E inv (((D.set O c₁).set A c₂).set N c₃) views rest (((db.set O t₁).set A t₂).set N t))
    (ok : (x.formed && x.calm && x.onKey i j && x.vars.isEmpty && x.ws.contains 1 && x.ws.contains 2) = true := by decide)
    (hAO : O ≠ A := by decide)
    (h₁ : (views.plan q₁).push [] = oldPlan T := by rfl)
    (h₂ : (views.plan q₂).push [] = x.actsPlan O SRC := by rfl)
    (h₃ : (views.plan q₃).push [] = x.afterPlan O A := by rfl) :
    Closure.Steps E inv D views ((O, .table q₁ c₁) :: (A, .table q₂ c₂) :: (N, .table q₃ c₃) :: rest) db :=
  upsert_key _hx i j sel S hT wid hsrc ko ks (fun b hb => ⟨(cells b hb).1, (cells b hb).2.1, fun a ha _ => (cells b hb).2.2 a ha⟩) free next ok hAO h₁ h₂ h₃

/-- 題名: キーで対応づける MERGE は、句がどのようなものでも、ソースのキーが重複しなければ失敗せず、できるテーブルの行は規則のとおりである

**MERGE on one key, any clauses**: also one that updates or deletes only some of the matched rows, as the one of a dbt snapshot does. The rows
afterwards are `Rules.result`; `on` says which rows belong together. Where every matched row is replaced and every other one inserted,
`Merge.upsert` says more.

変数:
* `_hx` — 生成された計画から、MERGE の条件と書く値（`x`）と、ソースの問い合わせ（`SRC`）を読んだ結果。具体的な計画では `rfl`
* `i`、`j` — キーの列の位置。`i` はテーブル、`j` はソースの列。例: 3 と 8
* `S` — ソースの行について示すこと
* `ko` — テーブルのどの行のキーも、比べられる値であること。重複しないことは求めない
* `next` — 残りのノードについて示すこと。`t` は MERGE の後のテーブルの行 -/
theorem by_key {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {q₁ q₂ q₃ : Rel} {c₁ c₂ c₃ : List SqlType}
    {rest : Closure} {db : Database} {T O A N : String} {old : Table} {x : Shape} {SRC : Rel}
    (_hx : Shape.read ((views.plan q₂).push []) ((views.plan q₃).push []) = (x, SRC)) (i j : Nat) (S : Table → Prop)
    (hT : db T = some old) (wid : ∀ a ∈ old, a.length = x.n)
    (hsrc : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → ∀ ch s, SRC.Risks (D.set O c₁) (E.at A) db' ch s (Row.full []) ∧
      ((SRC.den (E.at A) db' ch s (Row.full [])).errs = [] →
        (∀ b ∈ (SRC.den (E.at A) db' ch s (Row.full [])).rows, b.length = x.m) ∧ S (SRC.den (E.at A) db' ch s (Row.full [])).rows))
    (ko : ∀ a ∈ old, ∃ v, a[i]? = some v ∧ v.plain = true) (ks : ∀ src, S src → KeyedAt j src)
    (next : ∀ src t t₁ t₂, S src → (∀ a ∈ old, ∀ b ∈ src, (x.rules (E.at A).env).on a b = true ↔ a[i]? = b[j]?) →
      t.Perm ((x.rules (E.at A).env).result old src) →
      Closure.Steps E inv (((D.set O c₁).set A c₂).set N c₃) views rest (((db.set O t₁).set A t₂).set N t))
    (ok : (x.formed && x.calm && x.onKey i j && x.vars.isEmpty) = true := by decide) (hAO : O ≠ A := by decide)
    (h₁ : (views.plan q₁).push [] = oldPlan T := by rfl)
    (h₂ : (views.plan q₂).push [] = x.actsPlan O SRC := by rfl)
    (h₃ : (views.plan q₃).push [] = x.afterPlan O A := by rfl) :
    Closure.Steps E inv D views ((O, .table q₁ c₁) :: (A, .table q₂ c₂) :: (N, .table q₃ c₃) :: rest) db := by
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨ok1, ok2⟩, ok3⟩, ok4⟩ := ok
  have hon : ∀ src, S src → ∀ a ∈ old, ∀ b ∈ src, (x.rules (E.at A).env).on a b = true ↔ a[i]? = b[j]? := fun src hS a ha b hb =>
    on_key ok3 (wid a ha) (ko a ha) ((ks src hS).1 b hb)
  exact steps x SRC [] S hT wid (fun _ _ => by simp [List.isEmpty_iff.1 ok4]) hsrc
    (fun src hS a ha => .inl (Rules.one_of_key (k := (·[i]?)) (k' := (·[j]?)) (ks src hS).2 (fun a ha b hb h => (hon src hS a ha b hb).1 h) a ha))
    (fun src t t₁ t₂ hS ht => next src t t₁ t₂ hS (hon src hS) ht) (by simp [ok1, ok2]) hAO h₁ h₂ h₃

/-- 題名: MERGE の後のどの行も、テーブルの列の数だけの値を持つ

For a node that reads the table a MERGE has made.

変数:
* `x` — 生成された計画から読んだ、MERGE の形 -/
theorem Shape.result_length {x : Shape} {env : Env} {vs : Row} {old src : Table} (hv : x.vals.length = x.n) (wid : ∀ a ∈ old, a.length = x.n) :
    ∀ r ∈ (x.rules env vs).result old src, r.length = x.n := by
  have cell : ∀ r, (x.cell env vs r).2.length = x.n := fun r => by simp [Shape.cell, rowOf, exprsOf, hv]
  have acts : ∀ a, ∀ y ∈ (x.rules env vs).acts src a, y.2.length = x.n := by
    intro a y hy
    unfold Rules.acts at hy
    split at hy
    · rw [List.mem_singleton.1 hy]; exact cell _
    · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy; exact cell _
  refine Rules.result_forall (fun a ha r hr => ?_) fun b _ r hr => ?_
  · rcases List.mem_append.1 hr with hr | hr
    · split at hr
      · rw [List.mem_singleton.1 hr]; exact wid a ha
      · cases hr
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr; exact acts a y (List.mem_filter.1 hy).1
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
    rw [List.mem_singleton.1 (List.mem_filter.1 hy).1]; exact cell _

/-! ## MERGE ON FALSE -/

/-- 意味: ON の条件が FALSE であること。テーブルの行とソースの行は、どれも対応しない。 -/
def Shape.onFalse (x : Shape) : Bool :=
  match x.on with
  | .lit _ (some (.bool false)) => true
  | _ => false

/-- 題名: ON FALSE の MERGE の後のテーブルは、DELETE の条件に合わない前からの行と、ソースのすべての行からなる

`gone` says which rows the DELETE removes; where the MERGE has none it is `fun _ => false`. `sel` is the row a clause makes of a row of the
source.

変数:
* `vs` — 句の条件が読む、スクリプトの変数の値
* `stay`、`go` — 残る行にはどの句も当てはまらず、除く行には、行を書かない句（DELETE）が当てはまること
* `next` — 残りのノードについて示すこと。`t` は MERGE の後のテーブルの行 -/
theorem replace {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {q₁ q₂ q₃ : Rel} {c₁ c₂ c₃ : List SqlType}
    {rest : Closure} {db : Database} {T O A N : String} {old : Table} {x : Shape} {SRC : Rel}
    (_hx : Shape.read ((views.plan q₂).push []) ((views.plan q₃).push []) = (x, SRC)) (vs : Row) (gone : Row → Bool) (sel : Row → Row)
    (S : Table → Prop) (hT : db T = some old) (wid : ∀ a ∈ old, a.length = x.n)
    (hv : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → x.vars.map db' = vs.map fun v => some [[v]])
    (hsrc : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → ∀ ch s, SRC.Risks (D.set O c₁) (E.at A) db' ch s (Row.full []) ∧
      ((SRC.den (E.at A) db' ch s (Row.full [])).errs = [] →
        (∀ b ∈ (SRC.den (E.at A) db' ch s (Row.full [])).rows, b.length = x.m) ∧ S (SRC.den (E.at A) db' ch s (Row.full [])).rows))
    (cells : ∀ b : Row, b.length = x.m → x.ws.contains ((x.rules (E.at A).env vs).source b).1 = true ∧ ((x.rules (E.at A).env vs).source b).2 = sel b)
    (stay : ∀ a ∈ old, gone a = false → ((x.rules (E.at A).env vs).target a).1 = 0)
    (go : ∀ a ∈ old, gone a = true → ((x.rules (E.at A).env vs).target a).1 ≠ 0 ∧ x.ws.contains ((x.rules (E.at A).env vs).target a).1 = false)
    (next : ∀ src t t₁ t₂, S src → t.Perm ((old.filter fun a => !gone a) ++ src.map sel) →
      Closure.Steps E inv (((D.set O c₁).set A c₂).set N c₃) views rest (((db.set O t₁).set A t₂).set N t))
    (ok : (x.formed && x.calm && x.onFalse) = true := by decide) (hAO : O ≠ A := by decide)
    (h₁ : (views.plan q₁).push [] = oldPlan T := by rfl)
    (h₂ : (views.plan q₂).push [] = x.actsPlan O SRC := by rfl)
    (h₃ : (views.plan q₃).push [] = x.afterPlan O A := by rfl) :
    Closure.Steps E inv D views ((O, .table q₁ c₁) :: (A, .table q₂ c₂) :: (N, .table q₃ c₃) :: rest) db := by
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨ok1, ok2⟩, ok3⟩ := ok
  have w0 : x.ws.contains 0 = false := by
    simp only [Shape.formed, Bool.and_eq_true] at ok1
    simpa using ok1.1.1.1.1.2
  have hon : ∀ a b, (x.rules (E.at A).env vs).on a b = false := fun a b => by
    show (x.on.eval _ _ _).val.isTrue = false
    unfold Shape.onFalse at ok3
    split at ok3
    · rename_i e; rw [e]; rfl
    · cases ok3
  refine steps x SRC vs (fun src => (∀ b ∈ src, b.length = x.m) ∧ S src) hT wid hv
    (fun db' h ch s => ⟨(hsrc db' h ch s).1, fun he => ⟨((hsrc db' h ch s).2 he).1, (hsrc db' h ch s).2 he⟩⟩)
    (fun src _ a _ => .inl (by rw [List.filter_eq_nil_iff.2 fun b _ => by simp [hon a b]]; exact Nat.zero_le 1))
    (fun src t t₁ t₂ hS ht => next src t t₁ t₂ hS.2 (ht.trans (.of_eq (Rules.overwrite_rows (M := x.rules (E.at A).env vs)
      (fun a _ b _ => hon a b) stay go (fun b hb => cells b (hS.1 b hb)) w0)))) (by simp [ok1, ok2]) hAO h₁ h₂ h₃

/-- 題名: 一覧にある行を入れ替える MERGE（ON FALSE）の後のテーブルにも、ソースのすべての行が在る

The same as `replace` where the rows to be deleted are those a list names, which is only known in the run (`insert_overwrite`). What the
DELETE takes is said by the rules of the statement itself. `go`: a clause for a row of the table writes no row. -/
theorem replace_listed {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {q₁ q₂ q₃ : Rel} {c₁ c₂ c₃ : List SqlType}
    {rest : Closure} {db : Database} {T O A N : String} {old : Table} {x : Shape} {SRC : Rel}
    (_hx : Shape.read ((views.plan q₂).push []) ((views.plan q₃).push []) = (x, SRC)) (vs : Row) (sel : Row → Row)
    (S : Table → Prop) (hT : db T = some old) (wid : ∀ a ∈ old, a.length = x.n)
    (hv : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → x.vars.map db' = vs.map fun v => some [[v]])
    (hsrc : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → ∀ ch s, SRC.Risks (D.set O c₁) (E.at A) db' ch s (Row.full []) ∧
      ((SRC.den (E.at A) db' ch s (Row.full [])).errs = [] →
        (∀ b ∈ (SRC.den (E.at A) db' ch s (Row.full [])).rows, b.length = x.m) ∧ S (SRC.den (E.at A) db' ch s (Row.full [])).rows))
    (cells : ∀ b : Row, b.length = x.m → x.ws.contains ((x.rules (E.at A).env vs).source b).1 = true ∧ ((x.rules (E.at A).env vs).source b).2 = sel b)
    (go : ∀ a ∈ old, x.ws.contains ((x.rules (E.at A).env vs).target a).1 = false)
    (next : ∀ src t t₁ t₂, S src → t.Perm ((old.filter fun a => decide (((x.rules (E.at A).env vs).target a).1 = 0)) ++ src.map sel) →
      Closure.Steps E inv (((D.set O c₁).set A c₂).set N c₃) views rest (((db.set O t₁).set A t₂).set N t))
    (ok : (x.formed && x.calm && x.onFalse) = true := by decide) (hAO : O ≠ A := by decide)
    (h₁ : (views.plan q₁).push [] = oldPlan T := by rfl)
    (h₂ : (views.plan q₂).push [] = x.actsPlan O SRC := by rfl)
    (h₃ : (views.plan q₃).push [] = x.afterPlan O A := by rfl) :
    Closure.Steps E inv D views ((O, .table q₁ c₁) :: (A, .table q₂ c₂) :: (N, .table q₃ c₃) :: rest) db :=
  replace _hx vs (fun a => !decide (((x.rules (E.at A).env vs).target a).1 = 0)) sel S hT wid hv hsrc cells
    (fun a _ h => by simpa using h) (fun a ha h => ⟨by simpa using h, go a ha⟩)
    (fun src t t₁ t₂ hS ht => next src t t₁ t₂ hS (by simpa only [Bool.not_not] using ht)) ok hAO h₁ h₂ h₃

/-- 題名: 行を除く句（DELETE）だけがテーブルの行に当てはまる MERGE では、テーブルの行を書く句は無い

What `replace_listed` asks as `go`, for the statement the tools send: clause 1 deletes the rows for which `c` is TRUE. `h` is `rfl`.

変数:
* `c` — DELETE の条件 -/
theorem deletes {x : Shape} {env : Env} {vs a : Row} {c e₀ e₂ : Expr} (ha : a.length = x.n)
    (h : x.act = .ite (.col (x.n + 1)) (.ite (.col (x.n + x.m + 2)) e₀ (.ite c (num 1) (num 0))) e₂ := by rfl)
    (h1 : (x.ws.contains 0 || x.ws.contains 1) = false := by decide) : x.ws.contains ((x.rules env vs).target a).1 = false := by
  obtain ⟨w0, w1⟩ := Bool.or_eq_false_iff.1 h1
  have g1 : (half x.m a ++ vs)[x.n + 1]? = some tt := by simp [half, ← ha, List.append_assoc]
  have g2 : (half x.m a ++ vs)[x.n + x.m + 2]? = some none := by
    rw [half, List.append_assoc, List.getElem?_append_right (by simp [ha]), List.getElem?_append_left (by simp [nulls, ha])]
    simp [nulls, ha]
  have pick : ∀ d : EDen, intOf (EDen.ite d (.pure (some (.int 1))) (.pure (some (.int 0)))).val = 1 ∨
      intOf (EDen.ite d (.pure (some (.int 1))) (.pure (some (.int 0)))).val = 0 := by
    intro d; unfold EDen.ite; (repeat' split) <;> first | exact .inl rfl | exact .inr rfl
  have key : ((x.rules env vs).target a).1 = 1 ∨ ((x.rules env vs).target a).1 = 0 := by
    show intOf ((x.act.eval env [] (half x.m a ++ vs).full).val) = 1 ∨ intOf ((x.act.eval env [] (half x.m a ++ vs).full).val) = 0
    rw [h]
    simp only [Expr.eval, cellAt_full g1, cellAt_full g2, num]
    exact pick _
  rcases key with e | e <;> rw [e] <;> assumption

/-! ## INSERT -/

/-- 題名: INSERT の後のテーブルは、前の行に、追加した問い合わせの行を足したものである

The rows that are there before stay as they are. `B` is the query whose rows are inserted. -/
theorem append_step {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {q : Rel} {c : List SqlType} {rest : Closure}
    {db : Database} {T N : String} {old : Table} (B : Rel) (S : Table → Prop) (hT : db T = some old)
    (hB : ∀ ch s, B.Risks D (E.at N) db ch s (Row.full []) ∧ ((B.den (E.at N) db ch s (Row.full [])).errs = [] →
      S (B.den (E.at N) db ch s (Row.full [])).rows))
    (next : ∀ new t, S new → t.Perm (old ++ new) → Closure.Steps E inv (D.set N c) views rest (db.set N t))
    (hp : (views.plan q).push [] = .union (.scan T) B := by rfl) :
    Closure.Steps E inv D views ((N, .table q c) :: rest) db := by
  refine Closure.Steps.table (.union (.scan T) B) (fun ch => ⟨⟨trivial, (hB _ _).1⟩, fun he t ht => ?_⟩) hp
  obtain ⟨-, h2, h3⟩ := Rel.union_rows (o := []) he
  rw [h3] at ht
  exact next _ t ((hB _ _).2 h2) (ht.symm.trans ((Rel.scan_rows hT).append_right _))

end Merge

/-- 題名: 追加の後もキーが重複しないのは、足す行のキーどうしが重複せず、前からある行のキーとも重ならないときである -/
theorem keyed_append {β : Type} {k : Row → β} {old new : Table} (ho : (old.map k).Nodup) (hn : (new.map k).Nodup)
    (apart : ∀ a ∈ old, ∀ b ∈ new, k a ≠ k b) : ((old ++ new).map k).Nodup := by
  rw [List.map_append]
  refine List.nodup_append.2 ⟨ho, hn, ?_⟩
  rintro x hx y hy rfl
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  obtain ⟨b, hb, e⟩ := List.mem_map.1 hy
  exact apart a ha b hb e.symm

end Flowtract.GoogleSql.Core
