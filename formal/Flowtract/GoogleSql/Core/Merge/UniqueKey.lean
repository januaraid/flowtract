import Flowtract.GoogleSql.Core.Merge.Variable

/-!
# Flowtract.GoogleSql.Core.Merge.UniqueKey — MERGE on a key, whatever the keys of the table are

`Merge.upsert` asks for a table whose keys are there and unique. Normal execution does not need that, and a requirement about single rows
does not either. `Merge.unique_key` asks for the types of the table only and hands over what holds in any case (`Merge.Upserted`), with what the
unique keys add as implications.

The key is one column (`0`) or a list of columns (`[0, 2]`): `KeyCols`.

It also takes the ON that is written for a dbt model whose `unique_key` is a string: `(flowtract_nulls_match AND both keys are NULL) OR the keys
are equal`. Where the keys of the source are not NULL, the first part is never TRUE, so the variable decides nothing.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: キーの列の指定。1 つの列なら位置（例: `0`）、複数の列なら位置の一覧（例: `[0, 2]`）を書く。

* `cols` — 列の位置の一覧。
* `key` — 行 `r` のキーの値。1 つの列なら `r[i]?`、一覧なら、その並び。
* `Here` — 行のキーの列のどれにも値があり、NULL でないこと。
* `Unique` — テーブルのどの行も `Here` で、キーが重複しないこと。1 つの列なら `KeyedAt`、一覧なら `KeyHolds`。 -/
class KeyCols (ι : Type) (κ : outParam Type) where
  cols : ι → List Nat
  key : ι → Row → κ
  Here : ι → Row → Prop
  Unique : ι → Table → Prop
  key_eq {i j : ι} {r s : Row} : key i r = key j s ↔ (cols i).map (r[·]?) = (cols j).map (s[·]?)
  here_iff {i : ι} {r : Row} : Here i r ↔ ∀ c ∈ cols i, ∃ v, r[c]? = some v ∧ v.plain = true
  unique_iff {i : ι} {t : Table} : Unique i t ↔ (∀ r ∈ t, Here i r) ∧ (t.map (key i)).Nodup

@[reducible] instance KeyCols.one : KeyCols Nat (Option Value) where
  cols i := [i]
  key i r := r[i]?
  Here i r := ∃ v, r[i]? = some v ∧ v.plain = true
  Unique := KeyedAt
  key_eq := by simp
  here_iff := by simp
  unique_iff := .rfl

@[reducible] instance KeyCols.many : KeyCols (List Nat) (List (Option Value)) where
  cols is := is
  key is r := is.map (r[·]?)
  Here is r := ∀ c ∈ is, ∃ v, r[c]? = some v ∧ v.plain = true
  Unique := KeyHolds
  key_eq := .rfl
  here_iff := .rfl
  unique_iff := .rfl

/-- 意味: NULL でないどの値も `Value.plain` である型。`=` が TRUE になることと、同じ値であることが一致する。 -/
def SqlType.plain : SqlType → Bool
  | .int64 | .string | .date | .timestamp | .numeric | .bignumeric | .bytes | .bool | .time | .datetime => true
  | _ => false

theorem Value.plain_of_type {v : Value} {t : SqlType} (ht : t.plain = true) (h : v.HasType t) : v = none ∨ v.plain = true := by
  rcases v with _ | d
  · exact .inl rfl
  · have := h d rfl
    cases t <;> simp only [SqlType.plain, Bool.false_eq_true] at ht <;> cases d <;> simp_all [Datum.HasType, Value.plain]

/-- `=` between two columns, of which the first can be NULL. -/
theorem eq_cols_null {env : Env} {out : Cells} {i j : Nat} {r : Row} {u v : Value} (hi : r[i]? = some u) (hj : r[j]? = some v)
    (hu : u = none ∨ u.plain = true) (hv : v.plain = true) :
    (((Expr.call .eq [.col i, .col j]).eval env out r.full).val.isTrue = true ↔ u = v) ∧
      (((Expr.call .eq [.col j, .col i]).eval env out r.full).val.isTrue = true ↔ u = v) := by
  rcases hu with rfl | hu
  · have : (none : Value) ≠ v := by rintro rfl; simp [Value.plain] at hv
    rcases v with _ | d
    · exact absurd rfl this
    · simp [Expr.eval, Expr.evalList, cellAt_full hi, cellAt_full hj, EDen.pure, EDen.call, EDen.ofRes, Fn.app, cmp, strict2, Value.isTrue]
  · exact ⟨eq_cols hi hj hu hv, (eq_cols hj hi hv hu).trans eq_comm⟩

/-- Where one of the operands of an AND is FALSE, an OR with one more operand is that operand. -/
theorem or_false_left {env : Env} {o c : Cells} {ps : List Expr} {p e : Expr} (hp : p ∈ ps) (h : p.eval env o c = .pure (some (.bool false)))
    (he : (e.eval env o c).val.isTrue = true → (e.eval env o c).ok = true) :
    ((Expr.conn true [.conn false ps, e]).eval env o c).val.isTrue = (e.eval env o c).val.isTrue := by
  have h1 : (Expr.evalList env o c ps).any (·.is (some (.bool false))) = true := by
    rw [Expr.evalList_eq, List.any_map]
    exact List.any_eq_true.2 ⟨p, hp, by simp [h, EDen.is, EDen.pure]⟩
  have h2 : ((Expr.conn false ps).eval env o c).ok = true ∧ ((Expr.conn false ps).eval env o c).val = some (.bool false) := by
    rw [Expr.eval]; unfold EDen.conn; simp [h1]
  rw [Expr.eval, Expr.evalList, Expr.evalList, Expr.evalList]
  generalize (Expr.conn false ps).eval env o c = d at h2
  generalize e.eval env o c = x at he ⊢
  obtain ⟨dv, dok, derrs⟩ := d
  obtain ⟨v, ok, errs⟩ := x
  obtain ⟨rfl, rfl⟩ := h2
  rcases v with _ | v
  · cases ok <;> cases errs <;> simp [EDen.conn, EDen.is, Value.isTrue]
  cases v with
  | bool b =>
    cases b
    · cases ok <;> cases errs <;> simp [EDen.conn, EDen.is, Value.isTrue]
    · have : ok = true := he rfl
      subst this; simp [EDen.conn, EDen.is, Value.isTrue]
  | _ => cases ok <;> cases errs <;> simp [EDen.conn, EDen.is, Value.isTrue]

namespace Merge

/-- 意味: 式が、組の列 `a` と `b` の等しさであること。どちらを左に書いてもよい。 -/
def isEq (a b : Nat) : Expr → Bool
  | .call .eq [.col c, .col d] => (c == a && d == b) || (c == b && d == a)
  | _ => false

/-- 意味: 式が、組の列 `a` と `b` の等しさであるか、それと「列 `b` が NULL であることを条件の 1 つとする AND」とを OR で結んだものであること。
後のほうは、`unique_key` を文字列で書いた dbt のモデルの形で、NULL どうしのキーを等しいとみなすかどうかを表す。 -/
def joins (a b : Nat) (e : Expr) : Bool :=
  isEq a b e ||
    match e with
    | .conn true [.conn false ps, e] => isEq a b e && ps.any fun p => match p with
      | .call .isNull [.col c] => c == b
      | _ => false
    | _ => false

/-- 意味: 式が、テーブルの列（位置が `n` より前）についての `c IS NULL OR c IS NOT NULL` であること。いつも TRUE である。`require_partition_filter` のある表で、dbt が ON に加える。 -/
def idle (n : Nat) : Expr → Bool
  | .conn true [.call .isNull [.col c], .call .not [.call .isNull [.col d]]] => c == d && decide (c < n)
  | _ => false

/-- 意味: AND で結ばれた条件の一覧。AND でなければ、その式だけ。 -/
def parts : Expr → List Expr
  | .conn false ps => ps
  | e => [e]

/-- 意味: ON の AND で結ばれた条件のうち、キーの列の等しさ（`joins`）でも、いつも TRUE の条件（`idle`）でもないもの。例: 日付の条件。 -/
def Shape.others {ι κ : Type} [KeyCols ι κ] (x : Shape) (i j : ι) : List Expr :=
  (parts x.on).filter fun p => !(idle x.n p || ((KeyCols.cols i).zip (KeyCols.cols j)).any fun k => joins k.1 (x.n + 2 + k.2) p)

/-- 意味: ON の条件が、キーのどの列についても、テーブルの列 `i` とソースの列 `j` が等しいこと（`joins`）を AND で結んだものであること。順は問わない。
別の条件（`Shape.others`）が加わっていてもよい。 -/
def Shape.onWith {ι κ : Type} [KeyCols ι κ] (x : Shape) (i j : ι) : Bool :=
  (KeyCols.cols i).length == (KeyCols.cols j).length &&
    (((KeyCols.cols i).zip (KeyCols.cols j)).all fun k => (parts x.on).any (joins k.1 (x.n + 2 + k.2))) &&
    ((x.others i j).isEmpty || match x.on with | .conn false _ => true | _ => false)

/-- 意味: ON の条件が、キーの等しさと、いつも TRUE の条件だけからなること。 -/
def Shape.onUnique {ι κ : Type} [KeyCols ι κ] (x : Shape) (i j : ι) : Bool := x.onWith i j && (x.others i j).isEmpty

/-- 意味: キーの列がどれも、`=` が TRUE になることと同じ値であることが一致する型（`SqlType.plain`）を持つこと。 -/
def plainKey {ι κ : Type} [KeyCols ι κ] (ts : List SqlType) (i : ι) : Bool := (KeyCols.cols i).all fun c => (ts[c]?).any SqlType.plain

private theorem isEq_iff {env : Env} {out : Cells} {e : Expr} {i j : Nat} (h : isEq i j e = true) {r : Row} {u v : Value} (hi : r[i]? = some u)
    (hj : r[j]? = some v) (hu : u = none ∨ u.plain = true) (hv : v.plain = true) :
    ((e.eval env out r.full).val.isTrue = true ↔ u = v) ∧ ((e.eval env out r.full).val.isTrue = true → (e.eval env out r.full).ok = true) := by
  unfold isEq at h
  split at h
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨?_, ?_⟩
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (eq_cols_null hi hj hu hv).1
      · exact (eq_cols_null hi hj hu hv).2
    · rw [Expr.eval, EDen.call]
      unfold EDen.ofRes
      split
      · split <;> simp [Value.isTrue]
      · simp [Value.isTrue]
  · cases h

/-- An AND or OR whose value is TRUE has been evaluated. -/
theorem conn_ok {b : Bool} {ds : List EDen} (h : (EDen.conn b ds).val.isTrue = true) : (EDen.conn b ds).ok = true := by
  unfold EDen.conn at h ⊢
  dsimp only at h ⊢
  split at h <;> rename_i h1
  · simp [h1]
  split at h <;> rename_i h2
  · simp [Value.isTrue] at h
  split at h <;> rename_i h3
  · simp [Value.isTrue] at h
  split at h <;> rename_i h4
  · simp [h1, h2, h3, h4]
  · simp [Value.isTrue] at h

/-- An AND is TRUE exactly when every operand is. -/
theorem and_true {ds : List EDen} : (EDen.conn false ds).val.isTrue = true ↔ ∀ d ∈ ds, d.is (some (.bool true)) = true := by
  constructor
  · intro h
    unfold EDen.conn at h
    dsimp only at h
    split at h
    · simp [Value.isTrue] at h
    split at h
    · simp [Value.isTrue] at h
    split at h
    · simp [Value.isTrue] at h
    split at h <;> rename_i h4
    · exact List.all_eq_true.1 h4
    · simp [Value.isTrue] at h
  · intro h
    have val : ∀ d ∈ ds, d.ok = true ∧ d.val = some (.bool true) := fun d hd => by simpa [EDen.is] using h d hd
    have h1 : ds.any (·.is (some (.bool false))) = false := List.any_eq_false.2 fun d hd => by simp [EDen.is, val d hd]
    have h2 : ds.any (fun d => !d.ok && d.errs.isEmpty) = false := List.any_eq_false.2 fun d hd => by simp [val d hd]
    have h3 : ds.any (·.is none) = false := List.any_eq_false.2 fun d hd => by simp [EDen.is, val d hd]
    have h4 : ds.all (·.is (some (.bool !false))) = true := List.all_eq_true.2 h
    unfold EDen.conn
    dsimp only; rw [h1, h2, h3, h4]; rfl

theorem is_true {d : EDen} (h : d.val.isTrue = true → d.ok = true) : d.is (some (.bool true)) = true ↔ d.val.isTrue = true := by
  obtain ⟨v, ok, errs⟩ := d
  rcases v with _ | v
  · simp [EDen.is, Value.isTrue]
  · cases v <;> simp [EDen.is, Value.isTrue] at h ⊢
    rename_i b; cases b <;> simp_all

/-- One column of the key, where that of the source is not NULL. -/
theorem joins_iff {env : Env} {e : Expr} {i j : Nat} (h : joins i j e = true) {r : Row} {u v : Value} (hi : r[i]? = some u) (hj : r[j]? = some v)
    (hu : u = none ∨ u.plain = true) (hv : v.plain = true) : (e.eval env [] r.full).is (some (.bool true)) = true ↔ u = v := by
  unfold joins at h
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · have := isEq_iff (env := env) (out := []) h hi hj hu hv
    exact (is_true this.2).trans this.1
  · split at h
    · rename_i ps e
      rw [Bool.and_eq_true] at h
      obtain ⟨p, hp, hn⟩ := List.any_eq_true.1 h.2
      have hs := isEq_iff (env := env) (out := []) h.1 hi hj hu hv
      have hf : p.eval env [] r.full = .pure (some (.bool false)) := by
        split at hn
        · obtain rfl := beq_iff_eq.1 hn
          rcases v with _ | d
          · simp [Value.plain] at hv
          · simp [Expr.eval, Expr.evalList, cellAt_full hj, EDen.pure, EDen.call, EDen.ofRes, Fn.app]
        · cases hn
      refine (is_true fun ht => ?_).trans (or_false_left hp hf hs.2 ▸ hs.1)
      rw [Expr.eval] at ht ⊢; exact conn_ok ht
    · cases h

theorem idle_true {env : Env} {e : Expr} {n : Nat} (h : idle n e = true) {r : Row} (hr : n ≤ r.length) : (e.eval env [] r.full).is (some (.bool true)) = true := by
  unfold idle at h
  split at h
  · rename_i c d
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    have hc : r[c]? = some r[c] := List.getElem?_eq_getElem (by omega)
    generalize r[c] = v at hc
    cases v <;> simp [Expr.eval, Expr.evalList, cellAt_full hc, EDen.pure, EDen.call, EDen.ofRes, Fn.app, EDen.conn, EDen.is, Value.isBoolish, strict1]
  · cases h

theorem joins_ok {env : Env} {e : Expr} {i j : Nat} (h : joins i j e = true) {c : Cells} (ht : (e.eval env [] c).val.isTrue = true) : (e.eval env [] c).ok = true := by
  cases e with
  | conn b ds => simp only [Expr.eval] at ht ⊢; exact conn_ok ht
  | call f as =>
    simp only [Expr.eval, EDen.call, EDen.ofRes] at ht ⊢
    split at ht <;> rename_i all
    · split at ht
      · simp only [all, ↓reduceIte]
      · simp [Value.isTrue] at ht
    · simp [Value.isTrue] at ht
  | _ => simp [joins, isEq] at h

theorem parts_true {env : Env} {e : Expr} {r : Row}
    (h : (∃ ps, e = .conn false ps) ∨ ∀ p ∈ parts e, (p.eval env [] r.full).val.isTrue = true → (p.eval env [] r.full).ok = true) :
    (e.eval env [] r.full).val.isTrue = true ↔ ∀ p ∈ parts e, (p.eval env [] r.full).is (some (.bool true)) = true := by
  revert h
  unfold parts
  split
  · intro _; rw [Expr.eval, and_true, Expr.evalList_eq]; simp
  · rename_i ne
    intro h
    rcases h with ⟨ps, rfl⟩ | h
    · exact absurd rfl (ne ps)
    · simp only [List.mem_singleton, forall_eq] at h ⊢; exact (is_true h).symm

/-- **Which rows belong together**, where the key of the source is not NULL: those with the same key for which the other conditions are TRUE. -/
theorem on_with {ι κ : Type} [KeyCols ι κ] {x : Shape} {env : Env} {vs : Row} {i j : ι} {ts : List SqlType} (hx : x.onWith i j = true) (plain : plainKey ts i = true)
    {a b : Row} (ha : a.length = x.n) (ta : a.Typed ts) (kb : KeyCols.Here j b) : (x.rules env vs).on a b = true ↔
      KeyCols.key i a = KeyCols.key j b ∧ ∀ p ∈ x.others i j, (p.eval env [] (pair a b).full).is (some (.bool true)) = true := by
  rw [KeyCols.key_eq]
  replace kb := KeyCols.here_iff.1 kb
  unfold Shape.onWith at hx
  unfold Shape.others at hx ⊢
  unfold plainKey at plain
  generalize KeyCols.cols i = is at hx plain ⊢
  generalize KeyCols.cols j = js at hx kb ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at hx
  obtain ⟨⟨len, all⟩, only⟩ := hx
  have sort : ∀ p ∈ parts x.on, (idle x.n p || (is.zip js).any fun k => joins k.1 (x.n + 2 + k.2) p) = true ∨
      p ∈ (parts x.on).filter fun p => !(idle x.n p || (is.zip js).any fun k => joins k.1 (x.n + 2 + k.2) p) := fun p hp => by
    cases h : idle x.n p || (is.zip js).any fun k => joins k.1 (x.n + 2 + k.2) p with
    | true => exact .inl rfl
    | false => exact .inr (List.mem_filter.2 ⟨hp, by rw [h]; rfl⟩)
  have col : ∀ k ∈ is.zip js, ∀ p, joins k.1 (x.n + 2 + k.2) p = true → ((p.eval env [] (pair a b).full).is (some (.bool true)) = true ↔ a[k.1]? = b[k.2]?) := by
    intro k hk p hp
    obtain ⟨t, ht, pt⟩ : ∃ t, ts[k.1]? = some t ∧ t.plain = true := by
      have := List.all_eq_true.1 plain k.1 (List.of_mem_zip hk).1
      cases e : ts[k.1]? with
      | none => simp [e] at this
      | some t => exact ⟨t, rfl, by simpa [e] using this⟩
    obtain ⟨u, hu, tu⟩ := ta.get ht
    obtain ⟨v, hv, pv⟩ := kb k.2 (List.of_mem_zip hk).2
    have h1 : (pair a b)[k.1]? = some u := by rw [pair_left (List.getElem?_eq_some_iff.1 hu).1, hu]
    have h2 : (pair a b)[x.n + 2 + k.2]? = some v := by rw [← ha, pair_right (List.getElem?_eq_some_iff.1 hv).1, hv]
    rw [hu, hv, Option.some.injEq]
    exact joins_iff hp h1 h2 (Value.plain_of_type pt tu) pv
  have on := parts_true (env := env) (e := x.on) (r := pair a b) (by
    rcases Bool.or_eq_true _ _ ▸ only with none | conn
    · refine .inr fun p hp => ?_
      rcases sort p hp with h | h
      · rcases Bool.or_eq_true _ _ ▸ h with hi | hi
        · have := idle_true (env := env) hi (r := pair a b) (by simp [pair]; omega)
          simp only [EDen.is, Bool.and_eq_true] at this; exact fun _ => this.1
        · obtain ⟨k, -, hj⟩ := List.any_eq_true.1 hi
          exact joins_ok hj
      · rw [List.isEmpty_iff.1 none] at h; cases h
    · left; split at conn
      · rename_i e; exact ⟨_, e⟩
      · cases conn)
  show (x.on.eval env [] (pair a b).full).val.isTrue = true ↔ _
  rw [on]
  have same : is.map (a[·]?) = js.map (b[·]?) ↔ ∀ k ∈ is.zip js, a[k.1]? = b[k.2]? := by
    clear col on only all kb plain sort
    induction is generalizing js with
    | nil => cases js <;> simp_all
    | cons i is ih =>
      cases js with
      | nil => simp at len
      | cons j js => simp only [List.map_cons, List.cons.injEq, List.zip_cons_cons, List.forall_mem_cons, ih js (by simpa using len)]
  rw [same]
  constructor
  · intro h
    refine ⟨fun k hk => ?_, fun p hp => h p (List.mem_filter.1 hp).1⟩
    obtain ⟨p, hp, hj⟩ := List.any_eq_true.1 (List.all_eq_true.1 all k hk)
    exact (col k hk p hj).1 (h p hp)
  · rintro ⟨h, h'⟩ p hp
    rcases sort p hp with hs | hs
    · rcases Bool.or_eq_true _ _ ▸ hs with hi | hi
      · exact idle_true hi (by simp [pair]; omega)
      · obtain ⟨k, hk, hj⟩ := List.any_eq_true.1 hi
        exact (col k hk p hj).2 (h k hk)
    · exact h' p hs

/-- `on_with` without another condition. -/
theorem on_unique {ι κ : Type} [KeyCols ι κ] {x : Shape} {env : Env} {vs : Row} {i j : ι} {ts : List SqlType} (hx : x.onUnique i j = true) (plain : plainKey ts i = true)
    {a b : Row} (ha : a.length = x.n) (ta : a.Typed ts) (kb : KeyCols.Here j b) : (x.rules env vs).on a b = true ↔ KeyCols.key i a = KeyCols.key j b := by
  obtain ⟨h, none⟩ := (Bool.and_eq_true ..).mp hx
  refine (on_with h plain ha ta kb).trans (and_iff_left fun p hp => ?_)
  rw [List.isEmpty_iff.1 none] at hp; cases hp

section
variable {ι κ : Type} [KeyCols ι κ] [DecidableEq κ]

/-- 意味: キーで対応づける、更新と追加の MERGE の後のテーブル `t` について、テーブルの前からのキーが何であっても言えること。`old` は前からの行、
`src` はソースの行、`i` と `j` はテーブルとソースのキーの列の位置（1 つの列なら位置、複数の列なら位置の一覧）、`sel` はソースの行から書く行を作る関数。

* `mem` — どの行も、前から在った行であるか、ソースの行から書いた行である。
* `here` — ソースの行から書いた行は、どれも在る。
* `stays` — ソースに同じキーの行が無い、前からの行は、残る。
* `keyed` — 前からの行でキーが重複しないなら、できるテーブルでも重複しない。NULL は、キーの列ごとに 1 つの値として数える（`(1, NULL)` の行が 2 つあれば重複、
  `(1, NULL)` と `(2, NULL)` は別のキー）。
* `rows` — 前からの行でキーが重複しないなら、できるテーブルは、ソースに同じキーの行が無い前からの行と、ソースから書いた行の、ちょうどすべてからなる。 -/
structure Upserted (i j : ι) (sel : Row → Row) (old src t : Table) : Prop where
  mem : ∀ r ∈ t, r ∈ old ∨ ∃ b ∈ src, r = sel b
  here : ∀ b ∈ src, sel b ∈ t
  stays : ∀ a ∈ old, (∀ b ∈ src, KeyCols.key i a ≠ KeyCols.key j b) → a ∈ t
  keyed : (old.map (KeyCols.key i)).Nodup → (t.map (KeyCols.key i)).Nodup
  rows : (old.map (KeyCols.key i)).Nodup → t.Perm ((old.filter fun a => !src.any fun b => decide (KeyCols.key i a = KeyCols.key j b)) ++ src.map sel)

theorem Rules.upserted {M : Rules} {i j : ι} {sel : Row → Row} {old src t : Table} (hon : ∀ a ∈ old, ∀ b ∈ src, M.on a b = true ↔ KeyCols.key i a = KeyCols.key j b)
    (hs : (src.map (KeyCols.key j)).Nodup) (both : ∀ a ∈ old, ∀ b ∈ src, KeyCols.key i a = KeyCols.key j b → M.both a b = (1, sel b)) (free : ∀ a ∈ old, (M.target a).1 = 0)
    (new : ∀ b ∈ src, M.source b = (2, sel b)) (key : ∀ b ∈ src, KeyCols.key i (sel b) = KeyCols.key j b) (w0 : M.writes 0 = false) (w1 : M.writes 1 = true)
    (w2 : M.writes 2 = true) (ht : t.Perm (M.result old src)) : Upserted i j sel old src t := by
  have one := Rules.one_of_key (M := M) (old := old) (k := (KeyCols.key i)) (k' := (KeyCols.key j)) hs fun a ha b hb h => (hon a ha b hb).1 h
  have born : ∀ b ∈ src, M.born b = [sel b] := fun b hb => by simp [Rules.born, Rules.written, new b hb, w2]
  have fate : ∀ a ∈ old, (M.fate src a = [a] ∧ ∀ b ∈ src, KeyCols.key i a ≠ KeyCols.key j b) ∨ ∃ b ∈ src, KeyCols.key i a = KeyCols.key j b ∧ M.fate src a = [sel b] := fun a ha => by
    match e : src.filter (M.on a), one a ha with
    | [], _ =>
      exact .inl ⟨fate_free e (free a ha) w0, fun b hb h => by
        have := List.filter_eq_nil_iff.1 e b hb; exact this ((hon a ha b hb).2 h)⟩
    | [b], _ =>
      obtain ⟨h1, h2⟩ := List.mem_filter.1 (e ▸ List.mem_singleton.2 rfl : b ∈ src.filter (M.on a))
      have h := (hon a ha b h1).1 h2
      exact .inr ⟨b, h1, h, by rw [fate_one e (by rw [both a ha b h1 h]; exact Int.one_ne_zero) (by rw [both a ha b h1 h]; exact w1), both a ha b h1 h]⟩
    | _ :: _ :: _, h => exact absurd h (by simp)
  have same : (old.filter fun a => !src.any (M.on a)) = old.filter fun a => !src.any fun b => decide (KeyCols.key i a = KeyCols.key j b) := by
    refine List.filter_congr fun a ha => congrArg _ ?_
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    exact exists_congr fun b => and_congr_right fun hb => by rw [hon a ha b hb, decide_eq_true_eq]
  refine ⟨fun r hr => ?_, fun b hb => ht.mem_iff.2 ?_, fun a ha h => ht.mem_iff.2 ?_, fun ho => ?_, fun ho => ?_⟩
  · rcases List.mem_append.1 (ht.mem_iff.1 hr) with h | h
    · obtain ⟨a, ha, h⟩ := List.mem_flatMap.1 h
      rcases fate a ha with ⟨e, -⟩ | ⟨b, hb, -, e⟩ <;> rw [e] at h <;> obtain rfl := List.mem_singleton.1 h
      · exact .inl ha
      · exact .inr ⟨b, hb, rfl⟩
    · obtain ⟨b, hb, h⟩ := List.mem_flatMap.1 h
      have hb := (List.mem_filter.1 hb).1
      rw [born b hb] at h
      exact .inr ⟨b, hb, List.mem_singleton.1 h⟩
  · cases e : old.all fun a => !M.on a b with
    | true => exact List.mem_append_right _ (List.mem_flatMap.2 ⟨b, List.mem_filter.2 ⟨hb, e⟩, by rw [born b hb]; exact List.mem_singleton.2 rfl⟩)
    | false =>
      obtain ⟨a, ha, h⟩ := List.all_eq_false.1 e
      have h : KeyCols.key i a = KeyCols.key j b := (hon a ha b hb).1 (by simpa using h)
      refine List.mem_append_left _ (List.mem_flatMap.2 ⟨a, ha, ?_⟩)
      rcases fate a ha with ⟨-, no⟩ | ⟨b', hb', h', e⟩
      · exact absurd h (no b hb)
      · rw [e, eq_of_key hs hb hb' (h.symm.trans h')]; exact List.mem_singleton.2 rfl
  · refine List.mem_append_left _ (List.mem_flatMap.2 ⟨a, ha, ?_⟩)
    rcases fate a ha with ⟨e, -⟩ | ⟨b, hb, h', -⟩
    · rw [e]; exact List.mem_singleton.2 rfl
    · exact absurd h' (h b hb)
  · refine (ht.map _).nodup_iff.2 (Rules.result_keyed (k' := (KeyCols.key j)) ho hs (fun a ha => ?_) (fun b hb => ?_) fun a ha b hb h => .inl ((hon a ha b hb).2 h))
    · rcases fate a ha with ⟨e, -⟩ | ⟨b, hb, h, e⟩ <;> rw [e]
      · exact .refl _
      · simp [key b hb, h]
    · simp [born b hb, key b hb]
  · rw [← same]
    exact ht.trans (Rules.upsert_rows (fun a ha b hb h => both a ha b hb ((hon a ha b hb).1 h)) free new w0 w1 w2 one
      (Rules.once_of_key (k := (KeyCols.key i)) (k' := (KeyCols.key j)) ho fun a ha b hb h => (hon a ha b hb).1 h))

/-- 題名: キーで対応づける、更新と追加の MERGE は、ソースのキーのどの列も NULL でなく、キーが重複しなければ、テーブルの前からのキーが何であっても失敗しない

**MERGE on a key, UPDATE and INSERT, without a premise about the rows before.** Dataform と、dbt の `unique_key` の MERGE のどちらにも使える。キーは、1 つの列でも
複数の列でもよい（`i`、`j`）。`unique_key` を
文字列で書いた dbt のモデルの ON は `(flowtract_nulls_match AND 両方のキーが NULL) OR キーが等しい` となるが、ソースのキーのどの列も NULL でないので、変数
`flowtract_nulls_match` の値は結果を変えない。

述べていないこと:
* 別の条件が ON にある MERGE（dbt が `require_partition_filter` のあるテーブルについて ON に加える、いつも TRUE の `c IS NULL OR c IS NOT NULL` は除く。これがあっても使える）と、キーが `SqlType.plain` でない型（FLOAT64 など）の
  MERGE。これらには `Merge.steps` を使う。日付など、テーブルの行だけについての条件なら `Merge.unique_key_fixed` もある。
* キーの一部の列だけが NULL のソースの行。この名前の補題はどれも、そのような行があるソースには使えない。ふつうの `=` の比較では、その行はどの行とも対応せず、実行のたびに
  もう一度追加される。

変数:
* `_hx` — 生成された計画から、MERGE の条件と書く値（`x`）と、ソースの問い合わせ（`SRC`）を読んだ結果。具体的な計画では `rfl`
* `i`、`j` — キーの列の位置。`i` はテーブル、`j` はソースの列。1 つの列なら `0` と `0` のように、複数の列なら `[0, 1]` と `[0, 1]` のように、対応する順に一覧で書く。
  キーを述べる `KeyCols` の式は、1 つの列なら `KeyedAt j src` と `a[i]?`、一覧なら `KeyHolds j src` と `i.map (a[·]?)` と同じである
* `sel` — ソースの行から、テーブルに書く行を作る関数。例: 3 列のテーブルで、ソースの末尾に変数があるなら `(·.take 3)`
* `S` — ソースの行について示すこと
* `hT` — テーブルに在る行。テーブルの名前 `T` は、`(T := "p.mart.t")` と文字列で渡す
* `ts`、`typed` — テーブルの列の型と、前からの行がその型を持つこと。`inputsConform_iff` から分かる
* `hsrc` — ソースの問い合わせが失敗せず、その行について `S` が成り立つこと。`db'` は、`db` に、MERGE の途中の表 `O` を足したもの
* `cells`、`free` — 句が書く行。具体的な計画では、`Merge.each` で列ごとの値に分けると、残りは `rfl`
* `next` — 残りのノードについて示すこと。`t` は MERGE の後のテーブルの行で、`Merge.Upserted` が成り立つ -/
theorem unique_key {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {q₁ q₂ q₃ : Rel} {c₁ c₂ c₃ : List SqlType}
    {rest : Closure} {db : Database} {T O A N : String} {old : Table} {x : Shape} {SRC : Rel}
    (_hx : Shape.read ((views.plan q₂).push []) ((views.plan q₃).push []) = (x, SRC)) (i j : ι) (sel : Row → Row) (S : Table → Prop)
    (ts : List SqlType) (hT : db T = some old) (typed : ∀ a ∈ old, a.Typed ts)
    (hsrc : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → ∀ ch s, SRC.Risks (D.set O c₁) (E.at A) db' ch s (Row.full []) ∧
      ((SRC.den (E.at A) db' ch s (Row.full [])).errs = [] →
        (∀ b ∈ (SRC.den (E.at A) db' ch s (Row.full [])).rows, b.length = x.m) ∧ S (SRC.den (E.at A) db' ch s (Row.full [])).rows))
    (ks : ∀ src, S src → KeyCols.Unique j src)
    (cells : ∀ b : Row, b.length = x.m → (x.rules (E.at A).env).source b = (2, sel b) ∧ KeyCols.key i (sel b) = KeyCols.key j b ∧
      ∀ a : Row, a.length = x.n → KeyCols.key i a = KeyCols.key j b → (x.rules (E.at A).env).both a b = (1, sel b))
    (free : ∀ a : Row, a.length = x.n → ((x.rules (E.at A).env).target a).1 = 0)
    (next : ∀ src t t₁ t₂, S src → Upserted i j sel old src t →
      Closure.Steps E inv (((D.set O c₁).set A c₂).set N c₃) views rest (((db.set O t₁).set A t₂).set N t))
    (ok : (x.formed && x.calm && x.onUnique i j && x.vars.isEmpty && x.ws.contains 1 && x.ws.contains 2 && ts.length == x.n &&
      plainKey ts i) = true := by decide)
    (hAO : O ≠ A := by decide)
    (h₁ : (views.plan q₁).push [] = oldPlan T := by rfl)
    (h₂ : (views.plan q₂).push [] = x.actsPlan O SRC := by rfl)
    (h₃ : (views.plan q₃).push [] = x.afterPlan O A := by rfl) :
    Closure.Steps E inv D views ((O, .table q₁ c₁) :: (A, .table q₂ c₂) :: (N, .table q₃ c₃) :: rest) db := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨ok1, ok2⟩, ok3⟩, ok4⟩, w1⟩, w2⟩, hn⟩, hp⟩ := ok
  have w0 : x.ws.contains 0 = false := by
    simp only [Shape.formed, Bool.and_eq_true] at ok1
    simpa using ok1.1.1.1.1.2
  have wid : ∀ a ∈ old, a.length = x.n := fun a ha => (typed a ha).length.trans hn
  have hon : ∀ src, S src → ∀ a ∈ old, ∀ b ∈ src, (x.rules (E.at A).env).on a b = true ↔ KeyCols.key i a = KeyCols.key j b := fun src hS a ha b hb =>
    on_unique ok3 hp (wid a ha) (typed a ha) ((KeyCols.unique_iff.1 (ks src hS)).1 b hb)
  refine steps x SRC [] (fun src => (∀ b ∈ src, b.length = x.m) ∧ S src) hT wid (fun _ _ => by simp [List.isEmpty_iff.1 ok4])
    (fun db' h ch s => ⟨(hsrc db' h ch s).1, fun he => ⟨((hsrc db' h ch s).2 he).1, (hsrc db' h ch s).2 he⟩⟩)
    (fun src hS a ha => .inl (Rules.one_of_key (k := (KeyCols.key i)) (k' := (KeyCols.key j)) (KeyCols.unique_iff.1 (ks src hS.2)).2
      (fun a ha b hb h => (hon src hS.2 a ha b hb).1 h) a ha))
    (fun src t t₁ t₂ hS ht => ?_) (by simp [ok1, ok2]) hAO h₁ h₂ h₃
  obtain ⟨hl, hS⟩ := hS
  exact next src t t₁ t₂ hS (Rules.upserted (hon src hS) (KeyCols.unique_iff.1 (ks src hS)).2 (fun a ha b hb h => (cells b (hl b hb)).2.2 a (wid a ha) h)
    (fun a ha => free a (wid a ha)) (fun b hb => (cells b (hl b hb)).1) (fun b hb => (cells b (hl b hb)).2.1) w0 w1 w2 ht)

/-! ## An UPDATE that sets some of the columns -/

/-- 意味: キーで対応づける、更新と追加の MERGE の後のテーブル `t` の行の、ちょうどすべて。`upd a b` は、前からの行 `a` に、キーの等しいソースの行 `b` から
一部の列を書いた行、`sel b` は、ソースの行 `b` から追加する行。

* ソースに同じキーの行 `b` が在る、前からの行 `a` は、`upd a b` になる。
* ソースに同じキーの行が無い、前からの行は、そのまま残る。
* 前からの行に同じキーの行が無い、ソースの行 `b` からは、`sel b` が加わる。 -/
def Patched (i j : ι) (upd : Row → Row → Row) (sel : Row → Row) (old src t : Table) : Prop :=
  t.Perm ((old.map fun a => ((src.find? fun b => decide (KeyCols.key i a = KeyCols.key j b)).map (upd a)).getD a) ++
    (src.filter fun b => old.all fun a => !decide (KeyCols.key i a = KeyCols.key j b)).map sel)

/-- 題名: 一部の列を更新する MERGE の後のどの行も、残った行、更新した行、追加した行のどれかである -/
theorem Patched.mem {i j : ι} {upd : Row → Row → Row} {sel : Row → Row} {old src t : Table} (h : Patched i j upd sel old src t) :
    ∀ r ∈ t, (r ∈ old ∧ ∀ b ∈ src, KeyCols.key i r ≠ KeyCols.key j b) ∨ (∃ a ∈ old, ∃ b ∈ src, KeyCols.key i a = KeyCols.key j b ∧ r = upd a b) ∨
      ∃ b ∈ src, (∀ a ∈ old, KeyCols.key i a ≠ KeyCols.key j b) ∧ r = sel b := by
  intro r hr
  rcases List.mem_append.1 (h.mem_iff.1 hr) with hr | hr
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr
    cases e : src.find? fun b => decide (KeyCols.key i a = KeyCols.key j b) with
    | none => exact .inl ⟨ha, fun b hb => by simpa using List.find?_eq_none.1 e b hb⟩
    | some b => exact .inr (.inl ⟨a, ha, b, List.mem_of_find?_eq_some e, by simpa using List.find?_some e, rfl⟩)
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hr
    obtain ⟨hb, no⟩ := List.mem_filter.1 hb
    exact .inr (.inr ⟨b, hb, fun a ha => by simpa using List.all_eq_true.1 no a ha, rfl⟩)

/-- 題名: 一部の列を更新する MERGE は、前からの行でキーが重複しないなら、キーを重複させない -/
theorem Patched.keyed {i j : ι} {upd : Row → Row → Row} {sel : Row → Row} {old src t : Table} (h : Patched i j upd sel old src t)
    (hu : ∀ a ∈ old, ∀ b ∈ src, KeyCols.key i a = KeyCols.key j b → KeyCols.key i (upd a b) = KeyCols.key i a) (hs : ∀ b ∈ src, KeyCols.key i (sel b) = KeyCols.key j b)
    (ks : (src.map (KeyCols.key j)).Nodup) (ko : (old.map (KeyCols.key i)).Nodup) : (t.map (KeyCols.key i)).Nodup := by
  have e₁ : (old.map fun a => ((src.find? fun b => decide (KeyCols.key i a = KeyCols.key j b)).map (upd a)).getD a).map (KeyCols.key i) = old.map (KeyCols.key i) := by
    rw [List.map_map]
    refine List.map_congr_left fun a ha => ?_
    show KeyCols.key i (((src.find? fun b => decide (KeyCols.key i a = KeyCols.key j b)).map (upd a)).getD a) = KeyCols.key i a
    cases e : src.find? fun b => decide (KeyCols.key i a = KeyCols.key j b) with
    | none => rfl
    | some b => exact hu a ha b (List.mem_of_find?_eq_some e) (by simpa using List.find?_some e)
  have e₂ : ((src.filter fun b => old.all fun a => !decide (KeyCols.key i a = KeyCols.key j b)).map sel).map (KeyCols.key i) =
      (src.filter fun b => old.all fun a => !decide (KeyCols.key i a = KeyCols.key j b)).map (KeyCols.key j) := by
    rw [List.map_map]
    exact List.map_congr_left fun b hb => hs b (List.mem_filter.1 hb).1
  refine (h.map _).nodup_iff.2 ?_
  rw [List.map_append, e₁, e₂]
  refine List.nodup_append.2 ⟨ko, (List.filter_sublist.map _).nodup ks, fun u hu v hv e => ?_⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hu
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hv
  have := List.all_eq_true.1 (List.mem_filter.1 hb).2 a ha
  simp [e] at this

private theorem flatMap_single {f : Row → List Row} {g : Row → Row} : ∀ {l : Table}, (∀ a ∈ l, f a = [g a]) → l.flatMap f = l.map g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, h a List.mem_cons_self, flatMap_single fun x hx => h x (List.mem_cons_of_mem _ hx)]; rfl

/-- What the rules of a MERGE on a key make of the rows, where the UPDATE writes `upd a b` and the INSERT `sel b`. -/
theorem Rules.patched {M : Rules} {i j : ι} {upd : Row → Row → Row} {sel : Row → Row} {old src t : Table}
    (hon : ∀ a ∈ old, ∀ b ∈ src, M.on a b = true ↔ KeyCols.key i a = KeyCols.key j b) (hs : (src.map (KeyCols.key j)).Nodup)
    (both : ∀ a ∈ old, ∀ b ∈ src, M.both a b = (1, upd a b)) (free : ∀ a ∈ old, (M.target a).1 = 0) (new : ∀ b ∈ src, M.source b = (2, sel b))
    (w0 : M.writes 0 = false) (w1 : M.writes 1 = true) (w2 : M.writes 2 = true) (ht : t.Perm (M.result old src)) : Patched i j upd sel old src t := by
  have one := Rules.one_of_key (M := M) (old := old) (k := (KeyCols.key i)) (k' := (KeyCols.key j)) hs fun a ha b hb h => (hon a ha b hb).1 h
  have same : ∀ a ∈ old, src.filter (M.on a) = src.filter fun b => decide (KeyCols.key i a = KeyCols.key j b) := fun a ha =>
    List.filter_congr fun b hb => by rw [Bool.eq_iff_iff, hon a ha b hb, decide_eq_true_eq]
  refine ht.trans (.of_eq ?_)
  unfold Rules.result
  congr 1
  · refine flatMap_single fun a ha => ?_
    have h1 := one a ha
    rw [← List.head?_filter, ← same a ha]
    match e : src.filter (M.on a), h1 with
    | [], _ => exact Rules.fate_free e (free a ha) w0
    | [b], _ =>
      have h2 := both a ha b (List.mem_filter.1 (e ▸ List.mem_singleton.2 rfl : b ∈ src.filter (M.on a))).1
      rw [Rules.fate_one e (by rw [h2]; exact Int.one_ne_zero) (by rw [h2]; exact w1), h2]; rfl
    | _ :: _ :: _, h => exact absurd h (by simp)
  · have e : M.unmatched old src = src.filter fun b => old.all fun a => !decide (KeyCols.key i a = KeyCols.key j b) := by
      refine List.filter_congr fun b hb => ?_
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      exact forall₂_congr fun a ha => by rw [Bool.not_eq_true', Bool.not_eq_true', Bool.eq_false_iff, Bool.eq_false_iff, Ne, Ne, hon a ha b hb, decide_eq_true_eq]
    rw [e]
    exact flatMap_single fun b hb => by simp [Rules.born, Rules.written, new b (List.mem_filter.1 hb).1, w2]

/-- 題名: 一部の列だけを更新する、キーで対応づける MERGE も、ソースのキーのどの列も NULL でなく、キーが重複しなければ失敗しない

**`Merge.unique_key` for an UPDATE that leaves columns as they are**: dbt with `merge_update_columns` or `merge_exclude_columns`. The row that is written over a row
`a` of the table is `upd a b`; `Merge.Patched` says exactly which rows the table then has, `Patched.mem` and `Patched.keyed` what is asked most.
That no key is there twice afterwards (`Patched.keyed`) also needs that the UPDATE leaves the key as it is and that the INSERT writes the key of the source; the
lemma itself does not ask for it.

述べていないこと: FLOAT64 や配列の列を持つテーブル（目標が `Closure.StoredSteps` のもの）。`Merge.unique_key_columns_stored`、`Merge.unique_key_columns_arrays` を使う。

変数: `Merge.unique_key` と同じ。違うのは次のとおり。
* `upd` — 前からの行とソースの行から、更新した行を作る関数。例: 3 列のうち 2 番目だけを更新するなら `fun a b => a.take 1 ++ (b.drop 1).take 1 ++ a.drop 2`
* `next` — `t` は MERGE の後のテーブルの行で、`Merge.Patched` が成り立つ -/
theorem unique_key_columns {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {q₁ q₂ q₃ : Rel} {c₁ c₂ c₃ : List SqlType}
    {rest : Closure} {db : Database} {T O A N : String} {old : Table} {x : Shape} {SRC : Rel}
    (_hx : Shape.read ((views.plan q₂).push []) ((views.plan q₃).push []) = (x, SRC)) (i j : ι) (upd : Row → Row → Row) (sel : Row → Row)
    (S : Table → Prop) (ts : List SqlType) (hT : db T = some old) (typed : ∀ a ∈ old, a.Typed ts)
    (hsrc : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → ∀ ch s, SRC.Risks (D.set O c₁) (E.at A) db' ch s (Row.full []) ∧
      ((SRC.den (E.at A) db' ch s (Row.full [])).errs = [] →
        (∀ b ∈ (SRC.den (E.at A) db' ch s (Row.full [])).rows, b.length = x.m) ∧ S (SRC.den (E.at A) db' ch s (Row.full [])).rows))
    (ks : ∀ src, S src → KeyCols.Unique j src)
    (cells : ∀ b : Row, b.length = x.m → (x.rules (E.at A).env).source b = (2, sel b) ∧
      ∀ a : Row, a.length = x.n → (x.rules (E.at A).env).both a b = (1, upd a b))
    (free : ∀ a : Row, a.length = x.n → ((x.rules (E.at A).env).target a).1 = 0)
    (next : ∀ src t t₁ t₂, S src → Patched i j upd sel old src t →
      Closure.Steps E inv (((D.set O c₁).set A c₂).set N c₃) views rest (((db.set O t₁).set A t₂).set N t))
    (ok : (x.formed && x.calm && x.onUnique i j && x.vars.isEmpty && x.ws.contains 1 && x.ws.contains 2 && ts.length == x.n &&
      plainKey ts i) = true := by decide)
    (hAO : O ≠ A := by decide)
    (h₁ : (views.plan q₁).push [] = oldPlan T := by rfl)
    (h₂ : (views.plan q₂).push [] = x.actsPlan O SRC := by rfl)
    (h₃ : (views.plan q₃).push [] = x.afterPlan O A := by rfl) :
    Closure.Steps E inv D views ((O, .table q₁ c₁) :: (A, .table q₂ c₂) :: (N, .table q₃ c₃) :: rest) db := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨ok1, ok2⟩, ok3⟩, ok4⟩, w1⟩, w2⟩, hn⟩, hp⟩ := ok
  have w0 : x.ws.contains 0 = false := by
    simp only [Shape.formed, Bool.and_eq_true] at ok1
    simpa using ok1.1.1.1.1.2
  have wid : ∀ a ∈ old, a.length = x.n := fun a ha => (typed a ha).length.trans hn
  have hon : ∀ src, S src → ∀ a ∈ old, ∀ b ∈ src, (x.rules (E.at A).env).on a b = true ↔ KeyCols.key i a = KeyCols.key j b := fun src hS a ha b hb =>
    on_unique ok3 hp (wid a ha) (typed a ha) ((KeyCols.unique_iff.1 (ks src hS)).1 b hb)
  have one := fun src (hS : S src) => Rules.one_of_key (M := x.rules (E.at A).env) (old := old) (k := (KeyCols.key i)) (k' := (KeyCols.key j)) (KeyCols.unique_iff.1 (ks src hS)).2
    fun a ha b hb h => (hon src hS a ha b hb).1 h
  refine steps x SRC [] (fun src => (∀ b ∈ src, b.length = x.m) ∧ S src) hT wid (fun _ _ => by simp [List.isEmpty_iff.1 ok4])
    (fun db' h ch s => ⟨(hsrc db' h ch s).1, fun he => ⟨((hsrc db' h ch s).2 he).1, (hsrc db' h ch s).2 he⟩⟩)
    (fun src hS a ha => .inl (one src hS.2 a ha))
    (fun src t t₁ t₂ hS ht => ?_) (by simp [ok1, ok2]) hAO h₁ h₂ h₃
  obtain ⟨hl, hS⟩ := hS
  exact next src t t₁ t₂ hS (Rules.patched (hon src hS) (KeyCols.unique_iff.1 (ks src hS)).2 (fun a ha b hb => (cells b (hl b hb)).2 a (wid a ha)) (fun a ha => free a (wid a ha))
    (fun b hb => (cells b (hl b hb)).1) w0 w1 w2 ht)

end

end Merge

/-! ## A variable with a new value -/

/-- 題名: `RAND()` などから 1 つの値を計算する変数の表には、ちょうど 1 行がある

**The table of a variable such as `flowtract_nulls_match`**, declared with a value that is new in each run. That the query cannot fail is
`Rel.quiet_risks` with `by decide`. What the value is stays open.

変数:
* `e` — 値を計算する式。例: `RAND() < 0.5`
* `f` — 新しい値を返す関数。例: `RAND()` -/
theorem Rel.drawn_row {w : World} {db : Database} {ch : Choice} {s : Site} {e : Expr} {f : WinFn} {t : Table}
    (h : ((Rel.project [.col 0] (.project [e] (.window [] [] f [] (.values [] [[]])))).den w db ch s (Row.full [])).errs = [])
    (ht : (((Rel.project [.col 0] (.project [e] (.window [] [] f [] (.values [] [[]])))).den w db ch s (Row.full [])).rows).Perm t) :
    ∃ v : Value, t = [[v]] := by
  obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) h
  obtain ⟨h2, r2⟩ := Rel.project_rows (o := []) h1
  obtain ⟨-, -, r3⟩ := Rel.window_rows (o := []) h2
  rw [r1, r2, r3] at ht
  generalize hl : Den.windowOf (α := Row) (β := Row) _ _ _ _ _ _ _ = l at ht
  have hp : (l.map (·.1)).length = 1 := by
    rw [← hl]; exact (Den.windowOf_perm (β := Row)).length_eq
  match l, hp with
  | [_], _ => exact ⟨_, (List.singleton_perm.1 (show List.Perm [[_]] t from ht)).symm⟩

end Flowtract.GoogleSql.Core
