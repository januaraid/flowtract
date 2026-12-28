import Flowtract.GoogleSql.Tree.Say.RawOnly
import Flowtract.GoogleSql.Tree.Script.Inside

/-!
# What a statement that changes rows does to its table

`Say/RawOnly.lean` ends at the copy of a statement: the parts of the answer by their official names. `Does` says what INSERT, UPDATE, DELETE, MERGE and TRUNCATE in this form do: which column of the table gets which value, which rows a
clause is about, what a clause without a condition means. It is written from the comments of `ResolvedInsertStmt`, `ResolvedUpdateStmt`, `ResolvedDeleteStmt`, `ResolvedMergeStmt` and `ResolvedMergeWhen` in the source of the analyzer and from the page "Data manipulation language (DML)
statements in GoogleSQL" of BigQuery (both read 2026-12-28), and it uses none of the definitions by which the reader makes a command (`RawStmt.commands`, `Scope.rowOf`, `setsOf`, `Scope.clauseOf`, `newRow`) or finds what is known of a column (`defaultAt`, `Target.limitOf`; `At` says it by the place of the column).

* `dml_does`: the command the reader makes is one the statement does.
* `does_unique`: there is no other one. With `raw_only` an answer determines the change (`item_change`, Say/ItemDoes.lean).

**The value of a column that is given none.** The answer for INSERT, UPDATE or MERGE does not say it: it is what the statement that made the table, or an ALTER after it, declares, and this was said by the answer for that statement. So `Does` takes it
as a parameter `dflt`; `DefaultIs` says it from the defaults that are known of the table (`ScopeTable.defaults`). The change is determined by both answers, not by the one for the statement alone.

Shared with the reader, so that an error there is not noticed here:

* `Limit.rounded`, how a value is brought into a column with a precision or a rounding mode (its meaning: `Limit.Applied`, `limits_met`);
* `sourceWith`, by which the variables of the script stand beside the rows of the source;
* the form of the change (`Dml`), whose meaning is `Dml.Ev`; an UPDATE with FROM is a MERGE there with one clause, and so is an UPDATE or DELETE whose condition or values read a variable.
-/

namespace Flowtract.GoogleSql.Tree.Change

open Core (Each)

/-- What is known of the columns of a table stands in a list beside them, one entry for each column in the same order.

意味: 列 `cols` と同じ順に並ぶ `xs` のうち、列 `c` のものが `x` であること。`c` が `cols` の `i` 番目（それより前には無い）なら、`xs` の `i` 番目が `x`。 -/
def At {α : Type} (cols : List Col) (xs : List α) (c : Col) (x : α) : Prop := ∃ i : Nat, cols[i]? = some c ∧ (∀ j < i, cols[j]? ≠ some c) ∧ xs[i]? = some x

theorem at_lookup {α : Type} {c : Col} {x : α} : ∀ {cols : List Col} {xs : List α}, At cols xs c x ↔ (cols.zip xs).lookup c = some x
  | [], xs => by simp [At]
  | d :: cols, [] => by simp [At]
  | d :: cols, y :: xs => by
    rw [List.zip_cons_cons, List.lookup_cons]
    by_cases hd : c = d
    · subst hd
      simp only [beq_self_eq_true]
      constructor
      · rintro ⟨i, -, h2, h3⟩
        cases i with
        | zero => exact h3
        | succ i => exact absurd rfl (h2 0 (Nat.succ_pos i))
      · intro h; exact ⟨0, rfl, nofun, h⟩
    · rw [show (c == d) = false from beq_eq_false_iff_ne.2 hd, ← at_lookup]
      constructor
      · rintro ⟨i, h1, h2, h3⟩
        cases i with
        | zero => exact absurd (Option.some.inj h1).symm hd
        | succ i => exact ⟨i, h1, fun j hj => h2 (j + 1) (Nat.succ_lt_succ hj), h3⟩
      · rintro ⟨i, h1, h2, h3⟩
        refine ⟨i + 1, h1, fun j hj => ?_, h3⟩
        cases j with
        | zero => exact fun e => hd (Option.some.inj e).symm
        | succ j => exact h2 j (Nat.lt_of_succ_lt_succ hj)

/-- 意味: テーブル `t` の列 `c` の制限（NOT NULL、長さ、桁数）が `l` であること。並び `t.limits` に `c` のものが無ければ、制限は無い。 -/
def LimitIs (t : Target) (c : Col) (l : Limit) : Prop := At t.cols t.limits c l ∨ (∀ l', ¬ At t.cols t.limits c l') ∧ l = {}

theorem limitIs_limitOf {t : Target} {c : Col} : LimitIs t c (t.limitOf c) := by
  unfold LimitIs Target.limitOf
  cases h : (t.cols.zip t.limits).lookup c with
  | some l => exact .inl (at_lookup.2 h)
  | none => exact .inr ⟨fun l' h' => by (cases h.symm.trans (at_lookup.1 h')), rfl⟩

theorem limitIs_only {t : Target} {c : Col} {l : Limit} (h : LimitIs t c l) : l = t.limitOf c := by
  unfold Target.limitOf
  rcases h with h | ⟨h, rfl⟩
  · rw [at_lookup.1 h]; rfl
  · cases e : (t.cols.zip t.limits).lookup c with
    | some l => exact absurd (at_lookup.2 e) (h l)
    | none => rfl

/-- 意味: テーブル `t` の、列ごとの既定の値について分かっていること `ds` のもとで、文が値を与えない列 `c` に書かれる式が `e` であること。既定の値が無ければ NULL、あれば、その式を列の制限に合わせたもの。
分からないときは、どの式も当てはまらない。 -/
def DefaultIs (t : Target) (ds : List Default) (c : Col) (e : Expr) : Prop :=
  (At t.cols ds c .none ∧ e = nullOf c.type) ∨ ∃ k v l, At t.cols ds c (.expr k v) ∧ LimitIs t c l ∧ v.type = c.type ∧ e = l.rounded c.type v

theorem defaultIs_only {t : Target} {ds : List Default} (c : Col) (e e' : Expr) (h : DefaultIs t ds c e) (h' : DefaultIs t ds c e') : e = e' := by
  rcases h with ⟨h, rfl⟩ | ⟨k, v, l, h, hl, -, rfl⟩ <;> rcases h' with ⟨h', rfl⟩ | ⟨k', v', l', h', hl', -, rfl⟩ <;> have := (at_lookup.1 h).symm.trans (at_lookup.1 h') <;> cases this
  · rfl
  · rw [limitIs_only hl, limitIs_only hl']

section
variable (t : Target) (dflt : Col → Expr → Prop)

/-- 意味: 列 `c` に、書かれた値 `x` を与えると、式 `e` の値が書かれること。`DEFAULT` と書かれていれば既定の値、式なら、それを列の制限に合わせたもの。 -/
def Writes (c : Col) : RawValue → Expr → Prop
  | .inl _, e => dflt c e
  | .inr x, e => x.type = c.type ∧ ∃ l, LimitIs t c l ∧ e = l.rounded c.type x

/-- "The columns in the `row_list` match positionally with `insert_column_list`" (`ResolvedInsertStmt`; its `query_output_column_list` does so too). "Duplicate names are not allowed in the list of target columns. […] If an omitted column
has a default value, then that value is used. […] Otherwise, the column value is NULL" (the page).

意味: 名前を書いた列 `cols` に、同じ順の値 `vals` を与えて作る新しい行 `row`。行は、テーブルの列の順に、式を 1 つずつ持つ。名前を書かなかった列には、既定の値が入る。 -/
structure NewRow (cols : List Col) (vals : List RawValue) (row : List Expr) : Prop where
  fits : cols.length = vals.length
  once : cols.Nodup
  there : ∀ c ∈ cols, c ∈ t.cols
  values : Each (fun c e => (∃ x, (c, x) ∈ cols.zip vals ∧ Writes t dflt c x e) ∨ (c ∉ cols ∧ dflt c e)) t.cols row

/-- 意味: UPDATE の項目 `items` は、どれもテーブルの列 1 つの全体に値を与え、同じ列は 2 度現れない。 -/
structure Items (items : List (Expr × RawValue)) : Prop where
  columns : ∀ i ∈ items, ∃ c ∈ t.cols, i.1 = .col c false
  once : (items.map (·.1)).Nodup

/-- 意味: 項目 `items` で変えた行 `row`。項目に無い列は、いまの値のままである。 -/
structure Changed (items : List (Expr × RawValue)) (row : List Expr) : Prop extends Items t items where
  values : Each (fun c e => (∃ x, (.col c false, x) ∈ items ∧ Writes t dflt c x e) ∨ ((∀ i ∈ items, i.1 ≠ .col c false) ∧ e = .col c false)) t.cols row

/-- 意味: `Changed` と同じことを、変えない列に式を置かずに述べたもの。 -/
structure Sets (items : List (Expr × RawValue)) (sets : List (Option Expr)) : Prop extends Items t items where
  values : Each (fun c e => (∃ x v, (.col c false, x) ∈ items ∧ e = some v ∧ Writes t dflt c x v) ∨ ((∀ i ∈ items, i.1 ≠ .col c false) ∧ e = none)) t.cols sets

/-- **One WHEN clause of a MERGE** (`ResolvedMergeWhen`). "The not_matched_by_target_clause defines how to insert into the target table if a row from source table does not match any row in the target table",
"the not_matched_by_source_clause defines how to update or delete a row in the target table if that row does not match any row in the source table" (the page).

意味: 句の種類が、どの行についてのものか。 -/
inductive MatchType : String → Side → Prop
  | matched {m} : m = "MATCHED" → MatchType m .both
  | bySource {m} : m = "NOT_MATCHED_BY_SOURCE" → MatchType m .target
  | byTarget {m} : m = "NOT_MATCHED_BY_TARGET" → MatchType m .source

/-- 意味: MERGE の句 `r` のすることが `c` であること。書かれていない条件は TRUE。DELETE と UPDATE はテーブルの行についての句に、INSERT は、対応するテーブルの行の無いソースの行についての句にある。 -/
inductive ClauseDoes : RawClause → Clause → Prop
  | delete {m side cond a} : a = "DELETE" → MatchType m side → side ≠ .source → ClauseDoes (m, cond, a, [], none, []) ⟨side, cond.getD trueExpr, none⟩
  | update {m side cond a items row} : a = "UPDATE" → MatchType m side → side ≠ .source → Changed t dflt items row → ClauseDoes (m, cond, a, [], none, items) ⟨side, cond.getD trueExpr, some row⟩
  | insert {m side cond a cols vals row} : a = "INSERT" → MatchType m side → side = .source → NewRow t dflt cols vals row → ClauseDoes (m, cond, a, cols, some vals, []) ⟨side, cond.getD trueExpr, some row⟩

/-- The one row beside which the variables `vars` of the script stand. -/
def variableRow (vars : List (Col × String)) : Scan := sourceWith vars.length (.singleRow ⟨[], false, []⟩) vars

/-- **What a statement that changes rows does to its table.**

意味: 文の写し `r` が、テーブル `t` の行を変更 `d` のとおりに変えること。`dflt` は、文が値を与えない列に書かれる式、`vars` は、文が読むスクリプトの変数。

* `insertQuery` — 問い合わせの行ごとに 1 行を加える。問い合わせの出力の列を、名前を書いた列に、同じ順で与える
* `insertRows` — 書かれた行を 1 行ずつ加える
* `update` — 条件が TRUE の行を変える。`updateFrom` は、`FROM` のソースの行と条件で組にして変える。`updateVars` は、変数を読む UPDATE で、変数の 1 行をソースとし、どの行もそれと組になる
* `delete`・`deleteVars` — 条件が TRUE の行を除く
* `merge` — ソースと結合し、句を書かれた順に当てはめる
* `truncate` — すべての行を除く -/
inductive Does (vars : List (Col × String)) : RawStmt → Dml → Prop
  | insertQuery {x cols q out access row} : NewRow t dflt cols (out.map fun c => .inr (.col c false)) row → Does vars (.insert x "OR_ERROR" cols (some q) out [] access) (.insert [(q, row)])
  | insertRows {x cols out rows access news} : rows ≠ [] → Each (fun vals n => n.1 = variableRow vars ∧ NewRow t dflt cols vals n.2) rows news →
      Does vars (.insert x "OR_ERROR" cols none out rows access) (.insert news)
  | update {x access cond items sets} : vars = [] → Sets t dflt items sets → Does vars (.update x access cond items none) (.update cond sets)
  | updateVars {x access cond items row} : vars ≠ [] → Changed t dflt items row → Does vars (.update x access cond items none) (.merge (variableRow vars) trueExpr [⟨.both, cond, some row⟩])
  | updateFrom {x access cond items q row} : Changed t dflt items row → Does vars (.update x access cond items (some q)) (.merge (sourceWith vars.length q vars) cond [⟨.both, trueExpr, some row⟩])
  | delete {x access cond} : vars = [] → Does vars (.delete x access cond) (.delete cond)
  | deleteVars {x access cond} : vars ≠ [] → Does vars (.delete x access cond) (.merge (variableRow vars) trueExpr [⟨.both, cond, none⟩])
  | merge {x access q on cs ds} : Each (ClauseDoes t dflt) cs ds → Does vars (.merge x access q on cs) (.merge (sourceWith vars.length q vars) on ds)
  | truncate {x} : Does vars (.truncate x) .truncate

end

/-! ## The change is determined -/

section
variable {t : Target} {dflt : Col → Expr → Prop}

theorem each_only {α β : Type} {P : α → β → Prop} : ∀ {l : List α} {m m' : List β}, (∀ a ∈ l, ∀ b b', P a b → P a b' → b = b') → Each P l m → Each P l m' → m = m'
  | [], [], [], _, _, _ => rfl
  | a :: l, b :: m, b' :: m', h, ⟨h1, h2⟩, ⟨h1', h2'⟩ => by rw [h a (.head _) b b' h1 h1', each_only (fun a ha => h a (.tail _ ha)) h2 h2']

theorem zip_only : ∀ {cols : List Col} {vals : List RawValue} {c : Col} {x y : RawValue}, cols.Nodup → (c, x) ∈ cols.zip vals → (c, y) ∈ cols.zip vals → x = y
  | [], _, _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, h, _ => by simp at h
  | c :: cs, v :: vs, _, _, _, hn, h, h' => by
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h h'
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hn
    rcases h with ⟨rfl, rfl⟩ | h <;> rcases h' with ⟨e, rfl⟩ | h'
    · rfl
    · exact absurd (List.of_mem_zip h').1 h1
    · exact absurd (e ▸ (List.of_mem_zip h).1) h1
    · exact zip_only h2 h h'

theorem items_once {α β : Type} : ∀ {l : List (α × β)} {a : α} {x y : β}, (l.map (·.1)).Nodup → (a, x) ∈ l → (a, y) ∈ l → x = y
  | (b, z) :: l, a, x, y, hn, h, h' => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
    simp only [List.mem_cons, Prod.mk.injEq] at h h'
    rcases h with ⟨rfl, rfl⟩ | h <;> rcases h' with ⟨e, rfl⟩ | h'
    · rfl
    · exact absurd rfl (hn.1 _ h')
    · exact absurd e (hn.1 _ h)
    · exact items_once hn.2 h h'

variable (hd : ∀ c e e', dflt c e → dflt c e' → e = e')
include hd

theorem gives_only {c : Col} {x : RawValue} {e e' : Expr} (h : Writes t dflt c x e) (h' : Writes t dflt c x e') : e = e' := by
  cases x with
  | inl _ => exact hd c e e' h h'
  | inr x =>
    obtain ⟨-, l, hl, rfl⟩ := h
    obtain ⟨-, l', hl', rfl⟩ := h'
    rw [limitIs_only hl, limitIs_only hl']

theorem newRow_unique {cols : List Col} {vals : List RawValue} {row row' : List Expr} (h : NewRow t dflt cols vals row) (h' : NewRow t dflt cols vals row') : row = row' :=
  each_only (fun c _ e e' h1 h2 => by
    rcases h1 with ⟨x, hx, h1⟩ | ⟨hn, h1⟩ <;> rcases h2 with ⟨y, hy, h2⟩ | ⟨hn', h2⟩
    · cases zip_only h.once hx hy; exact gives_only hd h1 h2
    · exact absurd (List.of_mem_zip hx).1 hn'
    · exact absurd (List.of_mem_zip hy).1 hn
    · exact hd c _ _ h1 h2) h.values h'.values

theorem changed_unique {items : List (Expr × RawValue)} {row row' : List Expr} (h : Changed t dflt items row) (h' : Changed t dflt items row') : row = row' :=
  each_only (fun c _ e e' h1 h2 => by
    rcases h1 with ⟨x, hx, h1⟩ | ⟨hn, h1⟩ <;> rcases h2 with ⟨y, hy, h2⟩ | ⟨hn', h2⟩
    · cases items_once h.once hx hy; exact gives_only hd h1 h2
    · exact absurd rfl (hn' _ hx)
    · exact absurd rfl (hn _ hy)
    · rw [h1, h2]) h.values h'.values

theorem sets_unique {items : List (Expr × RawValue)} {row row' : List (Option Expr)} (h : Sets t dflt items row) (h' : Sets t dflt items row') : row = row' :=
  each_only (fun c _ e e' h1 h2 => by
    rcases h1 with ⟨x, v, hx, rfl, h1⟩ | ⟨hn, h1⟩ <;> rcases h2 with ⟨y, w, hy, rfl, h2⟩ | ⟨hn', h2⟩
    · cases items_once h.once hx hy; rw [gives_only hd h1 h2]
    · exact absurd rfl (hn' _ hx)
    · exact absurd rfl (hn _ hy)
    · rw [h1, h2]) h.values h'.values

omit hd in
theorem matchType_only {m : String} {a b : Side} (h : MatchType m a) (h' : MatchType m b) : a = b := by
  cases h <;> rename_i h <;> subst h <;> cases h' <;> rename_i h' <;> first | rfl | (revert h'; decide)

theorem clauseDoes_unique {r : RawClause} {c c' : Clause} (h : ClauseDoes t dflt r c) (h' : ClauseDoes t dflt r c') : c = c' := by
  cases h with
  | delete ha hm _ => subst ha; cases h' with
    | delete _ hm' _ => rw [matchType_only hm hm']
    | update ha' => exact absurd ha' (by decide)
  | update ha hm _ hr => subst ha; cases h' with
    | delete ha' => exact absurd ha' (by decide)
    | update _ hm' _ hr' => rw [matchType_only hm hm', changed_unique hd hr hr']
  | insert _ hm _ hr => cases h' with
    | insert _ hm' _ hr' => rw [matchType_only hm hm', newRow_unique hd hr hr']

/-- 題名: 既定の値が決まっていれば、行を変える文のすることは 1 つだけである

**例えば、`INSERT INTO t (b, a) VALUES (1, 2)` は、`a` に 2 を、`b` に 1 を入れるもののほかには無い。**

変数:
* `t` — 文が変えるテーブル
* `dflt` — 文が値を与えない列に書かれる式。列ごとに 1 つに決まる
* `vars` — 文が読むスクリプトの変数
* `r` — 文の写し
* `d`、`d'` — 文のすること -/
theorem does_unique {vars : List (Col × String)} {r : RawStmt} {d d' : Dml} (h : Does t dflt vars r d) (h' : Does t dflt vars r d') : d = d' := by
  cases h with
  | insertQuery hr => cases h' with
    | insertQuery hr' => rw [newRow_unique hd hr hr']
  | insertRows _ hr => cases h' with
    | insertRows _ hr' => rw [each_only (fun _ _ n n' h h' => Prod.ext (h.1.trans h'.1.symm) (newRow_unique hd h.2 h'.2)) hr hr']
  | update hv hr => cases h' with
    | update _ hr' => rw [sets_unique hd hr hr']
    | updateVars hv' _ => exact absurd hv hv'
  | updateVars hv hr => cases h' with
    | update hv' _ => exact absurd hv' hv
    | updateVars _ hr' => rw [changed_unique hd hr hr']
  | updateFrom hr => cases h' with
    | updateFrom hr' => rw [changed_unique hd hr hr']
  | delete hv => cases h' with
    | delete _ => rfl
    | deleteVars hv' => exact absurd hv hv'
  | deleteVars hv => cases h' with
    | delete hv' => exact absurd hv' hv
    | deleteVars _ => rfl
  | merge hc => cases h' with
    | merge hc' => exact congrArg _ (each_only (P := ClauseDoes t dflt) (fun _ _ _ _ h h' => clauseDoes_unique hd h h') hc hc')
  | truncate => cases h' with
    | truncate => rfl

end

/-! ## The reader's command is what the statement does -/

theorem defaultValue_is {t : Target} {ds : List Default} {c : Col} {e : Expr} (h : defaultValue t ds c = .ok e) : DefaultIs t ds c e := by
  have known {d : Default} (hd : defaultAt t ds c = d) (hn : ∀ w, d ≠ .unknown w) : At t.cols ds c d := by
    unfold defaultAt at hd
    refine at_lookup.2 ?_
    cases e : (t.cols.zip ds).lookup c with
    | some x => rw [e] at hd; exact congrArg some hd
    | none => rw [e] at hd; exact absurd hd.symm (hn _)
  rcases defaultValue_ok.1 h with ⟨h1, rfl⟩ | ⟨k, v, h1, h2, rfl⟩
  · exact .inl ⟨known h1 nofun, rfl⟩
  · exact .inr ⟨k, v, _, known h1 nofun, limitIs_limitOf, h2, rfl⟩

theorem givenValue_gives {t : Target} {ds : List Default} {c : Col} {x : RawValue} {e : Expr} (ht : c.type = valueType x) (h : givenValue t ds c x = .ok e) :
    Writes t (DefaultIs t ds) c x e := by
  cases x with
  | inl _ => exact defaultValue_is h
  | inr x => cases h; exact ⟨ht.symm, _, limitIs_limitOf, rfl⟩

theorem mapV_each {α β : Type} {f : α → V β} : ∀ {l : List α} {m : List β}, mapV f l = .ok m → Each (fun a b => f a = .ok b) l m
  | [], _, h => by cases h; trivial
  | _ :: _, _, h => by
    obtain ⟨p, h1, rfl⟩ := map_ok.1 h
    exact ⟨(both_ok.1 h1).1, mapV_each (both_ok.1 h1).2⟩

/-- A row of new values, column by column. -/
theorem newRow_each {t : Target} {vs : List (Col × Expr)} {other : Col → Expr} {P : Col → Expr → Prop} (h : ∀ c ∈ t.cols, ∀ e, (c, e) ∈ vs → P c e)
    (h' : ∀ c ∈ t.cols, (∀ x ∈ vs, x.1 ≠ c) → P c (other c)) : Each P t.cols (newRow t vs other) := by
  unfold newRow
  rw [← Each.map_right]
  refine Each.same fun c hc => ?_
  cases hf : vs.find? (·.1 == c) with
  | none => exact h' c hc fun x hx e => by simpa [e] using List.find?_eq_none.1 hf x hx
  | some x =>
    have h1 := List.find?_some hf
    exact h c hc x.2 ((show x.1 = c by simpa using h1) ▸ List.mem_of_find?_eq_some hf)

theorem rowOf_row {t : Target} {ds : List Default} {cols : List Col} {vals : List RawValue} {row : List Expr} (h : Scope.rowOf t ds cols vals = .ok row) :
    NewRow t (DefaultIs t ds) cols vals row := by
  unfold Scope.rowOf at h
  split at h
  · cases h
  · rename_i hc
    simp only [not_or, Decidable.not_not, Bool.not_eq_true, Bool.not_eq_false', List.all_eq_true, List.contains_iff_mem, beq_iff_eq] at hc
    obtain ⟨h1, h2, h3, h4⟩ := hc
    obtain ⟨given, hg, h⟩ := bind_ok.1 h
    obtain ⟨rest, hr, h⟩ := bind_ok.1 h
    cases h
    refine ⟨h1, h2, h3, newRow_each (fun c hc e he => ?_) fun c hc hn => ?_⟩
    · rcases List.mem_append.1 he with he | he
      · obtain ⟨p, hp, e1⟩ := mapV_back hg _ he
        obtain ⟨v, hv, e2⟩ := map_ok.1 e1
        cases e2
        exact .inl ⟨p.2, hp, givenValue_gives (h4 p hp) hv⟩
      · obtain ⟨p, hp, e1⟩ := mapV_back hr _ he
        obtain ⟨v, hv, e2⟩ := map_ok.1 e1
        cases e2
        exact .inr ⟨by simpa using (List.mem_filter.1 hp).2, defaultValue_is hv⟩
    · exfalso
      by_cases hm : c ∈ cols
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hm
        have hz : (cols[i], vals[i]'(h1 ▸ hi)) ∈ cols.zip vals := List.mem_iff_getElem.2 ⟨i, by simp [← h1, hi], by simp⟩
        obtain ⟨b, hb, e1⟩ := mapV_to hg _ hz
        obtain ⟨v, -, rfl⟩ := map_ok.1 e1
        exact hn _ (List.mem_append_left _ hb) rfl
      · obtain ⟨b, hb, e1⟩ := mapV_to hr c (List.mem_filter.2 ⟨hc, by simpa using hm⟩)
        obtain ⟨v, -, rfl⟩ := map_ok.1 e1
        exact hn _ (List.mem_append_right _ hb) rfl

/-- What the pairs of an UPDATE are: one for each item, a whole column of the table each time, no column twice. -/
theorem setsOf_items {t : Target} {ds : List Default} {items : List (Expr × RawValue)} {sets : List (Col × Expr)} (h : setsOf t ds items = .ok sets) :
    Items t items ∧ (∀ c e, (c, e) ∈ sets → ∃ x, (.col c false, x) ∈ items ∧ Writes t (DefaultIs t ds) c x e) ∧ ∀ c, (∀ x ∈ sets, x.1 ≠ c) → ∀ i ∈ items, i.1 ≠ .col c false := by
  unfold setsOf at h
  obtain ⟨ss, h1, h⟩ := bind_ok.1 h
  split at h
  · rename_i hn
    cases h
    have key : ∀ (i : Expr × RawValue) (s : Col × Expr), (match i.1 with
        | .col c false => if t.cols.contains c && c.type == valueType i.2 then (givenValue t ds c i.2).map fun v => (c, v) else refuse (.inconsistent "ResolvedUpdateItemProto" "not a column of the table, or a value of another type")
        | _ => notCovered "UPDATE" "sets a field of a STRUCT" "whole columns") = .ok s →
        i.1 = .col s.1 false ∧ s.1 ∈ t.cols ∧ Writes t (DefaultIs t ds) s.1 i.2 s.2 := by
      intro i s hs
      split at hs
      · rename_i c hi
        split at hs
        · rename_i hc
          simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hc
          obtain ⟨v, hv, rfl⟩ := map_ok.1 hs
          exact ⟨hi, hc.1, givenValue_gives hc.2 hv⟩
        · cases hs
      · cases hs
    have same : sets.map (fun s => Expr.col s.1 false) = items.map (·.1) := mapV_same (fun a b hb => ((key a b hb).1).symm) h1
    refine ⟨⟨fun i hi => ?_, ?_⟩, fun c e he => ?_, fun c hc i hi e => ?_⟩
    · obtain ⟨s, -, hs⟩ := mapV_to h1 i hi
      exact ⟨s.1, (key i s hs).2.1, (key i s hs).1⟩
    · rw [← same, show (fun s : Col × Expr => Expr.col s.1 false) = (fun c => Expr.col c false) ∘ (·.1) from rfl, ← List.map_map]
      exact List.Pairwise.map _ (fun a b hab e => hab (Expr.col.inj e).1) hn
    · obtain ⟨i, hi, hs⟩ := mapV_back h1 _ he
      obtain ⟨k1, -, k3⟩ := key i _ hs
      exact ⟨i.2, k1 ▸ hi, k3⟩
    · obtain ⟨s, hs, hs'⟩ := mapV_to h1 i hi
      exact hc s hs (Expr.col.inj ((key i s hs').1.symm.trans e)).1
  · cases h

theorem setsOf_changed {t : Target} {ds : List Default} {items : List (Expr × RawValue)} {sets : List (Col × Expr)} (h : setsOf t ds items = .ok sets) :
    Changed t (DefaultIs t ds) items (newRow t sets fun c => .col c false) :=
  have ⟨h1, h2, h3⟩ := setsOf_items h
  { h1 with values := newRow_each (fun c _ e he => .inl (h2 c e he)) fun c _ hn => .inr ⟨h3 c hn, rfl⟩ }

theorem setsOf_sets {t : Target} {ds : List Default} {items : List (Expr × RawValue)} {sets : List (Col × Expr)} (h : setsOf t ds items = .ok sets) :
    Sets t (DefaultIs t ds) items (t.cols.map fun c => (sets.find? (·.1 == c)).map (·.2)) := by
  obtain ⟨h1, h2, h3⟩ := setsOf_items h
  refine { h1 with values := Each.map_right.1 (Each.same fun c hc => ?_) }
  cases hf : sets.find? (·.1 == c) with
  | none => exact .inr ⟨h3 c fun x hx e => by simpa [e] using List.find?_eq_none.1 hf x hx, rfl⟩
  | some x =>
    have h4 := List.find?_some hf
    obtain ⟨y, hy, hw⟩ := h2 c x.2 ((show x.1 = c by simpa using h4) ▸ List.mem_of_find?_eq_some hf)
    exact .inl ⟨y, x.2, hy, rfl, hw⟩

theorem clauseOf_does {t : Target} {ds : List Default} {r : RawClause} {c : Clause} (h : Scope.clauseOf t ds r = .ok c) : ClauseDoes t (DefaultIs t ds) r c := by
  obtain ⟨m, cond, a, cols, vals, items⟩ := r
  unfold Scope.clauseOf at h
  dsimp only at h
  split at h
  all_goals
    obtain ⟨side, hs, h⟩ := bind_ok.1 h
    cases hs
    first | cases h | skip
    all_goals (
      split at h
      · cases h; exact .delete rfl (by first | exact .matched rfl | exact .bySource rfl | exact .byTarget rfl) (by first | decide | contradiction)
      · cases h; exact .delete rfl (by first | exact .matched rfl | exact .bySource rfl | exact .byTarget rfl) (by first | decide | contradiction)
      · obtain ⟨sets, h1, h⟩ := bind_ok.1 h
        cases h; exact .update rfl (by first | exact .matched rfl | exact .bySource rfl | exact .byTarget rfl) (by first | decide | contradiction) (setsOf_changed h1)
      · obtain ⟨sets, h1, h⟩ := bind_ok.1 h
        cases h; exact .update rfl (by first | exact .matched rfl | exact .bySource rfl | exact .byTarget rfl) (by first | decide | contradiction) (setsOf_changed h1)
      · obtain ⟨row, h1, h⟩ := bind_ok.1 h
        cases h; exact .insert rfl (by first | exact .matched rfl | exact .bySource rfl | exact .byTarget rfl) (by first | rfl | contradiction) (rowOf_row h1)
      · cases h)

/-- 意味: 文の写しが、テーブルの行を変える文のものであること。 -/
def table? : RawStmt → Option RawTarget
  | .insert t .. | .update t .. | .delete t .. | .merge t .. | .truncate t => some t
  | _ => none

/-- **What the statement says of its table.**

意味: 文の写しにあるテーブル `r` が、見えるテーブル `x` のすべての列を、宣言の順に持つこと。`t` は、文が変えるテーブル。 -/
structure OfTable (r : RawTarget) (x : ScopeTable) (t : Target) : Prop where
  name : t.name = x.name
  columns : t.cols = r.1.all
  declared : r.1.all.map (fun c => (c.name, c.type)) = x.cols
  whole : r.2.2.1 = List.range x.cols.length
  limits : t.limits = x.limits

theorem targetOf_ofTable {s : Scope} {r : RawTarget} {t : Target} {x : ScopeTable} (h : s.targetOf r = .ok (t, x)) : s.table? r.2.1 = some x ∧ OfTable r x t := by
  unfold Scope.targetOf at h
  split at h
  · cases h
  · rename_i y hy
    split at h
    · rename_i hc
      cases h; exact ⟨hy, rfl, rfl, hc.1, hc.2, rfl⟩
    · cases h

/-- 題名: 行を変える文の写しから作るコマンドは、文がテーブルにすることをする

**例えば、`INSERT INTO t (b, a) VALUES (1, 2)` のコマンドは、列 `a` に 2 を、列 `b` に 1 を入れる。**

文の前に置く問い合わせ（`Target.beside`）は、落とす行の上の計算のエラーを許すためのもので、行を返さない。

変数:
* `s` — 文が見るテーブルと変数
* `place` — 文の場所
* `vars` — 文が読むスクリプトの変数
* `r` — 文の写し
* `rt` — 写しにある、変えるテーブル
* `cs`、`s'` — 作ったコマンドの並びと、次の文が見るもの -/
theorem dml_does {s s' : Scope} {place : Option String} {vars : List (Col × String)} {r : RawStmt} {rt : RawTarget} {cs : List Command} (hr : table? r = some rt)
    (h : r.commands s place vars = .ok (cs, s')) :
    ∃ x t d, s.table? rt.2.1 = some x ∧ OfTable rt x t ∧ Does t (DefaultIs t x.defaults) vars r d ∧ (cs = [.dml t d] ∨ cs = t.changed d) := by
  cases r with
  | insert _ mode cols src out rows access =>
    cases hr
    dsimp only [RawStmt.commands] at h
    obtain ⟨⟨t, x⟩, ht, h⟩ := bind_ok.1 h
    obtain ⟨hx, hn⟩ := targetOf_ofTable ht
    dsimp only at h
    by_cases hm : mode = "OR_ERROR"
    case neg => rw [ite_eq_left hm] at h; cases h
    subst hm
    rw [ite_eq_right (by simp)] at h
    split at h
    · obtain ⟨row, h1, h⟩ := bind_ok.1 h
      cases h; exact ⟨x, t, _, hx, hn, .insertQuery (rowOf_row h1), .inl rfl⟩
    · obtain ⟨new, h1, h⟩ := bind_ok.1 h
      cases h
      exact ⟨x, t, _, hx, hn, .insertRows nofun (Each.map_right.1 (Each.mono (fun _ _ hh => ⟨rfl, rowOf_row hh⟩) (mapV_each h1))), .inl rfl⟩
    · cases h
  | update _ access cond items source =>
    cases hr
    dsimp only [RawStmt.commands] at h
    obtain ⟨⟨t, x⟩, ht, h⟩ := bind_ok.1 h
    obtain ⟨hx, hn⟩ := targetOf_ofTable ht
    obtain ⟨sets, h1, h⟩ := bind_ok.1 h
    refine ⟨x, t, ?_⟩
    cases source with
    | some q => cases h; exact ⟨_, hx, hn, .updateFrom (setsOf_changed h1), .inr rfl⟩
    | none => cases vars with
      | nil => cases h; exact ⟨_, hx, hn, .update rfl (setsOf_sets h1), .inr rfl⟩
      | cons v vs => cases h; exact ⟨_, hx, hn, .updateVars nofun (setsOf_changed h1), .inr rfl⟩
  | delete _ access cond =>
    cases hr
    dsimp only [RawStmt.commands] at h
    obtain ⟨⟨t, x⟩, ht, h⟩ := bind_ok.1 h
    obtain ⟨hx, hn⟩ := targetOf_ofTable ht
    refine ⟨x, t, ?_⟩
    cases vars with
    | nil => cases h; exact ⟨_, hx, hn, .delete rfl, .inl rfl⟩
    | cons v vs => cases h; exact ⟨_, hx, hn, .deleteVars nofun, .inl rfl⟩
  | merge _ access source on clauses =>
    cases hr
    dsimp only [RawStmt.commands] at h
    obtain ⟨⟨t, x⟩, ht, h⟩ := bind_ok.1 h
    obtain ⟨hx, hn⟩ := targetOf_ofTable ht
    obtain ⟨ds, h1, h⟩ := bind_ok.1 h
    cases h
    exact ⟨x, t, _, hx, hn, .merge (Each.mono (fun _ _ hh => clauseOf_does hh) (mapV_each h1)), .inr rfl⟩
  | truncate _ =>
    cases hr
    dsimp only [RawStmt.commands] at h
    obtain ⟨⟨t, x⟩, ht, h⟩ := bind_ok.1 h
    obtain ⟨hx, hn⟩ := targetOf_ofTable ht
    cases h; exact ⟨x, t, _, hx, hn, .truncate, .inl rfl⟩
  | _ => cases hr

end Flowtract.GoogleSql.Tree.Change
