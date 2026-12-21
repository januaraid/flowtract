import Flowtract.GoogleSql.Exact
import Flowtract.GoogleSql.Resolved.Convert

/-!
# Flowtract.GoogleSql.Resolved.Preserve — the conversion keeps the meaning

Two semantics are stated separately: `QueryStmt.sem` on the tree of the analyzer, over
tables with every declared column (`Flowtract.GoogleSql.Resolved.Sem`), and `GoogleSql.srcSem` on the
positional query, over tables of the value model (`Flowtract.GoogleSql.Source`). Neither is
defined through the other or through `convert`. The theorems here connect them.

* `convert_preserves` — for a statement that `convert` accepts and a database that
  conforms to the declared schemas, the permitted outcomes of the statement are **exactly**
  the permitted outcomes of the converted query on the erased database. It is an
  equivalence, not only the inclusion soundness needs: the two semantics give an engine
  the same freedom (an expression may be evaluated, and may fail, on a row the filter
  drops; see the module text of `Flowtract.GoogleSql.Resolved.Sem`).
* `unread_irrelevant` — two conforming databases with the same erasure give a converted
  statement the same permitted outcomes. The erasure keeps every row (multiplicity and
  order) and every value and NULL of the columns of the value model, and drops exactly
  the columns of types without value semantics; so the content of those columns can
  change neither the rows of the result, nor their number, nor whether the statement may
  fail.
* `derived_types_eq` — the column types of `derivedColumns` are the output schema of the
  converted query whenever that query type-checks.
* `erase_hasSchema` — the rows of an erased table have the schema of the value model.

## What these theorems do not establish (trust boundaries)

* That `QueryStmt.sem` is the meaning GoogleSQL / BigQuery gives to these nodes of the
  Resolved AST, including the stated freedom of evaluation. It is a definition written
  from the documentation of the nodes; it is not compared with an engine here.
* The step from SQL text and catalog to the Resolved AST (the GoogleSQL analyzer), and the
  reading of the analyzer's output into `QueryStmt`.
* That the real table has the declared schema (`FullConforms` is a hypothesis: the outside
  premise in the form of the model).
* Nothing is proved about a statement `convert` refuses.
-/

namespace Flowtract.GoogleSql.Resolved

open Flowtract
open Flowtract.GoogleSql (SqlType Value Res Env SqlError okAll Pointwise Row Table)

variable {U : Type}

/-! ## Lists related position by position -/

theorem pointwise_nil_iff {α β : Type} {R : α → β → Prop} {l : List β} :
    Pointwise R [] l ↔ l = [] :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .nil⟩

theorem pointwise_cons_iff {α β : Type} {R : α → β → Prop} {a : α} {as : List α} {l : List β} :
    Pointwise R (a :: as) l ↔ ∃ b bs, R a b ∧ Pointwise R as bs ∧ l = b :: bs :=
  ⟨fun h => by cases h with | cons hab hrest => exact ⟨_, _, hab, hrest, rfl⟩,
   fun ⟨_, _, hab, hrest, hl⟩ => hl ▸ .cons hab hrest⟩

theorem pointwise_imp_mem {α β : Type} {R S : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, (∀ a ∈ as, ∀ b, R a b → S a b) → Pointwise R as bs →
      Pointwise S as bs
  | _, _, _, .nil => .nil
  | _, _, h, .cons hab hrest =>
    .cons (h _ List.mem_cons_self _ hab)
      (pointwise_imp_mem (fun a ha => h a (List.mem_cons_of_mem _ ha)) hrest)

theorem pointwise_map_left {α α' β : Type} {R : α' → β → Prop} (f : α → α') :
    ∀ {as : List α} {bs : List β},
      Pointwise R (as.map f) bs ↔ Pointwise (fun a b => R (f a) b) as bs
  | [], bs => by simp only [List.map_nil, pointwise_nil_iff]
  | a :: as, bs => by
    simp only [List.map_cons, pointwise_cons_iff, pointwise_map_left f (as := as)]

/-- Related inputs with equivalent row relations give the same related outputs. -/
theorem pointwise_transport {α β γ : Type} {E : α → γ → Prop} {R : α → β → Prop}
    {S : γ → β → Prop} (h : ∀ a c, E a c → ∀ y, R a y ↔ S c y) :
    ∀ {as : List α} {cs : List γ}, Pointwise E as cs →
      ∀ ys, Pointwise R as ys ↔ Pointwise S cs ys
  | _, _, .nil, ys => by simp only [pointwise_nil_iff]
  | _, _, .cons hac hrest, ys => by
    simp only [pointwise_cons_iff, h _ _ hac, pointwise_transport h hrest]

theorem pointwise_comp {α β γ : Type} {R : α → β → Prop} {S : β → γ → Prop} :
    ∀ {as : List α} {cs : List γ},
      (∃ bs, Pointwise R as bs ∧ Pointwise S bs cs) ↔
        Pointwise (fun a c => ∃ b, R a b ∧ S b c) as cs
  | [], cs => by
    constructor
    · rintro ⟨bs, h₁, h₂⟩
      cases h₁
      cases h₂
      exact .nil
    · intro h
      cases h
      exact ⟨[], .nil, .nil⟩
  | a :: as, cs => by
    constructor
    · rintro ⟨bs, h₁, h₂⟩
      cases h₁ with
      | cons hab hrest =>
        cases h₂ with
        | cons hbc hrest' => exact .cons ⟨_, hab, hbc⟩ (pointwise_comp.1 ⟨_, hrest, hrest'⟩)
    · intro h
      cases h with
      | cons hac hrest =>
        obtain ⟨b, hab, hbc⟩ := hac
        obtain ⟨bs, h₁, h₂⟩ := pointwise_comp.2 hrest
        exact ⟨b :: bs, .cons hab h₁, .cons hbc h₂⟩

/-- One row through a filter step `F` and then, if it is kept, through a step `G`. -/
abbrev chainStep {α β γ : Type} (F : α → Option β → Prop) (G : β → γ → Prop) (a : α)
    (y : Option γ) : Prop :=
  ∃ x, F a x ∧
    match x with
    | none => y = none
    | some b => ∃ c, G b c ∧ y = some c

/-- A row-wise filter followed by a row-wise map, as one row-wise step. -/
theorem pointwise_filter_chain {α β γ : Type} {F : α → Option β → Prop} {G : β → γ → Prop} :
    ∀ (as : List α) (cs : List γ),
      (∃ xs, Pointwise F as xs ∧ Pointwise G (xs.filterMap id) cs) ↔
        ∃ ys : List (Option γ), Pointwise (chainStep F G) as ys ∧ cs = ys.filterMap id
  | [], cs => by
    constructor
    · rintro ⟨xs, h₁, h₂⟩
      cases h₁
      cases h₂
      exact ⟨[], .nil, rfl⟩
    · rintro ⟨ys, h₁, rfl⟩
      cases h₁
      exact ⟨[], .nil, .nil⟩
  | a :: as, cs => by
    constructor
    · rintro ⟨xs, h₁, h₂⟩
      cases h₁ with
      | @cons _ x _ xs' hax hrest =>
        cases x with
        | none =>
          obtain ⟨ys, hys, rfl⟩ := (pointwise_filter_chain as cs).1 ⟨xs', hrest, h₂⟩
          exact ⟨none :: ys, .cons ⟨none, hax, rfl⟩ hys, rfl⟩
        | some b =>
          cases h₂ with
          | @cons _ c _ cs' hbc hrest' =>
            obtain ⟨ys, hys, rfl⟩ := (pointwise_filter_chain as cs').1 ⟨xs', hrest, hrest'⟩
            exact ⟨some c :: ys, .cons ⟨some b, hax, c, hbc, rfl⟩ hys, rfl⟩
    · rintro ⟨ys, h₁, rfl⟩
      cases h₁ with
      | @cons _ y _ ys' hay hrest =>
        obtain ⟨x, hax, hm⟩ := hay
        obtain ⟨xs, hxs, hg⟩ := (pointwise_filter_chain as _).2 ⟨ys', hrest, rfl⟩
        cases x with
        | none =>
          cases hm
          exact ⟨none :: xs, .cons hax hxs, hg⟩
        | some b =>
          obtain ⟨c, hbc, rfl⟩ := hm
          exact ⟨some b :: xs, .cons hax hxs, .cons hbc hg⟩

/-! ## Erasure -/

theorem eraseRow_get : ∀ {kept : List Nat} {rF : FullRow U} {r : Row},
    eraseRow kept rF = some r → ∀ (p i : Nat), kept[p]? = some i →
      ∃ x, rF[i]? = some (Cell.v x) ∧ r[p]? = some x
  | [], _, _, _, p, i, hp => by simp at hp
  | j :: js, rF, r, h, p, i, hp => by
    simp only [eraseRow] at h
    split at h
    · rename_i x rest hx hrest
      cases h
      cases p with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
        subst hp
        exact ⟨x, hx, rfl⟩
      | succ p =>
        simp only [List.getElem?_cons_succ] at hp
        simpa using eraseRow_get hrest p i hp
    · cases h

theorem eraseRow_some : ∀ {kept : List Nat} {rF : FullRow U},
    (∀ i ∈ kept, ∃ x, rF[i]? = some (Cell.v x)) → ∃ r, eraseRow kept rF = some r
  | [], _, _ => ⟨[], rfl⟩
  | j :: js, rF, h => by
    obtain ⟨x, hx⟩ := h j List.mem_cons_self
    obtain ⟨rest, hrest⟩ := eraseRow_some (kept := js) (rF := rF)
      fun i hi => h i (List.mem_cons_of_mem _ hi)
    exact ⟨x :: rest, by simp only [eraseRow, hx, hrest]⟩

theorem eraseRows_pointwise {kept : List Nat} : ∀ {rows : List (FullRow U)} {rows₀ : Table},
    eraseRows kept rows = some rows₀ →
      Pointwise (fun rF r => eraseRow kept rF = some r) rows rows₀
  | [], _, h => by
    simp only [eraseRows, Option.some.injEq] at h
    subst h
    exact .nil
  | rF :: rows, _, h => by
    simp only [eraseRows] at h
    split at h
    · rename_i a b ha hb
      cases h
      exact .cons ha (eraseRows_pointwise hb)
    · cases h

theorem eraseRows_some {kept : List Nat} : ∀ {rows : List (FullRow U)},
    (∀ rF ∈ rows, ∃ r, eraseRow kept rF = some r) → ∃ rows₀, eraseRows kept rows = some rows₀
  | [], _ => ⟨[], rfl⟩
  | rF :: rows, h => by
    obtain ⟨a, ha⟩ := h rF List.mem_cons_self
    obtain ⟨b, hb⟩ := eraseRows_some (rows := rows) fun x hx => h x (List.mem_cons_of_mem _ hx)
    exact ⟨a :: b, by simp only [eraseRows, ha, hb]⟩

theorem layoutOf_find (schemas : List Schema.Table) (name : String) :
    (layoutOf schemas).find name = (schemas.find? (·.table == name)).map (·.kept) := by
  induction schemas with
  | nil => rfl
  | cons t ts ih =>
    simp only [layoutOf, Layout.find, List.map_cons, List.find?_cons] at ih ⊢
    cases h : t.table == name with
    | true => rfl
    | false => exact ih

/-- A row that conforms to the declaration has a value at every kept position. -/
theorem rowConforms_erase {t : Schema.Table} {rF : FullRow U} (h : RowConforms t rF) :
    ∃ r, eraseRow t.kept rF = some r := by
  apply eraseRow_some
  intro i hi
  simp only [Schema.Table.kept, List.mem_map] at hi
  obtain ⟨⟨i', s⟩, hmem, rfl⟩ := hi
  obtain ⟨c, hc, hs⟩ := Schema.Table.keptTyped_mem hmem
  obtain ⟨x, hx, -⟩ := h.2 i' c s hc hs
  exact ⟨x, hx⟩

section Declared

variable {schemas : List Schema.Table} {name : String} {t : Schema.Table} {db : FullDb U}

theorem erase_eq (ht : schemas.find? (·.table == name) = some t) :
    erase (layoutOf schemas) db name = (db name).bind (eraseRows t.kept) := by
  simp only [erase, layoutOf_find, ht, Option.map_some]
  cases db name <;> rfl

/-- In a conforming database every row of a declared table can be erased. -/
theorem conforms_eraseRows (ht : schemas.find? (·.table == name) = some t)
    (hdb : FullConforms schemas db) {rows : List (FullRow U)} (hrows : db name = some rows) :
    ∃ rows₀, eraseRows t.kept rows = some rows₀ := by
  have hmem : t ∈ schemas := List.mem_of_find?_eq_some ht
  have hname : t.table = name := by simpa using List.find?_some ht
  exact eraseRows_some fun rF hrF => rowConforms_erase (hdb t hmem rows (hname ▸ hrows) rF hrF)

end Declared

/-! ## Scope of a table scan -/

theorem slotOf_value {table : String} {t : Schema.Table} {col : ScanCol} {p : Nat} {s : SqlType}
    (h : slotOf table t col = .ok (.value p s)) :
    t.modelPos col.index = some (p, s) ∧ col.type = .known s := by
  simp only [slotOf] at h
  split at h
  · cases h
  · split at h
    · split at h
      · rename_i s₁ p₁ s₂ hty hpos
        split at h
        · rename_i heq
          cases h
          exact ⟨heq ▸ hpos, hty⟩
        · cases h
      · split at h <;> cases h
      · cases h
    · cases h

/-- 意味: 走査の範囲（識別番号が値のモデルの何に当たるか）と、走査が出す行 `ρ`、値のモデルの
行 `r` が合っていること。値のモデルの位置 `p` に当たる識別番号は、`ρ` で値に結び付いていて、
その値が `r` の位置 `p` にある。 -/
def ScopeAgrees (sc : Scope) (ρ : Binding U) (r : Row) : Prop :=
  ∀ c p s, lookupId c sc = some (.value p s) → ∃ x, ρ c = some (Cell.v x) ∧ r[p]? = some x

/-- The row a table scan makes of a full row agrees with the erased row. -/
theorem scope_binding {table : String} {t : Schema.Table} {rF : FullRow U} {r : Row}
    (hr : eraseRow t.kept rF = some r) : ∀ {cols : List ScanCol} {sc : Scope},
      scopeOf table t cols = .ok sc → ScopeAgrees sc (bindRow cols rF) r
  | [], sc, h, c, p, s, hl => by
    simp only [scopeOf, Except.ok.injEq] at h
    subst h
    simp [lookupId] at hl
  | col :: rest, sc, h, c, p, s, hl => by
    simp only [scopeOf] at h
    split at h
    · rename_i sl sc' hsl hsc'
      cases h
      simp only [lookupId] at hl
      simp only [bindRow]
      by_cases hc : col.id = c
      · simp only [hc, ↓reduceIte, Option.some.injEq] at hl ⊢
        subst hl
        exact eraseRow_get hr p col.index (Schema.Table.modelPos_spec (slotOf_value hsl).1).1
      · simp only [hc, ↓reduceIte] at hl ⊢
        exact scope_binding hr hsc' c p s hl
    · cases h
    · cases h

/-- A value slot of the scope is a column of the scan with that type, at a position of
the model schema with that type. -/
theorem scope_model {table : String} {t : Schema.Table} : ∀ {cols : List ScanCol} {sc : Scope},
    scopeOf table t cols = .ok sc → ∀ c p s, lookupId c sc = some (.value p s) →
      t.modelSchema[p]? = some s ∧
        ∃ col, cols.find? (·.id == c) = some col ∧ col.type = .known s
  | [], sc, h, c, p, s, hl => by
    simp only [scopeOf, Except.ok.injEq] at h
    subst h
    simp [lookupId] at hl
  | col :: rest, sc, h, c, p, s, hl => by
    simp only [scopeOf] at h
    split at h
    · rename_i sl sc' hsl hsc'
      cases h
      simp only [lookupId] at hl
      by_cases hc : col.id = c
      · simp only [hc, ↓reduceIte, Option.some.injEq] at hl
        subst hl
        obtain ⟨hpos, hty⟩ := slotOf_value hsl
        exact ⟨(Schema.Table.modelPos_spec hpos).2, col, by simp [hc], hty⟩
      · simp only [hc, ↓reduceIte] at hl
        obtain ⟨hm, col', hfind, hty⟩ := scope_model hsc' c p s hl
        exact ⟨hm, col', by simp [hc, hfind], hty⟩
    · cases h
    · cases h

/-! ## Expressions -/

section Exprs

variable (env : Env) {table : String} {sc : Scope} {ρ : Binding U} {r : Row}

mutual
/-- A converted expression has, on the erased row, exactly the results the expression of
the tree has on the row of the scan. -/
theorem toSql_sem (hb : ScopeAgrees sc ρ r) : ∀ (e : Expr) (e' : GoogleSql.Expr),
    e.toSql table sc = .ok e' → ∀ res, e.Sem env ρ res ↔ e'.Sem env r res
  | .colRef c t, e', h, res => by
    simp only [Expr.toSql] at h
    split at h
    · rename_i p s hl
      split at h
      · cases h
        obtain ⟨x, hx, hr⟩ := hb c p s hl
        simp only [Expr.Sem, GoogleSql.Expr.Sem, hx, hr]
      · cases h
    · cases h
    · cases h
  | .lit t v, e', h, res => by
    simp only [Expr.toSql, Except.ok.injEq] at h
    subst h
    simp only [Expr.Sem, GoogleSql.Expr.Sem]
  | .call f sig args, e', h, res => by
    simp only [Expr.toSql] at h
    split at h
    · rename_i as has
      cases h
      simp only [Expr.Sem, GoogleSql.Expr.Sem]
      constructor
      · rintro ⟨rs, hrs, hap⟩
        exact ⟨rs, (toSqlList_sem hb args as has rs).1 hrs, hap⟩
      · rintro ⟨rs, hrs, hap⟩
        exact ⟨rs, (toSqlList_sem hb args as has rs).2 hrs, hap⟩
    · cases h
theorem toSqlList_sem (hb : ScopeAgrees sc ρ r) : ∀ (es : List Expr) (es' : List GoogleSql.Expr),
    Expr.toSqlList table sc es = .ok es' →
      ∀ rs, Expr.SemAll env ρ es rs ↔ GoogleSql.Expr.SemAll env r es' rs
  | [], es', h, rs => by
    simp only [Expr.toSqlList, Except.ok.injEq] at h
    subst h
    simp only [Expr.SemAll, GoogleSql.Expr.SemAll]
  | a :: as, es', h, rs => by
    simp only [Expr.toSqlList] at h
    split at h
    · rename_i a' as' ha has
      cases h
      simp only [Expr.SemAll, GoogleSql.Expr.SemAll]
      constructor
      · rintro ⟨x, rest, hx, hrest, rfl⟩
        exact ⟨x, rest, (toSql_sem hb a a' ha x).1 hx, (toSqlList_sem hb as as' has rest).1 hrest, rfl⟩
      · rintro ⟨x, rest, hx, hrest, rfl⟩
        exact ⟨x, rest, (toSql_sem hb a a' ha x).2 hx, (toSqlList_sem hb as as' has rest).2 hrest, rfl⟩
    · cases h
    · cases h
end

theorem semAll_length : ∀ {es : List Expr} {rs : List Res},
    Expr.SemAll env ρ es rs → rs.length = es.length
  | [], rs, h => by
    simp only [Expr.SemAll] at h
    subst h
    rfl
  | a :: as, rs, h => by
    simp only [Expr.SemAll] at h
    obtain ⟨x, rest, -, hrest, rfl⟩ := h
    simp [semAll_length hrest]

end Exprs

/-! ## The SELECT list: computed columns and table columns in output order -/

/-- The result shown for an output column that is a column of the table. -/
def cellRes (ρ : Binding U) (id : ColId) : Res :=
  match ρ id with
  | some (.v x) => .ok x
  | _ => .ok none

/-- Proof device: the results of the SELECT list of the positional model, made of the
results `rs` of the computed columns (consumed in order) and the cells of the table
columns, in output order. It follows the recursion of `selectOf`. -/
def weave (ρ : Binding U) : List (String × ColId) → List (ColId × Expr) → List Res → List Res
  | [], _, _ => []
  | (_, id) :: os, [], rs => cellRes ρ id :: weave ρ os [] rs
  | (_, id) :: os, (cid, e) :: comp, rs =>
    if id = cid then
      match rs with
      | x :: rs' => x :: weave ρ os comp rs'
      | [] => []
    else cellRes ρ id :: weave ρ os ((cid, e) :: comp) rs

theorem passSlot_ok {table : String} {sc : Scope} {id : ColId} {p : Nat}
    (h : passSlot table sc id = .ok p) : ∃ s, lookupId id sc = some (.value p s) := by
  simp only [passSlot] at h
  split at h
  · rename_i p' s hl
    cases h
    exact ⟨s, hl⟩
  · cases h
  · cases h

theorem extend_of_not_mem (ρ : Binding U) {k : ColId} : ∀ (ids : List ColId) (vs : List Value),
    k ∉ ids → extend ρ ids vs k = ρ k
  | [], _, _ => by simp only [extend]
  | _ :: _, [], _ => by simp only [extend]
  | c :: cs, x :: xs, h => by
    have hc : c ≠ k := fun hck => h (hck ▸ List.mem_cons_self)
    simp only [extend, hc, ↓reduceIte]
    exact extend_of_not_mem ρ cs xs fun hk => h (List.mem_cons_of_mem _ hk)

theorem outCell_congr {β β' : Binding U} {oc : String × ColId} (h : β oc.2 = β' oc.2)
    (x : Value) : OutCell β oc x ↔ OutCell β' oc x := by
  simp only [OutCell, h]

section Select

variable (env : Env) {table : String} {sc : Scope} {ρ : Binding U} {r : Row}

/-- The results of the converted SELECT list on the erased row are exactly the weavings
of the results of the computed columns on the row of the scan. -/
theorem select_sem (hb : ScopeAgrees sc ρ r) :
    ∀ (output : List (String × ColId)) (comp : List (ColId × Expr)) (sel : List GoogleSql.Expr),
      selectOf table sc output comp = .ok sel → ∀ rs',
        GoogleSql.Expr.SemAll env r sel rs' ↔
          ∃ rs, Expr.SemAll env ρ (comp.map (·.2)) rs ∧ rs' = weave ρ output comp rs
  | [], [], sel, h, rs' => by
    simp only [selectOf, Except.ok.injEq] at h
    subst h
    simp [GoogleSql.Expr.SemAll, Expr.SemAll, weave]
  | [], (cid, e) :: comp, sel, h, rs' => by simp [selectOf] at h
  | (n, id) :: os, [], sel, h, rs' => by
    simp only [selectOf] at h
    split at h
    · rename_i p sel' hp hsel
      cases h
      obtain ⟨s, hl⟩ := passSlot_ok hp
      obtain ⟨x, hx, hr⟩ := hb id p s hl
      have ih := select_sem hb os [] sel' hsel
      simp only [GoogleSql.Expr.SemAll, GoogleSql.Expr.Sem, hr, weave, cellRes, hx]
      constructor
      · rintro ⟨y, rest, rfl, hrest, rfl⟩
        obtain ⟨rs, hrs, rfl⟩ := (ih rest).1 hrest
        exact ⟨rs, hrs, rfl⟩
      · rintro ⟨rs, hrs, rfl⟩
        exact ⟨_, _, rfl, (ih _).2 ⟨rs, hrs, rfl⟩, rfl⟩
    · cases h
    · cases h
  | (n, id) :: os, (cid, e) :: comp, sel, h, rs' => by
    simp only [selectOf] at h
    split at h
    · rename_i hid
      subst hid
      split at h
      · cases h
      · split at h
        · rename_i e' sel' he hsel
          cases h
          have ih := select_sem hb os comp sel' hsel
          simp only [GoogleSql.Expr.SemAll, List.map_cons, Expr.SemAll]
          constructor
          · rintro ⟨y, rest, hy, hrest, rfl⟩
            obtain ⟨rs, hrs, rfl⟩ := (ih rest).1 hrest
            exact ⟨y :: rs, ⟨y, rs, (toSql_sem env hb e e' he y).2 hy, hrs, rfl⟩, by simp [weave]⟩
          · rintro ⟨_, ⟨y, rs, hy, hrs, rfl⟩, rfl⟩
            exact ⟨y, _, (toSql_sem env hb e e' he y).1 hy, (ih _).2 ⟨rs, hrs, rfl⟩, by simp [weave]⟩
        · cases h
        · cases h
    · rename_i hid
      split at h
      · cases h
      · split at h
        · rename_i p sel' hp hsel
          cases h
          obtain ⟨s, hl⟩ := passSlot_ok hp
          obtain ⟨x, hx, hr⟩ := hb id p s hl
          have ih := select_sem hb os ((cid, e) :: comp) sel' hsel
          simp only [GoogleSql.Expr.SemAll, GoogleSql.Expr.Sem, hr, weave, hid, ↓reduceIte, cellRes, hx]
          constructor
          · rintro ⟨y, rest, rfl, hrest, rfl⟩
            obtain ⟨rs, hrs, rfl⟩ := (ih rest).1 hrest
            exact ⟨rs, hrs, rfl⟩
          · rintro ⟨rs, hrs, rfl⟩
            exact ⟨_, _, rfl, (ih _).2 ⟨rs, hrs, rfl⟩, rfl⟩
        · cases h
        · cases h

theorem cellRes_not_error (ρ : Binding U) (id : ColId) (e : SqlError) :
    cellRes ρ id ≠ .error e := by
  simp only [cellRes]
  split <;> simp

/-- An error among the woven results is an error of a computed column. -/
theorem weave_error :
    ∀ (output : List (String × ColId)) (comp : List (ColId × Expr)) (sel : List GoogleSql.Expr),
      selectOf table sc output comp = .ok sel → ∀ rs : List Res, rs.length = comp.length →
        ∀ e, (.error e ∈ weave ρ output comp rs ↔ .error e ∈ rs)
  | [], [], sel, h, rs, hlen, e => by
    cases rs with
    | nil => simp [weave]
    | cons _ _ => simp at hlen
  | [], (cid, e') :: comp, sel, h, rs, hlen, e => by simp [selectOf] at h
  | (n, id) :: os, [], sel, h, rs, hlen, e => by
    simp only [selectOf] at h
    split at h
    · rename_i p sel' hp hsel
      have ih := weave_error os [] sel' hsel rs hlen e
      simp only [weave, List.mem_cons, ih]
      exact ⟨fun h' => h'.elim (fun h'' => absurd h''.symm (cellRes_not_error ρ id e)) fun h'' => h'', Or.inr⟩
    · cases h
    · cases h
  | (n, id) :: os, (cid, e') :: comp, sel, h, rs, hlen, e => by
    simp only [selectOf] at h
    split at h
    · rename_i hid
      subst hid
      split at h
      · cases h
      · split at h
        · rename_i e'' sel' he hsel
          cases rs with
          | nil => simp at hlen
          | cons y rs₁ =>
            have ih := weave_error os comp sel' hsel rs₁ (by simpa using hlen) e
            simp only [weave, ↓reduceIte, List.mem_cons, ih]
        · cases h
        · cases h
    · rename_i hid
      split at h
      · cases h
      · split at h
        · rename_i p sel' hp hsel
          have ih := weave_error os ((cid, e') :: comp) sel' hsel rs hlen e
          simp only [weave, hid, ↓reduceIte, List.mem_cons, ih]
          exact ⟨fun h' => h'.elim (fun h'' => absurd h''.symm (cellRes_not_error ρ id e)) fun h'' => h'',
            Or.inr⟩
        · cases h
        · cases h

theorem okAll_cons_eq {x : Res} {xs : List Res} {row : Row} (h : x :: xs = okAll row) :
    ∃ v row', row = v :: row' ∧ x = .ok v ∧ xs = okAll row' := by
  cases row with
  | nil => simp [okAll] at h
  | cons v row' =>
    simp only [okAll, List.map_cons, List.cons.injEq] at h
    exact ⟨v, row', rfl, h.1, h.2⟩

/-- The woven results are the values `row` exactly when the computed columns have values
and `row` shows the output columns of the row extended by those values. -/
theorem weave_ok (hb : ScopeAgrees sc ρ r) :
    ∀ (output : List (String × ColId)) (comp : List (ColId × Expr)) (sel : List GoogleSql.Expr),
      selectOf table sc output comp = .ok sel → ∀ rs : List Res, rs.length = comp.length →
        ∀ row : Row, (weave ρ output comp rs = okAll row ↔
          ∃ vs, rs = okAll vs ∧
            Pointwise (OutCell (extend ρ (comp.map (·.1)) vs)) output row)
  | [], [], sel, h, rs, hlen, row => by
    cases rs with
    | cons _ _ => simp at hlen
    | nil =>
      simp only [weave]
      constructor
      · intro h'
        cases row with
        | nil => exact ⟨[], rfl, .nil⟩
        | cons _ _ => simp [okAll] at h'
      · rintro ⟨vs, -, hp⟩
        cases hp
        rfl
  | [], (cid, e') :: comp, sel, h, rs, hlen, row => by simp [selectOf] at h
  | (n, id) :: os, [], sel, h, rs, hlen, row => by
    simp only [selectOf] at h
    split at h
    · rename_i p sel' hp hsel
      obtain ⟨s, hl⟩ := passSlot_ok hp
      obtain ⟨x, hx, -⟩ := hb id p s hl
      have ih := weave_ok hb os [] sel' hsel rs hlen
      simp only [weave, cellRes, hx]
      constructor
      · intro h'
        obtain ⟨v, row', rfl, hv, hrest⟩ := okAll_cons_eq h'
        cases hv
        obtain ⟨vs, hrs, hpw⟩ := (ih row').1 hrest
        exact ⟨vs, hrs, .cons (by simp [OutCell, extend, hx]) hpw⟩
      · rintro ⟨vs, hrs, hpw⟩
        cases hpw with
        | @cons _ y _ row' hcell hrest =>
          have hy : y = x := by simpa [OutCell, extend, hx] using hcell
          subst hy
          have := (ih row').2 ⟨vs, hrs, hrest⟩
          simp [this, okAll]
    · cases h
    · cases h
  | (n, id) :: os, (cid, e') :: comp, sel, h, rs, hlen, row => by
    simp only [selectOf] at h
    split at h
    · rename_i hid
      subst hid
      split at h
      · cases h
      · rename_i hnot
        split at h
        · rename_i e'' sel' he hsel
          cases rs with
          | nil => simp at hlen
          | cons y rs₁ =>
            have ih := weave_ok hb os comp sel' hsel rs₁ (by simpa using hlen)
            have hagree : ∀ (v : Value) (vs₁ : List Value), ∀ oc ∈ os,
                extend ρ (id :: comp.map (·.1)) (v :: vs₁) oc.2 =
                  extend ρ (comp.map (·.1)) vs₁ oc.2 := by
              intro v vs₁ oc hoc
              have hne : id ≠ oc.2 := fun heq => hnot (heq ▸ List.mem_map_of_mem hoc)
              simp only [extend, hne, ↓reduceIte]
            simp only [weave, ↓reduceIte, List.map_cons]
            constructor
            · intro h'
              obtain ⟨v, row', rfl, rfl, hrest⟩ := okAll_cons_eq h'
              obtain ⟨vs₁, rfl, hpw⟩ := (ih row').1 hrest
              refine ⟨v :: vs₁, rfl, .cons (by simp [OutCell, extend]) ?_⟩
              exact pointwise_imp_mem
                (fun oc hoc b hb' => (outCell_congr (hagree v vs₁ oc hoc) b).2 hb') hpw
            · rintro ⟨vs, hrs, hpw⟩
              cases vs with
              | nil => simp [okAll] at hrs
              | cons v vs₁ =>
                simp only [okAll, List.map_cons, List.cons.injEq] at hrs
                obtain ⟨rfl, rfl⟩ := hrs
                cases hpw with
                | @cons _ w _ row' hcell hrest =>
                  have hw : w = v := by simpa [OutCell, extend] using hcell
                  subst hw
                  have hrest' := pointwise_imp_mem
                    (fun oc hoc b hb' => (outCell_congr (hagree w vs₁ oc hoc) b).1 hb') hrest
                  have := (ih row').2 ⟨vs₁, rfl, hrest'⟩
                  simp [this, okAll]
        · cases h
        · cases h
    · rename_i hid
      split at h
      · cases h
      · rename_i hnot
        split at h
        · rename_i p sel' hp hsel
          obtain ⟨s, hl⟩ := passSlot_ok hp
          obtain ⟨x, hx, -⟩ := hb id p s hl
          have ih := weave_ok hb os ((cid, e') :: comp) sel' hsel rs hlen
          have hext : ∀ vs, extend ρ (cid :: comp.map (·.1)) vs id = some (Cell.v x) := by
            intro vs
            rw [extend_of_not_mem ρ _ vs (by
              simp only [List.mem_cons, not_or]
              exact ⟨hid, hnot⟩), hx]
          simp only [weave, hid, ↓reduceIte, cellRes, hx]
          constructor
          · intro h'
            obtain ⟨v, row', rfl, hv, hrest⟩ := okAll_cons_eq h'
            cases hv
            obtain ⟨vs, hrs, hpw⟩ := (ih row').1 hrest
            exact ⟨vs, hrs, .cons (by simp [OutCell, hext vs]) hpw⟩
          · rintro ⟨vs, hrs, hpw⟩
            cases hpw with
            | @cons _ y _ row' hcell hrest =>
              have hy : y = x := by simpa [OutCell, hext vs] using hcell
              subst hy
              have := (ih row').2 ⟨vs, hrs, hrest⟩
              simp [this, okAll]
        · cases h
        · cases h

/-- The converted SELECT list has the values `row` on the erased row exactly when the
projection of the tree has values and `row` shows its output columns. -/
theorem select_ok (hb : ScopeAgrees sc ρ r) {output : List (String × ColId)}
    {comp : List (ColId × Expr)} {sel : List GoogleSql.Expr}
    (hsel : selectOf table sc output comp = .ok sel) (row : Row) :
    GoogleSql.Expr.SemAll env r sel (okAll row) ↔
      ∃ vs, Expr.SemAll env ρ (comp.map (·.2)) (okAll vs) ∧
        Pointwise (OutCell (extend ρ (comp.map (·.1)) vs)) output row := by
  rw [select_sem env hb output comp sel hsel]
  constructor
  · rintro ⟨rs, hrs, hw⟩
    obtain ⟨vs, rfl, hp⟩ :=
      (weave_ok hb output comp sel hsel rs (by simpa using semAll_length env hrs) row).1 hw.symm
    exact ⟨vs, hrs, hp⟩
  · rintro ⟨vs, hvs, hp⟩
    exact ⟨okAll vs, hvs,
      ((weave_ok hb output comp sel hsel (okAll vs)
        (by simpa using semAll_length env hvs) row).2 ⟨vs, rfl, hp⟩).symm⟩

/-- The converted SELECT list may have the error `e` on the erased row exactly when a
computed column of the tree may have it. -/
theorem select_err (hb : ScopeAgrees sc ρ r) {output : List (String × ColId)}
    {comp : List (ColId × Expr)} {sel : List GoogleSql.Expr}
    (hsel : selectOf table sc output comp = .ok sel) (e : SqlError) :
    (∃ rs', GoogleSql.Expr.SemAll env r sel rs' ∧ .error e ∈ rs') ↔
      ∃ rs, Expr.SemAll env ρ (comp.map (·.2)) rs ∧ .error e ∈ rs := by
  constructor
  · rintro ⟨rs', hrs', he⟩
    obtain ⟨rs, hrs, rfl⟩ := (select_sem env hb output comp sel hsel rs').1 hrs'
    exact ⟨rs, hrs,
      (weave_error output comp sel hsel rs (by simpa using semAll_length env hrs) e).1 he⟩
  · rintro ⟨rs, hrs, he⟩
    exact ⟨weave ρ output comp rs, (select_sem env hb output comp sel hsel _).2 ⟨rs, hrs, rfl⟩,
      (weave_error output comp sel hsel rs (by simpa using semAll_length env hrs) e).2 he⟩

end Select

/-! ## One row: filter, projection and output against the positional query -/

section Rows

variable (env : Env) {table : String} {sc : Scope} {ρ : Binding U} {r : Row}
  {pred : Expr} {f : GoogleSql.Expr} {output : List (String × ColId)} {out : List ColId}
  {comp : List (ColId × Expr)} {sel : List GoogleSql.Expr}

/-- What filter, projection and output of the tree make of one row is what the converted
query makes of the erased row. -/
theorem row_sem (hb : ScopeAgrees sc ρ r) (hf : pred.toSql table sc = .ok f)
    (hsel : selectOf table sc output comp = .ok sel) (hout : ∀ oc ∈ output, oc.2 ∈ out)
    (x : Option Row) :
    chainStep (FilterStep env pred)
        (fun ρ₁ row => ∃ ρ₂, ProjectStep env out comp ρ₁ ρ₂ ∧ OutRow output ρ₂ row) ρ x ↔
      GoogleSql.Query.RowSem env { source := table, select := sel, filter := f } r x := by
  have hres : ∀ (vs : List Value) (row : Row),
      OutRow output (restrict out (extend ρ (comp.map (·.1)) vs)) row ↔
        Pointwise (OutCell (extend ρ (comp.map (·.1)) vs)) output row := by
    intro vs row
    have hcell : ∀ oc ∈ output, ∀ b,
        OutCell (restrict out (extend ρ (comp.map (·.1)) vs)) oc b ↔
          OutCell (extend ρ (comp.map (·.1)) vs) oc b := by
      intro oc hoc b
      exact outCell_congr (by simp only [restrict, hout oc hoc, ↓reduceIte]) b
    exact ⟨pointwise_imp_mem fun oc hoc b => (hcell oc hoc b).1,
      pointwise_imp_mem fun oc hoc b => (hcell oc hoc b).2⟩
  simp only [GoogleSql.Query.RowSem, FilterStep, chainStep]
  constructor
  · rintro ⟨y, ⟨v, hv, hcase⟩, hm⟩
    have hv' := (toSql_sem env hb pred f hf _).1 hv
    rcases hcase with ⟨hb₁, rfl⟩ | ⟨b, hb₁, hne, rfl⟩
    · obtain ⟨row, ⟨ρ₂, ⟨vs, hvs, rfl⟩, hrow⟩, rfl⟩ := hm
      exact ⟨v, hv', Or.inl ⟨hb₁, row,
        (select_ok env hb hsel row).2 ⟨vs, hvs, (hres vs row).1 hrow⟩, rfl⟩⟩
    · exact ⟨v, hv', Or.inr ⟨b, hb₁, hne, hm⟩⟩
  · rintro ⟨v, hv', hcase⟩
    have hv := (toSql_sem env hb pred f hf _).2 hv'
    rcases hcase with ⟨hb₁, row, hrow, rfl⟩ | ⟨b, hb₁, hne, rfl⟩
    · obtain ⟨vs, hvs, hpw⟩ := (select_ok env hb hsel row).1 hrow
      exact ⟨some ρ, ⟨v, hv, Or.inl ⟨hb₁, rfl⟩⟩, row,
        ⟨_, ⟨vs, hvs, rfl⟩, (hres vs row).2 hpw⟩, rfl⟩
    · exact ⟨none, ⟨v, hv, Or.inr ⟨b, hb₁, hne, rfl⟩⟩, rfl⟩

/-- The errors filter and projection of the tree may have on one row are the errors the
converted query may have on the erased row. -/
theorem row_err (hb : ScopeAgrees sc ρ r) (hf : pred.toSql table sc = .ok f)
    (hsel : selectOf table sc output comp = .ok sel) (e : SqlError) :
    (FilterErr env pred ρ e ∨ ProjectErr env comp ρ e) ↔
      GoogleSql.Query.RowErr env { source := table, select := sel, filter := f } r e := by
  simp only [GoogleSql.Query.RowErr, FilterErr, ProjectErr, select_err env hb hsel e]
  constructor
  · rintro ((h | ⟨v, hv, hb₁⟩) | h)
    · exact Or.inl ((toSql_sem env hb pred f hf _).1 h)
    · exact Or.inr (Or.inl ⟨v, (toSql_sem env hb pred f hf _).1 hv, hb₁⟩)
    · exact Or.inr (Or.inr h)
  · rintro (h | ⟨v, hv, hb₁⟩ | h)
    · exact Or.inl (Or.inl ((toSql_sem env hb pred f hf _).2 h))
    · exact Or.inl (Or.inr ⟨v, (toSql_sem env hb pred f hf _).2 hv, hb₁⟩)
    · exact Or.inr h

end Rows

/-! ## Statements -/

theorem scopeFault_none {cols : List ScanCol} {out : List ColId} {comp : List (ColId × Expr)}
    {output : List (String × ColId)} (h : scopeFault? cols out comp output = none) :
    ∀ oc ∈ output, oc.2 ∈ out := by
  simp only [scopeFault?] at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i hnone
        intro oc hoc
        have := List.find?_eq_none.1 hnone oc.2 (List.mem_map_of_mem hoc)
        simpa using this
  · cases h

theorem convertCore_ok {schemas : List Schema.Table} {output : List (String × ColId)}
    {name : String} {cols : List ScanCol} {pred : Expr} {out : List ColId}
    {comp : List (ColId × Expr)} {q : GoogleSql.Query}
    (h : convertCore schemas output name cols pred out comp = .ok q) :
    ∃ t sc f sel, schemas.find? (·.table == name) = some t ∧ scopeOf name t cols = .ok sc ∧
      (∀ oc ∈ output, oc.2 ∈ out) ∧ pred.toSql name sc = .ok f ∧
      selectOf name sc output comp = .ok sel ∧
      q = { source := name, select := sel, filter := f } := by
  simp only [convertCore] at h
  split at h
  · cases h
  · rename_i t ht
    split at h
    · cases h
    · rename_i sc hsc
      split at h
      · cases h
      · rename_i hfault
        split at h
        · rename_i f sel hf hsel
          cases h
          exact ⟨t, sc, f, sel, ht, hsc, scopeFault_none hfault, hf, hsel, rfl⟩
        · cases h
        · cases h

/-- Meaning preservation for the shape with a filter scan. -/
theorem convertCore_preserves (env : Env) {schemas : List Schema.Table}
    {output : List (String × ColId)} {name : String} {cols : List ScanCol} {pred : Expr}
    {out : List ColId} {comp : List (ColId × Expr)} {q : GoogleSql.Query} (db : FullDb U)
    (hc : convertCore schemas output name cols pred out comp = .ok q)
    (hdb : FullConforms schemas db) (o : Outcome Table) :
    QueryStmt.sem env ⟨output, .project (.filter (.table name cols) pred) out comp⟩ db o ↔
      GoogleSql.srcSem env q (erase (layoutOf schemas) db) o := by
  obtain ⟨t, sc, f, sel, ht, hsc, hout, hf, hsel, rfl⟩ := convertCore_ok hc
  have herase := erase_eq (db := db) ht
  have hrow : ∀ (rF : FullRow U) (r : Row), eraseRow t.kept rF = some r →
      ScopeAgrees sc (bindRow cols rF) r :=
    fun rF r hr => scope_binding hr hsc
  have hstep : ∀ (rF : FullRow U) (r : Row), eraseRow t.kept rF = some r → ∀ x,
      chainStep (FilterStep env pred)
          (fun ρ₁ row => ∃ ρ₂, ProjectStep env out comp ρ₁ ρ₂ ∧ OutRow output ρ₂ row)
          (bindRow cols rF) x ↔
        GoogleSql.Query.RowSem env { source := name, select := sel, filter := f } r x :=
    fun rF r hr x => row_sem env (hrow rF r hr) hf hsel hout x
  simp only [GoogleSql.srcSem, show GoogleSql.Query.OrderFree
    { source := name, select := sel, filter := f } from ⟨rfl, rfl⟩, ↓reduceIte, GoogleSql.srcCore,
    QueryStmt.sem, Scan.Rows, Scan.MayFail, Scan.Spec, GoogleSql.Query.Fails, herase]
  constructor
  · rintro (⟨bs, rows, tb, ⟨bs₀, ⟨_, xs, ⟨rowsF, hdbn, rfl⟩, hfs, rfl⟩, hps⟩, hrows, rfl, hperm⟩ |
      ⟨rfl, e, he⟩)
    · obtain ⟨rows₀, hr₀⟩ := conforms_eraseRows ht hdb hdbn
      have hpw := eraseRows_pointwise hr₀
      obtain ⟨ys, hys, rfl⟩ := (pointwise_filter_chain _ _).1
        ⟨xs, hfs, pointwise_comp.1 ⟨bs, hps, hrows⟩⟩
      refine Or.inl ⟨rows₀, ys, tb, by simp [hdbn, hr₀], ?_, rfl, hperm⟩
      exact (pointwise_transport hstep hpw ys).1 ((pointwise_map_left _).1 hys)
    · refine Or.inr ⟨rfl, e, ?_⟩
      rcases he with (⟨hnone, rfl⟩ | ⟨ρ, ⟨rowsF, hdbn, rF, hrF, rfl⟩, hfe⟩) |
        ⟨ρ, ⟨rowsF, hdbn, rF, hrF, rfl⟩, hpe⟩
      · exact Or.inl ⟨by simp [hnone], rfl⟩
      · obtain ⟨rows₀, hr₀⟩ := conforms_eraseRows ht hdb hdbn
        obtain ⟨r, hr, her⟩ := (eraseRows_pointwise hr₀).left rF hrF
        exact Or.inr ⟨rows₀, by simp [hdbn, hr₀], r, hr,
          (row_err env (hrow rF r her) hf hsel e).1 (Or.inl hfe)⟩
      · obtain ⟨rows₀, hr₀⟩ := conforms_eraseRows ht hdb hdbn
        obtain ⟨r, hr, her⟩ := (eraseRows_pointwise hr₀).left rF hrF
        exact Or.inr ⟨rows₀, by simp [hdbn, hr₀], r, hr,
          (row_err env (hrow rF r her) hf hsel e).1 (Or.inr hpe)⟩
  · rintro (⟨rows₀, ys, tb, he, hp, rfl, hperm⟩ | ⟨rfl, e, he⟩)
    · cases hdbn : db name with
      | none => simp [hdbn] at he
      | some rowsF =>
        simp only [hdbn, Option.bind_some] at he
        have hpw := eraseRows_pointwise he
        have hys := (pointwise_map_left (R := chainStep (FilterStep env pred)
          (fun ρ₁ row => ∃ ρ₂, ProjectStep env out comp ρ₁ ρ₂ ∧ OutRow output ρ₂ row))
          (bindRow cols)).2
          ((pointwise_transport hstep hpw ys).2 hp)
        obtain ⟨xs, hfs, hg⟩ := (pointwise_filter_chain _ _).2 ⟨ys, hys, rfl⟩
        obtain ⟨bs, hps, hrows⟩ := pointwise_comp.2 hg
        exact Or.inl ⟨bs, _, tb, ⟨_, ⟨_, xs, ⟨rowsF, rfl, rfl⟩, hfs, rfl⟩, hps⟩, hrows, rfl, hperm⟩
    · refine Or.inr ⟨rfl, e, ?_⟩
      cases hdbn : db name with
      | none =>
        rcases he with ⟨-, rfl⟩ | ⟨rows₀, he, -⟩
        · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
        · simp [hdbn] at he
      | some rowsF =>
        obtain ⟨rows₁, hr₁⟩ := conforms_eraseRows ht hdb hdbn
        rcases he with ⟨hnone, -⟩ | ⟨rows₀, he, r, hr, herr⟩
        · simp [hdbn, hr₁] at hnone
        · simp only [hdbn, Option.bind_some] at he
          obtain ⟨rF, hrF, her⟩ := (eraseRows_pointwise he).right r hr
          rcases (row_err env (hrow rF r her) hf hsel e).2 herr with hfe | hpe
          · exact Or.inl (Or.inr ⟨_, ⟨rowsF, rfl, rF, hrF, rfl⟩, hfe⟩)
          · exact Or.inr ⟨_, ⟨rowsF, rfl, rF, hrF, rfl⟩, hpe⟩

/-! ### A projection directly over the table: the condition TRUE -/

theorem filterStep_true (env : Env) (ρ : Binding U) (x : Option (Binding U)) :
    FilterStep env litTrue ρ x ↔ x = some ρ := by
  simp only [FilterStep, litTrue, Expr.Sem]
  constructor
  · rintro ⟨v, hv, ⟨-, rfl⟩ | ⟨b, hb, hne, -⟩⟩
    · rfl
    · cases hv
      cases hb
      exact absurd rfl hne
  · rintro rfl
    exact ⟨_, rfl, Or.inl ⟨rfl, rfl⟩⟩

theorem filterErr_true (env : Env) (ρ : Binding U) (e : SqlError) :
    ¬ FilterErr env litTrue ρ e := by
  simp only [FilterErr, litTrue, Expr.Sem]
  rintro (h | ⟨v, hv, hb⟩)
  · cases h
  · cases hv
    cases hb

theorem pointwise_some {α : Type} : ∀ {as : List α} {xs : List (Option α)},
    Pointwise (fun a x => x = some a) as xs ↔ xs = as.map some
  | [], xs => by simp only [pointwise_nil_iff, List.map_nil]
  | a :: as, xs => by
    simp only [pointwise_cons_iff, pointwise_some (as := as), List.map_cons]
    constructor
    · rintro ⟨_, _, rfl, rfl, rfl⟩
      rfl
    · rintro rfl
      exact ⟨_, _, rfl, rfl, rfl⟩

/-- A filter with the condition TRUE keeps every row and never fails. -/
theorem filter_true_sem (env : Env) (output : List (String × ColId)) (s : Scan)
    (out : List ColId) (comp : List (ColId × Expr)) (db : FullDb U) (o : Outcome Table) :
    QueryStmt.sem env ⟨output, .project s out comp⟩ db o ↔
      QueryStmt.sem env ⟨output, .project (.filter s litTrue) out comp⟩ db o := by
  have hrows : ∀ bs, Scan.Rows env db (.filter s litTrue) bs ↔ Scan.Rows env db s bs := by
    intro bs
    simp only [Scan.Rows]
    constructor
    · rintro ⟨bs₀, xs, h₀, hp, rfl⟩
      have hxs : xs = bs₀.map some :=
        pointwise_some.1 (pointwise_imp_mem (fun a _ b => (filterStep_true env a b).1) hp)
      subst hxs
      simpa using h₀
    · intro h
      exact ⟨bs, bs.map some,
        h, pointwise_imp_mem (fun a _ b => (filterStep_true env a b).2) (pointwise_some.2 rfl),
        by simp⟩
  have hfail : ∀ e, Scan.MayFail env db (.filter s litTrue) e ↔ Scan.MayFail env db s e := by
    intro e
    simp only [Scan.MayFail]
    constructor
    · rintro (h | ⟨ρ, -, hfe⟩)
      · exact h
      · exact absurd hfe (filterErr_true env ρ e)
    · exact Or.inl
  simp only [QueryStmt.sem, Scan.Rows, Scan.MayFail, Scan.Spec] at hrows hfail ⊢
  simp only [hrows, hfail]

/-- 題名: 変換に通った文の解析器の木と変換後のクエリは、宣言に合う入力で同じ実行結果を許す

**意味の保存。** `convert` が受け付けた文について、宣言に合うデータベースの上で解析器の木の
意味が許す実行結果は、変換後のクエリが、値のモデルに直したデータベースの上で許す実行結果と
ちょうど同じである（成功して得られるテーブル、行の重複の数、NULL、失敗してよいかどうかを含む）。

2 つの意味は別々に定義されている（`QueryStmt.sem` は識別番号で列を指す木の上、`GoogleSql.srcSem` は
位置で列を指すクエリの上）。解析器の木の意味が GoogleSQL の意味であること、SQL の文字列から
木を得る解析器の正しさは、この定理の外にある。

変数:
* `U` — 値の意味論が扱わない型の列の中身の型。例: TIMESTAMP の中身を表す何らかの型
* `env` — 実行環境（関数レジストリと実行時の文脈）。例: 中核の関数のレジストリ
* `schemas` — 宣言された入力テーブルのスキーマの一覧。例: `raw.orders` の 6 列の宣言
* `r` — 解析器の木としての問い合わせ文。例: `SELECT order_id FROM raw.orders WHERE NOT is_cancelled` の木
* `q` — 変換後のクエリ。例: 位置 0 の列を選び、位置 3 の列の否定を条件にするクエリ
* `db` — 宣言されたすべての列を持つ入力データベース。例: `raw.orders` に 6 列の行が 3 つ
* `o` — 実行結果。例: 2 行のテーブルを返して成功した -/
theorem convert_preserves (env : Env) {schemas : List Schema.Table} {r : QueryStmt}
    {q : GoogleSql.Query} (db : FullDb U) (hc : convert schemas r = .ok q)
    (hdb : FullConforms schemas db) (o : Outcome Table) :
    r.sem env db o ↔ GoogleSql.srcSem env q (erase (layoutOf schemas) db) o := by
  obtain ⟨output, scan⟩ := r
  simp only [convert] at hc
  split at hc
  · cases hc
  · split at hc
    · exact convertCore_preserves env db hc hdb o
    · exact (filter_true_sem env output _ _ _ db o).trans (convertCore_preserves env db hc hdb o)
    · cases hc

/-- 題名: 変換に通った文が許す実行結果は、値のモデルに直すと同じになる宣言に合う2つの入力で同じ

**読まれない列は結果に影響しない。** 値のモデルに直すと同じになる 2 つのデータベース（どちらも
宣言に合うもの）の上で、`convert` が受け付けた文が許す実行結果は同じである。値のモデルに直す
操作は、行の数と順序、値の意味論が扱える列の値と NULL をすべて残し、扱わない型の列だけを
落とす。したがって、落とした列の中身は、結果の行、行の重複の数、失敗してよいかどうかの
どれも変えない。利用者がそのための前提を書く必要はない。

変数:
* `U` — 値の意味論が扱わない型の列の中身の型。例: TIMESTAMP の中身を表す何らかの型
* `env` — 実行環境（関数レジストリと実行時の文脈）。例: 中核の関数のレジストリ
* `schemas` — 宣言された入力テーブルのスキーマの一覧。例: `raw.orders` の 6 列の宣言
* `r` — 解析器の木としての問い合わせ文。例: `ordered_at` を読まない `SELECT order_id ...` の木
* `q` — 変換後のクエリ。例: 位置 0 の列を選ぶクエリ
* `db` — 入力データベース。例: `ordered_at` が 2026-01-01 の行を持つもの
* `db'` — もう 1 つの入力データベース。例: `ordered_at` だけが違う値の行を持つもの
* `o` — 実行結果。例: 2 行のテーブルを返して成功した -/
theorem unread_irrelevant (env : Env) {schemas : List Schema.Table} {r : QueryStmt}
    {q : GoogleSql.Query} (db db' : FullDb U) (hc : convert schemas r = .ok q)
    (hdb : FullConforms schemas db) (hdb' : FullConforms schemas db')
    (h : erase (layoutOf schemas) db = erase (layoutOf schemas) db') (o : Outcome Table) :
    r.sem env db o ↔ r.sem env db' o :=
  (convert_preserves env db hc hdb o).trans
    (h ▸ (convert_preserves env db' hc hdb' o).symm)

/-! ## The erased tables have the schema of the value model -/

/-- 値のモデルに直したテーブルの行は、値のモデルのスキーマに合っている。

変数:
* `U` — 値の意味論が扱わない型の列の中身の型。例: TIMESTAMP の中身を表す何らかの型
* `schemas` — 宣言された入力テーブルのスキーマの一覧。例: `raw.orders` の 6 列の宣言
* `name` — テーブル名。例: `flowtract-fixture.raw.orders`
* `t` — そのテーブルの宣言。例: `raw.orders` の 6 列の宣言
* `db` — 宣言されたすべての列を持つ入力データベース。例: `raw.orders` に 6 列の行が 3 つ
* `rows` — 値のモデルに直したテーブルの内容。例: 4 列の行が 3 つ -/
theorem erase_hasSchema {schemas : List Schema.Table} {name : String} {t : Schema.Table}
    {db : FullDb U} {rows : Table} (ht : schemas.find? (·.table == name) = some t)
    (hdb : FullConforms schemas db) (h : erase (layoutOf schemas) db name = some rows) :
    ∀ r ∈ rows, GoogleSql.Row.HasSchema r t.modelSchema := by
  have hmem : t ∈ schemas := List.mem_of_find?_eq_some ht
  have hname : t.table = name := by simpa using List.find?_some ht
  rw [erase_eq ht] at h
  cases hdbn : db name with
  | none => simp [hdbn] at h
  | some rowsF =>
    simp only [hdbn, Option.bind_some] at h
    intro r hr p s hp
    obtain ⟨rF, hrF, her⟩ := (eraseRows_pointwise h).right r hr
    have hconf := hdb t hmem rowsF (hname ▸ hdbn) rF hrF
    simp only [Schema.Table.modelSchema, List.getElem?_map] at hp
    cases hk : t.keptTyped[p]? with
    | none => simp [hk] at hp
    | some entry =>
      obtain ⟨i, s'⟩ := entry
      simp only [hk, Option.map_some, Option.some.injEq] at hp
      subst hp
      obtain ⟨x, hx, hrp⟩ := eraseRow_get her p i (by simp [Schema.Table.kept, hk])
      obtain ⟨c, hc, hs⟩ := Schema.Table.keptTyped_mem (List.mem_of_getElem? hk)
      obtain ⟨x', hx', hty⟩ := hconf.2 i c s' hc hs
      rw [hx] at hx'
      cases hx'
      exact ⟨x, hrp, hty⟩

/-! ## The derived output schema -/

theorem toSql_type {g : GoogleSql.Registry} {ms : GoogleSql.Schema} {table : String} {sc : Scope}
    (hms : ∀ c p s, lookupId c sc = some (.value p s) → ms[p]? = some s) (e : Expr)
    (e' : GoogleSql.Expr) (h : e.toSql table sc = .ok e') (ty : SqlType)
    (hty : e'.typeOf g ms = some ty) : ty = e.type := by
  cases e with
  | colRef c t =>
    simp only [Expr.toSql] at h
    split at h
    · rename_i p s hl
      split at h
      · rename_i hst
        cases h
        simp only [GoogleSql.Expr.typeOf, hms c p s hl, Option.some.injEq] at hty
        simp only [Expr.type]
        rw [← hty, hst]
      · cases h
    · cases h
    · cases h
  | lit t v =>
    simp only [Expr.toSql, Except.ok.injEq] at h
    subst h
    simp only [GoogleSql.Expr.typeOf] at hty
    split at hty
    · cases hty
      rfl
    · cases hty
  | call f sig args =>
    simp only [Expr.toSql] at h
    split at h
    · cases h
      obtain ⟨-, -, -, hret⟩ := GoogleSql.Expr.typeOf_call hty
      exact hret.symm
    · cases h

theorem lookupId_of_not_mem {β : Type} {id : ColId} : ∀ {l : List (ColId × β)},
    id ∉ l.map (·.1) → lookupId id l = none
  | [], _ => rfl
  | (k, b) :: rest, h => by
    have hk : k ≠ id := fun hk => h (by simp [hk])
    simp only [lookupId, hk, ↓reduceIte]
    exact lookupId_of_not_mem fun hm => h (by simp [hm])

theorem derivedTypes_congr {table : String} {cols : List ScanCol}
    {comp comp' : List (ColId × Expr)} : ∀ {os : List (String × ColId)},
      (∀ oc ∈ os, lookupId oc.2 comp = lookupId oc.2 comp') →
        derivedTypes table cols comp os = derivedTypes table cols comp' os
  | [], _ => rfl
  | (n, id) :: os, h => by
    have hrest := derivedTypes_congr (table := table) (cols := cols)
      fun oc hoc => h oc (List.mem_cons_of_mem _ hoc)
    have hhead : lookupId id comp = lookupId id comp' := h (n, id) List.mem_cons_self
    simp only [derivedTypes, outType, hrest, hhead]

theorem derivedTypes_cons {table : String} {cols : List ScanCol} {comp : List (ColId × Expr)}
    {n : String} {id : ColId} {os : List (String × ColId)} {cs : List DerivedColumn}
    (h : derivedTypes table cols comp ((n, id) :: os) = .ok cs) :
    ∃ s rest, outType table cols comp id = .ok s ∧ derivedTypes table cols comp os = .ok rest ∧
      cs = ⟨n, s⟩ :: rest := by
  simp only [derivedTypes] at h
  split at h
  · rename_i s rest hs hrest
    cases h
    exact ⟨s, rest, hs, hrest, rfl⟩
  · cases h
  · cases h

section Types

variable {g : GoogleSql.Registry} {table : String} {t : Schema.Table} {cols : List ScanCol} {sc : Scope}

theorem outType_pass (hsc : scopeOf table t cols = .ok sc) {comp : List (ColId × Expr)}
    {id : ColId} {p : Nat} (hp : passSlot table sc id = .ok p) (hnot : id ∉ comp.map (·.1))
    {s : SqlType} (hs : outType table cols comp id = .ok s) :
    (GoogleSql.Expr.col p).typeOf g t.modelSchema = some s := by
  obtain ⟨s', hl⟩ := passSlot_ok hp
  obtain ⟨hm, col, hfind, hty⟩ := scope_model hsc id p s' hl
  simp only [outType, lookupId_of_not_mem hnot, hfind, hty, Except.ok.injEq] at hs
  subst hs
  simpa only [GoogleSql.Expr.typeOf] using hm

theorem types_core (hsc : scopeOf table t cols = .ok sc) :
    ∀ (output : List (String × ColId)) (comp : List (ColId × Expr)) (sel : List GoogleSql.Expr),
      selectOf table sc output comp = .ok sel → ∀ (cs : List DerivedColumn) (os : GoogleSql.Schema),
        derivedTypes table cols comp output = .ok cs →
        GoogleSql.Expr.typesOf g t.modelSchema sel = some os → cs.map (·.type) = os
  | [], [], sel, h, cs, os, hd, ho => by
    simp only [selectOf, Except.ok.injEq] at h
    subst h
    simp only [derivedTypes, Except.ok.injEq] at hd
    simp only [GoogleSql.Expr.typesOf, Option.some.injEq] at ho
    subst hd
    subst ho
    rfl
  | [], (cid, e) :: comp, sel, h, cs, os, hd, ho => by simp [selectOf] at h
  | (n, id) :: os', [], sel, h, cs, os, hd, ho => by
    simp only [selectOf] at h
    split at h
    · rename_i p sel' hp hsel
      cases h
      obtain ⟨s, rest, hs, hrest, rfl⟩ := derivedTypes_cons hd
      obtain ⟨t₀, ts, ht₀, hts, rfl⟩ := GoogleSql.Expr.typesOf_cons ho
      have := outType_pass (g := g) hsc hp (by simp) hs
      rw [ht₀] at this
      cases this
      simp [types_core hsc os' [] sel' hsel rest ts hrest hts]
    · cases h
    · cases h
  | (n, id) :: os', (cid, e) :: comp, sel, h, cs, os, hd, ho => by
    simp only [selectOf] at h
    split at h
    · rename_i hid
      subst hid
      split at h
      · cases h
      · rename_i hnot
        split at h
        · rename_i e' sel' he hsel
          cases h
          obtain ⟨s, rest, hs, hrest, rfl⟩ := derivedTypes_cons hd
          obtain ⟨t₀, ts, ht₀, hts, rfl⟩ := GoogleSql.Expr.typesOf_cons ho
          have hms : ∀ c p s, lookupId c sc = some (.value p s) → t.modelSchema[p]? = some s :=
            fun c p s hl => (scope_model hsc c p s hl).1
          have ht : t₀ = e.type := toSql_type hms e e' he t₀ ht₀
          simp only [outType, lookupId, ↓reduceIte, Except.ok.injEq] at hs
          have hrest' : derivedTypes table cols comp os' = .ok rest := by
            rw [← hrest]
            refine (derivedTypes_congr fun oc hoc => ?_).symm
            have hne : id ≠ oc.2 := fun heq => hnot (heq ▸ List.mem_map_of_mem hoc)
            simp only [lookupId, hne, ↓reduceIte]
          simp [types_core hsc os' comp sel' hsel rest ts hrest' hts, ht, ← hs]
        · cases h
        · cases h
    · rename_i hid
      split at h
      · cases h
      · rename_i hnot
        split at h
        · rename_i p sel' hp hsel
          cases h
          obtain ⟨s, rest, hs, hrest, rfl⟩ := derivedTypes_cons hd
          obtain ⟨t₀, ts, ht₀, hts, rfl⟩ := GoogleSql.Expr.typesOf_cons ho
          have := outType_pass (g := g) hsc hp (comp := (cid, e) :: comp)
            (by
              simp only [List.map_cons, List.mem_cons, not_or]
              exact ⟨hid, hnot⟩) hs
          rw [ht₀] at this
          cases this
          simp [types_core hsc os' ((cid, e) :: comp) sel' hsel rest ts hrest hts]
        · cases h
        · cases h

end Types

theorem derivedCore_ok {output : List (String × ColId)} {table : String} {cols : List ScanCol}
    {comp : List (ColId × Expr)} {cs : List DerivedColumn}
    (h : derivedCore output table cols comp = .ok cs) :
    derivedTypes table cols comp output = .ok cs := by
  simp only [derivedCore] at h
  split at h
  · cases h
  · exact h

theorem derivedCore_types {schemas : List Schema.Table} {output : List (String × ColId)}
    {name : String} {cols : List ScanCol} {pred : Expr} {out : List ColId}
    {comp : List (ColId × Expr)} {q : GoogleSql.Query} {cs : List DerivedColumn} {t : Schema.Table}
    {g : GoogleSql.Registry} {os : GoogleSql.Schema}
    (hc : convertCore schemas output name cols pred out comp = .ok q)
    (hd : derivedCore output name cols comp = .ok cs)
    (ht : schemas.find? (·.table == q.source) = some t)
    (ho : q.outSchema g t.modelSchema = some os) : cs.map (·.type) = os := by
  obtain ⟨t', sc, f, sel, ht', hsc, -, -, hsel, rfl⟩ := convertCore_ok hc
  rw [ht'] at ht
  cases ht
  exact types_core hsc output comp sel hsel cs os (derivedCore_ok hd) ho

/-- 題名: 変換に通った文から導いた出力の列の型は、変換後のクエリの出力の型と一致する

**導出した出力スキーマの型は、変換後のクエリの出力の型である。** 解析器の木から導出した
出力の列の型（`derivedColumns`）は、変換後のクエリが型検査に通るとき、その出力スキーマ
（`Query.outSchema`、値のモデルのスキーマの上で計算したもの）と一致する。列名は木から、型は
2 通りに求めて一致する、ということである。

変数:
* `schemas` — 宣言された入力テーブルのスキーマの一覧。例: `raw.orders` の 6 列の宣言
* `r` — 解析器の木としての問い合わせ文。例: `SELECT order_id, customer_id, amount_cents FROM ...` の木
* `q` — 変換後のクエリ。例: 位置 0・1・2 の列を選ぶクエリ
* `cs` — 導出した出力の列。例: `order_id`、`customer_id`、`amount_cents`（すべて INT64）
* `t` — クエリが読むテーブルの宣言。例: `raw.orders` の宣言
* `g` — 関数レジストリ。例: 中核の関数のレジストリ
* `os` — 変換後のクエリの出力スキーマ。例: （INT64、INT64、INT64） -/
theorem derived_types_eq {schemas : List Schema.Table} {r : QueryStmt} {q : GoogleSql.Query}
    {cs : List DerivedColumn} {t : Schema.Table} {g : GoogleSql.Registry} {os : GoogleSql.Schema}
    (hc : convert schemas r = .ok q) (hd : derivedColumns r = .ok cs)
    (ht : schemas.find? (·.table == q.source) = some t)
    (ho : q.outSchema g t.modelSchema = some os) : cs.map (·.type) = os := by
  obtain ⟨output, scan⟩ := r
  simp only [convert] at hc
  split at hc
  · cases hc
  · rename_i hne
    split at hc
    · simp only [derivedColumns, hne, ↓reduceIte] at hd
      exact derivedCore_types hc hd ht ho
    · simp only [derivedColumns, hne, ↓reduceIte] at hd
      exact derivedCore_types hc hd ht ho
    · cases hc

/-- 題名: 導いた出力の列の名前は、文の出力の列の名前と順に一致する

The derived columns have the names of the output columns, in order. -/
theorem derived_names_eq {r : QueryStmt} {cs : List DerivedColumn}
    (hd : derivedColumns r = .ok cs) : cs.map (·.name) = r.output.map (·.1) := by
  have key : ∀ {table : String} {cols : List ScanCol} {comp : List (ColId × Expr)}
      (output : List (String × ColId)) (cs : List DerivedColumn),
      derivedTypes table cols comp output = .ok cs → cs.map (·.name) = output.map (·.1) := by
    intro table cols comp output
    induction output with
    | nil =>
      intro cs h
      simp only [derivedTypes, Except.ok.injEq] at h
      subst h
      rfl
    | cons oc os ih =>
      intro cs h
      obtain ⟨n, id⟩ := oc
      obtain ⟨s, rest, -, hrest, rfl⟩ := derivedTypes_cons h
      simp [ih rest hrest]
  obtain ⟨output, scan⟩ := r
  simp only [derivedColumns] at hd
  split at hd
  · cases hd
  · split at hd
    · exact key _ _ (derivedCore_ok hd)
    · exact key _ _ (derivedCore_ok hd)
    · cases hd

end Flowtract.GoogleSql.Resolved
