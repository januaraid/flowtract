import Flowtract.GoogleSql.Resolved.Preserve

/-!
# Flowtract.GoogleSql.Resolved.Accepted — what an accepted statement may read and output

`convert` and `derivedColumns` refuse with a reason. This module states what that leaves:
in an accepted statement every column an expression reads and every column of the scanned
table that is output has value semantics in the declaration, the listed columns agree with
the declaration in name and type, and the output columns have ordinary, different names.
-/

namespace Flowtract.GoogleSql.Resolved

open Flowtract.GoogleSql (SqlType)

mutual
/-- 意味: 式が読む列（の識別番号）の一覧。関数の引数の中のものも含む。 -/
def Expr.reads : Expr → List ColId
  | .colRef c _ => [c]
  | .lit _ _ => []
  | .call _ _ as => Expr.readsList as
def Expr.readsList : List Expr → List ColId
  | [] => []
  | a :: as => a.reads ++ Expr.readsList as
end

/-- 意味: 走査の木が読む、テーブルの列の一覧（位置・名前・型つき）。 -/
def Scan.listed : Scan → List ScanCol
  | .table _ cols => cols
  | .filter input _ => input.listed
  | .project input _ _ => input.listed

/-- 意味: 走査の木が計算する列の識別番号。 -/
def Scan.computedIds : Scan → List ColId
  | .table _ _ => []
  | .filter input _ => input.computedIds
  | .project input _ computed => input.computedIds ++ computed.map (·.1)

/-- 意味: 走査の木の中の式（絞り込みの条件と、計算する列の式）が読む列の識別番号。 -/
def Scan.reads : Scan → List ColId
  | .table _ _ => []
  | .filter input pred => input.reads ++ pred.reads
  | .project input _ computed => input.reads ++ computed.flatMap (·.2.reads)

/-- 意味: 走査の列 `col` が、テーブルの宣言 `t` の、値の意味論が扱う列を指すこと。 -/
def HasValue (t : Schema.Table) (col : ScanCol) : Prop :=
  ∃ c, t.columns[col.index]? = some c ∧ c.sem?.isSome = true

/-- 意味: 走査の列 `col` が、テーブルの宣言 `t` の列と、名前と型で一致すること。値の意味論が扱う列なら
その値の型、扱わない列なら型の種類の名前で比べる。 -/
def Agrees (t : Schema.Table) (col : ScanCol) : Prop :=
  ∃ c, t.columns[col.index]? = some c ∧ c.name = col.name ∧
    ((∃ s, col.type = .known s ∧ c.sem? = some s) ∨
      (col.type = .noValue (declaredKind c) ∧ c.sem? = none))

theorem posIn_below : ∀ (cs : List Schema.Column) (n i : Nat), i < n →
    Schema.posIn i (Schema.keptFrom n cs) = none
  | [], _, _, _ => rfl
  | c :: cs, n, i, h => by
    unfold Schema.keptFrom
    cases c.sem? with
    | none => exact posIn_below cs (n + 1) i (by omega)
    | some s =>
      have : n ≠ i := by omega
      simp [Schema.posIn, this, posIn_below cs (n + 1) i (by omega)]

theorem posIn_keptFrom : ∀ (cs : List Schema.Column) (n k : Nat) (c : Schema.Column),
    cs[k]? = some c → (Schema.posIn (n + k) (Schema.keptFrom n cs)).map (·.2) = c.sem?
  | [], _, _, _, h => by simp at h
  | c0 :: cs, n, 0, c, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    unfold Schema.keptFrom
    cases hc : c0.sem? with
    | none => simp [posIn_below cs (n + 1) n (by omega)]
    | some s => simp [Schema.posIn]
  | c0 :: cs, n, k + 1, c, h => by
    simp only [List.getElem?_cons_succ] at h
    have ih := posIn_keptFrom cs (n + 1) k c h
    have e : n + 1 + k = n + (k + 1) := by omega
    rw [e] at ih
    unfold Schema.keptFrom
    cases c0.sem? with
    | none => exact ih
    | some s =>
      have : n ≠ n + (k + 1) := by omega
      simp only [Schema.posIn, this, ↓reduceIte]
      rw [← ih]
      cases Schema.posIn (n + (k + 1)) (Schema.keptFrom (n + 1) cs) <;> rfl

theorem modelPos_sem {t : Schema.Table} {i : Nat} {c : Schema.Column}
    (h : t.columns[i]? = some c) : (t.modelPos i).map (·.2) = c.sem? := by
  have := posIn_keptFrom t.columns 0 i c h
  simpa [Schema.Table.modelPos, Schema.Table.keptTyped] using this

theorem slotOf_agrees {table : String} {t : Schema.Table} {col : ScanCol} {s : Slot}
    (h : slotOf table t col = .ok s) :
    Agrees t col ∧ ((∃ p v, s = .value p v) → HasValue t col) := by
  unfold slotOf at h
  split at h
  · cases h
  · rename_i c hc
    have hsem := modelPos_sem hc
    split at h
    · rename_i hn
      split at h
      · rename_i s1 p s2 hty hpos
        split at h
        · rename_i hs
          cases h
          rw [hpos] at hsem
          have hsem : c.sem? = some s1 := by rw [← hsem, hs]; rfl
          exact ⟨⟨c, hc, hn, .inl ⟨s1, hty, hsem⟩⟩, fun _ => ⟨c, hc, by rw [hsem]; rfl⟩⟩
        · cases h
      · rename_i kind hty hpos
        split at h
        · rename_i hk
          cases h
          rw [hpos] at hsem
          refine ⟨⟨c, hc, hn, .inr ⟨by rw [hty, hk], hsem.symm⟩⟩, ?_⟩
          rintro ⟨_, _, h⟩
          cases h
        · cases h
      · cases h
    · cases h

theorem scopeOf_agrees {table : String} {t : Schema.Table} : ∀ {cols : List ScanCol} {sc : Scope},
    scopeOf table t cols = .ok sc → (∀ col ∈ cols, Agrees t col) ∧
      ∀ id p v, lookupId id sc = some (.value p v) → ∃ col ∈ cols, col.id = id ∧ HasValue t col
  | [], sc, h => by
    cases h
    exact ⟨fun _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩
  | col :: rest, sc, h => by
    simp only [scopeOf] at h
    split at h <;> first | cases h | skip
    rename_i s sc' hs hr
    obtain ⟨h1, h2⟩ := scopeOf_agrees hr
    obtain ⟨h3, h4⟩ := slotOf_agrees hs
    refine ⟨fun x hx => ?_, fun id p v hl => ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact h3
      · exact h1 x hx
    · simp only [lookupId] at hl
      split at hl
      · rename_i hid
        cases hl
        exact ⟨col, List.mem_cons_self, hid, h4 ⟨_, _, rfl⟩⟩
      · obtain ⟨c, hc, hc'⟩ := h2 id p v hl
        exact ⟨c, List.mem_cons_of_mem _ hc, hc'⟩

mutual
theorem toSql_reads {table : String} {sc : Scope} : ∀ (e : Expr) (e' : GoogleSql.Expr),
    e.toSql table sc = .ok e' → ∀ c ∈ e.reads, ∃ p s, lookupId c sc = some (.value p s)
  | .colRef c t, e', h, d, hd => by
    simp only [Expr.reads, List.mem_singleton] at hd
    subst hd
    simp only [Expr.toSql] at h
    split at h <;> first | cases h | skip
    rename_i p s hl
    exact ⟨p, s, hl⟩
  | .lit _ _, _, _, _, hd => by cases hd
  | .call f sig as, e', h, d, hd => by
    simp only [Expr.toSql] at h
    split at h
    · rename_i as' has
      exact toSqlList_reads as as' has d hd
    · cases h
theorem toSqlList_reads {table : String} {sc : Scope} : ∀ (es : List Expr) (es' : List GoogleSql.Expr),
    Expr.toSqlList table sc es = .ok es' →
      ∀ c ∈ Expr.readsList es, ∃ p s, lookupId c sc = some (.value p s)
  | [], _, _, _, hd => by cases hd
  | a :: as, es', h, d, hd => by
    simp only [Expr.toSqlList] at h
    split at h <;> first | cases h | skip
    rename_i a' as' ha has
    rcases List.mem_append.1 hd with hd | hd
    · exact toSql_reads a a' ha d hd
    · exact toSqlList_reads as as' has d hd
end

theorem passSlot_value {table : String} {sc : Scope} {id : ColId} {p : Nat}
    (h : passSlot table sc id = .ok p) : ∃ s, lookupId id sc = some (.value p s) := by
  unfold passSlot at h
  split at h <;> first | cases h | skip
  rename_i s hl
  exact ⟨s, hl⟩

theorem selectOf_values {table : String} {sc : Scope} :
    ∀ (os : List (String × ColId)) (comp : List (ColId × Expr)) (sel : List GoogleSql.Expr),
      selectOf table sc os comp = .ok sel →
      (∀ o ∈ os, o.2 ∈ comp.map (·.1) ∨ ∃ p s, lookupId o.2 sc = some (.value p s)) ∧
      ∀ ce ∈ comp, ∀ c ∈ ce.2.reads, ∃ p s, lookupId c sc = some (.value p s)
  | [], [], _, _ => ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | [], _ :: _, _, h => by simp [selectOf] at h
  | (n, id) :: os, [], sel, h => by
    simp only [selectOf] at h
    split at h <;> first | cases h | skip
    rename_i p sel' hp hs
    refine ⟨fun o ho => ?_, fun _ h => nomatch h⟩
    rcases List.mem_cons.1 ho with rfl | ho
    · exact .inr ⟨p, passSlot_value hp⟩
    · exact (selectOf_values os [] sel' hs).1 o ho
  | (n, id) :: os, (cid, e) :: comp, sel, h => by
    simp only [selectOf] at h
    split at h
    · rename_i hid
      split at h
      · cases h
      · split at h <;> first | cases h | skip
        rename_i e' sel' he hs
        obtain ⟨h1, h2⟩ := selectOf_values os comp sel' hs
        refine ⟨fun o ho => ?_, fun ce hce => ?_⟩
        · rcases List.mem_cons.1 ho with rfl | ho
          · left; simp [hid]
          · exact (h1 o ho).imp (List.mem_cons_of_mem _) (fun h => h)
        · rcases List.mem_cons.1 hce with rfl | hce
          · exact toSql_reads e e' he
          · exact h2 ce hce
    · split at h
      · cases h
      · split at h <;> first | cases h | skip
        rename_i p sel' hp hs
        obtain ⟨h1, h2⟩ := selectOf_values os ((cid, e) :: comp) sel' hs
        refine ⟨fun o ho => ?_, h2⟩
        rcases List.mem_cons.1 ho with rfl | ho
        · exact .inr ⟨p, passSlot_value hp⟩
        · exact h1 o ho

/-- The statement about the one accepted shape (with a filter). -/
theorem convertCore_values {schemas : List Schema.Table} {output : List (String × ColId)}
    {name : String} {cols : List ScanCol} {pred : Expr} {out : List ColId}
    {comp : List (ColId × Expr)} {q : GoogleSql.Query}
    (h : convertCore schemas output name cols pred out comp = .ok q) :
    ∃ t ∈ schemas, t.table = q.source ∧ (∀ col ∈ cols, Agrees t col) ∧
      (∀ id ∈ pred.reads ++ comp.flatMap (·.2.reads), ∃ col ∈ cols, col.id = id ∧ HasValue t col) ∧
      ∀ o ∈ output, o.2 ∈ comp.map (·.1) ∨ ∃ col ∈ cols, col.id = o.2 ∧ HasValue t col := by
  obtain ⟨t, sc, f, sel, ht, hsc, -, hf, hsel, rfl⟩ := convertCore_ok h
  obtain ⟨h1, h2⟩ := scopeOf_agrees hsc
  obtain ⟨h3, h4⟩ := selectOf_values _ _ _ hsel
  refine ⟨t, List.mem_of_find?_eq_some ht, by simpa using List.find?_some ht, h1,
    fun id hid => ?_, fun o ho => ?_⟩
  · rcases List.mem_append.1 hid with hid | hid
    · obtain ⟨p, s, hl⟩ := toSql_reads _ _ hf id hid
      exact h2 id p s hl
    · obtain ⟨ce, hce, hid⟩ := List.mem_flatMap.1 hid
      obtain ⟨p, s, hl⟩ := h4 ce hce id hid
      exact h2 id p s hl
  · rcases h3 o ho with h | ⟨p, s, hl⟩
    · exact .inl h
    · exact .inr (h2 _ p s hl)

/-- 題名: 変換が受け付けた文の走査の列は宣言と一致し、式が読む列と、そのまま出力する列は、どれも値の意味論が扱う列である

**変換が受け付けた文について、次が成り立つ。** 走査が挙げるどの列も、テーブルの宣言の列と名前と型で
一致する。絞り込みの条件と計算する列の式が読むどの列も、値の意味論が扱う型の列である。出力するどの列も、
計算した列か、値の意味論が扱う型の列である。したがって、値の意味論が扱わない型の列を式が読む文、
そのような列を出力する文、宣言と食い違う走査を持つ文は、変換されない。

変数:
* `schemas` — テーブルの宣言の一覧。例: `raw.orders` の宣言
* `r` — 解決済みの文。例: `SELECT order_id FROM raw.orders WHERE NOT is_cancelled`
* `q` — 変換の結果のクエリ。例: 位置 0 を選び、位置 3 を条件に使うクエリ
* `t` — 走査するテーブルの宣言。例: `raw.orders` の宣言
* `col` — 走査が挙げる列。例: 位置 3 の `is_cancelled`
* `id` — 式が読む列の識別番号。例: 4
* `o` — 出力の列（名前と識別番号）。例: （`order_id`、1） -/
theorem convert_values {schemas : List Schema.Table} {r : QueryStmt} {q : GoogleSql.Query}
    (h : convert schemas r = .ok q) :
    ∃ t ∈ schemas, t.table = q.source ∧ (∀ col ∈ r.scan.listed, Agrees t col) ∧
      (∀ id ∈ r.scan.reads, ∃ col ∈ r.scan.listed, col.id = id ∧ HasValue t col) ∧
      ∀ o ∈ r.output, o.2 ∈ r.scan.computedIds ∨
        ∃ col ∈ r.scan.listed, col.id = o.2 ∧ HasValue t col := by
  obtain ⟨output, scan⟩ := r
  simp only [convert] at h
  split at h
  · cases h
  · split at h
    · simpa [Scan.listed, Scan.reads, Scan.computedIds] using convertCore_values h
    · simpa [Scan.listed, Scan.reads, Scan.computedIds, litTrue, Expr.reads] using
        convertCore_values h
    · cases h

theorem nameFault_none : ∀ (ns : List String) (seen : List (List Char)),
    nameFault? ns seen = none →
      (∀ n ∈ ns, internalName n = false ∧ classicName n = true ∧ Schema.nameKey n ∉ seen ∧
        ∀ p ∈ reservedPrefixes, p.toList.isPrefixOf (Schema.nameKey n) = false) ∧
      (ns.map Schema.nameKey).Nodup
  | [], _, _ => ⟨(fun _ h => nomatch h), List.nodup_nil⟩
  | n :: ns, seen, h => by
    simp only [nameFault?] at h
    split at h
    · cases h
    · rename_i h1
      split at h
      · cases h
      · rename_i h2
        split at h
        · cases h
        · rename_i h3
          split at h
          · cases h
          · rename_i h4
            obtain ⟨ih1, ih2⟩ := nameFault_none ns _ h
            refine ⟨fun m hm => ?_, ?_⟩
            · rcases List.mem_cons.1 hm with rfl | hm
              · refine ⟨by simpa using h1, by simpa using h2, h4, ?_⟩
                intro p hp
                cases hb : p.toList.isPrefixOf (Schema.nameKey m) with
                | false => rfl
                | true => exact absurd (List.any_eq_true.2 ⟨p, hp, hb⟩) h3
              · obtain ⟨a, b, c, d⟩ := ih1 m hm
                exact ⟨a, b, fun hc => c (List.mem_cons_of_mem _ hc), d⟩
            · rw [List.map_cons, List.nodup_cons]
              refine ⟨fun hm => ?_, ih2⟩
              obtain ⟨m, hm, he⟩ := List.mem_map.1 hm
              exact (ih1 m hm).2.2.1 (by rw [he]; exact List.mem_cons_self)

/-- 題名: 出力の列を導出できた文では、どの出力の列にも普通の名前があり、大文字・小文字を区別しない重複は無い

**出力の列を導出できた文のどの出力の列も、解析器が内部で付けた名前でも、名前の無い列でもなく、
英字か `_` で始まり英数字と `_` だけの、BigQuery がテーブルで予約していない名前を持つ。大文字と小文字の
違いだけの重複も無い。** 導出した列の名前は、出力の列の名前そのものである（`derived_names_eq`）。

変数:
* `r` — 解決済みの文。例: `SELECT order_id, amount_cents FROM raw.orders`
* `cs` — 導出した出力の列。例: `order_id INT64`、`amount_cents INT64`
* `o` — 出力の列（名前と識別番号）。例: （`order_id`、1）
* `p` — BigQuery が予約している名前の始まり。例: `_partition` -/
theorem derived_names_ordinary {r : QueryStmt} {cs : List DerivedColumn}
    (h : derivedColumns r = .ok cs) :
    (∀ o ∈ r.output, internalName o.1 = false ∧ classicName o.1 = true ∧
      ∀ p ∈ reservedPrefixes, p.toList.isPrefixOf (Schema.nameKey o.1) = false) ∧
      (r.output.map fun o => Schema.nameKey o.1).Nodup := by
  have core : ∀ {table cols comp}, derivedCore r.output table cols comp = .ok cs →
      nameFault? (r.output.map (·.1)) [] = none := by
    intro table cols comp h
    unfold derivedCore at h
    split at h
    · cases h
    · assumption
  have hn : nameFault? (r.output.map (·.1)) [] = none := by
    unfold derivedColumns at h
    split at h
    · cases h
    · split at h
      · exact core h
      · exact core h
      · cases h
  obtain ⟨h1, h2⟩ := nameFault_none _ _ hn
  refine ⟨fun o ho => ?_, by simpa [Function.comp_def] using h2⟩
  obtain ⟨a, b, -, d⟩ := h1 o.1 (List.mem_map.2 ⟨o, ho, rfl⟩)
  exact ⟨a, b, d⟩

end Flowtract.GoogleSql.Resolved
