import Flowtract.GoogleSql.Tree.WrittenForm
import Flowtract.GoogleSql.Tree.Script.ReferenceParts

/-!
# Flowtract.GoogleSql.Tree.FormsAll — the traversal of a query overlooks no function that can fail

`WrittenForm.folds` is computed by walking over the tree. A place the walk forgot would mean a premise that is missing from an established verification. That none is forgotten is said here with the meaning of the statement and not with a second list of places: where the walk finds nothing, **the functions
that can fail have no say in the outcome**. Whatever they are taken to give, the statement permits the same results (`Stmt.Ev.unfolded`). A call at any place that counts for the result would break this.

The theorem is about one query (`Stmt`). It says nothing of the other parts of a script: which queries a DML statement, an assignment or a condition has, and that each of them is walked over.

A place the walk leaves out on purpose (the number of rows after LIMIT, the bounds of a frame, the labels of UNPIVOT) holds constants and parameters, which call nothing; the meaning reads them so.
-/

namespace Flowtract.GoogleSql.Tree

/-- 意味: 窓関数として呼んだ関数が、結果の型 `t`、NULL の扱い `nulls`、書かれた引数 `as` で、ある行の並びの上で失敗しうること。 -/
def Fn.windowFails (f : Fn) (t : Ty) (nulls : String) (as : List Expr) : Bool := if f.placed then f.placeFails t nulls as else f.aggFails

/-- 意味: 失敗しうる集約関数と窓関数を使わず、テーブル関数を呼ばないこと。 -/
def Asks.unfolded : Asks where
  call _ _ _ := True
  cast _ _ _ := True
  agg f _ := f.aggFails = false
  win f t nulls _ as := f.windowFails t nulls as = false
  tvf _ _ _ _ := False
  table _ := True

/-- 意味: 2 つの意味が、失敗しうる集約関数と窓関数、テーブル関数の結果のほかは、同じであること。失敗しうる関数の結果は、何でもよい。 -/
structure Meaning.SameUnfailing (M M' : Meaning) : Prop where
  scalar : M.scalar = M'.scalar
  form : M.form = M'.form
  cast : M.cast = M'.cast
  apart : M.apart = M'.apart
  inside : M.inside = M'.inside
  agg : ∀ f, f.aggFails = false ∨ (∃ t nulls as, f.windowFails t nulls as = false) → M.agg f = M'.agg f
  win : ∀ f, (∃ t nulls as, f.windowFails t nulls as = false) → M.win f = M'.win f
  pos : ∀ f t nulls s as, f.windowFails t nulls as = false → (∀ r ∈ s.rows, RowOf as r) → M.pos f t nulls s = M'.pos f t nulls s

theorem Meaning.SameUnfailing.symm {M M' : Meaning} (h : M.SameUnfailing M') : M'.SameUnfailing M :=
  ⟨h.scalar.symm, h.form.symm, h.cast.symm, h.apart.symm, h.inside.symm, fun f hf => (h.agg f hf).symm, fun f hf => (h.win f hf).symm, fun f t n s k hf hs => (h.pos f t n s k hf hs).symm⟩

theorem Meaning.SameUnfailing.follows {M M' : Meaning} (h : M.SameUnfailing M') : M.Follows .unfolded M' where
  scalar _ _ _ _ _ _ _ hr := h.scalar ▸ hr
  form _ _ _ _ _ _ hr := h.form ▸ hr
  apart _ _ _ _ hr := h.apart ▸ hr
  inside _ _ _ _ _ hr := ⟨h.inside ▸ hr, trivial⟩
  cast _ _ _ _ _ _ hr := h.cast ▸ hr
  agg f _ _ _ hf hr := h.agg f (.inl hf) ▸ hr
  win f t n k _ _ hf hr := h.win f ⟨t, n, k, hf⟩ ▸ hr
  pos f t n _ k s _ hf hs hr := h.pos f t n s k hf hs ▸ hr
  framed f t n k _ _ hf hr := h.agg f (.inr ⟨t, n, k, hf⟩) ▸ hr
  tvf _ _ _ _ _ _ hf _ _ := hf.elim

theorem Scan.isVariable_meets : ∀ {s : Scan}, s.isVariable = true → s.Meets .unfolded
  | .table .., _ => trivial
  | .keyed _ _ b, h => Scan.isVariable_meets (s := b) h
  | .project _ [] b, h => ⟨trivial, Scan.isVariable_meets (s := b) h⟩

/-- Every query of a WITH clause is among the names it adds. -/
theorem Entries.form_mem : ∀ (es : List (String × Scan)) (E : FormEnv), (∀ x ∈ E.names, x ∈ Entries.form E es)
  | [], _, _, h => by simpa only [Entries.form] using h
  | (n, s) :: es, E, x, h => by
    rw [Entries.form]
    exact Entries.form_mem es _ x (List.mem_cons_of_mem _ h)

mutual
theorem Expr.unfolded {E : FormEnv} : ∀ (a : Expr) {L row}, (a.form E L row).folds = false → a.Meets .unfolded
  | .lit .., _, _, _ | .col .., _, _, _ => trivial
  | .call f _ as, L, row, h => ⟨trivial, Exprs.unfolded (E := E) (L := L) (row := row) as (by simp only [Expr.form] at h; split at h <;> exact h)⟩
  | .cast _ a _, L, row, h => ⟨trivial, Expr.unfolded (E := E) (L := L) (row := row) a (by simpa only [Expr.form] using h)⟩
  | .getField _ a _, L, row, h => Expr.unfolded (E := E) (L := L) (row := row) a (by simpa only [Expr.form] using h)
  | .makeStruct _ as, L, row, h => Exprs.unfolded (E := E) (L := L) (row := row) as (by simpa only [Expr.form] using h)
  | .withExpr _ _ _ b, L, row, h => Expr.unfolded (E := E) (L := L) (row := row) b (by simpa only [Expr.form] using h)
  | .subquery _ _ _ (some a) s, L, row, h => by
    simp only [Expr.form, Bool.or_eq_false_iff] at h
    exact ⟨Expr.unfolded a h.1, Scan.unfolded s h.2⟩
  | .subquery _ _ _ none s, L, row, h => by
    simp only [Expr.form] at h
    split at h
    · exact ⟨trivial, Scan.isVariable_meets ‹_›⟩
    · exact ⟨trivial, Scan.unfolded s h⟩
theorem Exprs.unfolded {E : FormEnv} : ∀ (as : List Expr) {L row}, (Exprs.form E L row as).folds = false → Exprs.Meets .unfolded as
  | [], _, _, _ => trivial
  | a :: as, _, _, h => by
    simp only [Exprs.form, ExprForm.or, Bool.or_eq_false_iff] at h
    exact ⟨Expr.unfolded a h.1, Exprs.unfolded as h.2⟩
theorem Expr.unfolded? {E : FormEnv} : ∀ (a : Option Expr) {L row}, (Expr.form? E L row a).folds = false → Expr.Meets? .unfolded a
  | none, _, _, _ => trivial
  | some a, _, _, h => Expr.unfolded a (by simpa only [Expr.form?] using h)
theorem Computed.unfolded {E : FormEnv} : ∀ (as : List (Col × Expr)) {L row}, (Computed.form E L row as).1.folds = false → Computed.Meets .unfolded as
  | [], _, _, _ => trivial
  | (_, a) :: as, _, _, h => by
    simp only [Computed.form, ExprForm.or, Bool.or_eq_false_iff] at h
    exact ⟨Expr.unfolded a h.1, Computed.unfolded as h.2⟩
theorem Aggs.unfolded {E : FormEnv} : ∀ (as : List (Col × Agg)) {L row}, (Aggs.form E L row as).1.folds = false → Aggs.Meets .unfolded as
  | [], _, _, _ => trivial
  | (_, .mk _ _ as _ _ _ _ _) :: rest, _, _, h => by
    simp only [Aggs.form, ExprForm.or, Bool.or_eq_false_iff] at h
    exact ⟨⟨h.2, Exprs.unfolded as h.1.1⟩, Aggs.unfolded rest h.1.2⟩
theorem Calls.unfolded {E : FormEnv} : ∀ (as : List Agg) {L row}, (Calls.form E L row as).1.folds = false → Calls.Meets .unfolded as
  | [], _, _, _ => trivial
  | .mk _ _ as _ _ _ _ _ :: rest, _, _, h => by
    simp only [Calls.form, ExprForm.or, Bool.or_eq_false_iff] at h
    exact ⟨⟨h.2, Exprs.unfolded as h.1.1⟩, Calls.unfolded rest h.1.2⟩
theorem Wins.unfolded {E : FormEnv} : ∀ (as : List (Col × Win)) {L row keys}, (Wins.form E L row keys as).1.folds = false → Wins.Meets .unfolded as
  | [], _, _, _, _ => trivial
  | (_, .mk _ _ as _ _ _) :: rest, _, _, _, h => by
    simp only [Wins.form, ExprForm.or, Bool.or_eq_false_iff] at h
    exact ⟨⟨h.2, Exprs.unfolded as h.1.1⟩, Wins.unfolded rest h.1.2⟩
theorem Groups.unfolded {E : FormEnv} : ∀ (gs : List WinGroup) {L row}, (Groups.form E L row gs).1.folds = false → Groups.Meets .unfolded gs
  | [], _, _, _ => trivial
  | .mk _ _ fs :: rest, _, _, h => by
    simp only [Groups.form, ExprForm.or, Bool.or_eq_false_iff] at h
    exact ⟨Wins.unfolded fs h.1, Groups.unfolded rest h.2⟩
theorem Entries.unfolded : ∀ (es : List (String × Scan)) {E : FormEnv}, (∀ x ∈ Entries.form E es, x.2.form.folds = false) → Entries.Meets .unfolded es
  | [], _, _ => trivial
  | (n, s) :: es, E, h => by
    rw [Entries.form] at h
    exact ⟨Scan.unfolded (E := E) (L := []) s (h _ (Entries.form_mem es _ _ List.mem_cons_self)), Entries.unfolded es h⟩
theorem Inputs.unfolded {E : FormEnv} : ∀ (is : List (Scan × List Col)) {L cols}, (Inputs.form E L cols is).folds = false → Inputs.Meets .unfolded is
  | [], _, _, _ => trivial
  | (s, _) :: is, _, _, h => by
    simp only [Inputs.form, Bool.or_eq_false_iff] at h
    exact ⟨Scan.unfolded s h.1, Inputs.unfolded is h.2⟩
theorem Scan.unfolded? {E : FormEnv} : ∀ (s : Option Scan) {L}, (Input.form E L s).folds = false → Scan.Meets? .unfolded s
  | none, _, _ => trivial
  | some s, _, h => Scan.unfolded s (by simpa only [Input.form] using h)
theorem Scan.unfolded : ∀ (s : Scan) {E : FormEnv} {L}, (s.form E L).folds = false → s.Meets .unfolded
  | .singleRow _, _, _, _ | .withRef .., _, _, _ | .table .., _, _, _ | .recursiveRef _, _, _, _ => trivial
  | .filter _ i p, _, _, h => by
    simp only [Scan.form, Bool.or_eq_false_iff] at h
    exact ⟨Scan.unfolded i h.1, Expr.unfolded p h.2⟩
  | .project _ cs i, _, _, h => by
    simp only [Scan.form, Bool.or_eq_false_iff] at h
    exact ⟨Computed.unfolded cs h.2, Scan.unfolded i h.1⟩
  | .join _ _ l r on _, _, _, h => by
    simp only [Scan.form, Bool.or_eq_false_iff] at h
    exact ⟨Scan.unfolded l h.1.1, Scan.unfolded r h.1.2, Expr.unfolded? on h.2⟩
  | .aggregate _ i ks as, _, _, h => by
    simp only [Scan.form, Bool.or_eq_false_iff] at h
    exact ⟨Scan.unfolded i h.1.1, Computed.unfolded ks h.1.2, Aggs.unfolded as h.2⟩
  | .analytic _ i gs, _, _, h => by
    simp only [Scan.form, Bool.or_eq_false_iff] at h
    exact ⟨Scan.unfolded i h.1, Groups.unfolded gs h.2⟩
  | .setOp _ k is, _, _, h => by
    simp only [Scan.form] at h
    split at h <;> exact Inputs.unfolded is h
  | .array _ i as _ _ on _, _, _, h => by
    simp only [Scan.form, Bool.or_eq_false_iff] at h
    exact ⟨Scan.unfolded? i h.1.1, Exprs.unfolded as h.1.2, Expr.unfolded? on h.2⟩
  | .grouping _ _ _ _ _ _ b, _, _, h | .keyed _ _ b, _, _, h => Scan.unfolded b (by simpa only [Scan.form] using h)
  | .withs _ es q, _, _, h => by
    simp only [Scan.form, Bool.or_eq_false_iff, List.any_eq_false, Bool.not_eq_true] at h
    exact ⟨Entries.unfolded es h.2, Scan.unfolded q h.1⟩
  | .recursive _ b st, _, _, h => by
    simp only [Scan.form, Bool.or_eq_false_iff] at h
    exact ⟨Inputs.unfolded b h.1, Inputs.unfolded st h.2⟩
  | .tvf .., _, _, h => by simp only [Scan.form] at h; cases h
  | .orderBy _ i _, _, _, h => Scan.unfolded i (by simpa only [Scan.form] using h)
  | .limit _ i _ _, _, _, h => Scan.unfolded i (by simpa only [Scan.form] using h)
  | .pivot _ i ks calls t vs _, _, _, h => by
    simp only [Scan.form, Bool.or_eq_false_iff] at h
    exact ⟨fun _ _ => trivial, Scan.unfolded i h.1.1.1.1, Computed.unfolded ks h.1.1.1.2, Calls.unfolded calls h.2, Expr.unfolded t h.1.1.2, Exprs.unfolded vs h.1.2⟩
  | .unpivot _ i _ _ _ _ ps _, _, _, h => by
    simp only [Scan.form, Bool.or_eq_false_iff] at h
    exact ⟨Scan.unfolded i h.1, Computed.unfolded ps h.2⟩
  | .sample _ i .., _, _, h => Scan.unfolded i (by simpa only [Scan.form] using h)
end

/-- **The traversal overlooks no function that can fail.** If it finds none in a statement, the results of such functions have no say in the outcome, whatever they are: not in a nested query, a WITH query, a join condition, an argument or a window. So an error of such a function, on whatever rows an
engine computes it, does not come from this statement. A table that is a view is a statement of its own and is walked over by itself.

題名: 文の書き方をたどって、失敗しうる集約関数、窓関数、テーブル関数が見つからないなら、そのような関数の結果を何に変えても、文に許される結果は変わらない

変数:
* `q` — 書かれた文
* `E` — ビューの名前と、契約の約束
* `M`、`M'` — 失敗しうる関数の結果のほかは同じ、2 つの意味
* `T` — 読めるテーブルの内容
* `r` — 文の結果 -/
theorem Stmt.Ev.unfolded {q : Stmt} {E : FormEnv} (h : (q.scan.form E []).folds = false) {M M' : Meaning} (hM : M.SameUnfailing M') {T : Tables} {r} : Stmt.Ev M T q r ↔ Stmt.Ev M' T q r :=
  ⟨fun hr => hr.still hM.follows (fun _ _ _ h => h) (Scan.unfolded _ h), fun hr => hr.still hM.symm.follows (fun _ _ _ h => h) (Scan.unfolded _ h)⟩

end Flowtract.GoogleSql.Tree
