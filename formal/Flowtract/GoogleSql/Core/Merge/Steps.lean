import Flowtract.GoogleSql.Core.Merge.After
import Flowtract.GoogleSql.Core.Equal
import Flowtract.GoogleSql.Core.Fixed

/-!
# Flowtract.GoogleSql.Core.Merge.Steps — a MERGE as one step of a proof

`Closure.Steps` goes through a pipeline node by node. `Merge.steps` takes the three nodes of a MERGE together: what is left to show
speaks about the rows of the source and about `Rules.result`, and no longer about row numbers, pairs or subqueries.

`Shape.read` reads the parameters off the generated queries, so the author of a proof does not write them down.
-/

namespace Flowtract.GoogleSql.Core.Merge

/-! ## Reading the shape off the queries -/

/-- 意味: 句の番号の条件から、番号の並びを読む。 -/
def writesOf : Expr → List Int
  | .ite (.call _ [_, .lit _ v]) _ e => intOf v :: writesOf e
  | _ => []

/-- 意味: 変数を足す演算を除き、変数の名前と、下の問い合わせに分ける。 -/
def varsOf : Rel → List String → List String × Rel
  | .apply _ _ (.scan v) q, vs => varsOf q (v :: vs)
  | q, vs => (vs, q)

/-- 意味: MERGE の 2 番目と 3 番目の問い合わせから読み取った、形と、ソースの問い合わせ。`Merge.steps` の仮定が、読み取ったものが問い合わせと
一致することを求めるので、読み違えたまま証明に使われることは無い。 -/
def Shape.read : Rel → Rel → Shape × Rel
  | .project (_ :: _ :: vals) (.project es q), .union _ (.project _ (.filter (.conn _ [w]) _)) =>
    match varsOf q [] with
    | (vars, .join _ wl wr on _ (.project _ src)) => (⟨wl - 2, wr - 1, on, es.getLastD no, vals, writesOf w, vars⟩, src)
    | _ => (⟨0, 0, no, no, [], [], []⟩, .values [] [])
  | _, _ => (⟨0, 0, no, no, [], [], []⟩, .values [] [])

/-! ## The step -/

section
variable {w : World} {db : Database} {ch : Choice} {s : Site}

theorem old_risks {D : Decls} {T : String} {o : Cells} : (oldPlan T).Risks D w db ch s o :=
  ⟨trivial, exprsSafe_static rfl, fun _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩

theorem vars_risks {D : Decls} {o : Cells} : ∀ {vars : List String} {vs : Row} {k : Nat} {q : Rel} {ch : Choice} {s : Site},
    vars.map db = (vs.map fun v => some [[v]]) → (∀ ch s, q.Risks D w db ch s o) → (varsOver vars k q).Risks D w db ch s o
  | [], _, _, _, _, _, _, h => h _ _
  | v :: vars, [], _, _, _, _, hv, _ => by simp at hv
  | v :: vars, x :: vs, k, q, ch, s, hv, h => by
    simp only [List.map_cons, List.cons.injEq] at hv
    refine vars_risks (vars := vars) (vs := vs) hv.2 fun ch s => ⟨h _ _, trivial, fun _ _ _ _ => ?_, fun i c _ => ⟨trivial, fun _ _ _ => ?_⟩⟩
    all_goals rw [(Rel.scan_rows hv.1).length_eq]; exact Nat.le_refl 1

/-- **The second query does not fail**, if no expression of the MERGE can fail and the source does not. -/
theorem acts_risks {D : Decls} {x : Shape} {O : String} {SRC : Rel} {vs : Row} (hc : x.calm = true)
    (hv : x.vars.map db = vs.map fun v => some [[v]]) (hs : ∀ ch s, SRC.Risks D w db ch s (Row.full [])) :
    (x.actsPlan O SRC).Risks D w db ch s (Row.full []) := by
  simp only [Shape.calm, Bool.and_eq_true] at hc
  refine ⟨⟨vars_risks hv fun ch s => ⟨⟨trivial, exprsSafe_static ?_⟩, ⟨hs _ _, exprsSafe_static ?_⟩, exprsSafe_static ?_⟩, exprsSafe_static ?_⟩,
    exprsSafe_static ?_⟩
  · simp only [List.all_append, cols_static, Bool.true_and]; rfl
  · simp only [List.all_append, cols_static, Bool.true_and]; rfl
  · simp [hc.1.1]
  · simp only [List.all_append, cols_static, List.all_cons, hc.1.2, List.all_nil, Bool.and_self]
  · simp only [List.all_cons, hc.2, Expr.static, Bool.and_self]

/-- 意味: MERGE の式（ON の条件、句の条件、書く値）のうち、失敗しうるのに列を読まない部分。例: `d >= DATE_SUB(CURRENT_DATE(), INTERVAL 7 DAY)` の `DATE_SUB(…)`。 -/
def Shape.fixed (x : Shape) : List Expr := x.on.fixed ++ (x.act.fixed ++ Expr.fixedAll x.vals)

/-- 意味: MERGE の式の、失敗しうる部分が、どれも列を読まないこと（`Shape.fixed`）。`Shape.calm` より広い。 -/
def Shape.mild (x : Shape) : Bool := x.on.mild && x.act.mild && Expr.mildAll x.vals

private theorem varsOver_type {D : Decls} {os : List SqlType} : ∀ {vars : List String} {k : Nat} {q : Rel} {us : List SqlType},
    (varsOver vars k q).type? D os = some us → ∃ ts, q.type? D os = some ts
  | [], _, _, us, h => ⟨us, h⟩
  | v :: vars, k, q, us, h => by
    obtain ⟨ts, h⟩ := varsOver_type (vars := vars) h
    cases e : q.type? D os with
    | none => simp [Rel.type?, e] at h
    | some ts => exact ⟨ts, rfl⟩

private theorem cols_mild : ∀ {l : List Nat} {es : List Expr}, Expr.mildAll es = true → Expr.mildAll (l.map Expr.col ++ es) = true
  | [], _, h => h
  | _ :: l, es, h => by
    rw [List.map_cons, List.cons_append]; have := cols_mild (l := l) h; simp only [Expr.mildAll, Expr.mildInAll] at this ⊢; rw [this, Bool.and_true]; rfl

private theorem cols_fixed : ∀ {l : List Nat} {es : List Expr}, Expr.fixedAll (l.map Expr.col ++ es) = Expr.fixedAll es
  | [], _ => rfl
  | _ :: l, es => by
    rw [List.map_cons, List.cons_append]; have := cols_fixed (l := l) (es := es); simp only [Expr.fixedAll, Expr.partsInAll] at this ⊢; rw [this]; rfl

/-- **The second query does not fail**, if the parts of the expressions that read no column do not (`Shape.fixed`) and the source does not. That the other
parts cannot fail rests on the types of the rows: `hg` and `ht`. -/
theorem acts_risks_fixed {D : Decls} {x : Shape} {O : String} {SRC : Rel} {vs : Row} {us : List SqlType} (hw : w.Conforms D.contracts) (hg : D.Given db)
    (ht : (x.actsPlan O SRC).type? D [] = some us) (hc : x.mild = true) (hf : ∀ k ∈ x.fixed, (k.eval w.env [] []).errs = [])
    (hv : x.vars.map db = vs.map fun v => some [[v]]) (hs : ∀ ch s, SRC.Risks D w db ch s (Row.full [])) :
    (x.actsPlan O SRC).Risks D w db ch s (Row.full []) := by
  have none : CellsTyped (Row.full []) [] := trivial
  simp only [Shape.mild, Bool.and_eq_true] at hc
  have fOn := fun k hk => hf k (List.mem_append_left _ hk)
  have fAct := fun k hk => hf k (List.mem_append_right _ (List.mem_append_left _ hk))
  have fVals := fun k hk => hf k (List.mem_append_right _ (List.mem_append_right _ hk))
  -- the types of the queries inside
  unfold Shape.actsPlan at ht ⊢
  generalize hq₂ : (Rel.project (cols (x.n + x.m + 3) ++ [x.act]) _) = q₂ at ht ⊢
  obtain ⟨t₂, h₂⟩ : ∃ t, q₂.type? D [] = some t := by
    cases e : q₂.type? D [] with
    | none => simp [Rel.type?, e] at ht
    | some t => exact ⟨t, rfl⟩
  simp only [Rel.type?, h₂] at ht
  have typed₂ := fun ch s => q₂.den_given hw hg h₂ ch s none
  subst hq₂
  generalize hq₁ : varsOver x.vars (x.n + x.m + 3) _ = q₁ at h₂ typed₂ ⊢
  obtain ⟨t₁, h₁⟩ : ∃ t, q₁.type? D [] = some t := by
    cases e : q₁.type? D [] with
    | none => simp [Rel.type?, e] at h₂
    | some t => exact ⟨t, rfl⟩
  simp only [Rel.type?, h₁] at h₂
  have typed₁ := fun ch s => q₁.den_given hw hg h₁ ch s none
  subst hq₁
  refine ⟨⟨vars_risks hv fun ch s => ?_, exprsSafe_fixed none (typed₁ _ _) h₂ ?_ ?_⟩, exprsSafe_fixed none (typed₂ _ _) ht ?_ ?_⟩
  · -- the join
    obtain ⟨t₀, h₀⟩ := varsOver_type h₁
    refine ⟨⟨trivial, exprsSafe_static ?_⟩, ⟨hs _ _, exprsSafe_static ?_⟩, ?_⟩
    · simp only [List.all_append, cols_static, Bool.true_and]; rfl
    · simp only [List.all_append, cols_static, Bool.true_and]; rfl
    · simp only [Rel.type?.eq_def D [] (.join _ _ _ _ _ _)] at h₀
      split at h₀
      · rename_i ts us hl hr
        split at h₀
        · rename_i hj
          obtain ⟨e₁, e₂, e₃⟩ := hj
          rw [e₁, e₂]
          refine exprsSafe_fixed (us := [.bool]) none
            (Den.onCells_typed (Rel.den_given hw hg _ hl _ _ none) (Rel.den_given hw hg _ hr _ _ none)) (by simp [Expr.types?, e₃]) (by simp [Expr.mildAll, Expr.mildInAll, hc.1.1]) ?_
          simpa only [Expr.fixedAll, Expr.partsInAll, List.append_nil] using fOn
        · cases h₀
      · cases h₀
  · exact cols_mild (by simp [Expr.mildAll, Expr.mildInAll, hc.1.2])
  · rw [cols, cols_fixed]; simpa only [Expr.fixedAll, Expr.partsInAll, List.append_nil] using fAct
  · simp only [Expr.mildAll, Expr.mildInAll, hc.2, Bool.and_true]; rfl
  · exact fVals

end

theorem Shape.rules_width {x : Shape} (ok : x.formed = true) {env : Env} {vs : Row} {L : List (Row × Int)} {src : Table} :
    ∀ y ∈ lines (x.rules env vs) L src, y.2.2.length = x.n := by
  have hl : ∀ r, (x.cell env vs r).2.length = x.n := by
    intro r
    simp only [Shape.formed, Bool.and_eq_true, beq_iff_eq] at ok
    simpa [Shape.cell, rowOf, exprsOf] using ok.1.1.1.2
  intro y hy
  rcases List.mem_append.1 hy with hy | hy
  · obtain ⟨a, -, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    unfold Rules.acts at hz
    split at hz
    · rw [List.mem_singleton.1 hz]; exact hl _
    · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hz; exact hl _
  · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy; exact hl _

theorem Rules.Single.perm {M : Rules} {old old' src : Table} (h : M.Single old src) (p : old'.Perm old) : M.Single old' src :=
  fun a ha => h a (p.mem_iff.1 ha)

/-- The common part of `steps`, `steps_fixed` and `steps_checked` (`Core.Merge.Checked`): the second node has a plan `P` that does not fail on the numbered
rows and gives rows that `Shape.actsPlan` gives (`pairs`). -/
theorem steps_of {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {q₁ q₂ q₃ : Rel} {c₁ c₂ c₃ : List SqlType}
    {rest : Closure} {db : Database} {T O A N : String} {old : Table} (x : Shape) (SRC : Rel) (vs : Row) (S : Table → Prop)
    (hT : db T = some old) (wid : ∀ a ∈ old, a.length = x.n)
    (hv : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → x.vars.map db' = vs.map fun v => some [[v]])
    {P : Rel} (pairs : ∀ t ch, (∃ ch s, ((oldPlan T).den (E.at O) db ch s (Row.full [])).errs = [] ∧ t.Perm ((oldPlan T).den (E.at O) db ch s (Row.full [])).rows) →
      P.Risks (D.set O c₁) (E.at A) (db.set O t) ch (.top A) (Row.full []) ∧
      ((P.den (E.at A) (db.set O t) ch (.top A) (Row.full [])).errs = [] → ∃ ch' s', ((x.actsPlan O SRC).den (E.at A) (db.set O t) ch' s' (Row.full [])).errs = [] ∧
        (P.den (E.at A) (db.set O t) ch (.top A) (Row.full [])).rows = ((x.actsPlan O SRC).den (E.at A) (db.set O t) ch' s' (Row.full [])).rows))
    (hsrc : ∀ t ch s, (SRC.den (E.at A) (db.set O t) ch s (Row.full [])).errs = [] →
      (∀ b ∈ (SRC.den (E.at A) (db.set O t) ch s (Row.full [])).rows, b.length = x.m) ∧ S (SRC.den (E.at A) (db.set O t) ch s (Row.full [])).rows)
    (one : ∀ src, S src → (x.rules (E.at A).env vs).Single old src)
    (next : ∀ src t t₁ t₂, S src → t.Perm ((x.rules (E.at A).env vs).result old src) →
      Closure.Steps E inv (((D.set O c₁).set A c₂).set N c₃) views rest (((db.set O t₁).set A t₂).set N t))
    (ok : x.formed = true := by decide) (hAO : O ≠ A := by decide)
    (h₁ : (views.plan q₁).push [] = oldPlan T := by rfl)
    (h₂ : (views.plan q₂).push [] = P := by rfl)
    (h₃ : (views.plan q₃).push [] = x.afterPlan O A := by rfl) :
    Closure.Steps E inv D views ((O, .table q₁ c₁) :: (A, .table q₂ c₂) :: (N, .table q₃ c₃) :: rest) db := by
  refine Closure.Steps.table (oldPlan T) (fun ch => ⟨old_risks, fun he t₁ ht₁ => ?_⟩) h₁
  have own : ∃ ch s, ((oldPlan T).den (E.at O) db ch s (Row.full [])).errs = [] ∧ t₁.Perm ((oldPlan T).den (E.at O) db ch s (Row.full [])).rows := ⟨_, _, he, ht₁.symm⟩
  obtain ⟨L₀, hL₀, hn₀, r₁⟩ := old_rows (o := []) hT he
  rw [r₁] at ht₁
  obtain ⟨L, hL, rfl⟩ := perm_map_inv ht₁ L₀ rfl
  have hp : (L.map (·.1)).Perm old := (hL.map _).trans hL₀
  have hn : (L.map (·.2)).Nodup := (hL.map _).nodup_iff.2 hn₀
  have widL : ∀ y ∈ L, y.1.length = x.n := fun y hy => wid _ (hp.mem_iff.1 (List.mem_map_of_mem hy))
  refine Closure.Steps.table P (fun ch => ⟨(pairs _ ch own).1, fun he t₂ ht₂ => ?_⟩) h₂
  obtain ⟨ch₀, s₀, he, r₀⟩ := (pairs _ ch own).2 he
  rw [r₀] at ht₂
  obtain ⟨ch', s', L', hL', hse, r₂⟩ := acts_rows (vs := vs) (ch := ch₀) (s := s₀) ok (by simp [Database.set])
    (hv _ fun m hm => by simp [Database.set, hm]) widL (Rel.den_good _ _ _ _ _ [] he)
  obtain ⟨wS, hS⟩ := hsrc _ _ _ (hse he)
  replace r₂ := r₂ wS
  generalize (SRC.den (E.at A) _ ch' s' (Row.full [])).rows = src at hS r₂
  rw [r₂] at ht₂
  obtain ⟨X, hX, rfl⟩ := perm_map_inv ht₂ _ rfl
  have hp' : (L'.map (·.1)).Perm old := (hL'.map _).trans hp
  have hn' : (L'.map (·.2)).Nodup := (hL'.map _).nodup_iff.2 hn
  have alone : Alone X := (lines_alone hn' ((one src hS).perm hp')).perm hX
  refine Closure.Steps.table (x.afterPlan O A) (fun ch => ⟨after_risks (by simp [Database.set]) alone, fun he t ht => ?_⟩) h₃
  refine next src t _ _ hS (ht.symm.trans ((after_rows (o := []) (L := L) (x := x) ?_ (by simp [Database.set]) (hX.trans (lines_perm hL'))
    hn widL (fun y hy => Shape.rules_width ok y (hX.mem_iff.1 hy)) (fun _ => rfl) he).trans (Rules.result_perm hp)))
  simp [Database.set, hAO]

/-- 題名: MERGE の 3 つのノードは、ソースが失敗せず、対応する行が 1 つに決まるなら失敗せず、できるテーブルの行は規則のとおりである

The three nodes of a MERGE as one step of `Closure.Steps`, where no expression of the MERGE can fail (`Shape.calm`). `Merge.steps_fixed` is for one with an
expression such as `DATE_SUB(CURRENT_DATE(), INTERVAL 7 DAY)`.

変数:
* `x`、`SRC` — 問い合わせから読み取った形と、ソースの問い合わせ（`Shape.read`）
* `vs` — スクリプトの変数の値。変数が無ければ空
* `S` — ソースの行について示すこと。作成者が選ぶ。例: キーが重複しない
* `hsrc` — ソースが失敗しないこと、ソースの行が `m` 列で、`S` を満たすこと
* `one` — テーブルのどの行にも、句の当てはまる相手が高々 1 つであること。MERGE が失敗しないことは、ここから出る
* `next` — 残りのノードについて示すこと -/
theorem steps {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {q₁ q₂ q₃ : Rel} {c₁ c₂ c₃ : List SqlType}
    {rest : Closure} {db : Database} {T O A N : String} {old : Table} (x : Shape) (SRC : Rel) (vs : Row) (S : Table → Prop)
    (hT : db T = some old) (wid : ∀ a ∈ old, a.length = x.n)
    (hv : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → x.vars.map db' = vs.map fun v => some [[v]])
    (hsrc : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → ∀ ch s, SRC.Risks (D.set O c₁) (E.at A) db' ch s (Row.full []) ∧
      ((SRC.den (E.at A) db' ch s (Row.full [])).errs = [] →
        (∀ b ∈ (SRC.den (E.at A) db' ch s (Row.full [])).rows, b.length = x.m) ∧ S (SRC.den (E.at A) db' ch s (Row.full [])).rows))
    (one : ∀ src, S src → (x.rules (E.at A).env vs).Single old src)
    (next : ∀ src t t₁ t₂, S src → t.Perm ((x.rules (E.at A).env vs).result old src) →
      Closure.Steps E inv (((D.set O c₁).set A c₂).set N c₃) views rest (((db.set O t₁).set A t₂).set N t))
    (ok : (x.formed && x.calm) = true := by decide) (hAO : O ≠ A := by decide)
    (h₁ : (views.plan q₁).push [] = oldPlan T := by rfl)
    (h₂ : (views.plan q₂).push [] = x.actsPlan O SRC := by rfl)
    (h₃ : (views.plan q₃).push [] = x.afterPlan O A := by rfl) :
    Closure.Steps E inv D views ((O, .table q₁ c₁) :: (A, .table q₂ c₂) :: (N, .table q₃ c₃) :: rest) db := by
  simp only [Bool.and_eq_true] at ok
  have same : ∀ (t : Table) m, m ≠ O → db.set O t m = db m := fun t m hm => by simp [Database.set, hm]
  exact steps_of x SRC vs S hT wid hv (fun t ch _ => ⟨acts_risks ok.2 (hv _ (same t)) fun ch s => (hsrc _ (same t) ch s).1, fun he => ⟨ch, _, he, rfl⟩⟩)
    (fun t ch s => (hsrc _ (same t) ch s).2) one next ok.1 hAO h₁ h₂ h₃

/-- `acts_risks_fixed` on the numbered rows of the table, whose types follow from those of the table. -/
theorem acts_risks_typed {E : RunWorld} {D : Decls} {c₁ c₂ : List SqlType} {db : Database} {T O A : String} {t : Table} {ch : Choice} {s : Site} (x : Shape) (SRC : Rel)
    (vs : Row) (hE : E.Conforms D.contracts) (hg : D.Given db) (fixed : ∀ k ∈ x.fixed, (k.eval (E.at A).env [] []).errs = []) (ok : x.mild = true)
    (g₁ : (oldPlan T).type? D [] = some c₁) (g₂ : (x.actsPlan O SRC).type? (D.set O c₁) [] = some c₂)
    (hv : x.vars.map (db.set O t) = vs.map fun v => some [[v]]) (hs : ∀ ch s, SRC.Risks (D.set O c₁) (E.at A) (db.set O t) ch s (Row.full []))
    (own : ∃ ch s, ((oldPlan T).den (E.at O) db ch s (Row.full [])).errs = [] ∧ t.Perm ((oldPlan T).den (E.at O) db ch s (Row.full [])).rows) :
    (x.actsPlan O SRC).Risks (D.set O c₁) (E.at A) (db.set O t) ch s (Row.full []) := by
  obtain ⟨ch', s', -, ht⟩ := own
  have typed := ((oldPlan T).den_given (hE O) hg g₁ ch' s' (o := Row.full []) trivial).rows
  exact acts_risks_fixed (D := D.set O c₁) (hE A) (hg.set fun r hr => typed r (ht.subset hr)) g₂ ok fixed hv hs

/-- 題名: 失敗しうる式が列を読まない MERGE は、その式が失敗しなければ、`Merge.steps` と同じように進める

**`Merge.steps` for a MERGE with an expression that can fail and reads no column**, the usual case being Dataform's
`updatePartitionFilter: "d >= DATE_SUB(CURRENT_DATE(), INTERVAL 7 DAY)"` and dbt's `incremental_predicates`. That the rest of the condition cannot fail (the
comparison of the keys, for example) follows from the types of the rows. As for `Merge.steps`, the source, that a row has one partner at most, and the nodes that
follow are left to show; a source with the same date in its WHERE does not fail by `exprsSafe_fixed`.

述べていないこと:
* 前からの行のうち条件の外にあるものは、どのソースの行とも対応しない。同じキーのソースの行は、置き換えではなく、もう 1 行として追加される。キーが重複しないことは、この補題からは出ない（`Cases/MergeFiltered.lean` の `once`）。
* 列を読む式が失敗しうる MERGE（例: `T.a / S.b`）。`Shape.mild` が偽になる。3 つのテーブルを `Closure.Steps.table` で 1 つずつ進める。
* FLOAT64 か配列の列があるテーブル。`Merge.steps_fixed_stored` を使う。

変数: `Merge.steps` と同じ。違うのは次のとおり。
* `hE`、`hg` — 実行の環境が宣言した契約に従うこと、テーブルの行が型を持つこと。目標の仮定から分かる（`D.Fits db` なら `.given`）
* `fixed` — 列を読まない部分が失敗しないこと。`x.fixed` の 1 つずつについて、`Clock.InService.subDays` などで示す
* `g₁`、`g₂` — 問い合わせの型。`rfl` で済む -/
theorem steps_fixed {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {q₁ q₂ q₃ : Rel} {c₁ c₂ c₃ : List SqlType}
    {rest : Closure} {db : Database} {T O A N : String} {old : Table} (x : Shape) (SRC : Rel) (vs : Row) (S : Table → Prop)
    (hT : db T = some old) (wid : ∀ a ∈ old, a.length = x.n)
    (hE : E.Conforms D.contracts) (hg : D.Given db) (fixed : ∀ k ∈ x.fixed, (k.eval (E.at A).env [] []).errs = [])
    (hv : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → x.vars.map db' = vs.map fun v => some [[v]])
    (hsrc : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → ∀ ch s, SRC.Risks (D.set O c₁) (E.at A) db' ch s (Row.full []) ∧
      ((SRC.den (E.at A) db' ch s (Row.full [])).errs = [] →
        (∀ b ∈ (SRC.den (E.at A) db' ch s (Row.full [])).rows, b.length = x.m) ∧ S (SRC.den (E.at A) db' ch s (Row.full [])).rows))
    (one : ∀ src, S src → (x.rules (E.at A).env vs).Single old src)
    (next : ∀ src t t₁ t₂, S src → t.Perm ((x.rules (E.at A).env vs).result old src) →
      Closure.Steps E inv (((D.set O c₁).set A c₂).set N c₃) views rest (((db.set O t₁).set A t₂).set N t))
    (ok : (x.formed && x.mild) = true := by decide) (hAO : O ≠ A := by decide)
    (g₁ : (oldPlan T).type? D [] = some c₁ := by rfl) (g₂ : (x.actsPlan O SRC).type? (D.set O c₁) [] = some c₂ := by rfl)
    (h₁ : (views.plan q₁).push [] = oldPlan T := by rfl)
    (h₂ : (views.plan q₂).push [] = x.actsPlan O SRC := by rfl)
    (h₃ : (views.plan q₃).push [] = x.afterPlan O A := by rfl) :
    Closure.Steps E inv D views ((O, .table q₁ c₁) :: (A, .table q₂ c₂) :: (N, .table q₃ c₃) :: rest) db := by
  simp only [Bool.and_eq_true] at ok
  have same : ∀ (t : Table) m, m ≠ O → db.set O t m = db m := fun t m hm => by simp [Database.set, hm]
  exact steps_of x SRC vs S hT wid hv (fun t ch own => ⟨acts_risks_typed x SRC vs hE hg fixed ok.2 g₁ g₂ (hv _ (same t)) (fun ch s => (hsrc _ (same t) ch s).1) own, fun he => ⟨ch, _, he, rfl⟩⟩)
    (fun t ch s => (hsrc _ (same t) ch s).2) one next ok.1 hAO h₁ h₂ h₃

/-! ## Rows of a known width -/

/-- 意味: `n` 列のすべての行について `P` が成り立つことを、列ごとの値についての形で言ったもの。 -/
def Each : Nat → (Row → Prop) → Prop
  | 0, P => P []
  | n + 1, P => ∀ v, Each n fun r => P (v :: r)

theorem each {P : Row → Prop} : ∀ {n : Nat}, Each n P → ∀ a : Row, a.length = n → P a
  | 0, h, [], _ => h
  | _ + 1, h, v :: a, hl => each (P := fun r => P (v :: r)) (h v) a (by simpa using hl)

end Flowtract.GoogleSql.Core.Merge
