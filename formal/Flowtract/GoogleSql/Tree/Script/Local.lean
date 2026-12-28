import Flowtract.GoogleSql.Tree.Sem

/-!
# Flowtract.GoogleSql.Tree.Script.Local — an expression depends only on the columns it reads

The translation adds columns to the rows an expression is computed on. `Expr.Ev.on` says that this changes nothing, as long as the
ids are new.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err)

mutual
/-- 意味: 式が、いまの行から読む列の識別番号。副問い合わせに渡す列を含む。 -/
def Expr.reads : Expr → List ColId
  | .lit .. => []
  | .col c k => if k then [] else [c.id]
  | .call _ _ as => Expr.readsAll as
  | .cast _ a _ => a.reads
  | .makeStruct _ as => Expr.readsAll as
  | .getField _ a _ => a.reads
  | .withExpr _ _ _ b => b.reads
  | .subquery _ _ ps none _ => (ps.filter (!·.2)).map (·.1.id)
  | .subquery _ _ ps (some a) _ => (ps.filter (!·.2)).map (·.1.id) ++ a.reads
def Expr.readsAll : List Expr → List ColId
  | [] => []
  | a :: as => a.reads ++ Expr.readsAll as
end

theorem mem_readsAll {i : ColId} : ∀ {as : List Expr}, i ∈ Expr.readsAll as ↔ ∃ a ∈ as, i ∈ a.reads
  | [] => by simp [Expr.readsAll]
  | a :: as => by simp [Expr.readsAll, mem_readsAll (as := as)]

/-- 意味: 2 つの行が、列 `is` に同じ値を持つこと。 -/
def Asn.Same (is : List ColId) (r r' : Asn) : Prop := ∀ i ∈ is, r i = r' i

theorem Asn.Same.sub {is js : List ColId} {r r' : Asn} (h : Asn.Same is r r') (hs : ∀ i ∈ js, i ∈ is) : Asn.Same js r r' := fun i hi => h i (hs i hi)

theorem Asn.Same.symm {is : List ColId} {r r' : Asn} (h : Asn.Same is r r') : Asn.Same is r' r := fun i hi => (h i hi).symm

theorem Params.on {o r r' p : Asn} {ps : List (Col × Bool)} (h : Params o r ps p) (hr : Asn.Same ((ps.filter (!·.2)).map (·.1.id)) r r') :
    Params o r' ps p := by
  obtain ⟨vs, hv, rfl⟩ := h
  refine ⟨vs, ?_, rfl⟩
  rw [← hv]
  clear hv
  induction ps with
  | nil => rfl
  | cons c ps ih =>
    rw [List.mapM_cons, List.mapM_cons, ih (hr.sub fun i hi => ?_)]
    · cases hk : c.2 with
      | true => rfl
      | false => simp only [Bool.false_eq_true, ite_false]; rw [hr c.1.id (List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_cons_self, by simp [hk]⟩))]
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hi
      exact List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_cons_of_mem _ (List.mem_filter.1 hd).1, (List.mem_filter.1 hd).2⟩)

theorem valueArgs_reads {as : List Expr} {i : ColId} (h : i ∈ Expr.readsAll (valueArgs as)) : i ∈ Expr.readsAll as := by
  obtain ⟨a, ha, hi⟩ := mem_readsAll.1 h
  exact mem_readsAll.2 ⟨a, (List.mem_filter.1 ha).1, hi⟩

variable {M : Meaning} {x : Ctx} {o r r' : Asn}

theorem Apart.reads {a p : Expr} (h : Apart M a p) : ∀ i ∈ p.reads, i ∈ a.reads := by
  induction h with
  | sub | extern => exact fun _ h => h
  | operand _ _ ih => intro i hi; simp only [Expr.reads, List.mem_append]; exact .inr (ih i hi)
  | call hm _ ih => intro i hi; simp only [Expr.reads]; exact mem_readsAll.2 ⟨_, (List.mem_filter.1 hm).1, ih i hi⟩
  | inside _ =>
    intro i hi
    simp only [insideCall, Expr.reads] at hi ⊢
    obtain ⟨a, h1, h2⟩ := mem_readsAll.1 hi
    rcases insideArgs_mem h1 with ⟨_, _, rfl⟩ | h1
    · simp [Expr.reads] at h2
    · exact mem_readsAll.2 ⟨a, (List.mem_filter.1 h1).1, h2⟩
  | cast _ ih | getField _ ih | withExpr _ ih => intro i hi; simp only [Expr.reads]; exact ih i hi
  | makeStruct hm _ ih => intro i hi; simp only [Expr.reads]; exact mem_readsAll.2 ⟨_, hm, ih i hi⟩

theorem same_all {as : List Expr} (hr : Asn.Same (Expr.readsAll as) r r') : ∀ a ∈ as, Asn.Same a.reads r r' :=
  fun a ha i hi => hr i (mem_readsAll.2 ⟨a, ha, hi⟩)

theorem same_cons {a : Expr} {as : List Expr} (hr : Asn.Same (Expr.readsAll (a :: as)) r r') :
    Asn.Same a.reads r r' ∧ Asn.Same (Expr.readsAll as) r r' :=
  ⟨same_all hr a List.mem_cons_self, fun i hi => hr i (by simp only [Expr.readsAll, List.mem_append]; exact .inr hi)⟩

mutual
/-- **An expression has the same outcomes on two rows that agree on the columns it reads.**

意味: 式が読む列の値が同じなら、行にほかの列があっても、式に許される結果は同じ。 -/
theorem Expr.Ev.on {a : Expr} {res} (h : Expr.Ev M x o r a res) (hr : Asn.Same a.reads r r') : Expr.Ev M x o r' a res := by
  match h with
  | .lit hv => exact .lit hv
  | .col (c := c) hv => exact .col (by rw [← hr c.id (by simp [Expr.reads])]; exact hv)
  | .outer hv => exact .outer hv
  | .call hn hs hm => simp only [Expr.reads] at hr; exact .call hn (hs.on (hr.sub fun _ => valueArgs_reads)) hm
  | .callErr hn hs => simp only [Expr.reads] at hr; exact .callErr hn (hs.on (hr.sub fun _ => valueArgs_reads))
  | .callForm hn hs hm => simp only [Expr.reads] at hr; exact .callForm hn (hs.on (hr.sub fun _ => valueArgs_reads)) hm
  | .conn hf hs hm => simp only [Expr.reads] at hr; exact .conn hf (hs.on hr) hm
  | .connBad hf hs hm hv => simp only [Expr.reads] at hr; exact .connBad hf (hs.on hr) hm hv
  | .ifTrue hf h1 h2 =>
    simp only [Expr.reads] at hr; have hr := same_all hr
    exact .ifTrue hf (h1.on (hr _ (by simp))) (h2.on (hr _ (by simp)))
  | .ifElse hf h1 hv h2 =>
    simp only [Expr.reads] at hr; have hr := same_all hr
    exact .ifElse hf (h1.on (hr _ (by simp))) hv (h2.on (hr _ (by simp)))
  | .ifErr hf h1 => simp only [Expr.reads] at hr; exact .ifErr hf (h1.on (same_all hr _ (by simp)))
  | .ifBad hf h1 hv => simp only [Expr.reads] at hr; exact .ifBad hf (h1.on (same_all hr _ (by simp))) hv
  | .first hf h1 => simp only [Expr.reads] at hr; exact .first hf (h1.on hr)
  | .caseNo hf h1 => simp only [Expr.reads] at hr; exact .caseNo hf (h1.on hr)
  | .caseWith hf h1 h2 => simp only [Expr.reads] at hr; exact .caseWith hf (h1.on (same_cons hr).1) (h2.on (same_cons hr).2)
  | .caseErr hf h1 => simp only [Expr.reads] at hr; exact .caseErr hf (h1.on (same_cons hr).1)
  | .early hf hm hp h1 =>
    simp only [Expr.reads] at hr
    exact .early hf hm hp (h1.on ((same_all hr _ (List.mem_filter.1 hm).1).sub hp.reads))
  | .cast h1 hm => simp only [Expr.reads] at hr; exact .cast (h1.on hr) hm
  | .castErr h1 => simp only [Expr.reads] at hr; exact .castErr (h1.on hr)
  | .makeStruct h1 => simp only [Expr.reads] at hr; exact .makeStruct (h1.on hr)
  | .makeErr h1 => simp only [Expr.reads] at hr; exact .makeErr (h1.on hr)
  | .getField h1 hi => simp only [Expr.reads] at hr; exact .getField (h1.on hr) hi
  | .withExpr h1 => simp only [Expr.reads] at hr; exact .withExpr (h1.on hr)
  | .getNull h1 => simp only [Expr.reads] at hr; exact .getNull (h1.on hr)
  | .getBad h1 hi => simp only [Expr.reads] at hr; exact .getBad (h1.on hr) hi
  | .getErr h1 => simp only [Expr.reads] at hr; exact .getErr (h1.on hr)
  | .exists hp h1 => simp only [Expr.reads] at hr; exact .exists (hp.on hr) h1
  | .scalarNone hp h1 => simp only [Expr.reads] at hr; exact .scalarNone (hp.on hr) h1
  | .scalarOne hp h1 hv => simp only [Expr.reads] at hr; exact .scalarOne (hp.on hr) h1 hv
  | .scalarMany hp h1 => simp only [Expr.reads] at hr; exact .scalarMany (hp.on hr) h1
  | .array hp h1 hv => simp only [Expr.reads] at hr; exact .array (hp.on hr) h1 hv
  | .arrayMany hp h1 hv => simp only [Expr.reads] at hr; exact .arrayMany (hp.on hr) h1 hv
  | .in hk h1 hp h2 hv =>
    simp only [Expr.reads] at hr
    exact .in hk (h1.on (hr.sub fun _ h => List.mem_append_right _ h)) (hp.on (hr.sub fun _ h => List.mem_append_left _ h)) h2 hv
  | .inNone hk h1 hp h2 =>
    simp only [Expr.reads] at hr
    exact .inNone hk (h1.on (hr.sub fun _ h => List.mem_append_right _ h)) (hp.on (hr.sub fun _ h => List.mem_append_left _ h)) h2
  | .inErr hk h1 => simp only [Expr.reads] at hr; exact .inErr hk (h1.on (hr.sub fun _ h => List.mem_append_right _ h))
  | .subErr (i := none) hp h1 => simp only [Expr.reads] at hr; exact .subErr (hp.on hr) h1
  | .subErr (i := some _) hp h1 => simp only [Expr.reads] at hr; exact .subErr (hp.on (hr.sub fun _ h => List.mem_append_left _ h)) h1

theorem Exprs.Ev.on {as : List Expr} {res} (h : Exprs.Ev M x o r as res) (hr : Asn.Same (Expr.readsAll as) r r') : Exprs.Ev M x o r' as res := by
  match h with
  | .nil => exact .nil
  | .cons h1 h2 => exact .cons (h1.on (same_cons hr).1) (h2.on (same_cons hr).2)
  | .err hm h1 => exact .err hm (h1.on (same_all hr _ hm))

theorem Operands.Ev.on {as : List Expr} {res} (h : Operands.Ev M x o r as res) (hr : Asn.Same (Expr.readsAll as) r r') :
    Operands.Ev M x o r' as res := by
  match h with
  | .nil => exact .nil
  | .cons h1 h2 => exact .cons (h1.on (same_cons hr).1) (h2.on (same_cons hr).2)

theorem FirstNonNull.Ev.on {as : List Expr} {res} (h : FirstNonNull.Ev M x o r as res) (hr : Asn.Same (Expr.readsAll as) r r') :
    FirstNonNull.Ev M x o r' as res := by
  match h with
  | .nil => exact .nil
  | .found h1 => exact .found (h1.on (same_cons hr).1)
  | .next h1 h2 => exact .next (h1.on (same_cons hr).1) (h2.on (same_cons hr).2)
  | .err h1 => exact .err (h1.on (same_cons hr).1)

theorem Case.Ev.on {v : Value} {as : List Expr} {res} (h : Case.Ev M x o r v as res) (hr : Asn.Same (Expr.readsAll as) r r') :
    Case.Ev M x o r' v as res := by
  match h with
  | .else h1 => exact .else (h1.on (same_cons hr).1)
  | .hit h1 hv h2 => exact .hit (h1.on (same_cons hr).1) hv (h2.on (same_cons (same_cons hr).2).1)
  | .miss h1 hv h2 => exact .miss (h1.on (same_cons hr).1) hv (h2.on (same_cons (same_cons hr).2).2)
  | .err h1 => exact .err (h1.on (same_cons hr).1)
  | .bad h1 hv => exact .bad (h1.on (same_cons hr).1) hv
end

/-- 意味: 新しい識別番号の列を足しても、式に許される結果は変わらない。 -/
theorem Expr.ev_on {a : Expr} {res} (hr : Asn.Same a.reads r r') : Expr.Ev M x o r a res ↔ Expr.Ev M x o r' a res :=
  ⟨(·.on hr), (·.on hr.symm)⟩

theorem Exprs.ev_on {as : List Expr} {res} (hr : Asn.Same (Expr.readsAll as) r r') : Exprs.Ev M x o r as res ↔ Exprs.Ev M x o r' as res :=
  ⟨(·.on hr), (·.on hr.symm)⟩

end Flowtract.GoogleSql.Tree
