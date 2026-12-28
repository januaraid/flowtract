import Flowtract.GoogleSql.Tree.Script.PlainCommand
import Flowtract.GoogleSql.Tree.Script.ReferenceChanges
import Flowtract.GoogleSql.Tree.Script.ReferenceConverted
import Flowtract.GoogleSql.Tree.Script.Settled

/-!
# Flowtract.GoogleSql.Tree.Script.DmlWhole — the parts of a statement that changes rows, read off the queries it is turned into

The conversion sees INSERT, UPDATE, DELETE and MERGE only as queries (`Script.Translate`). Every part the author wrote stands in one of them; so what `Stmt.whole` says of the parts of these queries holds of the parts of the statement (`insert_good`, `update_good`, `delete_good`, `merge_good`; joined in `Command.answers`).
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each World)
open Build

variable (D : Decls) (w : World) (node : String) (T : Tables)

/-- 意味: 走査を変換が読む形に書き直したもののどの部分にも、`T` の上で意味があること。 -/
def Scan.Good (s : Scan) : Prop := (s.plain D.externs).Fits (meaning D w node) (.of T) [] ∧ (s.plain D.externs).Meets (.answered (meaning D w node) T)

/-- 意味: 式を変換が読む形に書き直したもののどの部分にも、列 `C` を持つどの行でも、`T` の上で意味があること。 -/
def Expr.Good (C : List ColId) (a : Expr) : Prop := (a.plain D.externs).Fits (meaning D w node) (.of T) [] C ∧ (a.plain D.externs).Meets (.answered (meaning D w node) T)

variable {D w node T}

/-! ## The columns an expression does not read do not matter -/

section
variable {M : Meaning} {S : InSight} {O C C' : List ColId} {E : List Extern}

private theorem params_move (ps : List (Col × Bool)) (hr : ∀ i ∈ (ps.filter (!·.2)).map (·.1.id), i ∈ C → i ∈ C') (h : ∀ p ∈ ps, if p.2 then p.1.id ∈ O else p.1.id ∈ C) :
    ∀ p ∈ ps, if p.2 then p.1.id ∈ O else p.1.id ∈ C' := fun p hp => by
  have h1 := h p hp
  cases hb : p.2 with
  | true => simpa [hb] using h1
  | false => exact by simpa using hr _ (List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp, by simp [hb]⟩, rfl⟩) (by simpa [hb] using h1)

mutual
theorem Expr.fits_reads : ∀ (a : Expr), (∀ i ∈ a.reads, i ∈ C → i ∈ C') → (a.plain E).Fits M S O C → (a.plain E).Fits M S O C'
  | .lit .., _, h => h
  | .col c b, hr, h => by
    cases b with
    | true => exact h
    | false => simpa [Expr.plain, Expr.Fits] using hr c.id (by simp [Expr.reads]) (by simpa [Expr.plain, Expr.Fits] using h)
  | .call _ _ as, hr, h => by
    simp only [Expr.plain, Expr.Fits] at h ⊢
    exact ⟨h.1, h.2.1, Exprs.fits_reads as hr h.2.2⟩
  | .makeStruct _ as, hr, h => by
    simp only [Expr.plain, Expr.Fits] at h ⊢
    exact Exprs.fits_reads as hr h
  | .cast _ a _, hr, h => by
    simp only [Expr.plain, Expr.Fits] at h ⊢
    exact Expr.fits_reads a hr h
  | .getField _ a _, hr, h => by
    simp only [Expr.plain, Expr.Fits] at h ⊢
    exact Expr.fits_reads a hr h
  | .withExpr _ _ _ b, hr, h => by
    simp only [Expr.plain, Expr.Fits] at h ⊢
    exact Expr.fits_reads b hr h
  | .subquery _ _ ps none s, hr, h => by
    simp only [Expr.plain, Expr.Fits] at h ⊢
    exact ⟨params_move ps (by simpa only [Expr.reads] using hr) h.1, h.2⟩
  | .subquery _ _ ps (some a) s, hr, h => by
    simp only [Expr.plain, Expr.Fits, Expr.reads, List.mem_append] at h hr ⊢
    exact ⟨params_move ps (fun i hi => hr i (.inl hi)) h.1, Expr.fits_reads a (fun i hi => hr i (.inr hi)) h.2.1, h.2.2⟩
theorem Exprs.fits_reads {p : Prop} : ∀ (as : List Expr), (∀ i ∈ Expr.readsAll as, i ∈ C → i ∈ C') → Exprs.Fits M p S O C (Exprs.plain E as) → Exprs.Fits M p S O C' (Exprs.plain E as)
  | [], _, _ => trivial
  | a :: as, hr, h => by
    simp only [Exprs.plain, Exprs.Fits, Expr.readsAll, List.mem_append] at h hr ⊢
    exact ⟨fun hp => Expr.fits_reads a (fun i hi => hr i (.inl hi)) (h.1 hp), Exprs.fits_reads as (fun i hi => hr i (.inr hi)) h.2⟩
end

end

theorem Expr.Good.moved {C C' : List ColId} {a : Expr} (h : a.Good D w node T C) (hr : ∀ i ∈ a.reads, i ∈ C → i ∈ C') : a.Good D w node T C' := ⟨Expr.fits_reads a hr h.1, h.2⟩

/-! ## From a clause to what stands in it -/

theorem exprs_plain_map {E : List Extern} : ∀ {as : List Expr}, Exprs.plain E as = as.map (·.plain E)
  | [] => rfl
  | _ :: _ => congrArg (_ :: ·) exprs_plain_map

theorem plain_head (w : World) (node : String) (s : Scan) : (s.plain D.externs).head = s.head :=
  (Scan.plain_same (w := w) (node := node) s (x := .mk noTables []) (x' := .mk noTables []) ⟨rfl, fun _ => trivial⟩).head.symm

theorem computed_good {S : InSight} {M : Meaning} {ask : Asks} {E : List Extern} {O C : List ColId} : ∀ {cs : List (Col × Expr)}, Computed.Fits M S O C (Computed.plain E cs) → Computed.Meets ask (Computed.plain E cs) →
    ∀ c ∈ cs, (c.2.plain E).Fits M S O C ∧ (c.2.plain E).Meets ask
  | [], _, _, _, hc => nomatch hc
  | (_, a) :: cs, h, m, c, hc => by
    simp only [Computed.plain, Computed.Fits, Computed.Meets] at h m
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨h.1, m.1⟩
    · exact computed_good h.2 m.2 c hc

theorem inputs_good {S : InSight} {M : Meaning} {ask : Asks} {E : List Extern} {O : List ColId} {n : Nat} : ∀ {is : List (Scan × List Col)}, Inputs.Fits M n S O (Inputs.plain E is) → Inputs.Meets ask (Inputs.plain E is) →
    ∀ i ∈ is, (i.1.plain E).Fits M S O ∧ (i.1.plain E).Meets ask
  | [], _, _, _, hc => nomatch hc
  | (_, _) :: cs, h, m, c, hc => by
    simp only [Inputs.plain, Inputs.Fits, Inputs.Meets] at h m
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨h.1.1, m.1⟩
    · exact inputs_good h.2 m.2 c hc

variable {s l r : Scan} {hh : Head} {C : List ColId}

theorem Scan.Good.project {cs : List (Col × Expr)} (h : (Scan.project hh cs s).Good D w node T) : s.Good D w node T ∧ ∀ c ∈ cs, c.2.Good D w node T s.head.ids := by
  obtain ⟨f, m⟩ := h
  simp only [Scan.plain, Scan.Fits, Scan.Meets, plain_head w node] at f m
  exact ⟨⟨f.1.1, m.2⟩, computed_good f.1.2 m.1⟩

theorem Scan.Good.plus {cs : List (Col × Expr)} (h : (s.plus cs).Good D w node T) : s.Good D w node T ∧ ∀ c ∈ cs, c.2.Good D w node T s.head.ids := Scan.Good.project h

theorem Scan.Good.filter {p : Expr} (h : (Scan.filter hh s p).Good D w node T) : s.Good D w node T := by
  obtain ⟨f, m⟩ := h
  simp only [Scan.plain, Scan.Fits, Scan.Meets] at f m
  exact ⟨f.1.1, m.1⟩

theorem Scan.Good.join {k : String} {p : Expr} {u : Bool} (h : (Scan.join hh k l r (some p) u).Good D w node T) :
    l.Good D w node T ∧ r.Good D w node T ∧ p.Good D w node T (l.head.ids ++ r.head.ids) := by
  obtain ⟨f, m⟩ := h
  simp only [Scan.plain, Scan.Fits, Scan.Meets, Expr.plain?, Expr.Fits?, Expr.Meets?, plain_head w node] at f m
  exact ⟨⟨f.1.1, m.1⟩, ⟨f.1.2.1, m.2.1⟩, f.1.2.2, m.2.2⟩

theorem Scan.Good.analytic {gs : List WinGroup} (h : (Scan.analytic hh s gs).Good D w node T) : s.Good D w node T := by
  obtain ⟨f, m⟩ := h
  simp only [Scan.plain, Scan.Fits, Scan.Meets] at f m
  exact ⟨f.1.1, m.1⟩

theorem Scan.Good.union {cs : List Col} {is : List (Scan × List Col)} (h : (unionOf cs is).Good D w node T) : ∀ i ∈ is, i.1.Good D w node T := by
  obtain ⟨f, m⟩ := h
  have e : (unionOf cs is).plain D.externs = .setOp ⟨cs, false, []⟩ "UNION_ALL" (Inputs.plain D.externs is) := by
    unfold unionOf Scan.plain plainSet
    exact ite_eq_right fun h => by simp at h
  rw [e] at f m
  simp only [Scan.Fits, Scan.Meets] at f m
  exact inputs_good f.1 m

theorem Scan.Good.settled {is : List ColId} (h : (s.settled is).Good D w node T) : s.Good D w node T := by
  rcases settled_cases s is with e | ⟨cs, _, _, _, e⟩
  · rwa [e] at h
  · rw [e] at h
    obtain ⟨f, m⟩ := h
    simp only [Scan.plain, Scan.Fits, Scan.Meets] at f m
    exact inputs_good f.1 m.1 _ (.head _)

theorem settled_within (s : Scan) (is : List ColId) : (s.settled is).head.ids ⊆ s.head.ids := by
  rcases settled_cases s is with e | ⟨cs, h1, h2, _, e⟩
  · rw [e]; exact fun _ h => h
  · rw [e]
    intro i hi
    exact ((h2 i).1 (List.map_subset _ (fun c hc => by simpa [Scan.head, Head.cols, kept] using (List.mem_filter.1 hc).1) hi)).1

theorem Scan.Good.limited {b : ColId} {e : Expr} {vs : List Col} {ls : List Limit} (h : (s.limited Scan.settled b e vs ls).Good D w node T) : s.Good D w node T := by
  unfold Scan.limited at h
  split at h
  · exact h
  · exact h.plus.1.plus.1.settled

theorem Expr.Good.ifE {t : Ty} {c a b : Expr} (h : (Build.ifE t c a b).Good D w node T C) : c.Good D w node T C ∧ a.Good D w node T C ∧ b.Good D w node T C := by
  obtain ⟨f, m⟩ := h
  have hl : (fn "GoogleSQL:if").name ∈ lazyNames := by decide
  simp only [Build.ifE, Expr.plain, exprs_plain_map, Expr.Fits, Expr.Meets, exprs_fit, exprs_meet, List.map_cons, List.map_nil, List.forall_mem_cons] at f m
  exact ⟨⟨f.2.2.1 (.inl hl), m.2.1⟩, ⟨f.2.2.2.1 (.inl hl), m.2.2.1⟩, f.2.2.2.2.1 (.inl hl), m.2.2.2.1⟩

theorem Expr.Good.caseE {t : Ty} {x d : Expr} {ws : List (Expr × Expr)} (h : (Build.caseE t x ws d).Good D w node T C) : ∀ p ∈ ws, p.2.Good D w node T C := by
  intro p hp
  unfold Build.caseE at h
  rw [ite_eq_right (fun e => by subst e; cases hp)] at h
  obtain ⟨f, m⟩ := h
  have hl : (fn "GoogleSQL:$case_with_value").name ∈ lazyNames := by decide
  simp only [Expr.plain, exprs_plain_map, Expr.Fits, Expr.Meets, exprs_fit, exprs_meet, List.forall_mem_map] at f m
  have hm : p.2 ∈ x :: (ws.flatMap (fun w => [w.1, w.2]) ++ [d]) := .tail _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, .tail _ (.head _)⟩))
  exact ⟨f.2.2 _ hm (.inl hl), m.2 _ hm⟩

/-! ## The statements -/

variable {t : Target} {b : ColId}

/-- 意味: 行を変える文を変換が読む形に書き直したもののどの部分にも、`T` の上で意味があること。行を読む文では、対象のテーブルも読めること。 -/
def Dml.Good (D : Decls) (w : World) (node : String) (T : Tables) (t : Target) (d : Dml) : Prop :=
  (d.plain D.externs).Fits (meaning D w node) T t ∧ (d.plain D.externs).Meets (.answered (meaning D w node) T) ∧ (d ≠ .truncate → t.scan.Good D w node T)

theorem mem_zip_right {α β : Type} : ∀ {as : List α} {bs : List β} {b : β}, bs.length ≤ as.length → b ∈ bs → ∃ a, (a, b) ∈ as.zip bs
  | [], b :: bs, _, h, _ => by simp at h
  | a :: as, b :: bs, c, h, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨a, .head _⟩
    · obtain ⟨a', h1⟩ := mem_zip_right (by simpa using h) hb
      exact ⟨a', .tail _ h1⟩

theorem insert_good {src : List (Scan × List Expr)} (hs : (Dml.insert src).sound t = true) (h : (insertScan Scan.settled b t src).Good D w node T) : (Dml.insert src).Good D w node T t := by
  unfold insertScan at h
  have h := h.union
  have h2 := (h _ (.tail _ (.head _))).limited.union
  simp only [Dml.sound, List.all_eq_true, beq_iff_eq] at hs
  have key : ∀ s ∈ src, s.1.Good D w node T ∧ ∀ e ∈ s.2, e.Good D w node T s.1.head.ids := fun s hm => by
    have h3 := Scan.Good.project (h2 _ (List.mem_map.2 ⟨s, hm, rfl⟩))
    have pick : ∀ e ∈ s.2, ∃ c, (c, e) ∈ (fresh b t.cols).zip s.2 := fun e he => mem_zip_right (by rw [fresh_length, hs s hm]; exact Nat.le_refl _) he
    split at h3
    · refine ⟨h3.1.settled, fun e he => ?_⟩
      obtain ⟨c, hc⟩ := pick e he
      exact (h3.2 _ hc).moved fun i _ hi => settled_within _ _ hi
    · refine ⟨h3.1, fun e he => ?_⟩
      obtain ⟨c, hc⟩ := pick e he
      exact h3.2 _ hc
  refine ⟨?_, ?_, fun _ => h _ (.head _)⟩
  · simp only [Dml.plain, Dml.Fits, List.forall_mem_map, exprs_plain_map, plain_head w node]
    exact fun s hm => ⟨(key s hm).1.1, fun e he => ((key s hm).2 e he).1⟩
  · simp only [Dml.plain, Dml.Meets, List.forall_mem_map, exprs_plain_map]
    exact fun s hm => ⟨(key s hm).1.2, fun e he => ((key s hm).2 e he).2⟩

theorem delete_good {c : Expr} (h : (deleteScan b t c).Good D w node T) : (Dml.delete c).Good D w node T t := by
  have h := h.filter.plus
  have h1 := h.2 _ (.head _)
  exact ⟨h1.1, h1.2, fun _ => h.1⟩

theorem update_good (ht : t.Sound) {c : Expr} {sets : List (Option Expr)} (hs : (Dml.update c sets).sound t = true) (h : (updateScan Scan.settled b t c sets).Good D w node T) :
    (Dml.update c sets).Good D w node T t := by
  have h := h.limited.project
  have h1 := h.1.plus
  have h2 := h1.2 _ (.head _)
  simp only [Dml.sound, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Expr.within, decide_eq_true_eq] at hs
  have key : ∀ e, some e ∈ sets → e.Good D w node T t.scan.head.ids := fun e he => by
    obtain ⟨k, hk⟩ := mem_zip_right (as := t.cols) (Nat.le_of_eq hs.1.1.2) he
    obtain ⟨v, hv⟩ := mem_zip_right (as := fresh (b + 1) t.cols) (by simp [fresh_length, List.length_zip]; omega) (List.mem_map_of_mem (f := setExpr (new b "holds" boolT)) hk)
    exact (h.2 _ hv).ifE.2.1.moved fun i hi _ => by rw [Target.head_ids ht]; simpa using List.all_eq_true.1 (hs.2 _ he) i hi
  refine ⟨⟨h2.1, fun e he => ?_⟩, ⟨h2.2, fun e he => ?_⟩, fun _ => h1.1⟩ <;>
    obtain ⟨o, ho, h3⟩ := List.mem_map.1 he <;> cases o <;> cases h3
  · exact (key _ ho).1
  · exact (key _ ho).2

theorem chain_good : ∀ {cs : List (Nat × Clause)}, (chain cs).Good D w node T C → ∀ c ∈ cs, c.2.cond.Good D w node T C
  | [], _, _, h => nomatch h
  | (n, c) :: cs, h, p, hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h.ifE.1
    · exact chain_good h.ifE.2.2 p hp

theorem clause_numbered {cs : List Clause} {c : Clause} (h : c ∈ cs) : ∃ n, (n, c) ∈ numbered cs ∧ (n, c) ∈ clausesFor c.side cs := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem h
  have h1 : (i + 1, c) ∈ numbered cs := List.mem_map.2 ⟨(c, i), List.mem_zipIdx_iff_getElem?.2 hi, rfl⟩
  exact ⟨_, h1, List.mem_filter.2 ⟨h1, by simp⟩⟩

theorem merge_good (ht : t.Sound) {s : Scan} {on : Expr} {cs : List Clause} {old : String} (hs : (Dml.merge s on cs).sound t = true)
    (h : (actScan Scan.settled (mergeCols b t) t old s on cs).Good D w node T) (h0 : t.scan.Good D w node T) : (Dml.merge s on cs).Good D w node T t := by
  have h := h.limited.project
  have hj : ((joinScan (mergeCols b t) t old s on).plus [((mergeCols b t).act, actExpr (mergeCols b t) cs)]).Good D w node T := by
    have h := h.1
    split at h
    · exact h.settled
    · exact h
  have hi := hj.plus
  obtain ⟨-, g1, g2⟩ := hi.1.join
  have g1 := g1.plus.1
  have g3 := (hi.2 _ (.head _)).ifE.2
  have g4 := g3.1.ifE.2
  simp only [Dml.sound, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Expr.within] at hs
  have e : t.scan.head.ids = t.ids := Target.head_ids ht
  have on' : on.Good D w node T (t.scan.head.ids ++ s.head.ids) := g2.moved fun i hi _ => e ▸ hs.1.2 i hi
  have key : ∀ c ∈ cs, c.cond.Good D w node T (t.scan.head.ids ++ s.head.ids) ∧ ∀ a ∈ c.values, a.Good D w node T (t.scan.head.ids ++ s.head.ids) := fun c hc => by
    have hs := hs.2 c hc
    obtain ⟨n, h1, h2⟩ := clause_numbered hc
    have h3 : ∃ C, c.cond.Good D w node T C := by
      revert h2
      cases c.side with
      | both => exact fun h2 => ⟨_, chain_good g4.1 _ h2⟩
      | target => exact fun h2 => ⟨_, chain_good g4.2 _ h2⟩
      | source => exact fun h2 => ⟨_, chain_good g3.2 _ h2⟩
    obtain ⟨_, h3⟩ := h3
    refine ⟨h3.moved fun i hi _ => e ▸ hs.1 i hi, fun a ha => ?_⟩
    cases h4 : c.act with
    | none => simp [Clause.values, h4] at ha
    | some es =>
      simp only [Clause.values, h4, Option.getD_some] at ha
      simp only [h4, Option.map_some, Option.getD_some, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hs
      obtain ⟨i, hi, hie⟩ := List.getElem_of_mem ha
      have hi' : i < t.cols.length := hs.2.1 ▸ hi
      have h5 : valueExpr (mergeCols b t) cs (t.cols[i], i) ∈ t.cols.zipIdx.map (valueExpr (mergeCols b t) cs) :=
        List.mem_map_of_mem (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hi'))
      obtain ⟨v, hv⟩ := mem_zip_right (as := (mergeCols b t).vals) (by simp [mergeCols, fresh_length]) h5
      have h6 := (h.2 _ hv).caseE (num n, a) (List.mem_map.2 ⟨(n, es), List.mem_filterMap.2 ⟨_, h1, by simp [h4]⟩, by simp [List.getElem?_eq_getElem hi, hie]⟩)
      exact h6.moved fun j hj _ => e ▸ hs.2.2 a ha j hj
  refine ⟨⟨g1.1, ?_, ?_⟩, ⟨g1.2, on'.2, ?_⟩, fun _ => h0⟩
  · rw [plain_head w node]; exact on'.1
  · intro c hc
    obtain ⟨c, h1, rfl⟩ := List.mem_map.1 hc
    rw [plain_head w node]
    refine ⟨(key c h1).1.1, fun a ha => ?_⟩
    obtain ⟨a, h2, rfl⟩ := values_plain ha
    exact ((key c h1).2 a h2).1
  · intro c hc
    obtain ⟨c, h1, rfl⟩ := List.mem_map.1 hc
    refine ⟨(key c h1).1.2, fun a ha => ?_⟩
    obtain ⟨a, h2, rfl⟩ := values_plain ha
    exact ((key c h1).2 a h2).2
where
  values_plain {c : Clause} {a : Expr} (h : a ∈ (c.plain D.externs).values) : ∃ a' ∈ c.values, a'.plain D.externs = a := by
    unfold Clause.values Clause.plain at h
    unfold Clause.values
    cases hc : c.act with
    | none => simp [hc] at h
    | some es => rw [hc] at h; exact List.mem_map.1 (exprs_plain_map (as := es) ▸ h)

end Flowtract.GoogleSql.Tree
