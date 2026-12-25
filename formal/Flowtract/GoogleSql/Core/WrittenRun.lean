import Flowtract.GoogleSql.Core.Established
import Flowtract.GoogleSql.Core.Push
import Flowtract.GoogleSql.Core.Written

/-!
# Flowtract.GoogleSql.Core.WrittenRun — where no error is possible, both runs say the same

`Closure.written_of_clean`: if no run of a pipeline has a possible error, every run of it with the
conditions where they are written succeeds, and gives what some run of `Closure.run` gives.
-/

namespace Flowtract.GoogleSql.Core

section
variable {D : Decls} {w : World} {db : Database} {q : Rel} {cols : Delivery} {node : String}

/-- 意味: 起こりうるエラーが無い問い合わせでは、書かれたとおりの評価の結果は、条件を早く評価する計画の、ある選択での結果と同じ。 -/
theorem Rel.writtenAnswer_clean (hw : w.Conforms D.contracts) (hdb : D.Fits db) (hq : q.type? D [] = some cols.types)
    (he : ∀ ch, (q.answer cols w db ch node).errs = []) (ch : Choice) :
    ∃ ch', (q.writtenAnswer cols w db ch node).ok = (q.answer cols w db ch' node).ok ∧
      (q.writtenAnswer cols w db ch node).rows = (q.answer cols w db ch' node).rows := by
  have hr : ∀ ch, (q.run w db ch node).errs = [] := fun ch => (List.append_eq_nil_iff.1 (he ch)).1
  obtain ⟨ch', m⟩ := (q.push_placed hw hdb (cs := []) nofun hq (.top node) (o := []) trivial hr).1 ch
  have hc : (q.den w db ch (.top node) (Row.full [])).core = _ := m.core
  simp only [Den.core, Prod.mk.injEq, show Row.full [] = [] from rfl] at hc
  refine ⟨ch', ?_, ?_⟩ <;> simp only [Rel.answer_deliver, Rel.writtenAnswer, Den.deliver, Rel.run, hc.1, hc.2]

end

namespace Closure

variable {E : RunWorld} {D : Decls} {target : String}

/-- 意味: 1 番目のノードの選択を `s` とし、残りを `st` とするもの。 -/
def stepCons (s : Step) (st : Nat → Step) : Nat → Step
  | 0 => s
  | i + 1 => st i

theorem writtenNodes_clean : ∀ (nodes : Closure) {D : Decls} {vs : Views} {db : Database}, E.Conforms D.contracts → D.Fits db →
    typed D vs nodes = true → (∀ st, (runNodes E vs nodes st db).errs = []) → ∀ st, ∃ st',
      (writtenNodes E vs nodes st db).ok = (runNodes E vs nodes st' db).ok ∧
      (writtenNodes E vs nodes st db).db = (runNodes E vs nodes st' db).db
  | [], _, _, _, _, _, _, _, st => ⟨st, rfl, rfl⟩
  | (n, .view q cols) :: rest, D, vs, db, hE, hf, ht, he, st => by
    simp only [typed, Bool.and_eq_true] at ht
    obtain ⟨st', h1, h2⟩ := writtenNodes_clean rest hE hf ht.2 (fun st => he (stepCons (st 0) st)) fun i => st (i + 1)
    exact ⟨stepCons (st 0) st', h1, h2⟩
  | (n, .result q cols) :: rest, D, vs, db, hE, hf, ht, he, st => by
    simp only [typed, Bool.and_eq_true, decide_eq_true_eq] at ht
    have hh : ∀ s : Step, ((cols.pick db (vs.plan q)).answer cols (E.at n) db s.choice n).errs = [] ∧
        (((cols.pick db (vs.plan q)).answer cols (E.at n) db s.choice n).ok = true → ∀ st, (runNodes E vs rest st
          (db.set n (s.stored.run ((cols.pick db (vs.plan q)).answer cols (E.at n) db s.choice n).rows))).errs = []) := by
      intro s
      have h1 := fun st => he (stepCons s st)
      unfold runNodes at h1
      simp only [stepCons] at h1
      cases hok : ((cols.pick db (vs.plan q)).answer cols (E.at n) db s.choice n).ok with
      | false => exact ⟨by simpa [hok] using h1 st, nofun⟩
      | true =>
        simp only [hok, ↓reduceIte, List.append_eq_nil_iff] at h1
        exact ⟨(h1 st).1, fun _ st => (h1 st).2⟩
    obtain ⟨ch', h1, h2⟩ := Rel.writtenAnswer_clean (hE n) hf (Delivery.pick_type ht.1.1 ht.1.2 db) (fun ch => (hh ⟨ch, (st 0).stored⟩).1) (st 0).choice
    unfold writtenNodes
    simp only [h1, h2]
    cases hok : ((cols.pick db (vs.plan q)).answer cols (E.at n) db ch' n).ok with
    | false =>
      refine ⟨stepCons ⟨ch', (st 0).stored⟩ st, ?_, ?_⟩ <;> (unfold runNodes; simp [stepCons, hok])
    | true =>
      have hs : ∀ r ∈ (st 0).stored.run ((cols.pick db (vs.plan q)).answer cols (E.at n) db ch' n).rows, r.Delivered cols := fun r hr =>
        Rel.answer_delivered (hE n) hf (Delivery.pick_type ht.1.1 ht.1.2 db) r (((st 0).stored.perm _).mem_iff.1 hr)
      obtain ⟨st', h3, h4⟩ := writtenNodes_clean rest (D := D.left n cols) (by rwa [Decls.left_contracts]) (fits_left hf fun hd r hr => (hs r hr).stored hd) ht.2
        ((hh ⟨ch', (st 0).stored⟩).2 hok) fun i => st (i + 1)
      refine ⟨stepCons ⟨ch', (st 0).stored⟩ st', ?_, ?_⟩ <;> (unfold runNodes; simp [stepCons, hok, h3, h4])

theorem views_typed : ∀ (nodes : Closure) {D : Decls} {vs : Views}, nodes.all (·.2.isView) = true → typed D vs nodes = true →
    (nodes.map (·.1)).Nodup → ∀ {p : Rel}, (views vs nodes).lookup target = some p →
      (target ∈ nodes.map (·.1) ∧ p.type? D [] = some (colsOf nodes target)) ∨ (target ∉ nodes.map (·.1) ∧ vs.lookup target = some p)
  | [], _, _, _, _, _, _, h => .inr ⟨by simp, h⟩
  | (_, .result ..) :: _, _, _, hv, _, _, _, _ => by simp [Node.isView] at hv
  | (n, .view q cols) :: rest, D, vs, hv, ht, hn, p, h => by
    simp only [typed, Bool.and_eq_true, decide_eq_true_eq] at ht
    simp only [List.all_cons, Bool.and_eq_true] at hv
    obtain ⟨hn1, hn2⟩ := List.nodup_cons.1 hn
    rcases views_typed rest hv.2 ht.2 hn2 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hne : target ≠ n := fun e => hn1 (e ▸ h1)
      exact .inl ⟨List.mem_cons_of_mem _ h1, by rw [h2]; simp [colsOf, List.lookup_cons, beq_eq_false_iff_ne.2 hne]⟩
    · by_cases e : target = n
      · subst e
        simp only [List.lookup_cons_self, Option.some.injEq] at h2
        subst h2
        exact .inl ⟨by simp, by rw [ht.1]; simp [colsOf, Node.cols]⟩
      · simp only [List.lookup_cons, beq_eq_false_iff_ne.2 e] at h2
        exact .inr ⟨by simp [e, h1], h2⟩

/-- 題名: 起こりうるエラーが無いパイプラインは、書かれたとおりに評価しても成功し、その結果は実行の結果の 1 つである

**Where no run has a possible error, a run as written succeeds**, and what it leaves in the target is what some run
leaves there.

変数:
* `D` — 宣言されたスキーマと契約。例: `raw.orders` の列の型
* `nodes` — 依存の順に並べた閉包。例: `mart.valid_orders` だけの閉包
* `st`、`st'` — エンジンの選択。例: 並べ替えをしない選択 -/
theorem written_of_clean {nodes : Closure} (hw : WellTyped D nodes) (hE : E.Conforms D.contracts) {db : Database} (hf : D.Fits db)
    (he : ∀ st, (run E nodes target st db).errs = []) (st : Nat → Step) :
    (written E nodes target st db).ok = true ∧ ∃ st', (written E nodes target st db).rows = (run E nodes target st' db).rows := by
  have hok : ∀ st, (run E nodes target st db).ok = true := fun st => run_good st (he st)
  suffices h : ∃ st', (written E nodes target st db).ok = (run E nodes target st' db).ok ∧
      (written E nodes target st db).rows = (run E nodes target st' db).rows by
    obtain ⟨st', h1, h2⟩ := h
    exact ⟨h1.trans (hok st'), st', h2⟩
  unfold written run
  unfold run at he
  split
  · rename_i hv
    simp only [hv, ↓reduceIte] at he
    split
    · rename_i p hp
      simp only [hp] at he
      have ht : p.type? D [] = some (colsOf nodes target) := by
        rcases views_typed nodes hv hw.types hw.names hp with h | h
        · exact h.2
        · cases h.2
      obtain ⟨ch', h1, h2⟩ := Rel.writtenAnswer_clean (cols := nodes.deliveryOf target) (hE target) hf (deliveryOf_types ▸ ht) (fun ch => he fun _ => ⟨ch, (st 0).stored⟩) (st 0).choice
      exact ⟨fun _ => ⟨ch', (st 0).stored⟩, by simp only [hp, h1], by simp only [hp, h2]⟩
    · rename_i hp
      exact ⟨st, by simp only [hp], by simp only [hp]⟩
  · rename_i hv
    simp only [hv, Bool.false_eq_true, ↓reduceIte] at he
    split
    · rename_i ht
      simp only [ht, ↓reduceIte] at he
      have he' : ∀ st, (runNodes E [] nodes st db).errs = [] := fun st => by
        have := he st
        split at this
        · exact this
        · exact absurd this (noTable_ne _)
      obtain ⟨st', h1, h2⟩ := writtenNodes_clean nodes hE hf hw.types he' st
      refine ⟨st', ?_⟩
      simp only [h2, h1]
      constructor <;> (split <;> rename_i h <;> simp only [h])
    · exact ⟨st, rfl, rfl⟩

end Closure

end Flowtract.GoogleSql.Core
