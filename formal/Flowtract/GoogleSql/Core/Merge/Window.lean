import Flowtract.GoogleSql.Core.Merge.Batch
import Flowtract.GoogleSql.Core.Exchange
import Flowtract.GoogleSql.Core.Established

/-!
# Flowtract.GoogleSql.Core.Merge.Window — the time span of a batch, in the pipeline that is delivered

`Batch.window_steps` is for a proof about one pipeline. Here the statements that draw the time span are recognised in any list of statements
(`Segment.hasWindow`), so that the conversion can check that they are there, and `runNodes_window` says what they leave: in every run without an error the start
is the beginning of an hour, a day, a month or a year in UTC, and the end is the start itself or the next beginning.
-/

namespace Flowtract.GoogleSql.Core

/-! ## Comparing plans -/

mutual
def Expr.decEq : (a b : Expr) → Decidable (a = b)
  | .col i, .col j => if h : i = j then .isTrue (h ▸ rfl) else .isFalse (fun e => h (Expr.col.inj e))
  | .outer i, .outer j => if h : i = j then .isTrue (h ▸ rfl) else .isFalse (fun e => h (Expr.outer.inj e))
  | .lit t v, .lit u w => if h : t = u ∧ v = w then .isTrue (h.1 ▸ h.2 ▸ rfl) else .isFalse (fun e => h (Expr.lit.inj e))
  | .call f as, .call g bs => if h : f = g then match Expr.decEqs as bs with
      | .isTrue h' => .isTrue (h ▸ h' ▸ rfl)
      | .isFalse h' => .isFalse (fun e => h' (Expr.call.inj e).2)
    else .isFalse (fun e => h (Expr.call.inj e).1)
  | .safe f as, .safe g bs => if h : f = g then match Expr.decEqs as bs with
      | .isTrue h' => .isTrue (h ▸ h' ▸ rfl)
      | .isFalse h' => .isFalse (fun e => h' (Expr.safe.inj e).2)
    else .isFalse (fun e => h (Expr.safe.inj e).1)
  | .conn f as, .conn g bs => if h : f = g then match Expr.decEqs as bs with
      | .isTrue h' => .isTrue (h ▸ h' ▸ rfl)
      | .isFalse h' => .isFalse (fun e => h' (Expr.conn.inj e).2)
    else .isFalse (fun e => h (Expr.conn.inj e).1)
  | .ite a b c, .ite a' b' c' => match Expr.decEq a a', Expr.decEq b b', Expr.decEq c c' with
      | .isTrue h, .isTrue h', .isTrue h'' => .isTrue (h ▸ h' ▸ h'' ▸ rfl)
      | .isFalse h, _, _ => .isFalse (fun e => h (Expr.ite.inj e).1)
      | _, .isFalse h, _ => .isFalse (fun e => h (Expr.ite.inj e).2.1)
      | _, _, .isFalse h => .isFalse (fun e => h (Expr.ite.inj e).2.2)
  | .ifNull a b, .ifNull a' b' => match Expr.decEq a a', Expr.decEq b b' with
      | .isTrue h, .isTrue h' => .isTrue (h ▸ h' ▸ rfl)
      | .isFalse h, _ => .isFalse (fun e => h (Expr.ifNull.inj e).1)
      | _, .isFalse h => .isFalse (fun e => h (Expr.ifNull.inj e).2)
  | .col _, .outer _ | .col _, .lit .. | .col _, .call .. | .col _, .safe .. | .col _, .conn .. | .col _, .ite .. | .col _, .ifNull ..
  | .outer _, .col _ | .outer _, .lit .. | .outer _, .call .. | .outer _, .safe .. | .outer _, .conn .. | .outer _, .ite .. | .outer _, .ifNull ..
  | .lit .., .col _ | .lit .., .outer .. | .lit .., .call .. | .lit .., .safe .. | .lit .., .conn .. | .lit .., .ite .. | .lit .., .ifNull ..
  | .call .., .col _ | .call .., .outer .. | .call .., .lit .. | .call .., .safe .. | .call .., .conn .. | .call .., .ite .. | .call .., .ifNull ..
  | .safe .., .col _ | .safe .., .outer .. | .safe .., .lit .. | .safe .., .call .. | .safe .., .conn .. | .safe .., .ite .. | .safe .., .ifNull ..
  | .conn .., .col _ | .conn .., .outer .. | .conn .., .lit .. | .conn .., .call .. | .conn .., .safe .. | .conn .., .ite .. | .conn .., .ifNull ..
  | .ite .., .col _ | .ite .., .outer .. | .ite .., .lit .. | .ite .., .call .. | .ite .., .safe .. | .ite .., .conn .. | .ite .., .ifNull ..
  | .ifNull .., .col _ | .ifNull .., .outer .. | .ifNull .., .lit .. | .ifNull .., .call .. | .ifNull .., .safe .. | .ifNull .., .conn .. | .ifNull .., .ite .. => .isFalse nofun
def Expr.decEqs : (a b : List Expr) → Decidable (a = b)
  | [], [] => .isTrue rfl
  | a :: as, b :: bs => match Expr.decEq a b, Expr.decEqs as bs with
      | .isTrue h, .isTrue h' => .isTrue (h ▸ h' ▸ rfl)
      | .isFalse h, _ => .isFalse (fun e => h (List.cons.inj e).1)
      | _, .isFalse h => .isFalse (fun e => h (List.cons.inj e).2)
  | [], _ :: _ | _ :: _, [] => .isFalse nofun
end
instance : DecidableEq Expr := Expr.decEq
deriving instance DecidableEq for AggCall
deriving instance DecidableEq for Rel

namespace Batch

/-- 意味: 文 `m` が、いつも、列の型 `cols` のテーブルを、問い合わせ `q` から作ること。 -/
def makes (m : Made) (q : Rel) (cols : List SqlType) : Bool := decide (m.rel = q) && decide (m.cols = cols) && m.gate.isNone

theorem makes_iff {m : Made} {q : Rel} {cols : List SqlType} : makes m q cols = true ↔ m = ⟨q, cols, none⟩ := by
  obtain ⟨a, b, c⟩ := m
  simp only [makes, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none, Made.mk.injEq, and_assoc]

/-- 意味: 名前 `n` の変数を持つテーブルの名前であること。例: `mart.events@after@1/@0:flowtract_batch_start` は、変数 `flowtract_batch_start` を持つ。 -/
def holds (n : String) (t : String) : Bool := (":" ++ n).toList.isSuffixOf t.toList

/-- 意味: 文の並びが、大きさ `p` のバッチの、時間、始まり、終わりを、続く 3 つの文で作ること。始まりと終わりの変数 `first`、`last` を持つテーブルを作る文は、ほかに無い。 -/
def draws (first last : String) (p : TimePart) : Segment → Bool
  | (H, h) :: (B, b) :: (N, n) :: rest => (makes h hourPlan [.int64] && makes b (startPlan p H) [.timestamp] && makes n (endPlan p B) [.timestamp] &&
      !holds first H && !holds last H && holds first B && holds last N && rest.all fun x => !holds first x.1 && !holds last x.1) || (!holds first H && !holds last H && draws first last p ((B, b) :: (N, n) :: rest))
  | _ => false

theorem draws_split {first last : String} {p : TimePart} : ∀ {ts : Segment}, draws first last p ts = true → ∃ a H B N c, ts = a ++ (H, ⟨hourPlan, [.int64], none⟩) :: (B, ⟨startPlan p H, [.timestamp], none⟩) ::
    (N, ⟨endPlan p B, [.timestamp], none⟩) :: c ∧ (holds first H = false ∧ holds last H = false) ∧ holds first B = true ∧ holds last N = true ∧ ∀ x ∈ a ++ c, holds first x.1 = false ∧ holds last x.1 = false
  | (H, h) :: (B, b) :: (N, n) :: rest, e => by
    rw [draws, Bool.or_eq_true] at e
    rcases e with e | e
    · simp only [Bool.and_eq_true, makes_iff, List.all_eq_true, Bool.not_eq_true'] at e
      obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, k1⟩, k2⟩, h1⟩, h2⟩, h3⟩ := e
      exact ⟨[], H, B, N, rest, rfl, ⟨k1, k2⟩, h1, h2, h3⟩
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at e
      obtain ⟨a, H', B', N', c, e1, k, h1, h2, h3⟩ := draws_split e.2
      exact ⟨(H, h) :: a, H', B', N', c, by rw [e1]; rfl, k, h1, h2, fun x hx => (List.mem_cons.1 hx).elim (fun hx => hx ▸ e.1) (h3 x)⟩

/-- A table that a query makes: its rows, when no error was possible. -/
theorem runNodes_table {E : RunWorld} {vs : Views} {n : String} {q plan : Rel} {cols : List SqlType} {rest : Closure} {st : Nat → Step} {db : Database}
    (hc : cols.all SqlType.storedAsIs = true) (hp : (vs.plan q).push [] = plan) (h : (Closure.runNodes E vs ((n, .table q cols) :: rest) st db).errs = []) :
    ∃ ch, ∃ t, (plan.den (E.at n) db ch (.top n) (Row.full [])).errs = [] ∧ (plan.den (E.at n) db ch (.top n) (Row.full [])).rows.Perm t ∧ ∃ st',
      (Closure.runNodes E vs rest st' (db.set n t)).errs = [] ∧ (Closure.runNodes E vs ((n, .table q cols) :: rest) st db).db = (Closure.runNodes E vs rest st' (db.set n t)).db := by
  have e : (Delivery.pick ⟨cols, false, none⟩ db (vs.plan q)) = vs.plan q := rfl
  cases hk : ((Delivery.pick ⟨cols, false, none⟩ db (vs.plan q)).answer ⟨cols, false, none⟩ (E.at n) db (st 0).choice n).ok with
  | false =>
    rw [Closure.runNodes_bad hk] at h
    rw [Rel.answer_good h] at hk; cases hk
  | true =>
    rw [Closure.runNodes_ok hk] at h ⊢
    simp only [List.append_eq_nil_iff] at h
    obtain ⟨h1, h2⟩ := h
    rw [e, Rel.answer_asIs hc] at h1 h2 ⊢
    exact ⟨(st 0).choice, _, hp ▸ h1, hp ▸ ((st 0).stored.perm _).symm, _, h2, rfl⟩

theorem views_none {m : String} : ∀ {l : Closure} {vs : Views}, m ∉ l.map (·.1) → vs.lookup m = none → (Closure.views vs l).lookup m = none
  | [], _, _, h => h
  | (n, .view q _) :: l, vs, hn, h => views_none (l := l) (fun hm => hn (List.mem_cons_of_mem _ hm)) (by
      rw [List.lookup_cons, show (m == n) = false by simpa using fun e : m = n => hn (e ▸ List.mem_cons_self)]; exact h)
  | (_, .result ..) :: l, _, hn, h => views_none (l := l) (fun hm => hn (List.mem_cons_of_mem _ hm)) h

theorem start_plan {vs : Views} {p : TimePart} {H : String} (h : vs.lookup H = none) : (vs.plan (startPlan p H)).push [] = startPlan p H := by
  have e : vs.plan (startPlan p H) = startPlan p H := by simp only [Views.plan, startPlan, Rel.assigned, Rel.alone, Rel.inline, h]; rfl
  rw [e]; rfl

theorem end_plan {vs : Views} {p : TimePart} {B : String} (h : vs.lookup B = none) : (vs.plan (endPlan p B)).push [] = endPlan p B := by
  have e : vs.plan (endPlan p B) = endPlan p B := by simp only [Views.plan, endPlan, Rel.assigned, Rel.alone, draw, Rel.inline, h]; rfl
  rw [e]; rfl

/-- **What every run draws.**

題名: バッチの期間を決める 3 つの文の後、始まりは、UTC の時、日、月、年の区切りのどれかで、終わりは、次の区切りか、始まりと同じ時刻である

パイプラインの実行に起こりうるエラーが無いとき、その終わりに、変数 `B` は始まり `b` を、変数 `N` は終わり `e` を持つ。後の文は、この 2 つを変えない。

変数:
* `E` — 実行の世界
* `p` — バッチの大きさ
* `H`、`B`、`N` — 任意の時間、始まり、終わりを持つテーブル
* `a`、`c` — その前と後のノード -/
theorem runNodes_window {E : RunWorld} {p : TimePart} (hp : p ∈ sizes) {H B N : String} {a c : Closure}
    (hn : ((a ++ (H, .table hourPlan [.int64]) :: (B, .table (startPlan p H) [.timestamp]) :: (N, .table (endPlan p B) [.timestamp]) :: c).map (·.1)).Nodup) {st : Nat → Step} {db : Database}
    (h : (Closure.runNodes E [] (a ++ (H, .table hourPlan [.int64]) :: (B, .table (startPlan p H) [.timestamp]) :: (N, .table (endPlan p B) [.timestamp]) :: c) st db).errs = []) :
    ∃ b e, IsStart p b ∧ (e = b ∨ e = next p b) ∧
      (Closure.runNodes E [] (a ++ (H, .table hourPlan [.int64]) :: (B, .table (startPlan p H) [.timestamp]) :: (N, .table (endPlan p B) [.timestamp]) :: c) st db).db B = some [[some (.timestamp b)]] ∧
      (Closure.runNodes E [] (a ++ (H, .table hourPlan [.int64]) :: (B, .table (startPlan p H) [.timestamp]) :: (N, .table (endPlan p B) [.timestamp]) :: c) st db).db N = some [[some (.timestamp e)]] := by
  have hp' : p.truncTotal = true := by
    simp only [sizes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> rfl
  simp only [List.map_append, List.map_cons] at hn
  obtain ⟨-, hn, hd⟩ := List.nodup_append.1 hn
  obtain ⟨h1, hn⟩ := List.nodup_cons.1 hn
  obtain ⟨h2, hn⟩ := List.nodup_cons.1 hn
  obtain ⟨h3, -⟩ := List.nodup_cons.1 hn
  have free : ∀ m, m ∈ [H, B, N] → m ∉ a.map (·.1) := fun m hm ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    refine hd m ha m ?_ rfl
    rcases hm with rfl | rfl | rfl <;> simp
  rw [Closure.runNodes_append] at h ⊢
  have ok : (Closure.runNodes E [] a st db).ok = true := by
    cases hk : (Closure.runNodes E [] a st db).ok with
    | true => rfl
    | false =>
      rw [Closure.State.andThen_bad hk] at h
      rw [Closure.runNodes_good _ _ _ _ h] at hk; cases hk
  rw [Closure.State.andThen_ok ok] at h ⊢
  replace h := (List.append_eq_nil_iff.1 h).2
  dsimp only at h ⊢
  generalize (Closure.runNodes E [] a st db).db = db1 at h ⊢
  have vH := views_none (vs := []) (free H (by simp)) rfl
  have vB := views_none (vs := []) (free B (by simp)) rfl
  generalize Closure.views [] a = vs at h vH vB ⊢
  obtain ⟨ch1, t1, e1, p1, st1, h, r1⟩ := runNodes_table (plan := hourPlan) (by decide) (by rfl) h
  rw [r1]
  obtain ⟨v, hv, r⟩ := hour_rows e1
  obtain rfl := List.perm_singleton.1 (r ▸ p1).symm
  obtain ⟨ch2, t2, e2, p2, st2, h, r2⟩ := runNodes_table (by decide) (start_plan vH) h
  rw [r2]
  have hH : (db1.set H [[v]]) H = some [[v]] := by simp [Database.set]
  obtain ⟨b, hb, r⟩ := (start_step (D := ⟨fun _ => none, []⟩) hp' hv hH).2 e2
  obtain rfl := List.perm_singleton.1 (r ▸ p2).symm
  obtain ⟨ch3, t3, e3, p3, st3, h, r3⟩ := runNodes_table (by decide) (end_plan vB) h
  rw [r3]
  have hB : ((db1.set H [[v]]).set B [[some (.timestamp b)]]) B = some [[some (.timestamp b)]] := by simp [Database.set]
  obtain ⟨e, he, r⟩ := (end_step (D := ⟨fun _ => none, []⟩) hp hb hB).2 e3
  obtain rfl := List.perm_singleton.1 (r ▸ p3).symm
  have hBN : B ≠ N := fun e => h2 (e ▸ List.mem_cons_self)
  refine ⟨b, e, hb, he, ?_, ?_⟩
  · rw [Closure.runNodes_other _ _ _ _ fun hm => h2 (List.mem_cons_of_mem _ hm)]
    simp [Database.set, hBN]
  · rw [Closure.runNodes_other _ _ _ _ h3]; simp [Database.set]

end Batch
end Flowtract.GoogleSql.Core
