import Flowtract.GoogleSql.Core.Cause
import Flowtract.GoogleSql.Core.Several

/-!
# Flowtract.GoogleSql.Core.Operands — what a cause of an error says

`Closure.causes` names the place of an error: node, operator, expression, call and row. Here is what follows
from such a place, so that a report states it as a fact and not as an explanation:

* the place is one of the plan the node is run with (`Closure.plan`), and the row is one of the named table
  where the operator reads the rows of a table as they are (`Closure.causes_place`);
* the call, applied to the values its operands have on the row, gives exactly the stated error
  (`Expr.callAt_error`).
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 関数の値が、文の実行が始まる時刻で決まること。 -/
def Fn.readsClock : Fn → Bool
  | .currentDate | .now => true
  | _ => false

/-- 意味: 関数の値を定めきっていないこと（`BuiltinFn`）。 -/
def Fn.isOpen : Fn → Bool
  | .builtin _ => true
  | _ => false

mutual
/-- 意味: 式の中のどこかで、`p` の成り立つ関数を呼び出していること。 -/
def Expr.uses (p : Fn → Bool) : Expr → Bool
  | .col _ | .outer _ | .lit .. => false
  | .call f as | .safe f as => p f || Expr.usesAny p as
  | .conn _ es => Expr.usesAny p es
  | .ite q a b => q.uses p || a.uses p || b.uses p
  | .ifNull a b => a.uses p || b.uses p
/-- 意味: 式の並びのどれかが、`p` の成り立つ関数を呼び出していること。 -/
def Expr.usesAny (p : Fn → Bool) : List Expr → Bool
  | [] => false
  | e :: es => e.uses p || Expr.usesAny p es
end

theorem Fn.app_env {f : Fn} {env env' : Env} (hc : f.readsClock = false ∨ env.toClock = env'.toClock)
    (ho : f.isOpen = false ∨ env.fns = env'.fns) : f.app env = f.app env' := by
  cases f <;> first
    | rfl
    | (rcases ho with h | h
       · cases h
       · simp only [Fn.app, h])
    | (rcases hc with h | h
       · cases h
       · simp only [Fn.app, h])

mutual
theorem Expr.uses_or (p q : Fn → Bool) : ∀ e : Expr, e.uses (fun f => p f || q f) = (e.uses p || e.uses q)
  | .col _ | .outer _ | .lit .. => rfl
  | .call f as | .safe f as => by simp only [Expr.uses, Expr.usesAny_or p q as]; ac_rfl
  | .conn _ es => by simp only [Expr.uses, Expr.usesAny_or p q es]
  | .ite c a b => by simp only [Expr.uses, Expr.uses_or p q c, Expr.uses_or p q a, Expr.uses_or p q b]; ac_rfl
  | .ifNull a b => by simp only [Expr.uses, Expr.uses_or p q a, Expr.uses_or p q b]; ac_rfl
theorem Expr.usesAny_or (p q : Fn → Bool) : ∀ es : List Expr, Expr.usesAny (fun f => p f || q f) es = (Expr.usesAny p es || Expr.usesAny q es)
  | [] => rfl
  | e :: es => by simp only [Expr.usesAny, Expr.uses_or p q e, Expr.usesAny_or p q es]; ac_rfl
end

theorem Expr.usesAny_mono {p q : Fn → Bool} (h : ∀ f, p f = true → q f = true) {es : List Expr} (hq : Expr.usesAny q es = false) :
    Expr.usesAny p es = false := by
  have e : (fun f => p f || q f) = q := by
    funext f; cases hp : p f
    · rfl
    · exact (h f hp).symm
  have := Expr.usesAny_or p q es
  rw [e, hq] at this
  exact (Bool.or_eq_false_iff.1 this.symm).1

section
variable {p : Fn → Bool} {env env' : Env}

mutual
theorem Expr.eval_uses (H : ∀ f : Fn, p f = false → f.app env = f.app env') (out c : Cells) : ∀ e : Expr, e.uses p = false → e.eval env out c = e.eval env' out c
  | .col _, _ => by unfold Expr.eval; rfl
  | .outer _, _ => by unfold Expr.eval; rfl
  | .lit _ _, _ => by unfold Expr.eval; rfl
  | .call f as, h => by
    simp only [Expr.uses, Bool.or_eq_false_iff] at h
    unfold Expr.eval; rw [Expr.evalList_uses H out c as h.2, H f h.1]
  | .safe f as, h => by
    simp only [Expr.uses, Bool.or_eq_false_iff] at h
    unfold Expr.eval; rw [Expr.evalList_uses H out c as h.2, H f h.1]
  | .conn _ es, h => by
    simp only [Expr.uses] at h
    unfold Expr.eval; rw [Expr.evalList_uses H out c es h]
  | .ite q a b, h => by
    simp only [Expr.uses, Bool.or_eq_false_iff] at h
    unfold Expr.eval; rw [Expr.eval_uses H out c q h.1.1, Expr.eval_uses H out c a h.1.2, Expr.eval_uses H out c b h.2]
  | .ifNull a b, h => by
    simp only [Expr.uses, Bool.or_eq_false_iff] at h
    unfold Expr.eval; rw [Expr.eval_uses H out c a h.1, Expr.eval_uses H out c b h.2]
theorem Expr.evalList_uses (H : ∀ f : Fn, p f = false → f.app env = f.app env') (out c : Cells) : ∀ es : List Expr, Expr.usesAny p es = false →
    Expr.evalList env out c es = Expr.evalList env' out c es
  | [], _ => by unfold Expr.evalList; rfl
  | e :: es, h => by
    simp only [Expr.usesAny, Bool.or_eq_false_iff] at h
    unfold Expr.evalList; rw [Expr.eval_uses H out c e h.1, Expr.evalList_uses H out c es h.2]
end
end

/-- 意味: 式が関数の呼び出しなら、その関数とオペランド。`SAFE.` の呼び出しでも同じ。 -/
def Expr.called : Expr → Option (Fn × List Expr)
  | .call f as | .safe f as => some (f, as)
  | _ => none

/-- 意味: 式の並びの、行 `c` の上での値。まだ評価できない式があれば「なし」。 -/
def Expr.valuesOn (env : Env) (out c : Cells) (es : List Expr) : Option (List Value) :=
  let ds := Expr.evalList env out c es
  if ds.all (·.ok) then some (ds.map (·.val)) else none

theorem Expr.valuesOn_uses {p : Fn → Bool} {env env' : Env} (H : ∀ f : Fn, p f = false → f.app env = f.app env') {out c : Cells}
    {es : List Expr} (h : Expr.usesAny p es = false) : Expr.valuesOn env out c es = Expr.valuesOn env' out c es := by
  unfold Expr.valuesOn; rw [Expr.evalList_uses H out c es h]

theorem ownRaised_of {d : EDen} {as : List EDen} {l : List Err} (h : d.errs = as.flatMap (·.errs) ++ l) :
    ownRaised d as = l.map (([], ·)) := by
  unfold ownRaised; rw [h, List.drop_left]

theorem ownRaised_call {f : List Value → Except Err Value} {as : List EDen} {x : Raised} (h : x ∈ ownRaised (.call f as) as) :
    as.all (·.ok) = true ∧ x.1 = [] ∧ f (as.map (·.val)) = .error x.2 := by
  cases hok : as.all (·.ok) with
  | false => rw [ownRaised_of (l := []) (by simp only [EDen.call, EDen.ofRes, hok, Bool.false_eq_true, ↓reduceIte, List.append_nil])] at h; cases h
  | true =>
    cases hf : f (as.map (·.val)) with
    | ok v => rw [ownRaised_of (l := []) (by simp only [EDen.call, EDen.ofRes, hok, hf, ↓reduceIte, List.append_nil])] at h; cases h
    | error e =>
      rw [ownRaised_of (l := [e]) (by simp only [EDen.call, EDen.ofRes, hok, hf, ↓reduceIte])] at h
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at h
      subst h; exact ⟨rfl, rfl, rfl⟩

mutual
/-- 題名: エラーを起こすと述べた呼び出しは、オペランドの値に対して、ちょうどそのエラーを返す

**The call that raises an error gives exactly this error for the values of its operands.** The one exception
is a value of a wrong type, which is met where the value is used and never happens in a statement whose types fit.

変数:
* `env` — 実行の環境（実行日）。例: 2026-01-01 の実行
* `out` — 外側の行。例: サブクエリの外なので空
* `c` — 式を評価した行。例: 金額が 0 の行
* `path` — 呼び出しの、式の中の位置。例: 式の全体なので空の並び
* `f`、`as` — その関数とオペランド。例: 割り算と、`100` と金額の列
* `vs` — オペランドの値。例: `100` と `0`
* `err` — エラーの種類。例: 0 による除算 -/
theorem Expr.callAt_error (env : Env) (out c : Cells) : ∀ (e : Expr) (path : List Nat) (err : Err) (f : Fn) (as : List Expr)
    (vs : List Value), (path, err) ∈ e.raised env out c → (e.at path).bind Expr.called = some (f, as) →
    Expr.valuesOn env out c as = some vs → err ≠ .typeMismatch → f.app env vs = .error err
  | .col _, path, _, _, _, _, h, hc, _, _ => by
    unfold Expr.raised at h; obtain ⟨_, _, he⟩ := List.mem_map.1 h; cases he; simp [Expr.at, Expr.called] at hc
  | .outer _, path, _, _, _, _, h, hc, _, _ => by
    unfold Expr.raised at h; obtain ⟨_, _, he⟩ := List.mem_map.1 h; cases he; simp [Expr.at, Expr.called] at hc
  | .lit _ _, _, _, _, _, _, h, _, _, _ => by unfold Expr.raised at h; cases h
  | .call g bs, path, err, f, as, vs, h, hc, hv, ht => by
    unfold Expr.raised at h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨i, p, k, rfl, hk, hp⟩ := Expr.raisedList_at env out c 0 bs path err h
      exact Expr.callAt_errorList env out c bs i k hk p err f as vs hp (by simpa [Expr.at, Expr.kids, hk] using hc) hv ht
    · obtain ⟨hok, rfl, hf⟩ := ownRaised_call h
      simp only [Expr.at, Expr.called, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      simp only [Expr.valuesOn, hok, ↓reduceIte, Option.some.injEq] at hv
      exact hv ▸ hf
  | .safe g bs, path, err, f, as, vs, h, hc, hv, ht => by
    unfold Expr.raised at h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨i, p, k, rfl, hk, hp⟩ := Expr.raisedList_at env out c 0 bs path err h
      exact Expr.callAt_errorList env out c bs i k hk p err f as vs hp (by simpa [Expr.at, Expr.kids, hk] using hc) hv ht
    · obtain ⟨hok, rfl, hf⟩ := ownRaised_call h
      simp only [Expr.at, Expr.called, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      simp only [Expr.valuesOn, hok, ↓reduceIte, Option.some.injEq] at hv
      subst hv
      split at hf
      · rename_i k hk; cases hf; exact hk
      · cases hf
  | .conn abs es, path, err, f, as, vs, h, hc, hv, ht => by
    unfold Expr.raised at h
    obtain ⟨i, p, k, rfl, hk, hp⟩ := Expr.raisedConn_at env out c 0 es path err h ht
    exact Expr.callAt_errorList env out c es i k hk p err f as vs hp (by simpa [Expr.at, Expr.kids, hk] using hc) hv ht
  | .ite q a b, path, err, f, as, vs, h, hc, hv, ht => by
    unfold Expr.raised at h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨⟨p, e⟩, hp, he⟩ := List.mem_map.1 h
      cases he
      exact q.callAt_error env out c p _ f as vs hp (by simpa [Expr.at, Expr.kids] using hc) hv ht
    · split at h
      · cases h
      · split at h
        · simp at h; exact absurd h.2 ht
        · split at h
          · obtain ⟨⟨p, e⟩, hp, he⟩ := List.mem_map.1 h
            cases he
            exact a.callAt_error env out c p _ f as vs hp (by simpa [Expr.at, Expr.kids] using hc) hv ht
          · obtain ⟨⟨p, e⟩, hp, he⟩ := List.mem_map.1 h
            cases he
            exact b.callAt_error env out c p _ f as vs hp (by simpa [Expr.at, Expr.kids] using hc) hv ht
  | .ifNull a b, path, err, f, as, vs, h, hc, hv, ht => by
    unfold Expr.raised at h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨⟨p, e⟩, hp, he⟩ := List.mem_map.1 h
      cases he
      exact a.callAt_error env out c p _ f as vs hp (by simpa [Expr.at, Expr.kids] using hc) hv ht
    · split at h
      · obtain ⟨⟨p, e⟩, hp, he⟩ := List.mem_map.1 h
        cases he
        exact b.callAt_error env out c p _ f as vs hp (by simpa [Expr.at, Expr.kids] using hc) hv ht
      · cases h
theorem Expr.callAt_errorList (env : Env) (out c : Cells) : ∀ (es : List Expr) (i : Nat) (k : Expr), es[i]? = some k →
    ∀ (path : List Nat) (err : Err) (f : Fn) (as : List Expr) (vs : List Value), (path, err) ∈ k.raised env out c →
    (k.at path).bind Expr.called = some (f, as) → Expr.valuesOn env out c as = some vs → err ≠ .typeMismatch →
    f.app env vs = .error err
  | [], _, _, h => by simp at h
  | e :: _, 0, k, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    rw [← h]; exact e.callAt_error env out c
  | _ :: es, i + 1, k, h => Expr.callAt_errorList env out c es i k (by simpa using h)
theorem Expr.raisedList_at (env : Env) (out c : Cells) : ∀ (n : Nat) (es : List Expr) (path : List Nat) (err : Err),
    (path, err) ∈ Expr.raisedList env out c n es → ∃ i p k, path = (n + i) :: p ∧ es[i]? = some k ∧ (p, err) ∈ k.raised env out c
  | _, [], _, _, h => by unfold Expr.raisedList at h; cases h
  | n, e :: es, path, err, h => by
    unfold Expr.raisedList at h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨⟨p, _⟩, hp, he⟩ := List.mem_map.1 h
      cases he; exact ⟨0, p, e, rfl, rfl, hp⟩
    · obtain ⟨i, p, k, rfl, hk, hp⟩ := Expr.raisedList_at env out c (n + 1) es path err h
      exact ⟨i + 1, p, k, by rw [Nat.add_right_comm, Nat.add_assoc], by simpa using hk, hp⟩
theorem Expr.raisedConn_at (env : Env) (out c : Cells) : ∀ (n : Nat) (es : List Expr) (path : List Nat) (err : Err),
    (path, err) ∈ Expr.raisedConn env out c n es → err ≠ .typeMismatch →
    ∃ i p k, path = (n + i) :: p ∧ es[i]? = some k ∧ (p, err) ∈ k.raised env out c
  | _, [], _, _, h, _ => by unfold Expr.raisedConn at h; cases h
  | n, e :: es, path, err, h, ht => by
    unfold Expr.raisedConn at h
    rcases List.mem_append.1 h with h | h
    · rcases List.mem_append.1 h with h | h
      · obtain ⟨⟨p, _⟩, hp, he⟩ := List.mem_map.1 h
        cases he; exact ⟨0, p, e, rfl, rfl, hp⟩
      · split at h
        · cases h
        · simp at h; exact absurd h.2 ht
    · obtain ⟨i, p, k, rfl, hk, hp⟩ := Expr.raisedConn_at env out c (n + 1) es path err h ht
      exact ⟨i + 1, p, k, by rw [Nat.add_right_comm, Nat.add_assoc], by simpa using hk, hp⟩
end

/-! ## The operator and the row -/

/-- The table whose rows a query gives, all of them or those that meet conditions.

意味: 問い合わせの行が、あるテーブルの行（または、そのうち条件を満たすもの）であるときの、そのテーブルの名前。結合や集計などを経た行に
ついては「なし」。 -/
def Rel.rowsOf : Rel → Option String
  | .scan n => some n
  | .filter _ q => q.rowsOf
  | _ => none

/-- 意味: 演算の式を評価する行が、あるテーブルの行であるときの、そのテーブルの名前。 -/
def Rel.source : Rel → Option String
  | .project _ q | .filter _ q => q.rowsOf
  | _ => none

theorem Rel.rowsOf_reach {w : World} {db : Database} {out : Cells} : ∀ {q : Rel} {ch : Choice} {s : Site} {n : String} {c : Cells},
    q.rowsOf = some n → c ∈ (q.den w db ch s out).reach → ∃ t, db n = some t ∧ ∃ r ∈ t, c = r.full
  | .scan m, ch, s, n, c, h, hc => by
    cases h
    unfold Rel.den at hc
    cases hd : db m with
    | none => simp [hd, Den.reach] at hc
    | some t =>
      simp only [hd, Den.reach, List.append_nil, List.mem_map] at hc
      obtain ⟨r, hr, rfl⟩ := hc
      exact ⟨t, rfl, r, ((ch.here.order 0).perm t).mem_iff.1 hr, rfl⟩
  | .filter _ q, _, _, _, _, h, hc => Rel.rowsOf_reach (q := q) h (Rel.filter_reach hc)
  | .values .., _, _, _, _, h, _ | .join .., _, _, _, _, h, _ | .union .., _, _, _, _, h, _ | .project .., _, _, _, _, h, _
  | .agg .., _, _, _, _, h, _ | .window .., _, _, _, _, h, _ | .unnest .., _, _, _, _, h, _ | .distinct .., _, _, _, _, h, _
  | .limit .., _, _, _, _, h, _ | .apply .., _, _, _, _, h, _ | .call .., _, _, _, _, h, _ | .rowwise .., _, _, _, _, h, _
  | .table .., _, _, _, _, h, _ | .recur .., _, _, _, _, h, _ => nomatch h

/-- **What a place with an expression is**, inside the query `q` whose own place is `rev` (in reverse).

意味: 場所 `c` が、問い合わせ `q` の中の演算と、その何番目かの式を指し、その式が行 `c.row` の上で、`c.sub` の位置でエラー `c.err` を
起こすこと。演算があるテーブルの行をそのまま読むなら、`c.row` はそのテーブルの行である。 -/
def Rel.Places (env : Env) (db : Database) (out : Cells) (q : Rel) (rev : List Nat) (c : Cause) : Prop :=
  ∀ i, c.expr = some i → ∃ path op e, c.path = rev.reverse ++ path ∧ q.at path = some op ∧ op.exprs[i]? = some e ∧
    (c.sub, c.err) ∈ e.raised env out c.row ∧ ∀ n, op.source = some n → ∃ t, db n = some t ∧ ∃ r ∈ t, c.row = r.full

section
variable {w : World} {db : Database}

theorem Rel.Places.kid {env : Env} {out : Cells} {q k : Rel} {j : Nat} {rev : List Nat} {c : Cause} (hk : q.kids[j]? = some k)
    (h : k.Places env db out (j :: rev) c) : q.Places env db out rev c := fun i hi => by
  obtain ⟨path, op, e, h1, h2, h3⟩ := h i hi
  exact ⟨j :: path, op, e, by simp [h1], by simp [Rel.at, hk, h2], h3⟩

theorem ownCauses_places {env : Env} {out : Cells} {q : Rel} {rev path : List Nat} {errs : List Err} {known : List Cause} :
    ∀ c ∈ ownCauses path errs known, q.Places env db out rev c := by
  intro c hc i hi
  simp only [ownCauses, List.mem_map] at hc
  obtain ⟨e, -, rfl⟩ := hc
  cases hi

theorem allCauses_places {q : Rel} {rev : List Nat} {env : Env} {out : Cells} {below : List Cause} {cs : List Cells}
    {errs : List Err} (h1 : ∀ c ∈ below, q.Places env db out rev c)
    (h2 : ∀ n, q.source = some n → ∀ c ∈ cs, ∃ t, db n = some t ∧ ∃ r ∈ t, c = r.full) :
    ∀ c ∈ allCauses rev.reverse env out below q.exprs cs errs, q.Places env db out rev c := by
  intro c hc
  simp only [allCauses, List.mem_append] at hc
  rcases hc with (hc | hc) | hc
  · exact h1 c hc
  · intro i hi
    simp only [exprCauses, List.mem_flatMap, List.mem_map] at hc
    obtain ⟨r, hr, ⟨e, k⟩, he, x, hx, rfl⟩ := hc
    cases hi
    exact ⟨[], q, e, by simp, rfl, List.mem_zipIdx_iff_getElem?.1 he, hx, fun n hn => h2 n hn r hr⟩
  · exact ownCauses_places c hc

theorem Rel.causes_places (out : Cells) (q : Rel) : ∀ (ch : Choice) (s : Site) (rev : List Nat),
    ∀ c ∈ q.causes w db ch s out rev, q.Places w.env db out rev c := by
  induction q <;> intro ch s rev <;> unfold Rel.causes
  case scan | values => exact ownCauses_places
  case join k wl wr on l r ih1 ih2 =>
    refine allCauses_places (q := .join k wl wr on l r) (fun c hc => ?_) (fun n hn => nomatch hn)
    rcases List.mem_append.1 hc with hc | hc
    · exact (ih1 _ _ _ c hc).kid rfl
    · exact (ih2 _ _ _ c hc).kid rfl
  case union l r ih1 ih2 =>
    refine allCauses_places (q := .union l r) (fun c hc => ?_) (fun n hn => nomatch hn)
    rcases List.mem_append.1 hc with hc | hc
    · exact (ih1 _ _ _ c hc).kid rfl
    · exact (ih2 _ _ _ c hc).kid rfl
  case filter p q ih =>
    exact allCauses_places (q := .filter p q) (fun c hc => (ih _ _ _ c hc).kid rfl) fun _ hn _ hc => Rel.rowsOf_reach (q := q) hn hc
  case project es q ih =>
    exact allCauses_places (q := .project es q) (fun c hc => (ih _ _ _ c hc).kid rfl) fun _ hn _ hc => Rel.rowsOf_reach (q := q) hn hc
  case apply k n sub q _ ih =>
    exact allCauses_places (q := .apply k n sub q) (fun c hc => (ih _ _ _ c hc).kid rfl) fun _ hn => nomatch hn
  case agg keys aggs q ih =>
    exact allCauses_places (q := .agg keys aggs q) (fun c hc => (ih _ _ _ c hc).kid rfl) fun _ hn => nomatch hn
  case window part order f args q ih =>
    exact allCauses_places (q := .window part order f args q) (fun c hc => (ih _ _ _ c hc).kid rfl) fun _ hn => nomatch hn
  case unnest e o q ih =>
    exact allCauses_places (q := .unnest e o q) (fun c hc => (ih _ _ _ c hc).kid rfl) fun _ hn => nomatch hn
  case distinct q ih =>
    exact allCauses_places (q := .distinct q) (fun c hc => (ih _ _ _ c hc).kid rfl) fun _ hn => nomatch hn
  case limit order n q ih =>
    exact allCauses_places (q := .limit order n q) (fun c hc => (ih _ _ _ c hc).kid rfl) fun _ hn => nomatch hn
  case call f consts args q ih =>
    exact allCauses_places (q := .call f consts args q) (fun c hc => (ih _ _ _ c hc).kid rfl) fun _ hn => nomatch hn
  case rowwise f consts is n q ih =>
    exact allCauses_places (q := .rowwise f consts is n q) (fun c hc => (ih _ _ _ c hc).kid rfl) fun _ hn => nomatch hn
  case table f consts q ih =>
    exact allCauses_places (q := .table f consts q) (fun c hc => (ih _ _ _ c hc).kid rfl) fun _ hn => nomatch hn
  case recur d b st ih _ =>
    exact allCauses_places (q := .recur d b st) (fun c hc => (ih _ _ _ c hc).kid rfl) fun _ hn => nomatch hn

end

/-! ## A run of the pipeline -/

namespace Closure

/-- **The query of a node with the views it reads in place**, every condition where the query has it. The places of an
error of the run as written are places of it (`Closure.failures`).

意味: 閉包のノードの問い合わせに、読むビューの問い合わせを埋め込んだもの。条件は、書かれた位置のままである。文を実行する条件（`Gate`）の付いた
ノードでも、書かれた問い合わせである。条件が成り立たない実行では、どの式も計算しないので、この中の式が原因に挙がることはない。 -/
def writtenPlan (nodes : Closure) (node : String) : Option Rel :=
  go [] nodes
where
  go : Views → Closure → Option Rel
    | _, [] => none
    | vs, (n, .view q _) :: rest => if n = node then some (vs.plan q) else go ((n, vs.plan q) :: vs) rest
    | vs, (n, .result q _) :: rest => if n = node then some (vs.plan q) else go vs rest

/-- **The plan a node is run with**: the views it reads are part of it, and conditions are moved to where they are
evaluated. The places of a cause (`Cause.path`) are places of this plan.

意味: 閉包のノードが実際に評価する実行計画。読むビューの問い合わせを含み、条件は評価される場所に移してある。原因の場所は、この計画の
中の位置である。 -/
def plan (nodes : Closure) (node : String) : Option Rel := (writtenPlan nodes node).map (·.push [])

/-- 意味: 原因の場所が実行計画 `p` の中で指すもの。演算と、その式。計画が無いか、式のエラーでなければ「なし」。 -/
def placeIn (p : Option Rel) (c : Cause) : Option (Rel × Expr) :=
  (p.bind (·.at c.path)).bind fun op => (c.expr.bind (op.exprs[·]?)).map (op, ·)

/-- 意味: 原因の場所が指すもの。ノードの実行計画の演算と、その式。式のエラーでなければ「なし」。 -/
def placeOf (nodes : Closure) (c : NodeCause) : Option (Rel × Expr) := placeIn (plan nodes c.node) c.at_

section
variable {E : RunWorld}

theorem lookup_views_mem {t : String} {p : Rel} : ∀ {nodes : Closure} {vs : Views}, t ∉ nodes.map (·.1) →
    (views vs nodes).lookup t = some p → vs.lookup t = some p
  | [], _, _, h => h
  | (n, .view q cols) :: rest, vs, hn, h => by
    have := lookup_views_mem (nodes := rest) (fun hm => hn (List.mem_cons_of_mem _ hm)) h
    have hne : t ≠ n := fun e => hn (e ▸ List.mem_cons_self)
    simpa [List.lookup_cons, beq_eq_false_iff_ne.2 hne] using this
  | (_, .result ..) :: rest, _, hn, h => lookup_views_mem (nodes := rest) (fun hm => hn (List.mem_cons_of_mem _ hm)) h

theorem plan_views {t : String} {p : Rel} : ∀ {nodes : Closure} {vs : Views}, (nodes.map (·.1)).Nodup → vs.lookup t = none →
    (views vs nodes).lookup t = some p → writtenPlan.go t vs nodes = some p
  | [], vs, _, h0, h => by simp [views, h0] at h
  | (n, .view q cols) :: rest, vs, hd, h0, h => by
    obtain ⟨hn, hd⟩ := List.nodup_cons.1 hd
    unfold writtenPlan.go
    split
    · rename_i e
      subst e
      have := lookup_views_mem hn h
      simp only [List.lookup_cons, beq_self_eq_true] at this
      cases this; rfl
    · rename_i e
      exact plan_views hd (by simpa [List.lookup_cons, beq_eq_false_iff_ne.2 (Ne.symm e)] using h0) h
  | (n, .result q cols) :: rest, vs, hd, h0, h => by
    obtain ⟨hn, hd⟩ := List.nodup_cons.1 hd
    unfold writtenPlan.go
    split
    · rename_i e
      subst e
      rw [lookup_views_mem (nodes := rest) hn h] at h0
      cases h0
    · exact plan_views hd h0 h

/-- 意味: 1 つのノードの原因が指す場所。`db` は、そのノードを実行するときのテーブルの状態。 -/
def PlacedAt (E : RunWorld) (db : Database) (p : Rel) (c : NodeCause) : Prop :=
  p.Places (E.at c.node).env db [] [] c.at_

theorem answerCauses_placed {cols : Delivery} {db : Database} {ch : Choice} {node : String} {q : Rel} :
    ∀ c ∈ q.answerCauses cols (E.at node) db ch node, c.node = node ∧ PlacedAt E db (q.push []) c := by
  intro c hc
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
  refine ⟨rfl, ?_⟩
  rcases List.mem_append.1 hx with hx | hx
  · exact Rel.causes_places _ _ _ _ _ x hx
  · exact ownCauses_places x hx

/-- What a statement that is not run leaves is computed by no expression, so no place of an expression is named for it. -/
theorem idleCauses_placed {cols : Delivery} {db : Database} {ch : Choice} {node : String} {g : Gate} {ts : List SqlType} (p : Rel) :
    ∀ c ∈ (g.idle ts).answerCauses cols (E.at node) db ch node, c.node = node ∧ PlacedAt E db p c := by
  intro c hc
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
  refine ⟨rfl, ?_⟩
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨f, _ | b⟩ := g <;> exact ownCauses_places x hx
  · exact ownCauses_places x hx

theorem pickCauses_placed {cols : Delivery} {db : Database} {ch : Choice} {node : String} {q : Rel} :
    ∀ c ∈ (cols.pick db q).answerCauses cols (E.at node) db ch node, c.node = node ∧ PlacedAt E db (q.push []) c :=
  Delivery.picked (P := fun p => ∀ c ∈ p.answerCauses cols (E.at node) db ch node, c.node = node ∧ PlacedAt E db (q.push []) c)
    answerCauses_placed fun _ _ => idleCauses_placed _

/-- 意味: 入力が `db` の実行で、ノード `node` より前のノードがどれも成功し、その後のテーブルの状態が `db'` であること。 -/
def RunReaches (E : RunWorld) (nodes : Closure) (st : Nat → Step) (db : Database) (node : String) (db' : Database) : Prop :=
  ∃ errs, runNodes E [] (nodes.takeWhile (·.1 ≠ node)) st db = ⟨db', true, errs⟩

/-- Views leave the tables as they are. -/
theorem runNodes_views : ∀ (nodes : Closure) (vs : Views) (st : Nat → Step) (db : Database), nodes.all (·.2.isView) = true → runNodes E vs nodes st db = ⟨db, true, []⟩
  | [], _, _, _, _ => rfl
  | (_, .view _ _) :: rest, _, _, _, h => runNodes_views rest _ _ _ (by simpa [Node.isView] using h)
  | (_, .result _ _) :: _, _, _, _, h => by simp [Node.isView] at h

theorem nodeCauses_placed : ∀ (nodes : Closure) (vs : Views) (st : Nat → Step) (db : Database), (nodes.map (·.1)).Nodup →
    ∀ c ∈ nodeCauses E vs nodes st db, c.node ∈ nodes.map (·.1) ∧ ∃ p db' errs, writtenPlan.go c.node vs nodes = some p ∧
      PlacedAt E db' (p.push []) c ∧ runNodes E vs (nodes.takeWhile (·.1 ≠ c.node)) st db = ⟨db', true, errs⟩ ∧ ∀ n, n ∉ nodes.map (·.1) → db' n = db n
  | [], _, _, _, _, c, hc => nomatch hc
  | (n, .view q cols) :: rest, vs, st, db, hd, c, hc => by
    obtain ⟨hn, hd⟩ := List.nodup_cons.1 hd
    obtain ⟨hm, p, db', errs, h1, h2, h0, h3⟩ := nodeCauses_placed rest _ _ _ hd c hc
    have hne : n ≠ c.node := fun e => hn (e ▸ hm)
    exact ⟨List.mem_cons_of_mem _ hm, p, db', errs, by unfold writtenPlan.go; rw [ite_eq_right hne]; exact h1, h2,
      by rw [List.takeWhile_cons_of_pos (by simpa using hne)]; unfold runNodes; exact h0,
      fun m hm => h3 m fun h => hm (List.mem_cons_of_mem _ h)⟩
  | (n, .result q cols) :: rest, vs, st, db, hd, c, hc => by
    obtain ⟨hn, hd⟩ := List.nodup_cons.1 hd
    unfold nodeCauses at hc
    simp only at hc
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨e, h⟩ := pickCauses_placed c hc
      exact ⟨by simp [e], _, db, [], by unfold writtenPlan.go; rw [ite_eq_left e.symm], h, by rw [List.takeWhile_cons_of_neg (by simp [e])]; rfl, fun _ _ => rfl⟩
    · split at hc
      · rename_i hok
        obtain ⟨hm, p, db', errs, h1, h2, h0, h3⟩ := nodeCauses_placed rest _ _ _ hd c hc
        have hne : n ≠ c.node := fun e => hn (e ▸ hm)
        refine ⟨List.mem_cons_of_mem _ hm, p, db', _, by unfold writtenPlan.go; rw [ite_eq_right hne]; exact h1, h2,
          by rw [List.takeWhile_cons_of_pos (by simpa using hne)]; unfold runNodes; simp only [hok, ↓reduceIte, h0]; rfl, fun m hm => ?_⟩
        rw [h3 m fun h => hm (List.mem_cons_of_mem _ h)]
        have : m ≠ n := fun e => hm (e ▸ List.mem_cons_self)
        simp [Database.set, this]
      · cases hc

/-- 題名: 挙げた場所は、ノードの実行計画の中の式であり、示した行の上でそのエラーを起こす。演算があるテーブルの行をそのまま読むなら、示した行はそのテーブルの行である

**A listed place is an expression of the plan of its node, which raises the error on the stated row.** Where the
operator reads a table as it is, the row is one of that table; for a table no node writes, one of the input.

変数:
* `E` — 実行の世界。例: 外部の処理を呼ばないパイプラインの、任意の世界
* `nodes` — 依存の順に並べた閉包。例: `mart.valid_orders` だけの閉包
* `target` — 対象の名前。例: `mart.valid_orders`
* `st` — エンジンの選択。例: 並べ替えをしない選択
* `db` — 入力のデータベース。例: `raw.orders` に、金額が INT64 の最大値の行が 1 つ
* `c` — 挙げた場所。例: `mart.valid_orders` の射影の 0 番目の式と、その行
* `db'` — その実行で、`c.node` より前のノードがどれも成功して終わったときの、テーブルの状態。例: 入力のまま -/
theorem causes_place (E : RunWorld) (nodes : Closure) (target : String) (st : Nat → Step) (db : Database)
    (hd : (nodes.map (·.1)).Nodup) : ∀ c ∈ causes E nodes target st db, c.at_.expr ≠ none →
    ∃ (op : Rel) (e : Expr) (db' : Database), RunReaches E nodes st db c.node db' ∧ placeOf nodes c = some (op, e) ∧ (c.at_.sub, c.at_.err) ∈ e.raised (E.env c.node) [] c.at_.row ∧
      (∀ n, op.source = some n → ∃ t, db' n = some t ∧ ∃ r ∈ t, c.at_.row = r.full) ∧
      ∀ n, n ∉ nodes.map (·.1) → db' n = db n := by
  intro c hc hx
  have key : ∃ p db' errs, writtenPlan nodes c.node = some p ∧ PlacedAt E db' (p.push []) c ∧ runNodes E [] (nodes.takeWhile (·.1 ≠ c.node)) st db = ⟨db', true, errs⟩ ∧ ∀ n, n ∉ nodes.map (·.1) → db' n = db n := by
    unfold causes at hc
    split at hc
    · rename_i hall
      split at hc
      · rename_i q hq
        obtain ⟨e, h⟩ := answerCauses_placed c hc
        exact ⟨_, db, [], e ▸ plan_views hd rfl hq, h, runNodes_views _ _ _ _ (List.all_eq_true.2 fun x hx => List.all_eq_true.1 hall x ((List.takeWhile_sublist _).subset hx)), fun _ _ => rfl⟩
      · cases hc
    · split at hc
      · exact (nodeCauses_placed nodes [] st db hd c hc).2
      · cases hc
  obtain ⟨p, db', errs, h1, h2, h0, h3⟩ := key
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hx
  obtain ⟨path, op, e, h4, h5, h6, h7, h8⟩ := h2 i hi
  simp only [List.reverse_nil, List.nil_append] at h4
  exact ⟨op, e, db', ⟨errs, h0⟩, by simp [placeOf, placeIn, plan, h1, h4, h5, hi, h6], h7, h8, h3⟩

end

end Closure

end Flowtract.GoogleSql.Core
