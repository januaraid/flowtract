import Flowtract.GoogleSql.Tree.Script.Said.Told

/-!
# Flowtract.GoogleSql.Tree.Script.Said.Returns — a RETURN on the way

`Told` speaks of `Code.trail`, the written script without RETURN. For `IF c THEN …; RETURN; ELSE d END IF; q` this module gives the shape of the trail (`returned_trail`) and what has to be shown for its parts (`told_returned`): the THEN part by itself,
and the ELSE part with `q` behind it. The reader builds the same form (`onward`): `gathers_trail` (ReferenceOnward.lean) proves it for the shapes. That the statements in it are read as `Told` says is a hypothesis here as for the other forms of `Told`.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Flowtract.GoogleSql.Tree.Control (Flow)

theorem then_ifs {e : Expr} {p q k : Code} (h : (p.returns || q.returns) = true) : (Code.ifs e p q).then (some k) = .ifs e (p.then (some k)) (q.then (some k)) := by
  conv => lhs; unfold Code.then
  rw [ite_eq_left h]

theorem then_block {p k : Code} (h : p.quits = true) : (Code.block p).then (some k) = .block (p.then none) := by
  conv => lhs; unfold Code.then
  rw [ite_eq_left h]

theorem then_hold {n : String} {e : Expr} {p k : Code} (h : p.quits = true) : (Code.hold n e p).then (some k) = .hold n e (p.then none) := by
  conv => lhs; unfold Code.then
  rw [ite_eq_left h]

theorem then_seq {p q : Code} {k : Option Code} : (Code.seq p q).then k = if p.returns then p.then (some (q.then k)) else .seq p (q.then (if p.quits then none else k)) := by
  conv => lhs; unfold Code.then

/-- 題名: 必ず RETURN か RAISE に着く部分は、後に何を続けても、変わらない

変数:
* `p` — 書かれた部分
* `k` — 後に続けるもの -/
theorem quits_then : ∀ {p : Code}, p.quits = true → ∀ k, p.then k = p.then none
  | .return, _, none | .return, _, some _ | .raise _, _, none | .raise _, _, some _ => rfl
  | .seq p q, h, k => by
    rw [then_seq, then_seq]
    by_cases hp : p.quits = true
    · rw [quits_then hp (some (q.then k)), quits_then hp (some (q.then none)), ite_eq_left hp, ite_eq_left hp]
    · have hq : q.quits = true := by simpa [Code.quits, hp] using h
      rw [quits_then hq k, quits_then hq (if p.quits = true then none else k)]; simp
  | .ifs e p q, h, none => rfl
  | .ifs e p q, h, some k => by
    simp only [Code.quits, Bool.and_eq_true] at h
    rw [then_ifs h.1.1, quits_then h.1.2, quits_then h.2]; rfl
  | .block p, h, none => rfl
  | .block p, h, some k => then_block h
  | .hold n e p, h, none => rfl
  | .hold n e p, h, some k => then_hold h

/-- 題名: 成り立つ側が RETURN で終わる IF の後の文は、RETURN の無いスクリプトでは、ELSE の側の後に続く

変数:
* `e` — 書かれた条件
* `p` — 成り立つときの部分
* `d` — ELSE の部分
* `q` — IF の後の部分 -/
theorem returned_trail {e : Expr} {p d q : Code} (h : p.returns = true) (hp : p.quits = true) : (Code.seq (.ifs e p d) q).trail = .ifs e p.trail (d.then (some q.trail)) := by
  show (Code.seq (.ifs e p d) q).then none = _
  rw [then_seq, ite_eq_left (by simp [Code.returns, h]), then_ifs (by simp [h]), quits_then hp]; rfl

variable {α : Type} {S : Meaning → Tables} {P : String → Bool} {rd wr : String → Prop} {Any : Nat → Meaning → Prop} {role : α → Role} {kind : α → PlaceKind} {W : World}

/-- 題名: IF の成り立つ側が RETURN で終わるとき、その側と、ELSE の側に後の文を続けたものが、それぞれ読んだものであれば、全体も読んだものである

変数:
* `S` — 前からあるテーブルの内容
* `P` — 変数のテーブルの名前であること
* `rd` — 読む名前
* `wr` — 書く名前
* `Any` — 時刻ごとの、選べる意味
* `role` — 場所の役目
* `kind` — `Told` での場所の役目
* `W` — スクリプトの周り
* `Γ` — 前に見えるもの
* `Γ'` — 後に見えるもの
* `a` — 条件の場所
* `a1` — 成り立つ側の場所
* `a2` — ELSE の側の場所
* `x` — 条件を読んだもの
* `x1` — `a1` を読んだもの
* `x2` — `a2` を読んだもの
* `c` — 成り立つときの、書かれた部分
* `d` — 書かれた ELSE の部分
* `q` — 書かれた、IF の後の部分
* `p` — 成り立つ側の、構文木のスクリプト
* `p'` — ELSE の側に後の文を続けた、構文木のスクリプト
* `r` — `p` を読んだもの
* `r'` — `p'` を読んだもの -/
theorem told_returned {Γ Γ' : Scene} {a a1 a2 : α} {x x1 x2 : Reading α} {c d q : Code} {p p' : Flow α} {r r' : Flow (Reading α)} (h : c.returns = true) (hc : c.quits = true) (hk : kind a = .test) (hs : Stands Γ a x)
    (h1 : Told S P rd wr Any role kind W Γ c.trail p r Γ') (h2 : Told S P rd wr Any role kind W Γ (d.then (some q.trail)) p' r' Γ') :
    Told S P rd wr Any role kind W Γ (Code.seq (.ifs x.cond c d) q).trail (.ifs a a1 a2 p p' .done) (.ifs x x1 x2 r r' .done) Γ' := by
  rw [returned_trail h hc]
  exact .ifs hk hs h1 h2

end Flowtract.GoogleSql.Tree.Reference
