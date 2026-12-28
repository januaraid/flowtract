import Flowtract.GoogleSql.Tree.Script.ReferenceRun
import Flowtract.GoogleSql.Tree.Script.Items

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceForms — every form the reader accepts has a rule, and the rules say what the documentation says

* `Shape.forms` — which forms of a written script stand behind what the reader takes from the syntax tree. The match names every case, so a new shape has to say here what it is. RAISE,
  a block with a handler, FOR and the other loops are no shapes but constructors of `Control.Prog` (`raise`, `guarded`, `each`, `loop`); their forms are `Form.raise`, `.handler`, `.each`, `.loop`.
* `accepted_runs` — every shape but the refused one (`.other`) has a form with a rule, and a run.
* The rest are consequences of the rules, to compare with the text of the documentation: RETURN, RAISE and BREAK pass over what follows, a condition that is NULL is not met, ROLLBACK and an
  end without COMMIT bring the tables back, `LOOP END LOOP` never ends.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each)

variable {W : World}

/-! ## The forms -/

/-- 意味: スクリプトの文の形。`sequence` は、文の並び。`table` は、テーブルについての文。`handler` は、EXCEPTION のあるブロック。 -/
inductive Form where
  | sequence | table | function | declare | set | fields | conditional | caseOf | raise | block | handler | whilst | repeats | loop | each | leave | next | return
  | procedure | call | execute | outside | transaction | zone
  deriving DecidableEq, Repr

/-- 意味: 書かれたスクリプト `p` が、形 `f` であること。 -/
def Form.Is : Form → Code → Prop
  | .sequence, p => p = .skip ∨ ∃ a b, p = .seq a b
  | .table, p => ∃ cs, p = .tables cs
  | .function, p => ∃ n d, p = .function n d
  | .declare, p => ∃ ns t v, p = .declare ns t v
  | .set, p => ∃ n e, p = .set n e
  | .fields, p => ∃ ns e, p = .fields ns e
  | .conditional, p => ∃ c a b, p = .ifs c a b
  | .caseOf, p => ∃ n e a, p = .hold n e a
  | .raise, p => ∃ x, p = .raise x
  | .block, p => ∃ a, p = .block a
  | .handler, p => ∃ a h, p = .guarded a h
  | .whilst, p => ∃ c a, p = .whilst c a
  | .repeats, p => ∃ a c, p = .repeats a c
  | .loop, p => ∃ a, p = .loop a
  | .each, p => ∃ n rows a, p = .each n rows a
  | .leave, p => p = .leave
  | .next, p => p = .next
  | .return, p => p = .return
  | .procedure, p => ∃ n ps a, p = .procedure n ps a
  | .call, p => ∃ n as, p = .call n as
  | .execute, p => ∃ e ns us, p = .execute e ns us
  | .outside, p => ∃ n as ts ns, p = .outside n as ts ns
  | .transaction, p => p = .start ∨ p = .commit ∨ p = .rollback
  | .zone, p => ∃ e, p = .zone e

/-- 意味: 読み取りが構文木から取り出す部分の種類ごとの、もとの文の形。断る種類（`other`）では、空。 -/
def _root_.Flowtract.GoogleSql.Tree.Shape.forms : Shape → List Form
  | .statement ddl => if ddl then [.table, .function] else [.table]
  | .change => [.table]
  | .declare .. => [.declare]
  | .set .. => [.set]
  | .fields .. => [.fields]
  | .other _ => []
  | .leave => [.return]
  | .subject _ => [.caseOf]
  | .test none _ => [.conditional]
  | .test (some _) _ => [.caseOf]
  | .turn _ => [.whilst, .repeats, .loop, .leave, .next]
  | .row .. | .unturned .. => [.each]
  | .close _ => [.block]
  | .execute _ => [.execute]
  | .call _ | .back _ => [.call]
  | .outside .. => [.outside]
  | .defined _ => [.procedure]
  | .transaction .. => [.transaction]
  | .zone _ => [.zone]
  | .region => [.sequence]

theorem form_is : ∀ f : Form, ∃ p, f.Is p
  | .sequence => ⟨_, .inl rfl⟩
  | .table => ⟨_, [], rfl⟩
  | .function => ⟨_, "", ⟨[], default, .lit default .null false 0⟩, rfl⟩
  | .declare => ⟨_, [], none, none, rfl⟩
  | .set => ⟨_, "", .lit default .null false 0, rfl⟩
  | .fields => ⟨_, [], .lit default .null false 0, rfl⟩
  | .conditional => ⟨_, .lit default .null false 0, .skip, .skip, rfl⟩
  | .caseOf => ⟨_, "", .lit default .null false 0, .skip, rfl⟩
  | .raise => ⟨_, none, rfl⟩
  | .block => ⟨_, .skip, rfl⟩
  | .handler => ⟨_, .skip, .skip, rfl⟩
  | .whilst => ⟨_, .lit default .null false 0, .skip, rfl⟩
  | .repeats => ⟨_, .skip, .lit default .null false 0, rfl⟩
  | .loop => ⟨_, .skip, rfl⟩
  | .each => ⟨_, "", .elements (.lit default .null false 0) [], .skip, rfl⟩
  | .leave => ⟨_, rfl⟩
  | .next => ⟨_, rfl⟩
  | .return => ⟨_, rfl⟩
  | .procedure => ⟨_, "", [], .skip, rfl⟩
  | .call => ⟨_, "", [], rfl⟩
  | .execute => ⟨_, .lit default .null false 0, [], [], rfl⟩
  | .outside => ⟨_, "", [], [], [], rfl⟩
  | .transaction => ⟨_, .inl rfl⟩
  | .zone => ⟨_, .lit default .null false 0, rfl⟩

/-- 題名: 読み取りが断る種類のほかは、構文木から取り出すどの部分にも、書かれた文としての形があり、その形のスクリプトには、どの状態からも許される終わり方がある

形の対応は、定義 `Shape.forms` が述べるもので、読み取りがその文をその意味どおりに書き直すことは、ここでは述べない。

変数:
* `s` — 構文木から取り出した部分の種類 -/
theorem accepted_runs (s : Shape) (h : ∀ arm, s ≠ .other arm) : ∃ f ∈ s.forms, (∃ p, f.Is p) ∧ ∀ p, f.Is p → ∀ (W : World) n m, ∃ o, p.Run W n m o := by
  have key : ∃ f, f ∈ s.forms := by
    match s, h with
    | .other arm, h => exact absurd rfl (h arm)
    | .statement true, _ | .statement false, _ | .test none _, _ | .test (some _) _, _ => exact ⟨_, List.mem_cons_self⟩
    | .change, _ | .declare .., _ | .set .., _ | .fields .., _ | .leave, _ | .subject _, _ | .turn _, _ | .row .., _ | .unturned .., _ | .close _, _ | .execute _, _
    | .call _, _ | .back _, _ | .outside .., _ | .defined _, _ | .transaction .., _ | .zone _, _ | .region, _ => exact ⟨_, List.mem_cons_self⟩
  obtain ⟨f, hf⟩ := key
  exact ⟨f, hf, form_is f, fun p _ W n m => run_some W n p m⟩

/-! ## What the rules say -/

variable {n : Nat} {m : Memory} {o : Outcome} {p q : Code}

/-- 題名: RETURN の後の文は、実行されない

変数:
* `W` — スクリプトの周り
* `n` — 追う深さ
* `q` — RETURN の後の部分
* `m` — 始まりの状態
* `o` — 終わり方 -/
theorem return_ends : (Code.seq .return q).Run W n m o ↔ o = .returned m := by
  have key : ∀ x, Code.return.Run W n m x ↔ x = .returned m := by cases n <;> exact fun _ => Iff.rfl
  rw [run_seq]
  constructor
  · rintro (⟨t, h1, _⟩ | ⟨h1, _⟩)
    · cases (key _).1 h1
    · exact (key _).1 h1
  · rintro rfl; exact .inr ⟨(key _).2 rfl, trivial⟩

/-- 題名: RAISE の後の文は、実行されない

変数:
* `W` — スクリプトの周り
* `n` — 追う深さ
* `x` — RAISE の文字列
* `q` — RAISE の後の部分
* `m` — 始まりの状態
* `o` — 終わり方 -/
theorem raise_ends {x : Option Expr} : (Code.seq (.raise x) q).Run W n m o ↔ o = .failed m := by
  have key : ∀ y, (Code.raise x).Run W n m y ↔ y = .failed m := by cases n <;> exact fun _ => Iff.rfl
  rw [run_seq]
  constructor
  · rintro (⟨t, h1, _⟩ | ⟨h1, _⟩)
    · cases (key _).1 h1
    · exact (key _).1 h1
  · rintro rfl; exact .inr ⟨(key _).2 rfl, trivial⟩

/-- 題名: IF の条件が FALSE か NULL になりうるとき、ELSE の部分のすることは、どれも許される

変数:
* `W` — スクリプトの周り
* `n` — 追う深さ
* `c` — 条件
* `p` — THEN の部分
* `q` — ELSE の部分
* `m` — 始まりの状態
* `M` — 関数の意味
* `v` — 条件の値
* `o` — 終わり方 -/
theorem unmet_else {c : Expr} {M : Meaning} {v : Value} (hM : W.At m M) (h : W.Eval M m c (.ok v)) (hv : v = none ∨ v = some (.bool false)) (hq : q.Run W n m o) :
    (Code.ifs c p q).Run W n m o := by
  have ht : W.Test m c (some false) := ⟨M, hM, .inl ⟨v, h, by rcases hv with rfl | rfl <;> rfl, by rcases hv with rfl | rfl <;> rfl⟩⟩
  have key : W.Choice m c (p.Run W n m) (q.Run W n m) o := .inl ⟨some false, ht, hq⟩
  cases n <;> exact key

/-- 題名: ROLLBACK の後のテーブルは、トランザクションの始まりのものである。始まりが無ければ、失敗する

変数:
* `W` — スクリプトの周り
* `n` — 追う深さ
* `m` — 始まりの状態
* `o` — 終わり方 -/
theorem rollback_tables (h : Code.rollback.Run W n m o) : (∃ s t, m.saved = some s ∧ o = .on t ∧ t.tables = s.tables ∧ t.saved = none) ∨ (m.saved = none ∧ o = .failed m) := by
  have key : RolledBack m o := by cases n <;> exact h
  unfold RolledBack at key
  split at key
  · rename_i e; exact .inr ⟨e, key⟩
  · rename_i s e; obtain ⟨vs, _, rfl⟩ := key; exact .inl ⟨s, _, e, rfl, rfl, rfl⟩

/-- 題名: 何もしない LOOP は、終わらない

変数:
* `W` — スクリプトの周り
* `m` — 始まりの状態 -/
theorem loop_forever (W : World) (m : Memory) : (Code.loop .skip).Forever W m := by
  intro n
  have within : m.within m.vars.length = m := by simp [Memory.within]
  induction n with
  | zero => exact .inl ⟨m, .inl ⟨.on m, rfl, by simp [Outcome.map, within]⟩, rfl⟩
  | succ n ih => exact .inl ⟨m, .inl ⟨.on m, rfl, by simp [Outcome.map, within]⟩, ih⟩

/-- 題名: BREAK だけの LOOP は、すぐに普通に終わる

変数:
* `W` — スクリプトの周り
* `m` — 始まりの状態 -/
theorem loop_leaves (W : World) (n : Nat) (m : Memory) : (Code.loop .leave).Run W n m (.on m) := by
  have within : m.within m.vars.length = m := by simp [Memory.within]
  cases n <;> exact .inr (.inl ⟨m, ⟨.broke m, rfl, by simp [Outcome.map, within]⟩, rfl⟩)

end Flowtract.GoogleSql.Tree.Reference
