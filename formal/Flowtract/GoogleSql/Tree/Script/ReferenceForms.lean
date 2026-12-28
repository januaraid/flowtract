import Flowtract.GoogleSql.Tree.Script.ReferenceRun
import Flowtract.GoogleSql.Tree.Script.Items

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceForms — the forms the reader accepts, and consequences of the rules to compare with the documentation

* `Shape.forms` — which forms of a written script stand behind what the reader takes from the syntax tree. The match names every case, so a new shape has to say here what it is. RAISE,
  a block with a handler, FOR and the other loops are no shapes but constructors of `Control.Prog` (`raise`, `guarded`, `each`, `loop`); their forms are `Form.raise`, `.handler`, `.each`, `.loop`. It is a table
  for people: that a form has a rule is seen from `Code.Step`, which has one for every constructor of `Code`, and that every script has a run is `run_some`. Nothing here says that the reader rewrites a form
  according to its rule.
* The rest are consequences of the rules, to compare with the text of the documentation: RETURN, RAISE and BREAK pass over what follows, a condition that is NULL is not met, ROLLBACK and an end without COMMIT
  bring the tables back, `LOOP END LOOP` never ends, a statement
  for which one possible time permits nothing may be `unknown` (`tables_unknown`), and DDL on what is permanent fails in a transaction (`barred_fails`).
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each)

variable {W : World}

/-! ## The forms -/

/-- 意味: スクリプトの文の形。`sequence` は、文の並び。`table` は、テーブルについての文。`handler` は、EXCEPTION のあるブロック。 -/
inductive Form where
  | sequence | table | function | declare | set | fields | conditional | caseOf | raise | block | handler | whilst | repeats | loop | each | leave | next | return
  | procedure | call | execute | outside | transaction | zone | alter | passed
  deriving DecidableEq, Repr

/-- 意味: 書かれたスクリプト `p` が、形 `f` であること。 -/
def Form.Is : Form → Code → Prop
  | .sequence, p => p = .skip ∨ ∃ a b, p = .seq a b
  | .table, p => ∃ cs, p = .tables cs
  | .function, p => ∃ n mode temp d, p = .function n mode temp d
  | .declare, p => ∃ ns t l v, p = .declare ns t l v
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
  | .procedure, p => ∃ n mode ps a, p = .procedure n mode ps a
  | .call, p => ∃ n as, p = .call n as
  | .execute, p => ∃ e ns us, p = .execute e ns us
  | .outside, p => ∃ n as ts ns, p = .outside n as ts ns
  | .transaction, p => p = .start ∨ p = .commit ∨ p = .rollback
  | .zone, p => ∃ e, p = .zone e
  | .alter, p => ∃ n before as, p = .alter n before as
  | .passed, p => ∃ what name, p = .passed what name

/-- 意味: 読み取りが構文木から取り出す部分の種類ごとの、もとの文の形。断る種類（`other`）では、空。 -/
def _root_.Flowtract.GoogleSql.Tree.Shape.forms : Shape → List Form
  | .statement ddl => if ddl then [.table, .alter, .function, .passed] else [.table, .passed]
  | .routine _ => [.table, .alter, .function, .passed]
  | .tableFunction .. => [.passed]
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
  | .function => ⟨_, "", .new, true, ⟨[], default, .lit default .null false 0⟩, rfl⟩
  | .declare => ⟨_, [], none, .keep, none, rfl⟩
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
  | .each => ⟨_, "", .query ⟨[], .singleRow ⟨[], false, []⟩, false⟩ false, .skip, rfl⟩
  | .leave => ⟨_, rfl⟩
  | .next => ⟨_, rfl⟩
  | .return => ⟨_, rfl⟩
  | .procedure => ⟨_, "", .new, [], .skip, rfl⟩
  | .call => ⟨_, "", [], rfl⟩
  | .execute => ⟨_, .lit default .null false 0, [], [], rfl⟩
  | .outside => ⟨_, "", [], [], [], rfl⟩
  | .transaction => ⟨_, .inl rfl⟩
  | .zone => ⟨_, .lit default .null false 0, rfl⟩
  | .alter => ⟨_, "", [], [], rfl⟩
  | .passed => ⟨_, "", "", rfl⟩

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
* `s` — 条件を計算する時刻
* `M` — 関数の意味
* `v` — 条件の値
* `o` — 終わり方 -/
theorem unmet_else {s : Nat} (hs : m.now ≤ s) {c : Expr} {M : Meaning} {v : Value} (hM : W.At (m.at s) M) (h : W.Eval M (m.at s) c (.ok v)) (hv : v = none ∨ v = some (.bool false))
    (hq : q.Run W n (m.at s) o) :
    (Code.ifs c p q).Run W n m o := by
  have ht : W.Test M (m.at s) c (some (some false)) := ⟨some (.ok v), h, by rcases hv with rfl | rfl <;> rfl⟩
  have key : W.Choice m c (p.Run W n) (q.Run W n) o := ⟨_, M, .at hs, hM, .inl ⟨some false, ht, hq⟩⟩
  cases n <;> exact key

/-- 題名: ROLLBACK は、中の文が書いたテーブルを、トランザクションの始まりのものに戻す（`Memory.restored`）。ほかのテーブルから期限によって消えた行は、戻さない。始まりが無ければ、失敗する

変数:
* `W` — スクリプトの周り
* `n` — 追う深さ
* `m` — 始まりの状態
* `o` — 終わり方 -/
theorem rollback_tables (h : Code.rollback.Run W n m o) : (∃ s t, m.saved = some s ∧ o = .on t ∧ t.tables = m.restored s.tables ∧ t.saved = none) ∨ (m.saved = none ∧ o = .failed m) := by
  have key : RolledBack m o := by cases n <;> exact h
  unfold RolledBack at key
  split at key
  · rename_i e; exact .inr ⟨e, key⟩
  · rename_i s e; obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := key; exact .inl ⟨s, _, e, rfl, rfl, rfl⟩

/-- **A choice without an outcome is not hidden by one that has some.**

題名: 時刻としてありうるもののどれか 1 つで、テーブルについての文に、どの結果も許されないなら、文が `unknown` で終わることも許される

変数:
* `W` — スクリプトの周り
* `n` — 追う深さ
* `m` — 始まりの状態
* `s` — 文が始まる時刻
* `M` — その時刻の、関数の意味
* `c` — 文 -/
theorem tables_unknown {s : Nat} (h0 : m.now ≤ s) {M : Meaning} {c : Command} (hs : m.saved = none) (hM : W.At (m.at s) M) (h : ∀ r, ¬ Step.Ev (m.meaning M) W.there (W.before m.tables M) m.tables c r) :
    (Code.tables [c]).Run W n m .unknown := by
  have key : W.During m (fun m M => answered (W.Steps M m [c] m.tables) fun r o => o = wrote m r) .unknown :=
    ⟨_, M, .at h0, hM, .inr ⟨⟨none, fun ⟨r, hr⟩ => h r hr, rfl⟩, rfl⟩⟩
  cases n <;> exact .inr ⟨fun hk => (by rw [hs] at hk; cases hk.1), key⟩

/-- 題名: トランザクションの中では、一時的でないテーブルを作る文は、必ず失敗する

変数:
* `W` — スクリプトの周り
* `n` — 追う深さ
* `m` — 始まりの状態
* `c` — 文
* `o` — 終わり方 -/
theorem barred_fails {c : Command} (hs : m.saved.isSome = true) (hc : c.barred = some true) (h : (Code.tables [c]).Run W n m o) : o = .failed m := by
  have hb : [c].any (fun c => c.barred == some true) = true := by simp [hc]
  cases n <;> exact h.elim (·.2.2) fun h => absurd ⟨hs, hb⟩ h.1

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
