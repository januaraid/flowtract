import Flowtract.GoogleSql.Tree.Equal
import Flowtract.GoogleSql.Tree.Script.Read
import Flowtract.GoogleSql.Tree.Script.Reference

/-!
# Flowtract.GoogleSql.Tree.Script.Said.Alike — a test that two statements are the same

The rounds of a loop are read one by one, and each has to be the same written body. `Command.same` compares the statements; yes means equal (`Command.same_eq`), no means nothing. The depth `checkDepth` is far beyond any answer of the analyzer.
-/

namespace Flowtract.GoogleSql.Tree

/-- 意味: 2 つの問い合わせ文が同じであることの検査。 -/
def Stmt.same (q r : Stmt) : Bool := decide (q.output = r.output) && q.asRead == r.asRead && Scan.same checkDepth q.scan r.scan

theorem Stmt.same_eq {q r : Stmt} (h : q.same r = true) : q = r := by
  obtain ⟨o, s, f⟩ := q; obtain ⟨o', s', f'⟩ := r
  simp only [Stmt.same, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rw [h.1.1, h.1.2, Scan.same_eq _ _ _ h.2]

/-- 意味: MERGE の 2 つの句が同じであることの検査。 -/
def Clause.same (a b : Clause) : Bool := decide (a.side = b.side) && Expr.same checkDepth a.cond b.cond && sameSome (sameAll (Expr.same checkDepth)) a.act b.act

theorem Clause.same_eq (a b : Clause) (h : a.same b = true) : a = b := by
  obtain ⟨s, c, x⟩ := a; obtain ⟨s', c', x'⟩ := b
  simp only [Clause.same, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [h.1.1, Expr.same_eq _ _ _ h.1.2, sameSome_eq (fun _ _ => sameAll_eq (Expr.same_eq _)) h.2]

/-- 意味: 行を変える 2 つの文が同じであることの検査。 -/
def Dml.same : Dml → Dml → Bool
  | .insert xs, .insert ys => sameAll (samePair (Scan.same checkDepth) (sameAll (Expr.same checkDepth))) xs ys
  | .update c xs, .update d ys => Expr.same checkDepth c d && sameAll (sameSome (Expr.same checkDepth)) xs ys
  | .delete c, .delete d => Expr.same checkDepth c d
  | .truncate, .truncate => true
  | .merge s c xs, .merge t d ys => Scan.same checkDepth s t && Expr.same checkDepth c d && sameAll Clause.same xs ys
  | _, _ => false

theorem Dml.same_eq {a b : Dml} (h : a.same b = true) : a = b := by
  unfold Dml.same at h
  split at h
  · rw [sameAll_eq (samePair_eq (Scan.same_eq _) fun _ _ => sameAll_eq (Expr.same_eq _)) h]
  · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    rw [Expr.same_eq _ _ _ h1, sameAll_eq (fun _ _ => sameSome_eq (Expr.same_eq _)) h2]
  · rw [Expr.same_eq _ _ _ h]
  · rfl
  · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨h1, h3⟩ := Bool.and_eq_true_iff.1 h1
    rw [Scan.same_eq _ _ _ h1, Expr.same_eq _ _ _ h3, sameAll_eq Clause.same_eq h2]
  · cases h

/-- 意味: 2 つの文が同じであることの検査。 -/
def Command.same : Command → Command → Bool
  | .dml t a, .dml u b => decide (t = u) && a.same b
  | .create n m t q, .create n' m' t' q' => decide ((n, m, t) = (n', m', t')) && q.same q'
  | .empty n m t cs, .empty n' m' t' cs' => decide ((n, m, t, cs) = (n', m', t', cs'))
  | .drop n q, .drop n' q' => decide ((n, q) = (n', q'))
  | .set ns q, .set ns' q' => decide (ns = ns') && q.same q'
  | .assert q, .assert q' => q.same q'
  | .query b q, .query b' q' => decide (b = b') && q.same q'
  | .gated f a, .gated g b => decide (f = g) && a.same b
  | _, _ => false

theorem Command.same_eq : ∀ (a b : Command), a.same b = true → a = b
  | .dml _ _, b, h => by
    cases b <;> try exact absurd h Bool.false_ne_true
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    rw [of_decide_eq_true h1, Dml.same_eq h2]
  | .create _ _ _ _, b, h => by
    cases b <;> try exact absurd h Bool.false_ne_true
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    cases of_decide_eq_true h1; rw [Stmt.same_eq h2]
  | .empty _ _ _ _, b, h => by
    cases b <;> try exact absurd h Bool.false_ne_true
    cases of_decide_eq_true h; rfl
  | .drop _ _, b, h => by
    cases b <;> try exact absurd h Bool.false_ne_true
    cases of_decide_eq_true h; rfl
  | .set _ _, b, h => by
    cases b <;> try exact absurd h Bool.false_ne_true
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    rw [of_decide_eq_true h1, Stmt.same_eq h2]
  | .assert _, b, h => by
    cases b <;> try exact absurd h Bool.false_ne_true
    rw [Stmt.same_eq h]
  | .query _ _, b, h => by
    cases b <;> try exact absurd h Bool.false_ne_true
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    rw [of_decide_eq_true h1, Stmt.same_eq h2]
  | .gated _ a, b, h => by
    cases b <;> try exact absurd h Bool.false_ne_true
    rename_i g b
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    rw [of_decide_eq_true h1, Command.same_eq a b h2]

end Flowtract.GoogleSql.Tree
