import Flowtract.GoogleSql.Tree.Script.NodeWorlds

/-!
# Flowtract.GoogleSql.Tree.Script.OneWorld — the answers statement by statement are the answers of one world

A script that is run gets, at every statement, a clock, values of functions and answers of outside processing. A goal speaks about one `RunWorld`, in which every call stands at a site that bears the name of a node. Here the
two are joined.

* `World.voiced` — the answers at the sites of one name, given to every name. A meaning does not change by it (`meaning_voiced`): which name a site bears is a matter of the model.
* `Contract.Kept` — what the contract promises, said of the answers per statement and of the rest of the run.
* `conforms_voiced` — whichever statement each node takes its answers from, the one world so made follows the contracts.

What would have to be false for `conforms_voiced` to fail: that a promise about the whole run holds within each statement only. `Contract.Kept.same` therefore speaks about two statements, and `Contract.Kept.beside` about a statement
of the script and a call elsewhere in the run.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 名前 `from_` の場所での外部の処理の答えを、どの名前の場所での答えにもした世界。時計と関数の値は、変えない。 -/
def World.voiced (w : World) (from_ : String) : World := { w with ext := fun s => w.ext { s with node := from_ } }

/-- The value depends on the world and the site only through the answers there. -/
theorem AggFn.run_sites {w w' : World} {s s' : Site} (h : w'.ext s' = w.ext s) {a : AggFn} {ord : Shuffle Row} {rows : List Row} : a.run w' s' ord rows = a.run w s ord rows := by
  cases ha : a.external
  · exact AggFn.run_world ha
  · cases a <;> first | (cases ha; done) | simp only [AggFn.run, h]
    simp only [AggFn.external] at ha; simp only [ha, ↓reduceIte]

/-- **What a contract promises of a script that is run.** `V j k` is the world of the statement that begins at `k` and whose clock shows `j`; its calls stand at the sites without a name. `E` is the run around the script, and
`names` are the nodes that stand for the statements of the script.

意味: 契約 `c` が、スクリプトの文ごとの答え `V` と、パイプラインのほかの部分の答え `E` について、述べること。

* `permits` — 型の合うどの呼び出しの結果も、契約が許すものである
* `same` — 同じ引数に同じ結果を約束するなら、スクリプトのどの 2 つの呼び出しも、そのとおりである。約束が 1 つの文の中だけのものなら、同じ文の 2 つの呼び出しに限る
* `beside` — その約束が実行の全体についてのものなら、スクリプトの呼び出しと、ほかのノードの呼び出しも、そのとおりである。実行の後に対象のビューを読む者（`Scope.apart`）の呼び出しは、除く -/
structure Contract.Kept (c : Contract) (E : RunWorld) (names : List String) (V : Nat → Nat → World) : Prop where
  permits : ∀ j k s a, s.node = "" → c.TypedArgs a → c.Permits a ((V j k).ext s c.callee a)
  same : ∀ x, c.same = some x → ∀ j k j' k', (x.scope = .statement → j = j' ∧ k = k') → ∀ s s' a b t u, s.node = "" → s'.node = "" → c.TypedArgs a → c.TypedArgs b → c.Alike x a b →
    (V j k).ext s c.callee a = .ok t → (V j' k').ext s' c.callee b = .ok u → c.SameResult t u
  beside : ∀ x, c.same = some x → x.scope ≠ .statement → ∀ j k s s' a b t u, s.node = "" → s'.node ∉ names → x.scope ≠ .apart s'.node → c.TypedArgs a → c.TypedArgs b → c.Alike x a b →
    (V j k).ext s c.callee a = .ok t → E.ext s' c.callee b = .ok u → c.SameResult t u

theorem Contract.sameResult_symm {c : Contract} {t u : Table} (h : c.SameResult t u) : c.SameResult u t := by
  unfold SameResult at *; split at h
  · rename_i ho; rw [ite_eq_left ho]; exact h.symm
  · rename_i ho; rw [ite_eq_right ho]; exact h.symm

/-- 題名: 文ごとの答えが、契約の述べることを満たすなら、ノードごとにどの文の答えを選んでも、それをまとめた 1 つの世界は、契約に従う

変数:
* `E` — スクリプトのノードを除いた、実行の世界
* `cs` — 契約
* `names` — スクリプトの文から作ったノード
* `V` — 文の時刻ごとの世界
* `τ`、`σ` — ノードごとに選んだ、時計の時刻と、文の始まる時刻 -/
theorem conforms_voiced {E : RunWorld} {cs : List Contract} {names : List String} {V : Nat → Nat → World} (hE : E.Conforms cs) (h : ∀ c ∈ cs, c.Kept E names V) (τ σ : String → Nat) :
    (E.with names fun n => (V (τ n) (σ n)).voiced "").Conforms cs := by
  intro n c hc
  have hk := h c hc
  have old := hE n c hc
  have at_ : ∀ s : Site, s.node ∈ names → ∀ a, ((E.with names fun n => (V (τ n) (σ n)).voiced "").at n).ext s c.callee a = (V (τ s.node) (σ s.node)).ext { s with node := "" } c.callee a := by
    intro s hs a; show (if s.node ∈ names then _ else E.ext s : Callee → Args → Except Err Table) c.callee a = _; rw [ite_eq_left hs]; rfl
  have out : ∀ s : Site, s.node ∉ names → ∀ a, ((E.with names fun n => (V (τ n) (σ n)).voiced "").at n).ext s c.callee a = E.ext s c.callee a := by
    intro s hs a; show (if s.node ∈ names then _ else E.ext s : Callee → Args → Except Err Table) c.callee a = _; rw [ite_eq_right hs]
  constructor
  · intro s a ha
    by_cases hs : s.node ∈ names
    · rw [at_ s hs]; exact hk.permits _ _ _ _ rfl ha
    · rw [out s hs]; exact old.permits s a ha
  · intro x hx s s' a b t u hcov ha hb hab ht hu
    by_cases hs : s.node ∈ names <;> by_cases hs' : s'.node ∈ names
    · rw [at_ s hs] at ht; rw [at_ s' hs'] at hu
      refine hk.same x hx _ _ _ _ (fun e => ?_) _ _ a b t u rfl rfl ha hb hab ht hu
      rw [e] at hcov
      have e' : s.node = s'.node := hcov
      rw [e']; exact ⟨rfl, rfl⟩
    · rw [at_ s hs] at ht; rw [out s' hs'] at hu
      refine hk.beside x hx (fun e => ?_) _ _ _ s' a b t u rfl hs' (fun e => ?_) ha hb hab ht hu
      · rw [e] at hcov; exact hs' ((show s.node = s'.node from hcov) ▸ hs)
      · rw [e] at hcov; exact hs' (((show s.node = s'.node ↔ s'.node = s'.node from hcov).2 rfl) ▸ hs)
    · rw [out s hs] at ht; rw [at_ s' hs'] at hu
      refine Contract.sameResult_symm (hk.beside x hx (fun e => ?_) _ _ _ s b a u t rfl hs (fun e => ?_) hb ha (Contract.alike_symm hab) hu ht)
      · rw [e] at hcov; exact hs ((show s.node = s'.node from hcov) ▸ hs')
      · rw [e] at hcov; exact hs (((show s.node = s.node ↔ s'.node = s.node from hcov).1 rfl) ▸ hs')
    · rw [out s hs] at ht; rw [out s' hs'] at hu
      exact old.same x hx s s' a b t u hcov ha hb hab ht hu

end Flowtract.GoogleSql.Core

namespace Flowtract.GoogleSql.Tree

open Core (Value Err World Site RunWorld Fns)

/-- 意味: 名前 `n` の場所と、名前 `m` の場所は、同じ所での答えが同じなら、同じ答えを持つ。 -/
private theorem sites {n m : String} {P : Site → Prop} {Q : Site → Prop} (h : ∀ s : Site, P s ↔ Q { s with node := m }) :
    (∃ s : Site, s.node = n ∧ P s) ↔ ∃ s : Site, s.node = m ∧ Q s := by
  constructor
  · rintro ⟨s, -, hs⟩; exact ⟨{ s with node := m }, rfl, (h s).1 hs⟩
  · rintro ⟨s, rfl, hs⟩; exact ⟨{ s with node := n }, rfl, (h _).2 hs⟩

/-- 題名: どの名前の場所にも、名前 `m` の場所の答えを与えた世界で、どのノードの関数の意味も、もとの世界での、名前 `m` のノードの意味である

変数:
* `D` — 宣言されたもの
* `w` — もとの世界
* `m` — 答えを取る名前
* `n` — ノード -/
theorem meaning_voiced {D : Decls} {w : World} {m n : String} : meaning D (w.voiced m) n = meaning D w m := by
  have agg : ∀ {s : Site} {a : Core.AggFn} {o : Core.Shuffle Core.Row} {rows}, a.run (w.voiced m) s o rows = a.run w { s with node := m } o rows := Core.AggFn.run_sites (w := w) (w' := w.voiced m) rfl
  have win : ∀ {s : Site} {c : Core.Callee} {o : Core.Shuffle Core.Row} {rows : List Core.Row} {i : Nat}, (Core.WinFn.ext c []).run (w.voiced m) s o rows i = (Core.WinFn.ext c []).run w { s with node := m } o rows i := rfl
  unfold meaning
  congr 1
  · funext f parts t vs res
    split
    · exact propext (sites fun s => Iff.rfl)
    · rfl
  · funext f t rows res
    refine propext ⟨?_, ?_⟩
    · rintro ⟨s, sh, -, h⟩
      refine ⟨{ s with node := m }, sh, rfl, ?_⟩
      revert h; split
      · rw [agg]; exact id
      · exact fun ⟨a, h1, h2⟩ => ⟨a, h1, agg ▸ h2⟩
    · rintro ⟨s, sh, rfl, h⟩
      refine ⟨{ s with node := n }, sh, rfl, ?_⟩
      revert h; split
      · rw [agg]; exact id
      · exact fun ⟨a, h1, h2⟩ => ⟨a, h1, agg ▸ h2⟩
  · funext f t rows res
    refine propext ⟨?_, ?_⟩
    · rintro ⟨s, sh, fn, -, ⟨c, hc, rfl⟩, h⟩
      exact ⟨{ s with node := m }, sh, _, rfl, ⟨c, hc, rfl⟩, h⟩
    · rintro ⟨s, sh, fn, rfl, ⟨c, hc, rfl⟩, h⟩
      exact ⟨{ s with node := n }, sh, _, rfl, ⟨c, hc, rfl⟩, h⟩
  · funext f sig resolved args res
    have row : ∀ (c : Core.Contract) (consts : Core.Row) (is : List Nat), (fun (r : List Value) (a : Except Err Core.Table) => ∃ s' : Site, s'.node = n ∧ a = (w.voiced m).ext s' c.callee ⟨givenOf consts, [Core.Den.argRow is r]⟩) =
        fun r a => ∃ s' : Site, s'.node = m ∧ a = w.ext s' c.callee ⟨givenOf consts, [Core.Den.argRow is r]⟩ := fun c consts is => by
      funext r a; exact propext (sites fun s => Iff.rfl)
    refine propext ⟨?_, ?_⟩
    · rintro ⟨s, c, consts, tables, rows, -, h1, h2, h3, h⟩
      refine ⟨{ s with node := m }, c, consts, tables, rows, rfl, h1, h2, h3, ?_⟩
      revert h; split
      · exact fun ⟨p, is, e1, e2, out, e3, e4⟩ => ⟨p, is, e1, e2, out, (congrArg (Core.Each · rows out) (row c consts is)).mp e3, e4⟩
      · exact id
    · rintro ⟨s, c, consts, tables, rows, rfl, h1, h2, h3, h⟩
      refine ⟨{ s with node := n }, c, consts, tables, rows, rfl, h1, h2, h3, ?_⟩
      revert h; split
      · exact fun ⟨p, is, e1, e2, out, e3, e4⟩ => ⟨p, is, e1, e2, out, (congrArg (Core.Each · rows out) (row c consts is)).mpr e3, e4⟩
      · exact id

end Flowtract.GoogleSql.Tree
