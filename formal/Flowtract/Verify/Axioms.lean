import Flowtract.Verify.ProductRun
import Std.Data.HashSet.Lemmas
import Std.Data.HashMap.Lemmas
import Lean.Data.Name

/-!
# Flowtract.Verify.Axioms — the list of the axioms a theorem rests on has no gap

The verdict asks that the recorded axioms of a theorem are the permitted ones (`TheoremFact.clean`). The record is made here: `axiomsFrom` follows what a declaration
refers to until nothing new is found. The verifier runs it as it is and hands it one thing, `look`: whether a constant of the environment is an axiom, and which constants
it refers to. That this answer is the kernel's environment stays trusted; that nothing is lost between it and the verdict is proved.

A name the environment does not know gives no list at all. It is never passed over: what it refers to would be missing.
-/

namespace Flowtract.Verify

/-- 意味: 定数 1 つについて、環境から読み取ったもの。公理であるかどうかと、その型と中身が挙げる定数。例: 中身が `propext` を使う定理では、偽と、`propext` を含む一覧。 -/
abbrev Constant := Bool × List Lean.Name

/-- 意味: 既に読み取った定数の表。同じ定数の中身を、2 度読まないためのもの。 -/
abbrev Known := Std.HashMap Lean.Name Constant

/-- 意味: 読み取った表 `known` の答え。 -/
abbrev answers (known : Known) : Lean.Name → Option Constant := fun n => known[n]?

/-- 意味: 定数 `n` についての、既に読み取ったものか、環境の答え。 -/
def lookup (look : Lean.Name → Option Constant) (known : Known) (n : Lean.Name) : Option Constant :=
  match known[n]? with
  | some c => some c
  | none => look n

/-- 意味: `work` から参照をたどって届く公理を、`found` に加える。`seen` は、もうたどった定数。環境の知らない名前に届いたときと、`steps` 歩で終わらないときは「なし」。 -/
def walk (look : Lean.Name → Option Constant) : (steps : Nat) → (work : List Lean.Name) → (seen : Std.HashSet Lean.Name) → (known : Known) → (found : List Lean.Name) →
    Option (List Lean.Name × Known)
  | _, [], _, known, found => some (found, known)
  | 0, _ :: _, _, _, _ => none
  | steps + 1, n :: work, seen, known, found =>
    if seen.contains n then walk look steps work seen known found
    else match lookup look known n with
      | none => none
      | some c => walk look steps (c.2 ++ work) (seen.insert n) (known.insertIfNew n c) (if c.1 then n :: found else found)

/-- 意味: 定理 `root` が依存する公理の、名前の順の一覧と、読み取った定数の表。決められないときは「なし」で、公理が無いこととは別である。 -/
def axiomsFrom (look : Lean.Name → Option Constant) (steps : Nat) (root : Lean.Name) (known : Known := {}) : Option (List Lean.Name × Known) :=
  (walk look steps [root] {} known []).map fun r => (r.1.mergeSort fun a b => !b.lt a, r.2)

/-- 意味: 環境 `g` で、定数 `root` から参照をたどって、定数に届くこと。`root` 自身にも届く。 -/
inductive Reaches (g : Lean.Name → Option Constant) (root : Lean.Name) : Lean.Name → Prop
  | self : Reaches g root root
  | next {a b : Lean.Name} {c : Constant} : Reaches g root a → g a = some c → b ∈ c.2 → Reaches g root b

/-- 意味: `f` の答えるものは、どれも `g` の答えと同じであること。 -/
def Within (f g : Lean.Name → Option Constant) : Prop := ∀ n c, f n = some c → g n = some c

theorem lookup_within {look g : Lean.Name → Option Constant} {known : Known} (hl : Within look g) (hk : Within (answers known) g) : Within (lookup look known) g := by
  intro n c h
  unfold lookup at h
  split at h
  · rename_i v hn; exact hk n c (hn.trans h)
  · exact hl n c h

/-- What the walk leaves: every constant it went through is known, its axioms are found, and what it refers to was gone through as well. -/
theorem walk_spec {look g : Lean.Name → Option Constant} (hl : Within look g) {root : Lean.Name} : ∀ {steps : Nat} {work : List Lean.Name} {seen : Std.HashSet Lean.Name} {known : Known}
    {found : List Lean.Name} {r : List Lean.Name × Known}, walk look steps work seen known found = some r → Within (answers known) g →
    (∀ x ∈ seen, ∃ c, g x = some c ∧ (c.1 = true → x ∈ found) ∧ ∀ y ∈ c.2, y ∈ seen ∨ y ∈ work) → (∀ x ∈ work, Reaches g root x) →
    (∀ x ∈ found, Reaches g root x ∧ ∃ c, g x = some c ∧ c.1 = true) →
    Within (answers r.2) g ∧ (∀ x ∈ r.1, Reaches g root x ∧ ∃ c, g x = some c ∧ c.1 = true) ∧
      ∃ all : Std.HashSet Lean.Name, (∀ x, x ∈ seen ∨ x ∈ work → x ∈ all) ∧ ∀ x ∈ all, ∃ c, g x = some c ∧ (c.1 = true → x ∈ r.1) ∧ ∀ y ∈ c.2, y ∈ all := by
  intro steps
  induction steps with
  | zero =>
    intro work seen known found r h hk hs hw hf
    cases work with
    | nil =>
      cases h
      exact ⟨hk, hf, seen, fun x hx => hx.elim id (nomatch ·), fun x hx => (hs x hx).imp fun c hc => ⟨hc.1, hc.2.1, fun y hy => (hc.2.2 y hy).elim id (nomatch ·)⟩⟩
    | cons => cases h
  | succ steps ih =>
    intro work seen known found r h hk hs hw hf
    cases work with
    | nil =>
      cases h
      exact ⟨hk, hf, seen, fun x hx => hx.elim id (nomatch ·), fun x hx => (hs x hx).imp fun c hc => ⟨hc.1, hc.2.1, fun y hy => (hc.2.2 y hy).elim id (nomatch ·)⟩⟩
    | cons n work =>
      rw [walk] at h
      split at h
      · rename_i hn
        have hn : n ∈ seen := hn
        obtain ⟨h1, h2, all, h3, h4⟩ := ih h hk (fun x hx => (hs x hx).imp fun c hc => ⟨hc.1, hc.2.1, fun y hy => (hc.2.2 y hy).elim .inl fun e =>
          (List.mem_cons.1 e).elim (fun e => .inl (e ▸ hn)) .inr⟩) (fun x hx => hw x (List.mem_cons_of_mem _ hx)) hf
        exact ⟨h1, h2, all, fun x hx => h3 x (hx.elim .inl fun e => (List.mem_cons.1 e).elim (fun e => .inl (e ▸ hn)) .inr), h4⟩
      · split at h
        · cases h
        · rename_i c hc
          have hg := lookup_within hl hk n c hc
          have hr := hw n List.mem_cons_self
          have mem {x : Lean.Name} : x ∈ seen.insert n ↔ x = n ∨ x ∈ seen := by
            rw [Std.HashSet.mem_insert, beq_iff_eq, eq_comm]
          obtain ⟨h1, h2, all, h3, h4⟩ := ih h
            (fun x v hx => by
              unfold answers at hx
              rw [Std.HashMap.getElem?_insertIfNew] at hx
              split at hx
              · rename_i e; cases hx; rw [← eq_of_beq e.1]; exact hg
              · exact hk x v hx)
            (fun x hx => by
              rcases mem.1 hx with rfl | hx
              · exact ⟨c, hg, fun ha => by rw [ite_eq_left ha]; exact List.mem_cons_self, fun y hy => .inr (List.mem_append_left _ hy)⟩
              · obtain ⟨v, a1, a2, a3⟩ := hs x hx
                refine ⟨v, a1, fun ha => ?_, fun y hy => ?_⟩
                · split
                  · exact List.mem_cons_of_mem _ (a2 ha)
                  · exact a2 ha
                · rcases a3 y hy with e | e
                  · exact .inl (mem.2 (.inr e))
                  · rcases List.mem_cons.1 e with e | e
                    · exact .inl (mem.2 (.inl e))
                    · exact .inr (List.mem_append_right _ e))
            (fun x hx => (List.mem_append.1 hx).elim (fun e => .next hr hg e) fun e => hw x (List.mem_cons_of_mem _ e))
            (fun x hx => by
              split at hx
              · rename_i ha
                rcases List.mem_cons.1 hx with rfl | e
                · exact ⟨hr, c, hg, ha⟩
                · exact hf x e
              · exact hf x hx)
          refine ⟨h1, h2, all, fun x hx => ?_, h4⟩
          rcases hx with hx | hx
          · exact h3 x (.inl (mem.2 (.inr hx)))
          · rcases List.mem_cons.1 hx with e | e
            · exact h3 x (.inl (mem.2 (.inl e)))
            · exact h3 x (.inr (List.mem_append_right _ e))

/-- **The recorded axioms are exactly the axioms the theorem reaches.**

題名: 検証器が公理の一覧を作れたとき、その一覧は、定理から参照をたどって届く公理の全部であり、ほかのものを含まない。参照をたどって届く定数は、どれも環境にある

検証器は、一覧を作るこの定義を、そのまま実行する。環境の知らない名前に届いたときと、決めた歩数で終わらないときは、一覧を作らず、検査の失敗とする。

述べていないこと: 環境の答え `look` が、カーネルの受理した宣言のとおりであること。

変数:
* `look` — 検証器が環境から読み取る答え
* `g` — カーネルが確かめた環境の、定数の全部
* `steps` — 歩数の上限
* `root` — 定理の名前。例: `Shop.Proofs.amountsPositive`
* `known` — 前の定理について、既に読み取った定数の表
* `r` — できた一覧と、読み取った定数の表
* `a`、`c` — 定数と、環境にあるその内容 -/
theorem axiomsFrom_exact {look g : Lean.Name → Option Constant} {steps : Nat} {root : Lean.Name} {known : Known} {r : List Lean.Name × Known}
    (h : axiomsFrom look steps root known = some r) (hl : Within look g) (hk : Within (answers known) g) :
    (∀ a, a ∈ r.1 ↔ Reaches g root a ∧ ∃ c, g a = some c ∧ c.1 = true) ∧ (∀ a, Reaches g root a → ∃ c, g a = some c) ∧ Within (answers r.2) g := by
  unfold axiomsFrom at h
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h1, h2, all, h3, h4⟩ := walk_spec hl (root := root) hw hk (fun x hx => absurd hx Std.HashSet.not_mem_empty)
    (fun x hx => by rw [List.mem_singleton.1 hx]; exact .self) (fun x hx => nomatch hx)
  have hall : ∀ a, Reaches g root a → a ∈ all := by
    intro a ha
    induction ha with
    | self => exact h3 _ (.inr List.mem_cons_self)
    | next _ hg hb ih =>
      obtain ⟨c, hc, -, hn⟩ := h4 _ ih
      cases hc.symm.trans hg
      exact hn _ hb
  refine ⟨fun a => ?_, fun a ha => (h4 a (hall a ha)).imp fun _ h => h.1, h1⟩
  rw [List.mem_mergeSort]
  refine ⟨h2 a, fun ⟨ha, c, hc, hx⟩ => ?_⟩
  obtain ⟨v, hv, hf, -⟩ := h4 a (hall a ha)
  cases hv.symm.trans hc
  exact hf hx

/-- 意味: 定理についての事実 `f` の公理の一覧が、環境 `g` の答えから `axiomsFrom` の作ったものであること。検証器は、カーネルが受理した定理の一覧を、このとおりに作る。 -/
def Recorded (g : Lean.Name → Option Constant) (f : TheoremFact) : Prop :=
  ∃ look steps known known', Within look g ∧ Within (answers known) g ∧ axiomsFrom look steps f.name known = some (f.axioms, known')

/-- **Exit code 0 rests on theorems that reach no other axiom.**

題名: 検証が成立したなら、どの命題にも、今回の目標の証明として受理され、参照をどうたどっても、propext・Classical.choice・Quot.sound のほかの公理に届かない定理がある

述べていないこと: 環境の答えが、カーネルの受理した宣言のとおりであることと、検証器が、できた一覧をそのまま事実に書くこと（仮定 `recorded`）。

変数:
* `i` — 検証の入力
* `L` — ライブラリ
* `g` — カーネルが確かめた環境の、定数の全部
* `p` — 検証が判定する命題
* `used` — 証明が使う前提
* `en` — 証拠と事実の組
* `f` — その事実
* `a`、`c` — 定理から届く定数と、環境にあるその内容 -/
theorem established_reaches {i : Input} {L : Project} (h : Cli.exitCode (outcomeWith i L) = 0) {g : Lean.Name → Option Constant}
    (recorded : ∀ en ∈ entries i, ∀ f, en.fact = some f → f.proof.replayed = .yes → Recorded g f.proof) :
    ∀ p ∈ i.spec.propositions, ∃ used, ∃ en ∈ entries i, en.goal = some (genGoal i.spec i.impl.version p used) ∧ en.proofAccepted = true ∧
      ∃ f, en.fact = some f ∧ ∀ a, Reaches g f.proof.name a → ∃ c, g a = some c ∧ (c.1 = true → a ∈ allowedAxioms) := by
  intro p hp
  obtain ⟨used, en, hen, hg, hacc, f, hf, hall⟩ := established_axioms i L h p hp
  refine ⟨used, en, hen, hg, hacc, f, hf, fun a ha => ?_⟩
  have hy : f.proof.replayed = .yes := by
    unfold Entry.proofAccepted at hacc
    rw [hf] at hacc
    split at hacc <;> simp_all [TheoremFact.accepted]
  obtain ⟨look, steps, known, known', hl, hk, hx⟩ := recorded en hen f hf hy
  obtain ⟨h1, h2, -⟩ := axiomsFrom_exact hx hl hk
  obtain ⟨c, hc⟩ := h2 a ha
  exact ⟨c, hc, fun hc' => hall a ((h1 a).2 ⟨ha, c, hc, hc'⟩)⟩

end Flowtract.Verify
