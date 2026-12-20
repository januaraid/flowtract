import Flowtract.Reading.Vocabulary

/-! Constructed vocabulary for the check of the generator's dictionary.

* `alphaSpec` and `betaSpec` give the same word to fields of two different structures: allowed,
  the structure of the value tells them apart on the way back.
* `gammaSpec` is a phrase (not the word of a field) whose template equals those two words:
  `xの仕様` could be read back as either. Expected: three vocabulary problems (`gammaSpec`,
  `alphaSpec`, `betaSpec`), those three entries unused, and every other word still used —
  `alphaSize` and `otherP` in the readings of `uses` and `usesOther` at level 0. Before the
  fix the conflict was not reported and every reading that met `…の仕様` fell back to Lean
  names (level 3) while still counted as full. -/

namespace ReadbackCases.Vocab

structure Alpha where
  spec : Nat
  size : Nat

structure Beta where
  spec : Nat
  name : String

structure Gamma where
  inner : Beta

reading_phrase alphaSpec (a : Alpha) : "{a}の仕様" := a.spec
reading_phrase betaSpec (b : Beta) : "{b}の仕様" := b.spec
reading_phrase alphaSize (a : Alpha) : "{a}の大きさ" := a.size
reading_phrase gammaSpec (g : Gamma) : "{g}の仕様" := g.inner.spec

def other (n : Nat) : Prop := n = 3
reading_phrase otherP (n : Nat) : "{n}は特別な数である" := other n

theorem uses (a : Alpha) (b : Beta) (_h : other a.spec) : a.size + b.spec = a.size + b.spec := rfl
theorem usesG (g : Gamma) : g.inner.spec = g.inner.spec := rfl
theorem usesOther (n : Nat) (_h : other n) : n = n := rfl

end ReadbackCases.Vocab

/-! Two ways to read one part: 「n の札の番号」 is the number of the tag of n, or the tag number of n.
Only this part loses its words; the rest of the statement keeps them. -/
namespace ReadbackCases.Vocab
def tagOf (n : Nat) : Nat := n + 1
def numberOf (n : Nat) : Nat := n + 2
def tagNumberOf (n : Nat) : Nat := n + 3
def weightOf (n : Nat) : Nat := n + 4
reading_phrase tagWords (n : Nat) : "{n}の札" := tagOf n
reading_phrase numberWords (n : Nat) : "{n}の番号" := numberOf n
reading_phrase tagNumberWords (n : Nat) : "{n}の札の番号" := tagNumberOf n
reading_phrase weightWords (n : Nat) : "{n}の重さ" := weightOf n
def twoWays (n : Nat) : Prop := weightOf n = 1 ∧ numberOf (tagOf n) = 2 ∧ weightOf (n + 1) = 3
def otherWay (n : Nat) : Prop := weightOf n = 1 ∧ tagNumberOf n = 2 ∧ weightOf (n + 1) = 3
end ReadbackCases.Vocab
