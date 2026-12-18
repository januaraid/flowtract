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
