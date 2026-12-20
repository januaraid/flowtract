import Flowtract.Verify.Certificate
import Flowtract.SemanticsDigest

/-!
# Flowtract.Verify.SavedIdentity — what of a requirement system can affect a proof, and its identification

A saved verification result is compared with the present object by identifications
(`Flowtract.Verify.Saved`). The identification of the **specification** is defined here. It
covers exactly what a verification reads of the requirement system of the target:

* the certified tree (`Spec.systemTree`) of the **formalized part** of the system
  (`System.formalized`): the target, the requirements by identifier and in order, their conditions
  that have a proposition in order, the propositions of each with identifier, kind, statement and
  assumptions, and the common assumptions;
* for every statement and assumption it names, the name and the content identity of the
  constant (`Spec.refOf`; the digest of the closure of its declaration, so a changed definition
  it depends on changes it);
* the requirement identifiers that are used more than once, which a result could not be told
  apart by.

It leaves out what no verification depends on (`Verify.outcome_display_irrelevant`): the titles,
the purposes, the words of the conditions, the descriptions and the scenes of use. A change of
those needs a review by a person and no new verification; it is shown in the requirement
difference (`Catalog.itemChanges`, `Catalog.change` of the targets). It leaves out, too, the
conditions without a proposition: a verification states nothing about them and reports them apart
(`Flowtract.report_ignores_unformalized`), so writing one down, rewording or removing it changes
nothing that was proved. What a requirement shows as its state is computed over its present
conditions, so such a condition is shown as not formalized at once.

A condition is thereby identified by the propositions it has, not by its position among all the
conditions: a condition without a proposition inserted before it is no difference.

`specificationIdentity_same` states that equal identifications mean the same formalized part up to
its display data with the same named constants, unless the hash function collides on the two byte
strings; `specificationIdentity_display`, that display data do not change the identification;
`specificationIdentity_unformalized`, that conditions without a proposition do not. A
proposition moved to another condition is a different system (`specificationTree_arrangement`).
The bytes are the injective encoding of a tree (`Tree.bytes_inj`).
-/

namespace Flowtract.Verify

open SemanticsDigest

/-! ## The bytes of a tree -/

mutual
/-- 意味: 木のバイト列。種類の印に続けて、数、文字列（長さを先頭に付ける）、または、子の数と子のバイト列。 -/
def Tree.enc : Tree → List UInt8
  | .nat n => 0 :: encNat n
  | .str s => 1 :: encString s
  | .node ts => 2 :: (encNat ts.length ++ Tree.encs ts)
def Tree.encs : List Tree → List UInt8
  | [] => []
  | t :: ts => t.enc ++ Tree.encs ts
end

mutual
theorem Tree.enc_prefixFree : ∀ (x y : Tree) (r r' : List UInt8),
    x.enc ++ r = y.enc ++ r' → x = y ∧ r = r'
  | .nat n, y, r, r', h => by
    cases y <;> simp only [Tree.enc, List.cons_append, List.cons.injEq] at h
    · obtain ⟨h1, h2⟩ := encNat_prefixFree _ _ _ _ h.2; exact ⟨by rw [h1], h2⟩
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
  | .str s, y, r, r', h => by
    cases y <;> simp only [Tree.enc, List.cons_append, List.cons.injEq] at h
    · exact absurd h.1 (by decide)
    · obtain ⟨h1, h2⟩ := encString_prefixFree _ _ _ _ h.2; exact ⟨by rw [h1], h2⟩
    · exact absurd h.1 (by decide)
  | .node ts, y, r, r', h => by
    cases y <;> simp only [Tree.enc, List.cons_append, List.cons.injEq, List.append_assoc] at h
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · obtain ⟨hl, h2⟩ := encNat_prefixFree _ _ _ _ h.2
      obtain ⟨h3, h4⟩ := Tree.encs_prefixFree ts _ r r' hl h2
      exact ⟨by rw [h3], h4⟩
theorem Tree.encs_prefixFree : ∀ (xs ys : List Tree) (r r' : List UInt8), xs.length = ys.length →
    Tree.encs xs ++ r = Tree.encs ys ++ r' → xs = ys ∧ r = r'
  | [], ys, r, r', hl, h => by
    cases ys with
    | nil => exact ⟨rfl, by simpa [Tree.encs] using h⟩
    | cons y ys => simp at hl
  | x :: xs, ys, r, r', hl, h => by
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [Tree.encs, List.append_assoc] at h
      obtain ⟨h1, h2⟩ := Tree.enc_prefixFree x y _ _ h
      obtain ⟨h3, h4⟩ := Tree.encs_prefixFree xs ys r r' (by simpa using hl) h2
      exact ⟨by rw [h1, h3], h4⟩
end

/-- 意味: 木を、要約関数に渡すバイト列にしたもの。 -/
def Tree.bytes (t : Tree) : ByteArray := ⟨t.enc.toArray⟩

/-- 題名: バイト列が同じ 2 つの木は、同じ木である -/
theorem Tree.bytes_inj {x y : Tree} (h : x.bytes = y.bytes) : x = y := by
  have h' : x.enc ++ [] = y.enc ++ [] := by
    simpa [Tree.bytes] using congrArg (fun b => b.data.toList) h
  exact (Tree.enc_prefixFree x y [] [] h').1

/-- The identification of a tree: the hash of its bytes, with the name of the hash.

意味: 木の識別。そのバイト列の要約値。 -/
def Tree.identity (sha : ByteArray → String) (t : Tree) : String := "sha256:" ++ sha t.bytes

/-- Equal identifications, and no collision of the hash on the two byte strings: equal trees. -/
theorem Tree.identity_inj {sha : ByteArray → String} {x y : Tree}
    (hcoll : sha x.bytes = sha y.bytes → x.bytes = y.bytes)
    (h : x.identity sha = y.identity sha) : x = y := by
  refine Tree.bytes_inj (hcoll ?_)
  have := congrArg String.toList h
  simp only [Tree.identity, String.toList_append, List.append_cancel_left_eq] at this
  exact String.toList_inj.1 this

theorem Tree.identity_ne (sha : ByteArray → String) (t : Tree) : t.identity sha ≠ "" := by
  intro h
  have := congrArg String.length h
  simp [Tree.identity] at this

end Flowtract.Verify

namespace Flowtract.Spec

open Flowtract.Verify (Tree)

/-- 意味: 名前で挙げた定数の参照（名前と内容の識別値）の木。 -/
def refTree (r : String × Digest) : Tree := .node [.str r.1, .str r.2]

theorem refTree_inj (a b : String × Digest) : refTree a = refTree b ↔ a = b := by
  cases a; cases b; simp [refTree]

/-- 意味: 要件体系が名前で挙げる定数（要件の文と前提）の参照。名前と、内容の識別値。 -/
def System.refs (consts : List ConstInfo) (s : System) : List (String × Digest) :=
  (s.statements ++ s.assumptions).map (refOf consts)

/-- 意味: 要件体系のうち、証明に影響しうるもののすべての木。命題のある条件だけを残した要件体系
（`System.formalized`）の、カーネルが確かめる木（`systemTree`）と、名前で挙げた文と前提の、名前と内容の
識別値と、2 度以上使われている要件の識別子。題名、目的、条件の文、説明、利用シーン、命題の無い条件は入らない。 -/
def specificationTree (consts : List ConstInfo) (s : System) : Tree :=
  .node [systemTree s.formalized, Tree.ofList refTree (s.refs consts),
    Tree.ofList .str (duplicates (s.requirements.map (·.id)))]

/-- **The identification of a specification**: the hash of `specificationTree`. `none`: the
content identity of a named constant is missing, so there is nothing to compare.

意味: 仕様の識別。`specificationTree` の要約値。名前で挙げた定数の内容の識別値が求められなければ「なし」。

例: 題名だけを書き換えた要件体系の識別は、書き換える前と同じ。 -/
def specificationIdentity (sha : ByteArray → String) (consts : List ConstInfo) (s : System) :
    Option String :=
  if (s.refs consts).any (·.2 == "") then none else some ((specificationTree consts s).identity sha)

theorem specificationTree_eq_iff (ca cb : List ConstInfo) (a b : System) :
    specificationTree ca a = specificationTree cb b ↔
      a.formalized.withoutDisplay = b.formalized.withoutDisplay ∧ a.refs ca = b.refs cb ∧
        duplicates (a.requirements.map (·.id)) = duplicates (b.requirements.map (·.id)) := by
  simp [specificationTree, systemTree_eq_iff, Tree.ofList_inj refTree_inj,
    Tree.ofList_inj (f := Tree.str) (fun a b => by simp)]

/-- 題名: 仕様の識別が同じ 2 つの要件体系は、要約関数が衝突しない限り、命題のある条件について、表示用の情報を除いて同じ要件体系で、挙げている文と前提の内容も同じである

**Equal identifications of two specifications mean the same requirement system up to its display
data and its conditions without a proposition, with the same statements and assumptions** (names and content identities), unless the hash
collides on the two byte strings. So a proof is never taken for another proposition, other
assumptions or another arrangement of conditions because the identification ignores titles and
texts.

**識別が同じ 2 つの仕様は、題名・目的・条件の文・説明と、命題の無い条件を除けば同じ要件体系で、名前で挙げている文と前提の名前と
内容の識別値も同じである。** 仮定は、要約関数がその 2 つのバイト列で衝突しないことだけである。

変数:
* `sha` — バイト列を要約値にする関数。例: SHA-256
* `ca` — 一方の環境から読み取った定数。例: 検証したときの定数
* `cb` — もう一方の環境から読み取った定数。例: 現在のプロジェクトの定数
* `a` — 一方の要件体系。例: 検証したときの要件体系
* `b` — もう一方の要件体系。例: 題名を書き換えた現在の要件体系
* `v` — 両方の識別の値 -/
theorem specificationIdentity_same (sha : ByteArray → String) (ca cb : List ConstInfo)
    (a b : System) (v : String)
    (hcoll : sha (specificationTree ca a).bytes = sha (specificationTree cb b).bytes →
      (specificationTree ca a).bytes = (specificationTree cb b).bytes)
    (ha : specificationIdentity sha ca a = some v) (hb : specificationIdentity sha cb b = some v) :
    a.formalized.withoutDisplay = b.formalized.withoutDisplay ∧ a.refs ca = b.refs cb := by
  unfold specificationIdentity at ha hb
  split at ha
  · cases ha
  split at hb
  · cases hb
  simp only [Option.some.injEq] at ha hb
  have h := (specificationTree_eq_iff ca cb a b).1 (Tree.identity_inj hcoll (ha.trans hb.symm))
  exact ⟨h.1, h.2.1⟩

/-- 題名: 命題の無い条件を書き加えても、書き換えても、除いても、仕様の識別は変わらない

**Conditions without a proposition do not change the identification of a specification**: two
systems with the same formalized part up to display data, and the same requirement identifiers
used more than once (as a rule none), have the same one.

**命題のある条件について同じで、表示用の情報と、命題の無い条件だけが違う 2 つの要件体系は、同じ識別を持つ。**
命題の無い条件は、検証では何も証明されないので、その追加や変更だけでは、再検証は要求されない。

変数:
* `sha` — バイト列を要約値にする関数。例: SHA-256
* `consts` — 読み取った定数の一覧
* `a` — 要件体系。例: 検証したときの要件体系
* `b` — 命題のある条件が同じ要件体系。例: まだ形式化していない条件を書き加えたもの -/
theorem specificationIdentity_unformalized (sha : ByteArray → String) (consts : List ConstInfo)
    (a b : System) (h : a.formalized.withoutDisplay = b.formalized.withoutDisplay)
    (hd : duplicates (a.requirements.map (·.id)) = duplicates (b.requirements.map (·.id))) :
    specificationIdentity sha consts a = specificationIdentity sha consts b := by
  have hp : a.propositions = b.propositions := by
    rw [← a.formalized_propositions, ← b.formalized_propositions,
      ← a.formalized.withoutDisplay_propositions, ← b.formalized.withoutDisplay_propositions, h]
  have hc : a.commonAssumptions = b.commonAssumptions := by
    simpa [System.withoutDisplay, System.formalized] using congrArg System.commonAssumptions h
  have hr : a.refs consts = b.refs consts := by
    simp only [System.refs, System.statements, System.assumptions, hp, hc]
  have ht := (specificationTree_eq_iff consts consts a b).2 ⟨h, hr, hd⟩
  simp only [specificationIdentity, hr, ht]

/-- 題名: 題名・目的・条件の文・説明だけを変えても、仕様の識別は変わらない

**Display data do not change the identification of a specification**: two systems that differ
only in titles, purposes, words of conditions and descriptions have the same one.

**題名、目的、条件の文、説明（利用シーンを含む）だけが違う 2 つの要件体系は、同じ識別を持つ。** したがって、
これらの書き換えだけでは、再検証は要求されない。

変数:
* `sha` — バイト列を要約値にする関数。例: SHA-256
* `consts` — 読み取った定数の一覧
* `a` — 要件体系。例: 検証したときの要件体系
* `b` — 表示用の情報だけが違う要件体系。例: 題名を書き換えたもの -/
theorem specificationIdentity_display (sha : ByteArray → String) (consts : List ConstInfo)
    (a b : System) (h : a.withoutDisplay = b.withoutDisplay) :
    specificationIdentity sha consts a = specificationIdentity sha consts b := by
  refine specificationIdentity_unformalized sha consts a b
    (by rw [a.formalized_withoutDisplay, b.formalized_withoutDisplay, h]) ?_
  have hi : ∀ x : System, x.withoutDisplay.requirements.map (·.id) = x.requirements.map (·.id) := by
    intro x; simp [System.withoutDisplay, Requirement.withoutDisplay, Function.comp_def]
  rw [← hi a, ← hi b, h]

/-- 題名: 識別の対象が同じ 2 つの仕様では、要件の識別子の並びも、どの命題がどの条件に属するかも同じである

**Which propositions stand together in one condition is seen**: specifications with the same tree have
the same requirements with a formalized condition in order, each with the same propositions in
every one of its formalized conditions, in order.

**仕様の木が同じなら、命題のある要件の識別子の並びが同じで、各要件の、命題のある条件が順に持つ命題も同じである。**
同じ条件に属する命題の組が変わった要件体系は、違う仕様として識別される（条件の文の書き換えや、命題の無い条件の
追加は違いにならない。そのとき命題の属する条件がどう変わったかは、`Status.changeOf` が示す）。

変数:
* `ca` — 一方の環境から読み取った定数
* `cb` — もう一方の環境から読み取った定数
* `a` — 一方の要件体系
* `b` — もう一方の要件体系 -/
theorem specificationTree_arrangement (ca cb : List ConstInfo) (a b : System)
    (h : specificationTree ca a = specificationTree cb b) :
    a.formalized.requirements.map (fun r => (r.id, r.conditions.map (·.propositions))) =
      b.formalized.requirements.map (fun r => (r.id, r.conditions.map (·.propositions))) := by
  have hr := congrArg System.requirements ((specificationTree_eq_iff ca cb a b).1 h).1
  have := congrArg (List.map fun r : Requirement => (r.id, r.conditions.map (·.propositions))) hr
  simpa [System.withoutDisplay, Requirement.withoutDisplay, Condition.withoutDisplay,
    Function.comp_def] using this

end Flowtract.Spec
