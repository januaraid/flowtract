import Flowtract.Schema.Compare

/-!
# Flowtract.Schema.Contracts — the difference of two declarations of contracts

The contracts a project declares for external processing are premises of every verification whose SQL
calls that processing. The comparison of two sets of requirements shows which of them were added, removed
or changed. A contract is compared by the identification of its content, which changes with every part of
it and of the definitions it uses (`Verifier.Digest.closureDigest`); in which direction it changed — whether
it promises more or less — is not decided here, and the page says so.

Which final table calls which processing is not known to the catalog (it is made without the SQL), so
every requirement that has a target is marked (`Catalog.targetChanges`), as for the declared schemas.
-/

namespace Flowtract.DeclaredContracts

/-- 意味: 宣言した契約 1 つ。契約の定数の名前、呼ぶ処理の名前、渡すモデル（無ければ「なし」）、内容の識別値。 -/
structure Entry where
  name : String
  function : String
  model : Option String
  digest : String
  deriving DecidableEq, Repr

/-- What a project declares.

意味: プロジェクトが宣言した外部の処理の契約。宣言が無い、読み取れない（理由つき）、契約の一覧、のいずれか。 -/
inductive Declared where
  | none
  | unread (why : String)
  | contracts (cs : List Entry)
  deriving DecidableEq, Repr

def Declared.list : Declared → List Entry
  | .contracts cs => cs
  | _ => []

def Declared.why : Declared → Option String
  | .unread w => some w
  | _ => Option.none

/-- One contract that differs.

意味: 違いのある契約 1 つ。名前、古い方の宣言、新しい方の宣言。片方が空なら、追加または削除である。 -/
structure Change where
  name : String
  old : List Entry
  new : List Entry
  deriving DecidableEq, Repr

inductive Comparison where
  /-- 意味: 比べた結果。違いのある契約の一覧。 -/
  | compared (contracts : List Change)
  /-- 意味: 比べていない。古い方と新しい方の、読み取れなかった理由。 -/
  | notCompared (old new : Option String)
  deriving DecidableEq, Repr

/-- 意味: 宣言した契約の古い方と新しい方を、名前ごとに比べる。どちらかが読み取れなければ、比べずに理由を挙げる。 -/
def compare (old new : Declared) : Comparison :=
  if old.why.isSome || new.why.isSome then .notCompared old.why new.why
  else .compared ((Schema.deltaBy (·.name) old.list new.list).map fun d => ⟨d.1, d.2.1, d.2.2⟩)

/-- Any difference is a changed premise, an added contract too: it may take the place of processing whose failure or
result nothing was promised about.

意味: 宣言した契約の違いを、前提の変更として知らせるか。契約が加わった、無くなった、内容が変わったとき、または比べられなかったとき。 -/
def Comparison.premiseChanged : Comparison → Bool
  | .notCompared .. => true
  | .compared cs => !cs.isEmpty

/-- 題名: 契約について前提の変更と知らせないのは、どちらの宣言も読み取れ、どの名前の契約も以前と同じ内容のときに限る

**契約が強くなっても弱くなっても、加わっても無くなっても、必ず前提の変更として知らせる。** 比べられなかったときも知らせる。
強くなったか弱くなったかは決めない。

変数:
* `old` — 古い方の宣言。例: 以前に宣言した契約の一覧
* `new` — 新しい方の宣言。例: スコアが NULL でないことを加えた一覧
* `n` — 契約の定数の名前。例: `Contracts.churnPrediction` -/
theorem premiseChanged_iff (old new : Declared) :
    (compare old new).premiseChanged = false ↔
      old.why = none ∧ new.why = none ∧
        ∀ n, old.list.filter (·.name == n) = new.list.filter (·.name == n) := by
  unfold compare
  split
  · rename_i h
    simp only [Comparison.premiseChanged, Bool.true_eq_false, false_iff]
    rintro ⟨h1, h2, _⟩
    simp [h1, h2] at h
  · rename_i h
    simp only [Bool.or_eq_true, not_or, Option.not_isSome_iff_eq_none] at h
    simp only [Comparison.premiseChanged, Bool.not_eq_false', List.isEmpty_iff, List.map_eq_nil_iff, h.1, h.2, true_and]
    constructor
    · intro ha n
      apply Decidable.byContradiction
      intro hne
      have := (Schema.deltaBy_iff (·.name) old.list new.list n _ _).2 ⟨rfl, rfl, hne⟩
      rw [ha] at this
      cases this
    · intro ha
      refine List.eq_nil_iff_forall_not_mem.2 ?_
      rintro ⟨k, a, b⟩ hd
      obtain ⟨rfl, rfl, hne⟩ := (Schema.deltaBy_iff _ _ _ _ _ _).1 hd
      exact hne (ha k)

/-- 題名: 契約の比較に挙がる名前は、契約の内容が違うものだけであり、違うものはすべて挙がる

変数:
* `old` — 古い方の宣言。例: 以前に宣言した契約の一覧
* `new` — 新しい方の宣言。例: 現在宣言している契約の一覧
* `cs` — 違いのある契約。例: `Contracts.churnPrediction` の 1 件
* `n` — 契約の定数の名前。例: `Contracts.churnPrediction`
* `c` — 違いの 1 件。例: 内容の識別値が変わった `Contracts.churnPrediction` -/
theorem compare_contracts (old new : Declared) (cs : List Change) (h : compare old new = .compared cs) (n : String) :
    (∃ c ∈ cs, c.name = n) ↔ old.list.filter (·.name == n) ≠ new.list.filter (·.name == n) := by
  unfold compare at h
  split at h
  · cases h
  · cases h
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨⟨k, a, b⟩, hd, rfl⟩ := List.mem_map.1 hc
      obtain ⟨rfl, rfl, hne⟩ := (Schema.deltaBy_iff _ _ _ _ _ _).1 hd
      exact hne
    · intro hne
      exact ⟨_, List.mem_map.2 ⟨(n, _, _), (Schema.deltaBy_iff _ _ _ _ _ _).2 ⟨rfl, rfl, hne⟩, rfl⟩, rfl⟩

end Flowtract.DeclaredContracts
