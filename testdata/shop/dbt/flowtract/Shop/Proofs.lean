import Shop.Goals

/-!
# Shop.Proofs — proofs of the requirement system of `mart.valid_orders`, and its evidence

The goals are the definitions of the generated module `Shop.Goals`
(`flowtract instruct --task prove`). A proof is a theorem whose type is a goal; the list
`Shop.evidence` names, per proposition, the theorem that proves it and the theorem that
shows that its stated assumptions can hold together.

No proof has been written yet: the list is empty, and `flowtract verify` reports every
proposition as not proved.
-/

namespace Shop

/-- 意味: 要件体系 `Shop.systems` の証拠の一覧。まだ証明は書かれていない。 -/
def evidence : List Flowtract.Spec.Evidence := []

end Shop
