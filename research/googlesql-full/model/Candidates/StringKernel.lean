import GModel.Sort

/-! What the kernel can compute on strings (candidate representation: Lean's `String`). -/

open GModel

example : Val.beq (.str "abcdefghij") (.str "abcdefghij") = true := by decide
example : (Fn.concat.app ⟨0, fun _ _ => .error .raised⟩ [.str "ab", .str "cd"]).toOption = some (.str "abcd") := by decide
example : ("a日本" : String).length = 3 := by decide
example : decide (("ab" : String) < "b") = true := by decide
example : Val.le (.str "ab") (.str "b") = true := by decide
/-- `String.toUpper` is defined by well-founded recursion; `decide` gets stuck on it. -/
example : True := by
  fail_if_success (have : ("ab" : String).toUpper = "AB" := by decide)
  trivial
example : String.ofList (("ab" : String).toList.map Char.toUpper) = "AB" := by decide
