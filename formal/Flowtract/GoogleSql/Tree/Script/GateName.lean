import Flowtract.GoogleSql.Core.Taken
import Flowtract.GoogleSql.Tree.Script.Read

/-!
# Flowtract.GoogleSql.Tree.Script.GateName — the flags that are made are the flags that are known

A counterexample is checked against the pipeline in which a branch that is not taken is not computed (`Core.Closure.taken`), and that pipeline knows
the flags by their names. `flagTable_known` says that the name `Scope.varTable` gives the variable of a condition, below any node, is such a name. If
the form of the names changes on one side only, this proof fails.
-/

namespace Flowtract.GoogleSql.Tree

open Core (nameBytes afterBytes? afterDigits? isBranchFlag)

private theorem nameBytes_append (a b : String) : nameBytes (a ++ b) = nameBytes a ++ nameBytes b := by
  simp [nameBytes, String.toByteArray_append]

private theorem afterBytes?_append : ∀ p l : List Nat, afterBytes? p (p ++ l) = some l
  | [], l => by simp [afterBytes?]
  | a :: p, l => by simp [afterBytes?, afterBytes?_append p l]

private theorem afterDigits?_append {ds : List Nat} {r : Nat} {rest : List Nat} (h : ∀ b ∈ ds, 48 ≤ b ∧ b ≤ 57) (h0 : ds ≠ []) (hr : ¬(48 ≤ r ∧ r ≤ 57)) :
    afterDigits? (ds ++ r :: rest) = some (r :: rest) := by
  have e : (ds ++ r :: rest).dropWhile (fun b => 48 ≤ b && b ≤ 57) = r :: rest := by
    rw [List.dropWhile_append_of_pos (fun b hb => by simpa using h b hb)]
    simp only [List.dropWhile_cons]
    rw [ite_eq_right (by simpa using hr)]
  have := List.length_pos_iff.2 h0
  simp only [afterDigits?, e]
  rw [ite_eq_left (by simp; omega)]

private theorem digits_ofList {l : List Char} (h : ∀ c ∈ l, c.isDigit = true) : nameBytes (String.ofList l) = l.map Char.toNat := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    have hc := h c (.head _)
    have ih := ih fun d hd => h d (.tail _ hd)
    simp only [nameBytes, String.toByteArray_ofList] at ih ⊢
    have h2 : c.toNat < 128 := by
      simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hc
      have := UInt32.le_iff_toNat_le.1 hc.2
      exact Nat.lt_of_le_of_lt this (by decide)
    have h3 : String.utf8EncodeChar c = [c.val.toUInt8] := String.utf8EncodeChar_eq_singleton (by
      rw [Char.utf8Size_eq_one_iff]; exact UInt32.le_iff_toNat_le.2 (by have e : (127 : UInt32).toNat = 127 := rfl; simp only [Char.toNat] at h2; omega))
    rw [List.utf8Encode_cons]
    simp only [ByteArray.data_append, Array.toList_append, List.map_append, ih, List.map_cons]
    simp only [List.utf8Encode, List.flatMap_cons, List.flatMap_nil, List.append_nil, h3]
    simp only [Char.toNat] at h2 ⊢
    refine congrArg (· :: _) ?_
    show c.val.toUInt8.toNat = c.val.toNat
    rw [UInt32.toNat_toUInt8, Nat.mod_eq_of_lt (by omega)]

private theorem number (n : Nat) : (∀ b ∈ nameBytes (toString n), 48 ≤ b ∧ b ≤ 57) ∧ nameBytes (toString n) ≠ [] := by
  have hd : ∀ c ∈ Nat.toDigits 10 n, c.isDigit = true := fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  have e : nameBytes (toString n) = (Nat.toDigits 10 n).map Char.toNat := digits_ofList hd
  rw [e]
  refine ⟨fun b hb => ?_, by simp [Nat.toDigits_ne_nil]⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
  have := hd c hc
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨UInt32.le_iff_toNat_le.1 this.1, UInt32.le_iff_toNat_le.1 this.2⟩

private theorem key_open (k : Nat) : variableKey (openName k) = "flowtract_if_" ++ toString k := by
  apply String.toList_injective
  simp only [variableKey, openName, String.toList_map, String.toList_append, List.map_append]
  congr 1
  refine (List.map_congr_left fun c hc => ?_).trans (List.map_id _)
  have hc : c ∈ Nat.toDigits 10 k := by simpa using hc
  have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at this
  simp only [Char.toLower, id]
  split
  · rename_i h
    have a := UInt32.le_iff_toNat_le.1 h.1
    have b := UInt32.le_iff_toNat_le.1 this.2
    exact absurd (Nat.le_trans a b) (by decide)
  · rfl

/-- 題名: IF や CASE の条件を持つ変数に Flowtract が付けるテーブルの名前は、どのノードの下でも、反例の検査が分岐の変数の名前として見分ける名前である

変数:
* `node` — ノードの名前
* `s` — 前の文までに見えるもの
* `k` — 条件の番号 -/
theorem flagTable_known (node : String) (s : Scope) (k : Nat) : isBranchFlag (below node (s.varTable (openName k))) = true := by
  obtain ⟨h1, h2⟩ := number s.job
  obtain ⟨h3, h4⟩ := number k
  have e : nameBytes (node ++ "/" ++ s.varTable (openName k)) =
      nameBytes node ++ (nameBytes "/@" ++ (nameBytes (toString s.job) ++ (nameBytes ":flowtract_if_" ++ nameBytes (toString k)))) := by
    rw [Scope.varTable, key_open, show ("/@" : String) = "/" ++ "@" from rfl, show (":flowtract_if_" : String) = ":" ++ "flowtract_if_" from rfl]
    simp only [nameBytes_append, List.append_assoc]
  have r1 : (nameBytes ":flowtract_if_").reverse = 95 :: (nameBytes ":flowtract_if").reverse := by decide +kernel
  have r2 : (nameBytes "/@").reverse = [64, 47] := by decide +kernel
  have m1 : ∀ b ∈ (nameBytes (toString k)).reverse, 48 ≤ b ∧ b ≤ 57 := fun b hb => h3 b (List.mem_reverse.1 hb)
  have m2 : ∀ b ∈ (nameBytes (toString s.job)).reverse, 48 ≤ b ∧ b ≤ 57 := fun b hb => h1 b (List.mem_reverse.1 hb)
  unfold isBranchFlag
  rw [e]
  simp only [List.reverse_append, List.append_assoc]
  conv => lhs; rw [r1, List.cons_append, afterDigits?_append m1 (by simpa using h4) (by decide), Option.bind_some, ← List.cons_append, afterBytes?_append,
    Option.bind_some, r2, List.cons_append, afterDigits?_append m2 (by simpa using h2) (by decide), Option.bind_some, ← List.cons_append, afterBytes?_append]
  rfl

end Flowtract.GoogleSql.Tree
