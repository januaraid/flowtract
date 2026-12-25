import Flowtract.GoogleSql.Tree.Plain
import Flowtract.GoogleSql.Tree.Settled

/-!
# Flowtract.GoogleSql.Tree.PlainOn — a condition that is always TRUE

`LEFT JOIN UNNEST(a) ON TRUE` is `LEFT JOIN UNNEST(a)`.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err)

variable {M : Meaning} {x : Ctx} {o : Asn}

theorem keep_true {t : Ty} {e : Bool} {i : Int} {l : List Asn} {res : Except Err (List Asn)} :
    Keep.Ev M x o (some (.lit t (.bool true) e i)) l res ↔ Keep.Ev M x o none l res := by
  rw [keep_settled (f := fun _ => some (.bool true)) (fun _ _ => lit_settled rfl)]
  constructor
  · rintro rfl
    rw [List.filter_eq_self.2 (fun _ _ => by simp)]
    exact .all
  · intro h
    cases h
    rw [List.filter_eq_self.2 (fun _ _ => by simp)]

theorem plainOn_keep {on : Option Expr} {l : List Asn} {res : Except Err (List Asn)} : Keep.Ev M x o on l res ↔ Keep.Ev M x o (plainOn on) l res := by
  unfold plainOn
  split
  · exact keep_true
  · exact .rfl

theorem plainOn_unnest {a : Expr} {cs : List ColId} {on : Option Expr} {out : Bool} : ∀ {l : List Asn} {res : Except Err (List Asn)},
    Unnest.Ev M x o a cs on out l res ↔ Unnest.Ev M x o a cs (plainOn on) out l res
  | [], _ => by
    constructor <;> intro h <;> cases h with
    | nil => exact .nil
    | err h _ => cases h
    | onErr h _ _ => cases h
  | r :: l, res => by
    constructor
    · intro h
      cases h with
      | cons h1 h2 h3 => exact .cons h1 (plainOn_keep.1 h2) (plainOn_unnest.1 h3)
      | err h1 h2 => exact .err h1 h2
      | onErr h1 h2 h3 => exact .onErr h1 h2 (plainOn_keep.1 h3)
    · intro h
      cases h with
      | cons h1 h2 h3 => exact .cons h1 (plainOn_keep.2 h2) (plainOn_unnest.2 h3)
      | err h1 h2 => exact .err h1 h2
      | onErr h1 h2 h3 => exact .onErr h1 h2 (plainOn_keep.2 h3)

/-- **A condition that is always TRUE can be left out of an expansion.** -/
theorem plainOn_ev (h : Head) (i : Option Scan) (as : List Expr) (cs : List Col) (off : Option Col) (on : Option Expr) (out : Bool) (res : Except Err (List Asn)) :
    Scan.Ev M x o (.array h i as cs off on out) res ↔ Scan.Ev M x o (.array h i as cs off (plainOn on) out) res := by
  constructor <;> intro hv <;> cases hv with
  | array h1 h2 h3 => first | exact .array h1 (plainOn_unnest.1 h2) h3 | exact .array h1 (plainOn_unnest.2 h2) h3
  | arrayErr h1 h2 => first | exact .arrayErr h1 (plainOn_unnest.1 h2) | exact .arrayErr h1 (plainOn_unnest.2 h2)
  | input h1 h2 =>
    cases i with
    | none => cases h1
    | some i => exact .input (s := .array h (some i) as cs off _ out) h1 h2

end Flowtract.GoogleSql.Tree
