import Flowtract.GoogleSql.Tree.Say.Rules

/-!
# Flowtract.GoogleSql.Tree.Say.Parts — the rules for the parts of expressions and scans say what `Say` states

Types, columns, constants, signatures, calls, aggregate and analytic functions.
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg Val)
open Say (node one opt many str int name flag text number numbers any undo)

theorem undo_all {α : Type} [Inhabited α] {R : List Rewrite} (hR : ∀ r, r ∈ R) (r : Rewrite) (a : α) : undo R r a = a := by simp [undo, hR r]

/-! ## Lists -/

theorem say_tyFields (fs : List (String × Ty)) :
    Say.tyFields fs = fs.map fun f => node "StructFieldProto" (str "field_name" f.1 ++ one "field_type" (Say.ty f.2)) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => obtain ⟨n, t⟩ := f; rw [Say.tyFields, ih]; rfl
theorem say_lits (ls : List Lit) : Say.lits ls = ls.map Say.lit := by
  induction ls with
  | nil => rfl
  | cons l ls ih => rw [Say.lits, ih]; rfl
theorem say_groupings (gs : List GroupingSet) : Say.groupings gs = gs.map Say.grouping := by
  induction gs with
  | nil => rfl
  | cons g gs ih => rw [Say.groupings, ih]; rfl

/-! ## Types and columns -/

theorem tyRule_says : ∀ n, (tyRule n).Says Say.ty
  | 0 => tooDeep_says
  | n + 1 => by
    have ih := tyRule_says n
    refine build_says (message_says (and_says fEnum_says (and_says (fMsg?_says (message_says (fMsg_says ih)))
      (and_says (fMsg?_says (message_says (fMsgs_says (message_says (and_says fStr_says (fMsg_says ih))))))
        (and_says (fMsg?_says (message_says (and_says fStr_says (and_says fStr_says (FRule.says_write _))))) (fMsg?_says (message_says (fMsg_says ih)))))))) ?_
    intro b c h
    rw [← tyOf_back b c h]
    cases c with
    | simple s => simp [tyBack, opt, Say.ty]
    | array e => simp [tyBack, opt, Say.ty, one]
    | struct fs => simp [tyBack, opt, Say.ty, one, say_tyFields]
    | enum n f => cases ho : opaqueMark n <;> simp [tyBack, opt, Say.ty, one, ho, FRule.andThen, fOpt, Rule.opt, vBool]
    | range e => simp [tyBack, opt, Say.ty, one]

theorem ty_says : ty.Says Say.ty := tyRule_says _

theorem colRule_says : colRule.Says Say.col :=
  iso_says (message_says (and_says fNat_says (and_says fText_says (and_says fStr_says (and_says (fMsg_says ty_says) fOnly_says))))) fun _ => by
    simp [Say.col, List.append_assoc]

theorem exprBase_says : exprBase.Says Say.exprOf :=
  iso_says (message_says (and_says (fMsg_says ty_says) fOnly_says)) fun _ => by simp [Say.exprOf]

theorem valueBase_says (env : Env) : (valueBase env).Says Say.exprOf := check_says exprBase_says

theorem columnRef_says : columnRef.Says fun c => Say.colRef c.1 c.2 :=
  build_says (message_says (and_says (fMsg_says exprBase_says) (and_says (fcheck_says (fMsg_says colRule_says)) fBool_says))) fun ⟨t, c, b⟩ r h => by
    dsimp only at h
    split at h
    · rename_i e; cases h; simp [Say.colRef, e]
    · cases h

theorem keyRef_says : keyRef.Says Say.key :=
  build_says columnRef_says fun ⟨c, b⟩ r h => by
    dsimp only at h
    split at h
    · cases h
    · rename_i hb; cases h; simp at hb; rw [hb]; rfl

theorem multiColumn_says : multiColumn.Says Say.batch := message_says (fMsgs_says keyRef_says)

theorem groupingRule_says : ∀ n, (groupingRule n).Says Say.grouping
  | 0 => tooDeep_says
  | n + 1 => by
    have ih := groupingRule_says n
    refine choice_says fun a ha x b hp _ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · obtain ⟨c, rfl, e⟩ := arm_says (message_says (fMsgs_says keyRef_says)) hp; rw [e, Say.grouping]; rfl
    · obtain ⟨c, rfl, e⟩ := arm_says (message_says (fMsgs_says multiColumn_says)) hp; rw [e, Say.grouping]; rfl
    · obtain ⟨c, rfl, e⟩ := arm_says (message_says (fMsgs_says multiColumn_says)) hp; rw [e, Say.grouping]; rfl
    · obtain ⟨c, rfl, e⟩ := arm_says (message_says (fMsgs_says ih)) hp; rw [e, Say.grouping, say_groupings]; rfl
    · obtain ⟨c, rfl, e⟩ := arm_says (message_says (fMsgs_says ih)) hp; rw [e, Say.grouping, say_groupings]; rfl

/-! ## Constants -/

theorem litRule_says : ∀ n, (litRule n).Says Say.lit
  | 0 => tooDeep_says
  | n + 1 => by
    have ih := litRule_says n
    refine build_says (message_says (and_says (FRule.says_write _) (and_says (FRule.says_write _) (and_says (FRule.says_write _) (and_says (FRule.says_write _)
      (and_says (FRule.says_write _) (and_says (FRule.says_write _) (and_says (fMsg?_says (message_says (fMsgs_says ih))) (and_says (fMsg?_says (message_says (fMsgs_says ih)))
        (and_says (FRule.says_write _) (and_says (FRule.says_write _) (fMsg?_says (message_says (and_says (fMsg_says ih) (fMsg_says ih))))))))))))))) ?_
    intro b c h
    rw [← litOf_back b c h]
    cases c <;> simp [litBack, opt, Say.lit, one, str, int, say_lits, FRule.andThen, fOpt, fOne, Rule.opt, vInt, vBool, vDouble, vStr, encodedRule]

/-- What a constant says, by its parts. -/
def Say.litOf (c : Ty × Lit × Bool × Int) : Msg := Say.literal c.1 c.2.1 c.2.2.1 c.2.2.2

theorem literalRule_says (env : Env) : (literalRule env).Says Say.litOf :=
  build_says (message_says (and_says (fMsg_says (valueBase_says env)) (and_says (fMsg_says (message_says (and_says (fMsg_says ty_says)
    (and_says fOnly_says (fMsg_says (litRule_says _)))))) (and_says fBool_says fNum_says)))) fun ⟨t, ⟨t', _, l⟩, e, f⟩ r h => by
    dsimp only at h
    split at h
    · rename_i hc; cases h; simp [Say.litOf, Say.literal, hc.1]
    · cases h

/-! ## Signatures -/

/-- A message that is kept says itself. -/
theorem keep_says {t : String} {fs : List String} : (keep t fs).Says (·.msg) := (keep t fs).sound

theorem sigArg_says : sigArg.Says Say.sigArg :=
  iso_says (message_says (and_says fEnum_says (and_says (fMsg?_says ty_says) (and_says fInt_says (fMsg?_says keep_says))))) fun _ => by
    simp [Say.sigArg, List.append_assoc]

theorem sigRule_says : sigRule.Says Say.sig :=
  iso_says (message_says (and_says (fMsgs_says sigArg_says) (and_says (fMsg_says sigArg_says) (and_says fInt_says (fMsg?_says keep_says))))) fun _ => by
    simp [Say.sig, List.append_assoc]

/-! ## Scans: the common part, tables, table functions -/

theorem headRule_says : headRule.Says Say.headOf :=
  build_says (message_says (and_says (fMsgs_says colRule_says) (and_says fBool_says fText_says))) fun ⟨c, o, s⟩ h hp => by
    dsimp only at hp
    split at hp
    · rename_i hs; cases hp; simp [Say.headOf, hs]
    · split at hp
      · cases hp; simp [Say.headOf]
      · cases hp

theorem outCol_says : outCol.Says Say.outColumn :=
  iso_says (message_says (and_says fStr_says (and_says (fMsg_says ty_says) (and_says fOnly_says fOnly_says)))) fun _ => by simp [Say.outColumn]

theorem orderItem_says : orderItem.Says Say.order :=
  iso_says (message_says (and_says (fMsg_says columnRef_says) (and_says fBool_says (and_says fEnum_says fOnly_says)))) fun _ => by
    simp [Say.order, List.append_assoc]

end Flowtract.GoogleSql.Tree
