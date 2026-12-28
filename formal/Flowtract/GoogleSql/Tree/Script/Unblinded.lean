import Flowtract.GoogleSql.Tree.Script.Zoned

/-!
# Flowtract.GoogleSql.Tree.Script.Unblinded — rewriting the columns without a value semantics changes no call

`stated` rewrites the type of the columns that have no value semantics. How the arguments of a call were written does not depend on it, so what is
said of the arguments can be said without naming those columns.
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg Val)

/-- 意味: 答え `m` のどの呼び出しも、契約によって型の違う位置の引数を、書かれたままの型で渡していること。

変数:
* `spelling` — 答えの中の名前と番号から、宣言した名前を得る対応と、契約によって型の違う位置
* `m` — 解析器の答え -/
def PassedAsWritten (spelling : Spellings) (m : Msg) : Prop :=
  ∀ c ∈ callsOf m, ∀ n k, calledName c = some (n, k) → ∀ i v, spelling.several n i (givesNull v) = true →
    ((c.get? "argument_list").getD [])[i]? = some v → ∃ a, v = .msg a ∧ passedAsWritten a = true

/-- One value, as `finerV` changes it. -/
private def fv : Val → Val
  | .msg m => .msg (finer m)
  | .enum e => .enum (if e = "TYPE_TIMESTAMP" then "TYPE_" ++ fineKind else e)
  | v => v

private theorem finerV_map : ∀ vs : List Val, finerV vs = vs.map fv
  | [] => rfl
  | .msg m :: vs => by simp only [finerV, List.map_cons, fv, finerV_map vs]
  | .enum e :: vs => by
    by_cases h : e = "TYPE_TIMESTAMP"
    · subst h; simp only [finerV, List.map_cons, fv, finerV_map vs, ite_true]
    · rw [finerV.eq_4 _ _ (by simp) (by simpa using h), List.map_cons, finerV_map vs, fv, ite_eq_right h]
  | .int _ :: vs | .nat _ :: vs | .bool _ :: vs | .str _ :: vs | .bytes _ :: vs | .float _ :: vs | .double _ :: vs => by
    simp only [finerV, List.map_cons, fv, finerV_map vs]

private theorem finerF_map : ∀ fs : List (String × List Val), finerF fs = fs.map fun f => (f.1, finerV f.2)
  | [] => rfl
  | (g, vs) :: fs => by simp only [finerF, List.map_cons, finerF_map fs]

mutual
private theorem finer_twice : ∀ m : Msg, finer (finer m) = finer m
  | .mk t fs => by simp only [finer, finerF_twice fs]
private theorem finerF_twice : ∀ fs : List (String × List Val), finerF (finerF fs) = finerF fs
  | [] => rfl
  | (g, vs) :: fs => by simp only [finerF, finerV_twice vs, finerF_twice fs]
private theorem finerV_twice : ∀ vs : List Val, finerV (finerV vs) = finerV vs
  | [] => rfl
  | .msg m :: vs => by simp only [finerV, finer_twice m, finerV_twice vs]
  | .enum e :: vs => by
    rw [finerV_map, finerV_map, List.map_cons, List.map_cons, ← finerV_map, ← finerV_map, finerV_twice vs, finerV_map]
    refine congrArg (· :: _) ?_
    simp only [fv]
    by_cases h : e = "TYPE_TIMESTAMP"
    · rw [ite_eq_left h, ite_eq_right (by decide)]
    · rw [ite_eq_right h, ite_eq_right h]
  | .int _ :: vs | .nat _ :: vs | .bool _ :: vs | .str _ :: vs | .bytes _ :: vs | .float _ :: vs | .double _ :: vs => by
    simp only [finerV, finerV_twice vs]
end

private theorem finer_blindColumn (ids : List Int) (m : Msg) : finer (blindColumn ids m) = finer m := by
  unfold blindColumn
  split
  · split
    · simp only [finer, finerF_map, List.map_map]
      refine congrArg _ (List.map_congr_left fun f _ => ?_)
      simp only [Function.comp]
      split
      · simp only [finerV_twice]
      · rfl
    · rfl
  · rfl

mutual
private theorem finer_unless (ids : List Int) : ∀ m : Msg, finer (mapUnless (fun _ => false) (blindColumn ids) m) = finer m
  | .mk t fs => by
    simp only [mapUnless, Bool.false_eq_true, ite_false, finer_blindColumn, finer, finer_unlessF ids fs]
private theorem finer_unlessF (ids : List Int) : ∀ fs : List (String × List Val), finerF (mapUnlessF (fun _ => false) (blindColumn ids) fs) = finerF fs
  | [] => rfl
  | (g, vs) :: fs => by simp only [mapUnlessF, finerF, finer_unlessV ids vs, finer_unlessF ids fs]
private theorem finer_unlessV (ids : List Int) : ∀ vs : List Val, finerV (mapUnlessV (fun _ => false) (blindColumn ids) vs) = finerV vs
  | [] => rfl
  | .msg m :: vs => by simp only [mapUnlessV, finerV, finer_unless ids m, finer_unlessV ids vs]
  | .enum e :: vs => by
    have h := finer_unlessV ids vs
    simp only [finerV_map] at h ⊢
    simp only [mapUnlessV, List.map_cons, h]
  | .int _ :: vs | .nat _ :: vs | .bool _ :: vs | .str _ :: vs | .bytes _ :: vs | .float _ :: vs | .double _ :: vs => by
    simp only [mapUnlessV, finerV, finer_unlessV ids vs]
end

private theorem finer_blinded (b : String → List Nat) (m : Msg) : finer (blinded b m) = finer m := by
  unfold blinded
  split
  · rfl
  · exact finer_unless _ m

mutual
private theorem calls_finer : ∀ m : Msg, callsOf (finer m) = (callsOf m).map finer
  | .mk t fs => by
    simp only [finer, callsOf, calls_finerF fs, List.map_append]
    refine congrArg (· ++ _) ?_
    split <;> simp [finer]
private theorem calls_finerF : ∀ fs : List (String × List Val), callsOfF (finerF fs) = (callsOfF fs).map finer
  | [] => rfl
  | (g, vs) :: fs => by simp only [finerF, callsOfF, calls_finerV vs, calls_finerF fs, List.map_append]
private theorem calls_finerV : ∀ vs : List Val, callsOfV (finerV vs) = (callsOfV vs).map finer
  | [] => rfl
  | .msg m :: vs => by simp only [finerV, callsOfV, calls_finer m, calls_finerV vs, List.map_append]
  | .enum e :: vs => by
    have h := calls_finerV vs
    simp only [finerV_map] at h ⊢
    simp only [List.map_cons, fv, callsOfV, h]
  | .int _ :: vs | .nat _ :: vs | .bool _ :: vs | .str _ :: vs | .bytes _ :: vs | .float _ :: vs | .double _ :: vs => by
    simp only [finerV, callsOfV, calls_finerV vs]
end

private theorem lookup_finer (f : String) : ∀ fs : List (String × List Val), (finerF fs).lookup f = (fs.lookup f).map (·.map fv)
  | [] => rfl
  | (g, vs) :: fs => by
    simp only [finerF, List.lookup_cons, lookup_finer f fs]
    split
    · simp [finerV_map]
    · rfl

private theorem get_finer (m : Msg) (f : String) : (finer m).get? f = (m.get? f).map (·.map fv) := by
  cases m; exact lookup_finer f _

private theorem oneMsg_finer (m : Msg) (f : String) : oneMsg (finer m) f = (oneMsg m f).map finer := by
  unfold oneMsg
  rw [get_finer]
  cases m.get? f with
  | none => rfl
  | some vs => cases vs with
    | nil => rfl
    | cons v vs => cases vs <;> cases v <;> rfl

private theorem nullLiteral_finer (m : Msg) : nullLiteral (finer m) = nullLiteral m := by
  unfold nullLiteral
  rw [oneMsg_finer]
  cases oneMsg m "value" with
  | none => rfl
  | some x =>
    simp only [Option.map_some, Option.bind_some, oneMsg_finer]
    cases oneMsg x "value" with
    | none => rfl
    | some y => cases y with
      | mk t fs => cases fs <;> rfl

private theorem type_finer (m : Msg) : (finer m).type = m.type := by cases m; rfl

private theorem calledName_finer (c : Msg) : calledName (finer c) = calledName c := by
  have key : ∀ x y : Msg, (match (finer x).get? "name", (finer y).get? "context_id" with
      | some [.str n], some [.int k] => some (n, k) | _, _ => none) =
      (match x.get? "name", y.get? "context_id" with | some [.str n], some [.int k] => some (n, k) | _, _ => none) := by
    intro x y
    rw [get_finer, get_finer]
    rcases x.get? "name" with _ | _ | ⟨v, _ | ⟨w, vs⟩⟩ <;> rcases y.get? "context_id" with _ | _ | ⟨v', _ | ⟨w', vs'⟩⟩ <;>
      first | rfl | (cases v <;> first | rfl | (cases v' <;> rfl)) | (cases v <;> rfl) | (cases v' <;> rfl)
  unfold calledName
  rw [type_finer]
  dsimp only [bind, Option.bind]
  simp only [oneMsg_finer]
  cases oneMsg c (if c.type = "googlesql.ResolvedTVFScanProto" then ("tvf", "function_call_signature") else ("function", "signature")).1 with
  | none => rfl
  | some x =>
    cases oneMsg c (if c.type = "googlesql.ResolvedTVFScanProto" then ("tvf", "function_call_signature") else ("function", "signature")).2 with
    | none => rfl
    | some y => exact key x y

private theorem fields_finer (m : Msg) : (finer m).fields = m.fields.map fun f => (f.1, f.2.map fv) := by
  cases m with
  | mk t fs => simp only [finer, Msg.fields, finerF_map, finerV_map]

private theorem passed_finer (a : Msg) : passedAsWritten (finer a) = passedAsWritten a := by
  unfold passedAsWritten
  rw [fields_finer]
  rcases a.fields with _ | ⟨⟨g, vs⟩, _ | ⟨f, fs⟩⟩
  · rfl
  · rcases vs with _ | ⟨v, _ | ⟨w, vs⟩⟩
    · rfl
    · cases v with
      | msg x =>
        simp only [List.map_cons, List.map_nil, fv, nullLiteral_finer, oneMsg_finer]
        cases oneMsg x "value" with
        | none => rfl
        | some y =>
          simp only [Option.map_some, Option.bind_some, oneMsg_finer]
          cases oneMsg y "type" with
          | none => rfl
          | some z =>
            simp only [Option.map_some, Option.bind_some, get_finer]
            rcases z.get? "type_kind" with _ | _ | ⟨u, _ | ⟨w, us⟩⟩
            · rfl
            · rfl
            · cases u with
              | enum e =>
                simp only [Option.map_some, List.map_cons, List.map_nil, fv]
                by_cases h : e = "TYPE_TIMESTAMP"
                · subst h; rfl
                · rw [ite_eq_right h]
              | _ => rfl
            · cases u <;> rfl
      | _ => rfl
    · cases v <;> rfl
  · rcases vs with _ | ⟨v, _ | ⟨w, vs⟩⟩ <;> first | rfl | (cases v <;> rfl)

private theorem literal_finer (e : Msg) : (match (finer e).fields with | [("resolved_literal_node", [.msg x])] => nullLiteral x | _ => false) =
    (match e.fields with | [("resolved_literal_node", [.msg x])] => nullLiteral x | _ => false) := by
  rw [fields_finer]
  rcases e.fields with _ | ⟨⟨g, vs⟩, _ | ⟨f, fs⟩⟩
  · rfl
  · by_cases hg : g = "resolved_literal_node"
    · subst hg
      rcases vs with _ | ⟨v, _ | ⟨w, vs⟩⟩
      · rfl
      · cases v <;> first | rfl | exact nullLiteral_finer _
      · cases v <;> rfl
    · simp [hg]
  · by_cases hg : g = "resolved_literal_node"
    · subst hg
      rcases vs with _ | ⟨v, _ | ⟨w, vs⟩⟩ <;> first | rfl | (cases v <;> rfl)
    · simp

private theorem cast_finer (F : Msg → Bool) (hF : ∀ x, F (finer x) = F x) (a : Msg) :
    (match (finer a).fields with | [("resolved_cast_node", [.msg x])] => F x | _ => false) =
      (match a.fields with | [("resolved_cast_node", [.msg x])] => F x | _ => false) := by
  rw [fields_finer]
  rcases a.fields with _ | ⟨⟨g, vs⟩, _ | ⟨f, fs⟩⟩
  · rfl
  · by_cases hg : g = "resolved_cast_node"
    · subst hg
      rcases vs with _ | ⟨v, _ | ⟨w, vs⟩⟩
      · rfl
      · cases v <;> first | rfl | exact hF _
      · cases v <;> rfl
    · simp [hg]
  · by_cases hg : g = "resolved_cast_node"
    · subst hg
      rcases vs with _ | ⟨v, _ | ⟨w, vs⟩⟩ <;> first | rfl | (cases v <;> rfl)
    · simp

private theorem givesNull_fv (v : Val) : givesNull (fv v) = givesNull v := by
  cases v with
  | msg a =>
    have h1 := literal_finer a
    have h2 := cast_finer (fun x => (oneMsg x "expr").any fun e => match e.fields with
      | [("resolved_literal_node", [.msg x])] => nullLiteral x
      | _ => false) (fun x => by
        rw [oneMsg_finer]
        cases oneMsg x "expr" with
        | none => rfl
        | some y => exact literal_finer y) a
    show (_ || _) = (_ || _)
    exact congr (congrArg or h1) h2
  | _ => rfl

private theorem passedAsWritten_finer (spelling : Spellings) (m : Msg) : PassedAsWritten spelling (finer m) ↔ PassedAsWritten spelling m := by
  unfold PassedAsWritten
  rw [calls_finer]
  constructor
  · intro h c hc n k hn i v hs hv
    obtain ⟨a, ha, hp⟩ := h (finer c) (List.mem_map.2 ⟨c, hc, rfl⟩) n k ((calledName_finer c).trans hn) i (fv v) ((givesNull_fv v).symm ▸ hs) (by
      rw [get_finer]
      cases hg : c.get? "argument_list" with
      | none => rw [hg] at hv; simp at hv
      | some vs => rw [hg] at hv; simp only [Option.getD_some] at hv; simp [hv])
    cases v with
    | msg b => cases ha; exact ⟨b, rfl, (passed_finer b).symm.trans hp⟩
    | _ => cases ha
  · intro h c' hc' n k hn i v' hs hv'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
    rw [get_finer] at hv'
    cases hg : c.get? "argument_list" with
    | none => rw [hg] at hv'; simp at hv'
    | some vs =>
      rw [hg] at hv'
      simp only [Option.map_some, Option.getD_some, List.getElem?_map] at hv'
      cases hvi : vs[i]? with
      | none => rw [hvi] at hv'; cases hv'
      | some v =>
        rw [hvi] at hv'; cases hv'
        obtain ⟨b, hb, hp⟩ := h c hc n k ((calledName_finer c).symm.trans hn) i v ((givesNull_fv v) ▸ hs) (by rw [hg]; exact hvi)
        subst hb
        exact ⟨finer b, rfl, (passed_finer b).trans hp⟩

/-- What the syntax tree adds to an answer stands beside its fields. -/
private theorem finer_withSyntaxOf {m x y : Msg} (h : finer x = finer y) : finer (withSyntaxOf m x) = finer (withSyntaxOf m y) := by
  cases x; cases y
  simp only [finer, finerF_map, Msg.mk.injEq] at h
  simp only [withSyntaxOf, Msg.type, Msg.fields, finer, finerF_map, List.map_append, h.1, h.2]

/-- **How the arguments were written does not depend on which columns have no value semantics.** -/
theorem passedAsWritten_blind {spelling : Spellings} {b : String → List Nat} {sql : String} {free : Bool} {m : Msg}
    (h : PassedAsWritten spelling (stated b sql free m)) : PassedAsWritten spelling (stated (fun _ => []) sql free m) := by
  refine (passedAsWritten_finer _ _).1 ?_
  have e : finer (stated (fun _ => []) sql free m) = finer (stated b sql free m) := by
    unfold stated
    split
    · exact finer_withSyntaxOf (by rw [finer_blinded, finer_blinded])
    · rfl
  exact e ▸ (passedAsWritten_finer _ _).2 h

end Flowtract.GoogleSql.Tree
