import Flowtract.Adapter.Written
import Flowtract.Translate.Contracts
import Flowtract.Translate.Scripts

/-!
# Flowtract.Translate.ContractsWritten — different declarations of contracts are never written as the same document

The identification of the contracts is the SHA-256 of the written document (`contractsJson`). Here: equal documents mean equal declarations, for all
declarations and not for an example.
-/

namespace Flowtract.Translate

open Flowtract.Adapter (Json)
open Flowtract.GoogleSql.Core (SqlType Form Gives OutsideEffect Scope Same Fixed)

mutual
private theorem type_counts : ∀ t : SqlType, Json.Counts (typeJson t)
  | .array t => by simp only [typeJson, Json.Counts, Json.CountsFields, true_and, and_true]; exact type_counts t
  | .struct fs => by simp only [typeJson, Json.Counts, Json.CountsFields, true_and, and_true]; exact fields_counts fs
  | .bool | .int64 | .float64 | .string | .date | .timestamp | .json | .numeric | .bignumeric | .bytes | .time | .datetime | .interval | .geography
  | .range _ => by simp [typeJson, Json.Counts, Json.CountsFields]
private theorem fields_counts : ∀ fs : List (String × SqlType), Json.CountsItems (fieldsJson fs)
  | [] => trivial
  | (n, t) :: fs => by
    simp only [fieldsJson, Json.Counts, Json.CountsItems, Json.CountsFields, true_and, and_true]
    exact ⟨type_counts t, fields_counts fs⟩
end

mutual
private theorem type_inj : ∀ a b : SqlType, typeJson a = typeJson b → a = b
  | .array a, b, h => by
    cases b with
    | array b => simp only [typeJson, Json.obj.injEq, List.cons.injEq, Prod.mk.injEq, true_and, and_true] at h; rw [type_inj a b h]
    | range r => cases r <;> simp [typeJson] at h
    | _ => simp [typeJson] at h
  | .struct a, b, h => by
    cases b with
    | struct b => simp only [typeJson, Json.obj.injEq, List.cons.injEq, Prod.mk.injEq, true_and, and_true, Json.arr.injEq] at h; rw [fields_inj a b h]
    | range r => cases r <;> simp [typeJson] at h
    | _ => simp [typeJson] at h
  | .range r, b, h => by
    cases b with
    | range q => cases r <;> cases q <;> first | rfl | (simp only [typeJson, Json.obj.injEq, List.cons.injEq, Prod.mk.injEq, true_and, and_true, Json.str.injEq] at h; exact absurd h (by decide))
    | array _ | struct _ => cases r <;> simp [typeJson] at h
    | _ => cases r <;> (simp only [typeJson, Json.obj.injEq, List.cons.injEq, Prod.mk.injEq, true_and, and_true, Json.str.injEq] at h; exact absurd h (by decide))
  | .bool, b, h | .int64, b, h | .float64, b, h | .string, b, h | .date, b, h | .timestamp, b, h | .json, b, h | .numeric, b, h | .bignumeric, b, h
  | .bytes, b, h | .time, b, h | .datetime, b, h | .interval, b, h | .geography, b, h => by
    cases b with
    | range q => cases q <;> (simp only [typeJson, Json.obj.injEq, List.cons.injEq, Prod.mk.injEq, true_and, and_true, Json.str.injEq] at h; exact absurd h (by decide))
    | array _ | struct _ => simp [typeJson] at h
    | _ => first | rfl | (simp only [typeJson, Json.obj.injEq, List.cons.injEq, Prod.mk.injEq, true_and, and_true, Json.str.injEq] at h; exact absurd h (by decide))
private theorem fields_inj : ∀ a b : List (String × SqlType), fieldsJson a = fieldsJson b → a = b
  | [], [], _ => rfl
  | [], (_, _) :: _, h => by simp [fieldsJson] at h
  | (_, _) :: _, [], h => by simp [fieldsJson] at h
  | (n, t) :: a, (m, u) :: b, h => by
    simp only [fieldsJson, List.cons.injEq, Json.obj.injEq, Prod.mk.injEq, true_and, and_true, Json.str.injEq] at h
    rw [h.1.1, type_inj t u h.1.2, fields_inj a b h.2]
end

private theorem map_inj {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b) {l m : List α} (h : l.map f = m.map f) : l = m :=
  (List.map_inj_right hf).1 h

private theorem nat_inj {a b : Nat} (h : (Json.num (toString a)) = .num (toString b)) : a = b :=
  Nat.repr_injective (by simpa [Nat.toString_eq_repr] using h)

private theorem str_inj {a b : String} (h : Json.str a = .str b) : a = b := by simpa using h

private theorem flatten_inj {α : Type} : ∀ {a b : List (List α)}, a.flatten = b.flatten → a.map List.length = b.map List.length → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp at h
  | x :: a, y :: b, h1, h2 => by
    simp only [List.map_cons, List.cons.injEq] at h2
    obtain ⟨h3, h4⟩ := List.append_inj (by simpa using h1) h2.1
    rw [h3, flatten_inj h4 h2.2]

private theorem items_counts {α : Type} {f : α → Json} (h : ∀ a, Json.Counts (f a)) : ∀ l : List α, Json.CountsItems (l.map f)
  | [] => trivial
  | a :: l => ⟨h a, items_counts h l⟩

private theorem fields_append : ∀ {a b : List (String × Json)}, Json.CountsFields a → Json.CountsFields b → Json.CountsFields (a ++ b)
  | [], _, _, hb => hb
  | _ :: _, _, ha, hb => ⟨ha.1, fields_append ha.2 hb⟩

/-- The six members that write a form. -/
private def formMembers (f : Form) : Json × Json × Json × Json :=
  (.str (formName f), .arr ((match f with | .tables is _ => is.flatten | f => f.input).map typeJson),
    (match f with | .tables is _ => .arr (is.map fun t => .num (toString t.length)) | _ => .null),
    namedJson (match f with | .rowwise _ o | .table _ o | .tables _ o => o | f => f.output.map ("", ·)))

private theorem form_inj {a b : Form} (h : formMembers a = formMembers b) : a = b := by
  simp only [formMembers, Prod.mk.injEq, namedJson, Json.arr.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h2 := map_inj type_inj h2
  have h4 := fields_inj _ _ h4
  have tables {is js : List (List SqlType)} (h : Json.arr (is.map fun t => .num (toString t.length)) = .arr (js.map fun t => .num (toString t.length))) :
      is.map List.length = js.map List.length := by
    refine map_inj (f := fun n : Nat => Json.num (toString n)) (fun _ _ => nat_inj) ?_
    rw [List.map_map, List.map_map]
    exact Json.arr.inj h
  cases a <;> cases b <;> first
    | (simp only [formName, Json.str.injEq] at h1; exact absurd h1 (by decide))
    | (have h3 := tables h3
       dsimp only at h2 h4
       rw [flatten_inj h2 h3, h4])
    | simp_all [Form.input, Form.output]

private def sameJson : Option Same → Json
  | none => .null
  | some s => .obj [("scope", .str (match s.scope with | .statement => "statement" | .run => "run" | .apart n => "run, apart from the later reading of " ++ n)),
      ("columns", (s.columns.map fun l => .arr (l.map fun n => .num (toString n))).getD .null)]

private theorem scope_text {n : String} : "run, apart from the later reading of " ++ n ≠ "statement" ∧ "run, apart from the later reading of " ++ n ≠ "run" := by
  constructor <;> intro h <;> have := congrArg String.toList h <;> simp [String.toList_append] at this

private theorem same_inj {a b : Option Same} (h : sameJson a = sameJson b) : a = b := by
  cases a with
  | none => cases b <;> simp [sameJson] at h ⊢
  | some a => cases b with
    | none => simp [sameJson] at h
    | some b =>
      obtain ⟨s, c⟩ := a
      obtain ⟨t, d⟩ := b
      simp only [sameJson, Json.obj.injEq, List.cons.injEq, Prod.mk.injEq, true_and, and_true, Json.str.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have hs : s = t := by
        cases s <;> cases t <;> first
          | rfl
          | exact absurd h1 (by decide)
          | exact absurd h1 scope_text.1
          | exact absurd h1 scope_text.2
          | exact absurd h1.symm scope_text.1
          | exact absurd h1.symm scope_text.2
          | (dsimp only at h1; rw [String.append_right_inj] at h1; rw [h1])
      have hc : c = d := by
        cases c <;> cases d <;> simp only [Option.map_none, Option.map_some, Option.getD_none, Option.getD_some, Json.arr.injEq, reduceCtorEq] at h2
        · rfl
        · rw [map_inj (fun _ _ => nat_inj) h2]
      rw [hs, hc]

private theorem effect_inj {a b : Option OutsideEffect} (h : effectJson a = effectJson b) : a = b := by
  cases a with
  | none => cases b <;> simp [effectJson] at h ⊢
  | some a => cases b with
    | none => simp [effectJson] at h
    | some b =>
      obtain ⟨s, r, g, n⟩ := a
      obtain ⟨t, q, k, m⟩ := b
      simp only [effectJson, Json.obj.injEq, List.cons.injEq, Prod.mk.injEq, true_and, and_true, Json.str.injEq, Json.arr.injEq, Json.bool.injEq] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      have hg : g = k := by
        cases g <;> cases k <;> simp only [Gives.table?, Gives.makes, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some, reduceCtorEq, Json.str.injEq] at h3 h4 h5 <;>
          first | rfl | rw [h3] | rw [nat_inj h5]
      rw [h1, map_inj (fun _ _ => str_inj) h2, hg, map_inj (fun a b h => by simpa [Prod.ext_iff] using h) h6]

private theorem fixed_inj (a b : Fixed) (h : fixedJson a = fixedJson b) : a = b := by
  obtain ⟨i, f, v⟩ := a
  obtain ⟨j, g, w⟩ := b
  simp only [fixedJson, Json.obj.injEq, List.cons.injEq, Prod.mk.injEq, true_and, and_true, Json.str.injEq] at h
  obtain ⟨h1, rfl, h3⟩ := h
  cases nat_inj h1
  cases v <;> cases w <;> simp only [reduceCtorEq, Json.bool.injEq, Json.str.injEq, Json.obj.injEq, List.cons.injEq, Prod.mk.injEq, true_and, and_true] at h3
  · rw [h3]
  · have := nat_inj h3.1
    have h4 := decide_eq_decide.1 h3.2
    congr 2; omega
  · rw [h3]

/-- The members that are written only where there is something to say. -/
private theorem last_inj {a b : Option OutsideEffect} {m n : Bool}
    (h : (effectJson a ++ if m then [("made", Json.bool true)] else []) = effectJson b ++ if n then [("made", Json.bool true)] else []) : a = b ∧ m = n := by
  have : effectJson a = effectJson b ∧ m = n := by
    cases a <;> cases b <;> cases m <;> cases n <;> simp_all [effectJson]
  exact ⟨effect_inj this.1, this.2⟩

/-- 題名: 契約の宣言のデータは、書いた JSON の値が同じなら、宣言の並びの中の位置を除いて同じである

変数:
* `a`、`b` — 契約の宣言のデータ -/
theorem ContractDecl.toJson_injective {a b : ContractDecl} (h : a.toJson = b.toJson) : { a with index := b.index } = b := by
  obtain ⟨i, ⟨fn, model, variant⟩, form, inputs, placement, consts, options, ⟨min, max⟩, same, digest, effect, fixed, made⟩ := a
  obtain ⟨j, ⟨fn', model', variant'⟩, form', inputs', placement', consts', options', ⟨min', max'⟩, same', digest', effect', fixed', made'⟩ := b
  simp only [ContractDecl.toJson, List.cons_append, List.nil_append, Json.obj.injEq, List.cons.injEq, Prod.mk.injEq, true_and, and_true, Json.str.injEq, Json.arr.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h17, ⟨h12, h13⟩, h14, h15, h16⟩ := h
  have e2 : model = model' := by cases model <;> cases model' <;> simp_all
  have e4 : form = form' := form_inj (by simp only [formMembers, Prod.mk.injEq, Json.str.injEq, Json.arr.injEq]; exact ⟨h4, h5, h6, h9⟩)
  have e8 : placement = placement' := by
    cases placement with
    | none => cases placement' with
      | none => rfl
      | some p => cases p <;> simp at h8
    | some p => cases placement' with
      | none => cases p <;> simp at h8
      | some q => cases p <;> cases q <;> first | rfl | exact absurd h8 (by simp)
  have e13 : max = max' := by
    cases max <;> cases max' <;> simp only [optNat, reduceCtorEq] at h13
    · rfl
    · rw [nat_inj h13]
  have e14 : same = same' := same_inj (by cases same <;> cases same' <;> exact h14)
  obtain ⟨e16, e18⟩ := last_inj h16
  subst h1 e2 h3 e4 e8 e13 e14 h15 e16 e18
  rw [map_inj (fun _ _ => str_inj) h7, map_inj type_inj h10, map_inj (fun _ _ => str_inj) h11, nat_inj h12, map_inj fixed_inj h17]

private theorem fixed_counts (x : Fixed) : Json.Counts (fixedJson x) := by
  obtain ⟨i, f, v⟩ := x
  exact ⟨⟨i, rfl⟩, trivial, by cases v <;> first | trivial | exact ⟨⟨_, rfl⟩, trivial, trivial⟩, trivial⟩

private theorem decl_counts (c : ContractDecl) : Json.Counts c.toJson := by
  obtain ⟨i, ⟨fn, model, variant⟩, form, inputs, placement, consts, options, ⟨min, max⟩, same, digest, effect, fixed, made⟩ := c
  have num (n : Nat) : Json.Counts (.num (toString n)) := ⟨n, rfl⟩
  unfold ContractDecl.toJson
  refine fields_append (a := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _]) ⟨trivial, ?_, trivial, trivial, items_counts type_counts _, ?_, items_counts (f := Json.str) (fun _ => trivial) _, ?_, fields_counts _,
    items_counts type_counts _, items_counts (f := Json.str) (fun _ => trivial) _, items_counts fixed_counts _, ⟨num _, ?_, trivial⟩, ?_, trivial, trivial⟩ (fields_append ?_ (by cases made <;> trivial))
  · cases model <;> trivial
  · cases form <;> first | trivial | exact items_counts (fun _ => num _) _
  · cases placement with
    | none => trivial
    | some p => cases p <;> trivial
  · cases max with
    | none => trivial
    | some m => exact num m
  · cases same with
    | none => trivial
    | some s => cases s with
      | mk s l => cases l with
        | none => exact ⟨trivial, trivial, trivial⟩
        | some l => exact ⟨trivial, items_counts num _, trivial⟩
  · cases effect with
    | none => trivial
    | some e =>
      obtain ⟨s, r, g, n⟩ := e
      cases g <;> exact ⟨⟨trivial, items_counts (f := Json.str) (fun _ => trivial) _, by first | trivial | exact num _, trivial, by first | trivial | exact num _,
        items_counts (f := fun x : String × String => Json.obj [("table", .str x.1), ("column", .str x.2)]) (fun _ => ⟨trivial, trivial, trivial⟩) _, trivial⟩, trivial⟩

/-- 題名: 契約の宣言を書いた文書の文字列が同じなら、宣言のデータは、個数も順序も内容も同じである

宣言の並びの中の位置（`index`）は、文書に書かず、読むときに順番から付ける。そのため、位置は比べない。

変数:
* `cs`、`ds` — 契約の宣言のデータの並び -/
theorem contracts_text_injective {cs ds : List ContractDecl} (h : (contractsJson cs).render ++ "\n" = (contractsJson ds).render ++ "\n") :
    cs.map (fun c => { c with index := 0 }) = ds.map (fun c => { c with index := 0 }) := by
  have counts (l : List ContractDecl) : Json.Counts (contractsJson l) := ⟨trivial, items_counts decl_counts l, trivial⟩
  have h := Json.render_injective (counts cs) (counts ds) (String.append_left_inj _ |>.1 h)
  simp only [contractsJson, Json.obj.injEq, List.cons.injEq, Prod.mk.injEq, true_and, and_true, Json.arr.injEq] at h
  have go : ∀ {l m : List ContractDecl}, l.map (·.toJson) = m.map (·.toJson) → l.map (fun c => { c with index := 0 }) = m.map (fun c => { c with index := 0 }) := by
    intro l
    induction l with
    | nil => intro m h; cases m <;> simp at h ⊢
    | cons a l ih =>
      intro m h
      cases m with
      | nil => simp at h
      | cons b m =>
        simp only [List.map_cons, List.cons.injEq] at h ⊢
        exact ⟨by rw [← ContractDecl.toJson_injective h.1], ih h.2⟩
  exact go h

/-! ## The example contracts are contracts that are accepted -/

/-- 意味: 効果を述べる契約 `c` の処理を引数 `args` で呼ぶ文が、契約の関数の呼び出しに書き直せて、結果の行き先の引数も在ること。テーブルの列は、`inputs` と `ignores` の挙げるものとする。効果を述べない契約では、調べることが無い。 -/
def ContractDecl.callable (c : ContractDecl) (args : List String) : Bool := match c.served?, c.effect with
  | some s, some e =>
    let tables := (c.readParts e).map fun x => ({ table := x.1, columns := (x.2 ++ ignoredOf e x.1).map fun n => { name := n, type := .int64 } } : Schema.Table)
    (s.call "example" args) matches .ok _ && (unsaid? tables { target := "p.d.t" } c).isNone && (match e.gives with | .result i => i < args.length | _ => true)
  | _, _ => true

/-- 意味: 例の処理の引数。手続き `p.d.load(day, n)` は `n` に行の数を返し、`p.d.log()` には引数が無い。 -/
def exampleArguments (c : ContractDecl) : List String := if c.effect.any (·.statement == "p.d.load") then ["day", "n"] else []

-- No example is one that the conversion refuses for its form, with and without `same`
#guard (refusals exampleContracts).isEmpty && exampleContracts.all fun c => c.callable (exampleArguments c) && (c.effect.isNone || { c with same := some ⟨.run, none⟩ }.callable (exampleArguments c))
-- The check can fail: arguments behind the columns of a table that is read, and `same` over a table whose columns are not known
#guard (exampleContracts.filter (·.callee.fn == "p.d.after_load")).all fun c =>
  !{ c with form := .table [.int64, .date, .int64] [("id", .int64)] }.callable (exampleArguments c) && (unsaid? [] { target := "p.d.t" } { c with same := some ⟨.run, none⟩ }).isSome

end Flowtract.Translate
