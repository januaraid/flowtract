import Flowtract.GoogleSql.Tree.Say.Read

/-!
# Flowtract.GoogleSql.Tree.Say.Fields — two messages with the same fields

What `Say` writes is compared field by field: a field is looked up by its name (`get`), so an optional field that is absent in one message and present in the other is seen. On this
rests that a part of an answer says one type, one column, one constant and one call.
-/

namespace Flowtract.GoogleSql.Tree.Say

open Flowtract.Proto (Msg Val)

/-- 意味: 項目の並び `fs` の、名前が `g` の最初の項目の値の並び。 -/
def get (g : String) (fs : List (String × List Val)) : Option (List Val) := (fs.find? (·.1 = g)).map (·.2)

def optV (o : Option Msg) : Option (List Val) := o.map fun m => [.msg m]
def manyV (ms : List Msg) : Option (List Val) := if ms = [] then none else some (ms.map .msg)
def numbersV (ns : List Nat) : Option (List Val) := if ns = [] then none else some (ns.map fun (n : Nat) => .int n)
def flagV (b : Bool) : Option (List Val) := if b then some [.bool true] else none
def textV (s : String) : Option (List Val) := if s = "" then none else some [.str s]
def numberV (i : Int) : Option (List Val) := if i = 0 then none else some [.int i]

variable {g f : String} {r : List (String × List Val)}

theorem get_nil : get g [] = none := rfl
theorem get_cons {x : String × List Val} : get g (x :: r) = if x.1 = g then some x.2 else get g r := by
  unfold get; rw [List.find?_cons]; split <;> rename_i h
  · simp only [decide_eq_true_eq] at h; simp [h]
  · simp only [decide_eq_false_iff_not] at h; simp [h]
theorem get_one {m : Msg} : get g (one f m ++ r) = if f = g then some [.msg m] else get g r := get_cons
theorem get_str {s : String} : get g (str f s ++ r) = if f = g then some [.str s] else get g r := get_cons
theorem get_int {s : Int} : get g (int f s ++ r) = if f = g then some [.int s] else get g r := get_cons
theorem get_name {s : String} : get g (name f s ++ r) = if f = g then some [.enum s] else get g r := get_cons
theorem get_opt {o : Option Msg} : get g (opt f o ++ r) = if f = g then (optV o).or (get g r) else get g r := by
  cases o <;> simp [opt, optV, get_cons]
theorem get_many {ms : List Msg} : get g (many f ms ++ r) = if f = g then (manyV ms).or (get g r) else get g r := by
  cases ms <;> simp [many, manyV, get_cons]
theorem get_numbers {ns : List Nat} : get g (numbers f ns ++ r) = if f = g then (numbersV ns).or (get g r) else get g r := by
  cases ns <;> simp [numbers, numbersV, get_cons]
theorem get_flag {b : Bool} : get g (flag f b ++ r) = if f = g then (flagV b).or (get g r) else get g r := by
  cases b <;> simp [flag, flagV, get_cons]
theorem get_text {s : String} : get g (text f s ++ r) = if f = g then (textV s).or (get g r) else get g r := by
  unfold text textV; split <;> simp [get_cons]
theorem get_number {i : Int} : get g (number f i ++ r) = if f = g then (numberV i).or (get g r) else get g r := by
  unfold number numberV; split <;> simp [get_cons]

theorem optV_inj {a b : Option Msg} : optV a = optV b ↔ a = b := by cases a <;> cases b <;> simp [optV]
theorem manyV_inj {a b : List Msg} : manyV a = manyV b ↔ a = b := by
  have : ∀ {a b : List Msg}, a.map Val.msg = b.map Val.msg ↔ a = b := fun {a b} => List.map_inj_right fun _ _ h => by cases h; rfl
  cases a <;> cases b <;> simp [manyV, this]
theorem numbersV_inj {a b : List Nat} : numbersV a = numbersV b ↔ a = b := by
  have : ∀ {a b : List Nat}, (a.map fun (n : Nat) => Val.int n) = (b.map fun (n : Nat) => Val.int n) ↔ a = b := fun {a b} => List.map_inj_right fun _ _ h => by
    exact Int.ofNat.inj (Val.int.inj h)
  have hc : ∀ {a b : Nat}, (a : Int) = b ↔ a = b := by omega
  cases a <;> cases b <;> simp [numbersV, this, hc]
theorem flagV_inj {a b : Bool} : flagV a = flagV b ↔ a = b := by cases a <;> cases b <;> simp [flagV]
theorem textV_inj {a b : String} : textV a = textV b ↔ a = b := by
  unfold textV; split <;> split <;> simp_all [eq_comm]
theorem numberV_inj {a b : Int} : numberV a = numberV b ↔ a = b := by
  unfold numberV; split <;> split <;> simp_all [eq_comm]

theorem some_msg {a b : Msg} : some [Val.msg a] = some [Val.msg b] ↔ a = b := by simp
theorem some_str {a b : String} : some [Val.str a] = some [Val.str b] ↔ a = b := by simp
theorem some_int {a b : Int} : some [Val.int a] = some [Val.int b] ↔ a = b := by simp
theorem some_enum {a b : String} : some [Val.enum a] = some [Val.enum b] ↔ a = b := by simp

/-- Two messages that are equal have every field in common. -/
theorem node_get {t t' : String} {fs fs' : List (String × List Val)} (h : node t fs = node t' fs') (g : String) : get g (fs ++ []) = get g (fs' ++ []) := by
  unfold node at h; cases h' : (Msg.mk.inj h).2; rfl

theorem any_inj {t n n' : String} {m m' : Msg} : any t n m = any t n' m' ↔ n = n' ∧ m = m' := by simp [any, node]

/-- `h` says that two messages written with `node` are equal; the values of the named fields are. -/
macro "field " h:term:max g:str : term => `(by
  have := node_get $h $g
  simpa only [List.append_assoc, get_nil, get_cons, get_one, get_str, get_int, get_name, get_opt, get_many, get_numbers, get_flag, get_text, get_number, reduceIte, String.reduceEq, Option.or_none,
    optV_inj, manyV_inj, numbersV_inj, flagV_inj, textV_inj, numberV_inj, some_msg, some_str, some_int, some_enum] using this)

/-- `h` says that two messages written with `node` are equal, but only one of them has the named field, or it has another value there. -/
macro "apart " h:term:max g:str : tactic => `(tactic| (
  have := node_get $h $g
  simp only [List.append_assoc, List.cons_append, List.nil_append, get_nil, get_cons, get_one, get_str, get_int, get_name, get_opt, get_many, get_flag, get_text, get_number, reduceIte, String.reduceEq,
    Option.or_none, Option.some.injEq, List.cons.injEq, and_true, reduceCtorEq] at this))

/-- One thing is said by a message. -/
def Inj {α : Type} (say : α → Msg) : Prop := ∀ a b, say a = say b → a = b

theorem map_inj {α : Type} {say : α → Msg} (h : Inj say) {a b : List α} (e : a.map say = b.map say) : a = b := (List.map_inj_right fun x y => h x y).1 e
theorem omap_inj {α : Type} {say : α → Msg} (h : Inj say) {a b : Option α} (e : a.map say = b.map say) : a = b := by
  cases a <;> cases b <;> simp at e ⊢
  exact h _ _ e

/-! ## Types, columns, constants -/

mutual
theorem ty_inj : ∀ a b : Ty, ty a = ty b → a = b
  | .simple s, b, h => by
    cases b <;> simp only [ty] at h
    · have := field h "type_kind"; simp at this; rw [this]
    · apart h "array_type"
    · apart h "range_type"
    · apart h "struct_type"
    · apart h "enum_type"
  | .array a, b, h => by
    cases b <;> simp only [ty] at h
    case array b => rw [ty_inj a b (field (field h "array_type") "element_type")]
    all_goals apart h "array_type"
  | .range a, b, h => by
    cases b <;> simp only [ty] at h
    case range b => rw [ty_inj a b (field (field h "range_type") "element_type")]
    all_goals apart h "range_type"
  | .struct a, b, h => by
    cases b <;> simp only [ty] at h
    case struct b => rw [tyFields_inj a b (field (field h "struct_type") "field")]
    all_goals apart h "struct_type"
  | .enum n f, b, h => by
    cases b <;> simp only [ty] at h
    case enum n' f' => rw [show n = n' from field (field h "enum_type") "enum_name", show f = f' from field (field h "enum_type") "enum_file_name"]
    all_goals apart h "enum_type"
theorem tyFields_inj : ∀ a b : List (String × Ty), tyFields a = tyFields b → a = b
  | [], b, h => by cases b <;> simp [tyFields] at h ⊢
  | (n, t) :: as, [], h => by simp [tyFields] at h
  | (n, t) :: as, (n', t') :: bs, h => by
    simp only [tyFields, List.cons.injEq] at h
    rw [show n = n' from field h.1 "field_name", ty_inj t t' (field h.1 "field_type"), tyFields_inj as bs h.2]
end

theorem col_inj : Inj col := fun a b h => by
  obtain ⟨i, t, n, y⟩ := a; obtain ⟨i', t', n', y'⟩ := b
  have h1 := field h "column_id"
  rw [show i = i' from Int.ofNat.inj h1, show t = t' from field h "table_name", show n = n' from field h "name", ty_inj y y' (field h "type")]

theorem exprOf_inj : Inj exprOf := fun a b h => ty_inj a b (field h "type")

theorem colRef_inj {c c' : Col} {b b' : Bool} (h : colRef c b = colRef c' b') : c = c' ∧ b = b' := ⟨col_inj _ _ (field h "column"), field h "is_correlated"⟩
theorem key_inj : Inj key := fun _ _ h => (colRef_inj h).1
theorem batch_inj : Inj batch := fun _ _ h => map_inj key_inj (field h "column_list")

/-- The fields of a value the reader gives a kind of their own; every other one is kept as it was written (`Encoded`). -/
def valueFields : List String :=
  ["int64_value", "bool_value", "double_value", "string_value", "date_value", "enum_value", "array_value", "struct_value", "json_value", "range_value"]

mutual
/-- 意味: 解析器の書き方のまま残した値（`Encoded`）の項目が、読み取りが別の種類にするものでないこと。値の中の値についても。 -/
def _root_.Flowtract.GoogleSql.Tree.Lit.Written : Lit → Prop
  | .encoded e => e.field ∉ valueFields
  | .array ls | .struct ls => LitsWritten ls
  | .range a b => a.Written ∧ b.Written
  | _ => True
def LitsWritten : List Lit → Prop
  | [] => True
  | l :: ls => l.Written ∧ LitsWritten ls
end

mutual
theorem lit_inj (a b : Lit) (ha : a.Written) (hb : b.Written) (h : lit a = lit b) : a = b := by
  cases a <;> cases b <;> simp only [lit, node, int, str, one, Msg.mk.injEq, List.cons.injEq, Prod.mk.injEq, String.reduceEq, false_and, and_false, and_true, true_and, reduceCtorEq, Val.int.injEq,
    Val.bool.injEq, Val.double.injEq, Val.str.injEq, Val.msg.injEq] at h
  case null.null => rfl
  case bool.bool | int.int | double.double | string.string | date.date | json.json | enum.enum => rw [h]
  case encoded.encoded e e' => obtain ⟨f, v⟩ := e; obtain ⟨f', v'⟩ := e'; obtain ⟨rfl, rfl⟩ := h; rfl
  case range.range a b a' b' =>
    have h : node "ValueProto.Range" (one "start" (lit a) ++ one "end" (lit b)) = node "ValueProto.Range" (one "start" (lit a') ++ one "end" (lit b')) := by
      simpa only [node, one, Msg.mk.injEq, true_and] using h
    rw [lit_inj a a' ha.1 hb.1 (field h "start"), lit_inj b b' ha.2 hb.2 (field h "end")]
  case array.array a b =>
    have h : node "ValueProto.Array" (many "element" (lits a)) = node "ValueProto.Array" (many "element" (lits b)) := by simpa only [node, Msg.mk.injEq, true_and] using h
    rw [lits_inj a b ha hb (field h "element")]
  case struct.struct a b =>
    have h : node "ValueProto.Struct" (many "field" (lits a)) = node "ValueProto.Struct" (many "field" (lits b)) := by simpa only [node, Msg.mk.injEq, true_and] using h
    rw [lits_inj a b ha hb (field h "field")]
  all_goals first
    | exact absurd h.1 (fun e => ha (e ▸ by decide))
    | exact absurd h.1.symm (fun e => hb (e ▸ by decide))
theorem lits_inj (a b : List Lit) (ha : LitsWritten a) (hb : LitsWritten b) (h : lits a = lits b) : a = b := by
  match a, b with
  | [], [] => rfl
  | [], _ :: _ | _ :: _, [] => simp [lits] at h
  | a :: as, b :: bs =>
    simp only [lits, List.cons.injEq] at h
    rw [lit_inj a b ha.1 hb.1 h.1, lits_inj as bs ha.2 hb.2 h.2]
end

theorem literal_inj {t t' : Ty} {l l' : Lit} {e e' : Bool} {f f' : Int} (hl : l.Written) (hl' : l'.Written) (h : literal t l e f = literal t' l' e' f') : t = t' ∧ l = l' ∧ e = e' ∧ f = f' :=
  ⟨exprOf_inj _ _ (field h "parent"), lit_inj _ _ hl hl' (field (field h "value") "value"), field h "has_explicit_type", field h "float_literal_id"⟩

/-! ## Signatures and calls -/

theorem kept_inj : Inj Kept.msg := fun ⟨_⟩ ⟨_⟩ h => by cases h; rfl

theorem sigArg_inj : Inj sigArg := fun a b h => by
  obtain ⟨k, t, c, o⟩ := a; obtain ⟨k', t', c', o'⟩ := b
  rw [show k = k' from field h "kind", show c = c' from field h "num_occurrences", omap_inj ty_inj (show t.map ty = t'.map ty from field h "type"),
    omap_inj kept_inj (show o.map (·.msg) = o'.map (·.msg) from field h "options")]

theorem sig_inj : Inj sig := fun a b h => by
  obtain ⟨as, r, c, o⟩ := a; obtain ⟨as', r', c', o'⟩ := b
  rw [show c = c' from field h "context_id", map_inj sigArg_inj (show as.map sigArg = as'.map sigArg from field h "argument"), sigArg_inj r r' (field h "return_type"),
    omap_inj kept_inj (show o.map (·.msg) = o'.map (·.msg) from field h "options")]

theorem call_inj {f f' : Fn} {t t' : Ty} {as as' : List Msg} (h : call f t as = call f' t' as') : f = f' ∧ t = t' ∧ as = as' := by
  obtain ⟨n, s, b⟩ := f; obtain ⟨n', s', b'⟩ := f'
  have h1 := field h "error_mode"
  have hb : b = b' := by cases b <;> cases b' <;> simp at h1 ⊢
  rw [show n = n' from field (field h "function") "name", sig_inj s s' (field h "signature"), hb]
  exact ⟨rfl, exprOf_inj _ _ (field h "parent"), field h "argument_list"⟩

theorem nonScalar_inj {f f' : Fn} {t t' : Ty} {as as' : List Msg} {d d' : Bool} {n n' : String} (h : nonScalar f t as d n = nonScalar f' t' as' d' n') :
    (f = f' ∧ t = t' ∧ as = as') ∧ d = d' ∧ n = n' :=
  ⟨call_inj (field h "parent"), field h "distinct", field h "null_handling_modifier"⟩

theorem order_inj : Inj order := fun a b h => by
  obtain ⟨c, o, d, n⟩ := a; obtain ⟨c', o', d', n'⟩ := b
  obtain ⟨rfl, rfl⟩ := colRef_inj (field h "column_ref")
  rw [show d = d' from field h "is_descending", show n = n' from field h "null_order"]

theorem computedOf_inj {c c' : Col} {e e' : Msg} (h : computedOf c e = computedOf c' e') : c = c' ∧ e = e' := ⟨col_inj _ _ (field h "column"), field h "expr"⟩
theorem computedCallOf_inj {c c' : Col} {e e' : Msg} (h : computedCallOf c e = computedCallOf c' e') : c = c' ∧ e = e' := computedOf_inj (any_inj.1 (any_inj.1 h).2).2
theorem nonScalarExpr_inj {k k' : String} {m m' : Msg} (h : nonScalarExpr k m = nonScalarExpr k' m') : k = k' ∧ m = m' := any_inj.1 (any_inj.1 (any_inj.1 h).2).2

/-! ## Scans: the common part -/

/-- 意味: 走査に共通の部分の注記が、1 つまでで、空の文字列でないこと。集合演算と `WITH` の注記は、別に述べる。 -/
def _root_.Flowtract.GoogleSql.Tree.Head.Written (h : Head) : Prop := h.notes = [] ∨ ∃ s, s ≠ "" ∧ h.notes = [s]

theorem headOf_inj {a b : Head} (ha : a.Written) (hb : b.Written) (h : headOf a = headOf b) : a = b := by
  obtain ⟨c, o, n⟩ := a; obtain ⟨c', o', n'⟩ := b
  have h1 : n.headD "" = n'.headD "" := field h "node_source"
  rw [map_inj col_inj (show c.map col = c'.map col from field h "column_list"), show o = o' from field h "is_ordered"]
  rcases ha with rfl | ⟨s, hs, rfl⟩ <;> rcases hb with rfl | ⟨s', hs', rfl⟩ <;> simp_all

theorem outColumn_inj : Inj outColumn := fun a b h => by
  obtain ⟨n, t⟩ := a; obtain ⟨n', t'⟩ := b
  rw [show n = n' from field h "name", ty_inj t t' (field h "type")]

mutual
theorem grouping_inj (a b : GroupingSet) (h : grouping a = grouping b) : a = b := by
  cases a <;> cases b <;> simp only [grouping, any_inj, String.reduceEq, false_and, true_and] at h
  case set.set a b => rw [map_inj key_inj (show a.map key = b.map key from field h "group_by_column_list")]
  case rollup.rollup a b => rw [map_inj batch_inj (show a.map batch = b.map batch from field h "rollup_column_list")]
  case cube.cube a b => rw [map_inj batch_inj (show a.map batch = b.map batch from field h "cube_column_list")]
  case list.list a b => rw [groupings_inj a b (field h "elem_list")]
  case product.product a b => rw [groupings_inj a b (field h "input_list")]
theorem groupings_inj (a b : List GroupingSet) (h : groupings a = groupings b) : a = b := by
  match a, b with
  | [], [] => rfl
  | [], _ :: _ | _ :: _, [] => simp [groupings] at h
  | a :: as, b :: bs =>
    simp only [groupings, List.cons.injEq] at h
    rw [grouping_inj a b h.1, groupings_inj as bs h.2]
end

end Flowtract.GoogleSql.Tree.Say
