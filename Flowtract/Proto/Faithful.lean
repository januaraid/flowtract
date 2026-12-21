import Flowtract.Proto.Decode
import Flowtract.Proto.WireSound

/-!
# Flowtract.Proto.Faithful — `decode` loses nothing of its input

The answer of the analyzer reaches the rules of `Flowtract.GoogleSql.Resolved.read` only as the tree
`Msg` that `decode` returns. This module proves, for the real `decode` and for every input,
that the tree carries everything the bytes carry.

## What is proved

1. **Soundness against a specification of the encoding** (`decode_encodes`). `Encodes ds type
   m b` is written without any reader: the bytes are records laid end to end (`Wire.IsFields`);
   every record has a field number that the type declares; per field, the elements carried by
   the records of its number carry the values of that field in `m`, one by one and in order
   (`ValEnc`: the wire value that `wireOfScalar` / `wireOfEnum` computes from the value, or,
   for a message field, a length-delimited value whose content is an encoding of the nested
   message); and `m` lists exactly the fields that have a value, in descriptor order. When
   `decode ds type b = .ok m`, then `Encodes ds type m b`. So every byte and every record of an
   accepted input is accounted for by a value of the answer: there is no branch that skips
   (an unknown field number, a wrong wire type, a value outside its type are refusals).
2. **Injectivity up to the freedoms of the wire format** (`decode_injective`). When two inputs
   are decoded to the same tree, they are `WireEquiv`: per field number — also numbers the type
   does not declare — the records carry the same elements in the same order, where two
   elements are the same when they are equal as wire values, or, for a message field, when
   their contents are again `WireEquiv` for the nested type. `WireEquiv` mentions neither
   `Val` nor `decode`. What may differ between equivalent inputs is exactly what protobuf
   defines as writings of one message: the length of varints, the relative order of records
   of different field numbers, and for a repeated field of numbers or enums the choice
   between one record per value and packed records.
3. **The equivalence is tight** (`WireEquiv.same_elements`, with `Wire.IsFields.unique` and
   `Unpacked.unique`): for every field number that is not a message field, equivalent inputs
   give, from the fields `Wire.parse` reads, exactly the same list of elements; a record list
   has one reading only.
4. **The tables the product uses qualify** (`Descriptors.ofFileDescriptorSet_wf`,
   `decode_faithful`): 1 and 2 need a table in which no message has two fields with the same
   number or name and no enum two values with the same name (`Descriptors.wf`; with two
   fields of one name the tree could not say which one occurred). Every table that
   `Descriptors.ofFileDescriptorSet` answers has this form — it checks it and refuses
   otherwise —, so a caller that obtained its table there needs no further check.

## What is not proved

* The round trip `decode ds m.type b = .ok m` for `encode ds m = .ok b` (that `decode` accepts
  what `encode` writes), and completeness of `decode` for `Encodes`. Not needed for "nothing
  is lost": the product decodes answers and never encodes one.
* That the bytes `encode` writes are what a protobuf library writes or accepts, and that
  `Encodes` is the encoding protobuf defines: `Encodes`, `Wire.IsFields` and `WireEquiv` are
  this specification's own statement of the wire format, written to be read; they are
  compared with the protobuf library on examples only (`Flowtract.Proto.Examples`).
* Anything about the descriptor set being the one of the module that wrote the bytes (the
  trust boundary stated in `Flowtract.Proto.Descriptor`), and that the reader of descriptor
  sets itself loses nothing of a descriptor set.
* What is refused beyond `Encodes` (a non-repeated field that occurs twice, a missing
  required field, two members of a oneof, nesting beyond the bound) is not part of the
  statements: they say what holds when `decode` answers.
-/

namespace Flowtract.Proto

open Wire

/-! ## Scalar values: the wire value is a function of the decoded value -/

theorem lt64 (v : UInt64) : v.toNat < 18446744073709551616 := by simpa using v.toNat_lt
theorem lt32 (v : UInt32) : v.toNat < 4294967296 := by simpa using v.toNat_lt

theorem int32OfVarint_inv {n : Nat} {i : Int} (h : int32OfVarint n = some i)
    (hn : n < 18446744073709551616) :
    (unsigned32? i).isSome = true ∧ unsigned64? i = some n := by
  unfold int32OfVarint at h
  split at h
  · injection h with h; subst h
    unfold unsigned32? unsigned64?
    constructor
    · split <;> (try split) <;> simp <;> omega
    · split <;> (try split) <;> simp <;> omega
  · split at h
    · injection h with h; subst h
      unfold unsigned32? unsigned64?
      constructor
      · split <;> (try split) <;> simp <;> omega
      · split <;> (try split) <;> simp <;> omega
    · cases h

theorem unsigned32?_unzigzag {n : Nat} (h : n < 4294967296) :
    (unsigned32? (unzigzag n)).isSome = true := by
  unfold unsigned32? unzigzag
  split <;> split <;> (try split) <;> simp <;> omega

theorem unsigned64?_unzigzag {n : Nat} (h : n < 18446744073709551616) :
    (unsigned64? (unzigzag n)).isSome = true := by
  unfold unsigned64? unzigzag
  split <;> split <;> (try split) <;> simp <;> omega

theorem scalarOfWire_inv {b : ByteArray} {s : Scalar} {w : Item} {v : Val}
    (h : scalarOfWire b s w = .ok v) : wireOfScalar s v = .ok (w.toVal b) := by
  cases s <;> cases w <;> (try (simp [scalarOfWire] at h; done))
  case double.fixed64 x =>
    simp only [scalarOfWire, Except.ok.injEq] at h; subst h
    simp [wireOfScalar]
  case float.fixed32 x =>
    simp only [scalarOfWire, Except.ok.injEq] at h; subst h
    simp [wireOfScalar]
  case int64.varint x =>
    simp only [scalarOfWire, Except.ok.injEq] at h; subst h
    simp [wireOfScalar, unsigned64?_signed64 _ (lt64 x)]
  case uint64.varint x =>
    simp only [scalarOfWire, Except.ok.injEq] at h; subst h
    simp [wireOfScalar, lt64 x]
  case int32.varint x =>
    simp only [scalarOfWire] at h
    cases hi : int32OfVarint x.toNat with
    | none => rw [hi] at h; cases h
    | some i =>
      rw [hi] at h
      simp only [Except.ok.injEq] at h; subst h
      obtain ⟨h1, h2⟩ := int32OfVarint_inv hi (lt64 x)
      cases h32 : unsigned32? i with
      | none => rw [h32] at h1; cases h1
      | some k => simp [wireOfScalar, h32, h2]
  case fixed64.fixed64 x =>
    simp only [scalarOfWire, Except.ok.injEq] at h; subst h
    simp [wireOfScalar, lt64 x]
  case fixed32.fixed32 x =>
    simp only [scalarOfWire, Except.ok.injEq] at h; subst h
    simp [wireOfScalar, lt32 x]
  case bool.varint x =>
    simp only [scalarOfWire] at h
    by_cases h0 : x.toNat = 0
    · simp only [h0, ite_true, Except.ok.injEq] at h; subst h
      have : x = 0 := UInt64.toNat.inj (by simpa using h0)
      subst this
      simp [wireOfScalar]
    · simp only [h0, ite_false] at h
      by_cases h1 : x.toNat = 1
      · simp only [h1, ite_true, Except.ok.injEq] at h; subst h
        have : x = 1 := UInt64.toNat.inj (by simpa using h1)
        subst this
        simp [wireOfScalar]
      · simp only [h1, ite_false] at h; cases h
  case string.span st en =>
    simp only [scalarOfWire] at h
    cases hs : String.fromUTF8? (b.extract st en) with
    | none => rw [hs] at h; cases h
    | some str =>
      rw [hs] at h
      simp only [Except.ok.injEq] at h; subst h
      unfold String.fromUTF8? at hs
      split at hs
      · injection hs with hs; subst hs
        simp [wireOfScalar]
      · cases hs
  case bytes.span st en =>
    simp only [scalarOfWire, Except.ok.injEq] at h; subst h
    simp [wireOfScalar]
  case uint32.varint x =>
    simp only [scalarOfWire] at h
    by_cases hx : x.toNat < 4294967296
    · simp only [hx, ite_true, Except.ok.injEq] at h; subst h
      have : x.toNat < 18446744073709551616 := lt64 x
      simp [wireOfScalar, hx]
    · simp only [hx, ite_false] at h; cases h
  case sfixed32.fixed32 x =>
    simp only [scalarOfWire, Except.ok.injEq] at h; subst h
    simp [wireOfScalar, unsigned32?_signed32 _ (lt32 x)]
  case sfixed64.fixed64 x =>
    simp only [scalarOfWire, Except.ok.injEq] at h; subst h
    simp [wireOfScalar, unsigned64?_signed64 _ (lt64 x)]
  case sint32.varint x =>
    simp only [scalarOfWire] at h
    by_cases hx : x.toNat < 4294967296
    · simp only [hx, ite_true, Except.ok.injEq] at h; subst h
      have h1 := unsigned32?_unzigzag hx
      cases h32 : unsigned32? (unzigzag x.toNat) with
      | none => rw [h32] at h1; cases h1
      | some k => simp [wireOfScalar, h32, zigzag_unzigzag]
    · simp only [hx, ite_false] at h; cases h
  case sint64.varint x =>
    simp only [scalarOfWire, Except.ok.injEq] at h; subst h
    have h1 := unsigned64?_unzigzag (lt64 x)
    cases h64 : unsigned64? (unzigzag x.toNat) with
    | none => rw [h64] at h1; cases h1
    | some k => simp [wireOfScalar, h64, zigzag_unzigzag]


/-! ## What a well-formed table gives -/

theorem wf_message {ds : Descriptors} (h : ds.wf = true) {i : Nat} {md : MsgDesc}
    (hm : ds.messages[i]? = some md) :
    Descriptor.firstDupNat (md.fields.toList.map (·.number)) = none ∧
      Descriptor.firstDup (md.fields.toList.map (·.name)) = none := by
  unfold Descriptors.wf at h
  simp only [Bool.and_eq_true, Array.all_eq_true_iff_forall_mem, Option.isNone_iff_eq_none] at h
  exact h.1 md (Array.mem_of_getElem? hm)

theorem wf_enum {ds : Descriptors} (h : ds.wf = true) {j : Nat} {ed : EnumDesc}
    (he : ds.enums[j]? = some ed) :
    Descriptor.firstDup (ed.values.toList.map (·.1)) = none := by
  unfold Descriptors.wf at h
  simp only [Bool.and_eq_true, Array.all_eq_true_iff_forall_mem, Option.isNone_iff_eq_none] at h
  exact h.2 ed (Array.mem_of_getElem? he)

theorem numbers_inj {md : MsgDesc}
    (hnd : Descriptor.firstDupNat (md.fields.toList.map (·.number)) = none)
    {i j : Nat} {fd fd' : FieldDesc} (hi : md.fields[i]? = some fd) (hj : md.fields[j]? = some fd')
    (e : fd.number = fd'.number) : i = j :=
  Descriptor.firstDupNat_none hnd i j fd.number (by simp [hi]) (by simp [hj, e])

theorem names_inj {md : MsgDesc}
    (hnd : Descriptor.firstDup (md.fields.toList.map (·.name)) = none)
    {i j : Nat} {fd fd' : FieldDesc} (hi : md.fields[i]? = some fd) (hj : md.fields[j]? = some fd')
    (e : fd.name = fd'.name) : i = j :=
  Descriptor.firstDup_none hnd i j fd.name (by simp [hi]) (by simp [hj, e])

theorem fieldByNumber?_some {md : MsgDesc} {k i : Nat} {fd : FieldDesc}
    (h : md.fieldByNumber? k = some (i, fd)) : md.fields[i]? = some fd ∧ fd.number = k := by
  unfold MsgDesc.fieldByNumber? at h
  cases hf : md.fields.findIdx? (·.number == k) with
  | none => rw [hf] at h; cases h
  | some i' =>
    rw [hf] at h
    dsimp only at h
    cases hg : md.fields[i']? with
    | none => rw [hg] at h; cases h
    | some fd' =>
      rw [hg] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      subst h1; subst h2
      refine ⟨hg, ?_⟩
      obtain ⟨hlt, hp, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hf
      have : md.fields[i'] = fd' := by
        have := Array.getElem?_eq_getElem hlt
        rw [hg] at this
        injection this with this
        exact this.symm
      rw [this] at hp
      simpa using hp

theorem name?_number? {ed : EnumDesc}
    (hnd : Descriptor.firstDup (ed.values.toList.map (·.1)) = none) {i : Int} {n : String}
    (h : ed.name? i = some n) : ed.number? n = some i := by
  unfold EnumDesc.name? at h
  cases hf : ed.values.find? (·.2 == i) with
  | none => rw [hf] at h; cases h
  | some x =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hx2 : x.2 = i := by simpa using Array.find?_some hf
    have hxm := Array.mem_of_find?_eq_some hf
    unfold EnumDesc.number?
    cases hg : ed.values.find? (·.1 == n) with
    | none =>
      rw [Array.find?_eq_none] at hg
      exact absurd (by simpa using h) (hg x hxm)
    | some y =>
      have hy1 : y.1 = n := by simpa using Array.find?_some hg
      have hym := Array.mem_of_find?_eq_some hg
      obtain ⟨a, ha⟩ := Array.getElem?_of_mem hxm
      obtain ⟨c, hc⟩ := Array.getElem?_of_mem hym
      have := Descriptor.firstDup_none hnd a c n (by simp [ha, h]) (by simp [hc, hy1])
      subst this
      rw [ha] at hc; injection hc with hc; subst hc
      simp [hx2]

theorem enumOfWire_inv {b : ByteArray} {ed : EnumDesc} {w : Item} {v : Val}
    (hnd : Descriptor.firstDup (ed.values.toList.map (·.1)) = none)
    (h : enumOfWire ed w = .ok v) : wireOfEnum ed v = .ok (w.toVal b) := by
  cases w with
  | varint x =>
    simp only [enumOfWire] at h
    cases hi : int32OfVarint x.toNat with
    | none => rw [hi] at h; cases h
    | some i =>
      rw [hi] at h
      dsimp only at h
      cases hn : ed.name? i with
      | none => rw [hn] at h; cases h
      | some n =>
        rw [hn] at h
        simp only [Except.ok.injEq] at h; subst h
        simp [wireOfEnum, name?_number? hnd hn, (int32OfVarint_inv hi (lt64 x)).2]
  | fixed64 x => simp [enumOfWire] at h
  | span st en => simp [enumOfWire] at h
  | fixed32 x => simp [enumOfWire] at h

/-! ## Two lists side by side -/

/-- 意味: 2 つの並びが同じ長さで、同じ位置の要素どうしがどれも関係 `R` にある。

例: `Aligned (· < ·) [1, 2] [5, 6]` は成り立つ。長さが違えば成り立たない。 -/
inductive Aligned {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Aligned R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → Aligned R as bs → Aligned R (a :: as) (b :: bs)

theorem Aligned.append {α β : Type} {R : α → β → Prop} {l1 l1' : List α} {l2 l2' : List β}
    (h : Aligned R l1 l2) (h' : Aligned R l1' l2') : Aligned R (l1 ++ l1') (l2 ++ l2') := by
  induction h with
  | nil => exact h'
  | cons r _ ih => exact Aligned.cons r ih

theorem Aligned.join {α β γ : Type} {P : α → β → Prop} {Q : α → γ → Prop} {S : β → γ → Prop}
    (hS : ∀ a b c, P a b → Q a c → S b c) {l : List α} {es : List β} {es' : List γ}
    (h : Aligned P l es) (h' : Aligned Q l es') : Aligned S es es' := by
  induction h generalizing es' with
  | nil => cases h'; exact Aligned.nil
  | cons r _ ih =>
    cases h' with
    | cons r' t' => exact Aligned.cons (hS _ _ _ r r') (ih t')

theorem Aligned.of_mapM {ε : Type} {Q : Val → WireVal → Prop} {b : ByteArray}
    {read : Item → Except ε Val} (hq : ∀ w v, read w = .ok v → Q v (w.toVal b)) :
    ∀ {ws : List Item} {vals : List Val}, ws.mapM read = .ok vals →
      Aligned Q vals (ws.map (Item.toVal b)) := by
  intro ws
  induction ws with
  | nil =>
    intro vals h
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact Aligned.nil
  | cons w ws ih =>
    intro vals h
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
    cases hr : read w with
    | error e => rw [hr] at h; cases h
    | ok v =>
      rw [hr] at h
      dsimp only at h
      cases hm : ws.mapM read with
      | error e => rw [hm] at h; cases h
      | ok vs =>
        rw [hm] at h
        simp only [Except.ok.injEq] at h
        subst h
        exact Aligned.cons (hq w v hr) (ih hm)

/-! ## The specification: which bytes are an encoding of a message -/

/-- 意味: 1 つのフィールド番号のレコードの読み方の種類。`plain`: レコード 1 つが要素 1 つ。
`packable wireType`: 繰り返しの数値・列挙のフィールドで、レコードは要素 1 つ（wire type
`wireType`）か、要素をタグなしで並べた packed 形式の長さ付きの値。`message index`: レコード 1 つが
表の `index` 番目の型の入れ子のメッセージ 1 つ。 -/
inductive Shape where
  | plain
  | packable (wireType : Nat)
  | message (index : Nat)

/-- 意味: フィールド `fd` のレコードの読み方の種類。 -/
def FieldDesc.shape (fd : FieldDesc) : Shape :=
  match fd.type with
  | .scalar s => if (fd.label == .repeated && s.packable) = true then .packable s.wireType else .plain
  | .enum _ => if (fd.label == .repeated && true) = true then .packable 0 else .plain
  | .message j => .message j
  | .group => .plain

/-- 意味: メッセージ型 `md` の、フィールド番号 `number` のレコードの読み方の種類。型が宣言して
いない番号は `plain`。 -/
def MsgDesc.shape (md : MsgDesc) (number : Nat) : Shape :=
  match md.fieldByNumber? number with
  | some (_, fd) => fd.shape
  | none => .plain

/-- 意味: packed にできるフィールドのレコードの並び `ws` を、要素の並び `es` に開いたもの。
wire type が要素のもの（`wt`）のレコードは要素 1 つ、長さ付きのレコードは、その中身に隙間なく
並んだ要素（どれも wire type `wt`）。順序は保つ。

例: `wt = 0` で、レコードが「可変長整数 3」「中身が `01 02` の長さ付きの値」のとき、要素は
可変長整数 3、1、2。 -/
inductive Unpacked (wt : Nat) : List WireVal → List WireVal → Prop
  | nil : Unpacked wt [] []
  | single {w : WireVal} {ws es : List WireVal} :
      w.wireType = wt → Unpacked wt ws es → Unpacked wt (w :: ws) (w :: es)
  | packed {p : ByteArray} {xs ws es : List WireVal} :
      IsBodies xs p.data.toList → (∀ x ∈ xs, x.wireType = wt) → Unpacked wt ws es →
      Unpacked wt (.bytes p :: ws) (xs ++ es)

/-- 意味: 1 つのフィールド番号のレコードの並び `ws` が運ぶ要素の並びが `es` である。packed に
できるフィールドでは `Unpacked`、それ以外ではレコードがそのまま要素。 -/
def Shape.elements : Shape → List WireVal → List WireVal → Prop
  | .packable wt, ws, es => Unpacked wt ws es
  | .plain, ws, es => es = ws
  | .message _, ws, es => es = ws

/-- 意味: フィールドの並び `fs` の中の、番号 `k` のレコードの値を、現れた順に並べたもの。 -/
def occurrences (fs : List (Nat × WireVal)) (k : Nat) : List WireVal :=
  fs.filterMap (fun f => if f.1 = k then some f.2 else none)

/-- 意味: フィールド `fd` の値 `v` を運ぶワイヤ上の要素が `e` である。数値・文字列・バイト列では
`e` は `wireOfScalar` が `v` から決める値、列挙では `wireOfEnum` が決める値、メッセージ型では `e` は
長さ付きの値で、その中身が入れ子のメッセージ `v` の符号化（`R`）である。グループには値が無い。 -/
def ValEnc (ds : Descriptors) (R : Nat → Msg → List UInt8 → Prop) (fd : FieldDesc) (v : Val)
    (e : WireVal) : Prop :=
  match fd.type with
  | .scalar s => wireOfScalar s v = .ok e
  | .enum j => ∃ ed, ds.enums[j]? = some ed ∧ wireOfEnum ed v = .ok e
  | .message j => ∃ sub p, v = .msg sub ∧ e = .bytes p ∧ R j sub p.data.toList
  | .group => False

/-- The entry of position `j` in the list of the fields that occurred: nothing for a field
without a value. -/
def MsgDesc.listedAt (md : MsgDesc) (g : Nat → List Val) (j : Nat) : Option (String × List Val) :=
  match md.fields[j]? with
  | some fd => if (g j).isEmpty then none else some (fd.name, g j)
  | none => none

/-- 意味: 記述の位置ごとの値の並び `g` から作る、メッセージのフィールドの並び。値が 1 つ以上ある
フィールドだけを、記述の順に、名前と値の並びの組で並べる。 -/
def MsgDesc.listed (md : MsgDesc) (g : Nat → List Val) : List (String × List Val) :=
  (List.range md.fields.size).filterMap (md.listedAt g)

/-- 意味: バイトの並び `bs` が、表の `i` 番目の型のメッセージ `m` の 1 つの符号化である（入れ子の
深さは `n` 未満）。すなわち、`bs` はあるフィールドの並び `fs` のレコードを隙間なく並べたもの
（`IsFields`）で、どのレコードの番号も型が宣言しており、型のどのフィールドについても、その番号の
レコードが運ぶ要素の並びが `m` のそのフィールドの値の並びを 1 つずつ運び（`ValEnc`）、`m` は値の
あるフィールドをちょうど記述の順に並べたものである。`bs` のどのバイトも、どのレコードも、`m` の
どれかの値に対応する。 -/
def EncodesN (ds : Descriptors) : Nat → Nat → Msg → List UInt8 → Prop
  | 0, _, _, _ => False
  | n + 1, i, m, bs =>
    ∃ md fs g, ds.messages[i]? = some md ∧ IsFields fs bs ∧
      (∀ f ∈ fs, md.fieldByNumber? f.1 ≠ none) ∧
      (∀ j fd, md.fields[j]? = some fd →
        ∃ es, (md.shape fd.number).elements (occurrences fs fd.number) es ∧
          Aligned (ValEnc ds (EncodesN ds n) fd) (g j) es) ∧
      m = .mk md.name (md.listed g)

/-- 意味: バイト列 `b` が、完全修飾名 `type` の型のメッセージ `m` の 1 つの符号化である。protobuf の
ワイヤ形式の、読み方によらない記述：`b` はレコードを隙間なく並べたもので、どのレコードも型が
宣言するフィールドのもので、フィールドごとに、レコードが運ぶ要素が `m` の値を順に運ぶ。入れ子の
メッセージも同じ。同じ `m` の符号化どうしで異なり得るのは、可変長整数の長さ、番号の異なる
レコードどうしの前後、繰り返しの数値フィールドを packed 形式で書くかどうか（とその分け方）
だけである（`Encodes.wireEquiv`）。

例: `optional int32 a = 1;` だけを持つ型 `T` について、バイト列 `08 05` も `08 85 00` も
`Msg.mk "T" [("a", [Val.int 5])]` の符号化。 -/
def Encodes (ds : Descriptors) (type : String) (m : Msg) (b : ByteArray) : Prop :=
  ∃ i n, ds.messageIndex? type = some i ∧ EncodesN ds n i m b.data.toList

/-! ## The equivalence of two inputs -/

/-- 意味: 1 つのフィールド番号の 2 つの要素が同じものを運ぶ。メッセージ型のフィールドでは、
どちらも長さ付きの値で、中身どうしがその型のメッセージとして同じもの（`R`）。それ以外では、
ワイヤ上の値として等しい。 -/
def Shape.sameElement (R : Nat → List UInt8 → List UInt8 → Prop) : Shape → WireVal → WireVal → Prop
  | .message j, w, w' => ∃ p p', w = .bytes p ∧ w' = .bytes p' ∧ R j p.data.toList p'.data.toList
  | .plain, w, w' => w = w'
  | .packable _, w, w' => w = w'

/-- 意味: 2 つのバイトの並びが、表の `i` 番目の型のメッセージとして同じ内容を運ぶ（入れ子の深さは
`n` 未満）。どちらもレコードを隙間なく並べたもので、**どのフィールド番号 `k` についても**
（型が宣言していない番号も含めて）、その番号のレコードが運ぶ要素の並びが同じ長さで、同じ位置の
要素どうしが同じものを運ぶ（`Shape.sameElement`：ワイヤ上の値として等しいか、入れ子のメッセージ
として再帰的に同じ）。値の解釈（`Val`）にも `decode` にもよらない定義である。 -/
def WireEquivN (ds : Descriptors) : Nat → Nat → List UInt8 → List UInt8 → Prop
  | 0, _, _, _ => False
  | n + 1, i, bs, bs' =>
    ∃ md fs fs', ds.messages[i]? = some md ∧ IsFields fs bs ∧ IsFields fs' bs' ∧
      ∀ k : Nat, ∃ es es', (md.shape k).elements (occurrences fs k) es ∧
        (md.shape k).elements (occurrences fs' k) es' ∧
        Aligned ((md.shape k).sameElement (WireEquivN ds n)) es es'

/-- 意味: 2 つのバイト列が、完全修飾名 `type` の型のメッセージとして同じ内容を運ぶ。どちらも
レコードを隙間なく並べたもので、フィールド番号ごとに、同じ要素を同じ順に運ぶ。違ってよいのは、
protobuf が同じメッセージの書き方として定めている次の点だけである。

* 可変長整数（タグ、長さ、値）を最短より長く書くこと（`IsVarint`）；
* 番号の異なるフィールドのレコードの前後（番号ごとの順序は同じでなければならない）；
* 繰り返しの数値・列挙のフィールドを、値 1 つずつのレコードで書くか、packed 形式の長さ付きの
  レコードにまとめるか、その分け方（`Unpacked`）；
* 入れ子のメッセージの中での、同じ 3 点。

固定幅の値、文字列・バイト列の中身、値そのもの、フィールド番号、要素の個数と順序は、等しく
なければならない。

例: `repeated int32 r = 1;`（packed でない宣言）について、`08 01 08 02` と `0A 02 01 02` は
同じ内容。`08 01` と `08 02` は違う内容。 -/
def WireEquiv (ds : Descriptors) (type : String) (b b' : ByteArray) : Prop :=
  ∃ i n, ds.messageIndex? type = some i ∧ WireEquivN ds n i b.data.toList b'.data.toList

/-! ## `decode` answers only messages of which the input is an encoding -/

theorem Unpacked.append {wt : Nat} {ws ws' es es' : List WireVal} (h : Unpacked wt ws es)
    (h' : Unpacked wt ws' es') : Unpacked wt (ws ++ ws') (es ++ es') := by
  induction h with
  | nil => exact h'
  | single hw _ ih => exact Unpacked.single hw ih
  | packed hb hx _ ih =>
    rw [List.append_assoc]
    exact Unpacked.packed hb hx ih

/-- **packed にできるフィールド（要素の wire type は長さ付きでない）のレコードの並びが運ぶ要素の
並びは 1 つに決まる。**

変数:
* `wt` — 要素の wire type（2 でない）。
* `ws` — レコードの並び。
* `es`、`es'` — `ws` が運ぶ要素の並び。 -/
theorem Unpacked.unique {wt : Nat} (hwt : wt ≠ 2) {ws es es' : List WireVal}
    (h : Unpacked wt ws es) (h' : Unpacked wt ws es') : es = es' := by
  induction h generalizing es' with
  | nil => cases h'; rfl
  | @single w ws0 es0 hw _ ih =>
    cases h' with
    | single _ ht' => rw [ih ht']
    | packed _ _ _ => exact absurd hw (by simpa [WireVal.wireType] using hwt.symm)
  | @packed p xs ws0 es0 hb hx _ ih =>
    cases h' with
    | single hw' _ => exact absurd hw' (by simpa [WireVal.wireType] using hwt.symm)
    | packed hb' hx' ht' => rw [hb.unique hb' hx hx', ih ht']

theorem Shape.elements_nil (sh : Shape) : sh.elements [] [] := by
  cases sh
  · rfl
  · exact Unpacked.nil
  · rfl

theorem Shape.elements_append {sh : Shape} {ws ws' es es' : List WireVal}
    (h : sh.elements ws es) (h' : sh.elements ws' es') : sh.elements (ws ++ ws') (es ++ es') := by
  cases sh with
  | plain =>
    simp only [Shape.elements] at h h' ⊢
    rw [h, h']
  | packable wt => exact Unpacked.append h h'
  | message j =>
    simp only [Shape.elements] at h h' ⊢
    rw [h, h']

theorem oneOrPacked_sound {b : ByteArray} {rep : Bool} {wt : Nat} {pk : Bool}
    {read : Item → Except (DecodeErrorKind × String) Val} {w : Item} {vals : List Val}
    {Q : Val → WireVal → Prop} (hq : ∀ it v, read it = .ok v → Q v (it.toVal b))
    (h : oneOrPacked b rep wt pk read w = .ok vals) :
    ∃ es, (if (rep && pk) = true then Shape.packable wt else Shape.plain).elements [w.toVal b] es ∧
      Aligned Q vals es := by
  unfold oneOrPacked at h
  by_cases hw : w.wireType = wt
  · simp only [hw, ↓reduceIte] at h
    cases hr : read w with
    | error e => rw [hr] at h; cases h
    | ok v =>
      rw [hr] at h
      simp only [Except.ok.injEq] at h; subst h
      refine ⟨[w.toVal b], ?_, Aligned.cons (hq w v hr) Aligned.nil⟩
      split
      · exact Unpacked.single (by rw [Item.wireType_toVal]; exact hw) Unpacked.nil
      · rfl
  · simp only [hw, ↓reduceIte] at h
    cases w with
    | span st en =>
      dsimp only at h
      by_cases hp : (rep && pk) = true
      · simp only [hp, ↓reduceIte] at h
        cases hpr : parsePackedRange wt b st en with
        | error e => rw [hpr] at h; cases h
        | ok ws =>
          rw [hpr] at h
          dsimp only at h
          obtain ⟨g1, g2, _⟩ := parsePackedRange_sound hpr
          refine ⟨ws.map (Item.toVal b), ?_, Aligned.of_mapM hq h⟩
          simp only [hp, ↓reduceIte]
          have := Unpacked.packed (wt := wt) (p := b.extract st en) (xs := ws.map (Item.toVal b))
            (by rw [seg_extract]; exact g1)
            (by
              intro x hx
              obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
              rw [Item.wireType_toVal]; exact g2 it hit)
            Unpacked.nil
          simpa [Shape.elements] using this
      · simp only [hp] at h; cases h
    | varint x => cases h
    | fixed64 x => cases h
    | fixed32 x => cases h

theorem fieldValues_sound {ds : Descriptors} {b : ByteArray} {path : List String}
    {sub : Nat → List String → Nat → Nat → Except DecodeError Msg} {fd : FieldDesc} {w : Item}
    {vals : List Val} {R : Nat → Msg → List UInt8 → Prop} (hwf : ds.wf = true)
    (hsub : ∀ j path s e m, sub j path s e = .ok m → R j m (seg b s e))
    (h : fieldValues ds b path sub fd w = .ok vals) :
    ∃ es, fd.shape.elements [w.toVal b] es ∧ Aligned (ValEnc ds R fd) vals es := by
  unfold fieldValues at h
  cases ht : fd.type with
  | message j =>
    rw [ht] at h
    dsimp only at h
    cases w with
    | span s e =>
      dsimp only at h
      cases hs : sub j (fd.name :: path) s e with
      | error err => rw [hs] at h; cases h
      | ok m =>
        rw [hs] at h
        simp only [Except.ok.injEq] at h; subst h
        refine ⟨[.bytes (b.extract s e)], ?_, Aligned.cons ?_ Aligned.nil⟩
        · simp [FieldDesc.shape, ht, Shape.elements]
        · simp only [ValEnc, ht]
          exact ⟨m, _, rfl, rfl, by rw [seg_extract]; exact hsub _ _ _ _ _ hs⟩
    | varint x => cases h
    | fixed64 x => cases h
    | fixed32 x => cases h
  | scalar s =>
    rw [ht] at h
    dsimp only at h
    cases hv : valuesOfWire ds b fd w with
    | error e => rw [hv] at h; cases h
    | ok vs =>
      rw [hv] at h
      simp only [Except.ok.injEq] at h; subst h
      unfold valuesOfWire at hv
      rw [ht] at hv
      dsimp only at hv
      obtain ⟨es, g1, g2⟩ := oneOrPacked_sound (Q := ValEnc ds R fd)
        (fun it v hr => by simp only [ValEnc, ht]; exact scalarOfWire_inv hr) hv
      refine ⟨es, ?_, g2⟩
      unfold FieldDesc.shape
      rw [ht]
      exact g1
  | enum j =>
    rw [ht] at h
    dsimp only at h
    cases hv : valuesOfWire ds b fd w with
    | error e => rw [hv] at h; cases h
    | ok vs =>
      rw [hv] at h
      simp only [Except.ok.injEq] at h; subst h
      unfold valuesOfWire at hv
      rw [ht] at hv
      dsimp only at hv
      cases he : ds.enums[j]? with
      | none => rw [he] at hv; cases hv
      | some ed =>
        rw [he] at hv
        dsimp only at hv
        obtain ⟨es, g1, g2⟩ := oneOrPacked_sound (Q := ValEnc ds R fd)
          (fun it v hr => by
            simp only [ValEnc, ht]
            exact ⟨ed, he, enumOfWire_inv (wf_enum hwf he) hr⟩) hv
        refine ⟨es, ?_, g2⟩
        unfold FieldDesc.shape
        rw [ht]
        exact g1
  | group =>
    rw [ht] at h
    dsimp only at h
    cases hv : valuesOfWire ds b fd w with
    | error e => rw [hv] at h; cases h
    | ok vs =>
      unfold valuesOfWire at hv
      rw [ht] at hv
      cases hv

/-- What holds of the values collected so far, while the fields of a message are read: every
field read so far is declared, and the collected values of every field are carried by the
elements of the records of its number. -/
def BucketsOk (ds : Descriptors) (R : Nat → Msg → List UInt8 → Prop) (md : MsgDesc)
    (fs : List (Nat × WireVal)) (buckets : Array (Array Val)) : Prop :=
  buckets.size = md.fields.size ∧ (∀ f ∈ fs, md.fieldByNumber? f.1 ≠ none) ∧
    ∀ (j : Nat) (fd : FieldDesc), md.fields[j]? = some fd →
      ∃ es, (md.shape fd.number).elements (occurrences fs fd.number) es ∧
        Aligned (ValEnc ds R fd) (buckets[j]?.getD #[]).toList es

theorem lt_of_getElem? {α : Type} {xs : Array α} {i : Nat} {a : α} (h : xs[i]? = some a) :
    i < xs.size := by
  rcases Nat.lt_or_ge i xs.size with hlt | hge
  · exact hlt
  · rw [Array.getElem?_eq_none hge] at h; cases h

theorem decodeField_sound {ds : Descriptors} {b : ByteArray} {md : MsgDesc} {path : List String}
    {sub : Nat → List String → Nat → Nat → Except DecodeError Msg}
    {R : Nat → Msg → List UInt8 → Prop} (hwf : ds.wf = true)
    (hnum : Descriptor.firstDupNat (md.fields.toList.map (·.number)) = none)
    (hsub : ∀ j path s e m, sub j path s e = .ok m → R j m (seg b s e))
    {fs : List (Nat × WireVal)} {buckets buckets' : Array (Array Val)} {f : Nat × Item}
    (hinv : BucketsOk ds R md fs buckets)
    (h : decodeField ds b md path sub buckets f = .ok buckets') :
    BucketsOk ds R md (fs ++ [(f.1, f.2.toVal b)]) buckets' := by
  unfold decodeField at h
  cases hk : md.fieldByNumber? f.1 with
  | none => rw [hk] at h; cases h
  | some r =>
    obtain ⟨i, fd⟩ := r
    rw [hk] at h
    dsimp only at h
    cases hv : fieldValues ds b path sub fd f.2 with
    | error e => rw [hv] at h; cases h
    | ok vals =>
      rw [hv] at h
      dsimp only at h
      split at h
      · cases h
      · simp only [Except.ok.injEq] at h; subst h
        obtain ⟨hi, hnumk⟩ := fieldByNumber?_some hk
        obtain ⟨es1, g1, g2⟩ := fieldValues_sound hwf hsub hv
        obtain ⟨hsz, hall, hper⟩ := hinv
        refine ⟨by simp [hsz], ?_, ?_⟩
        · intro g hg
          rcases List.mem_append.mp hg with hg | hg
          · exact hall g hg
          · simp only [List.mem_singleton] at hg; subst hg; simp [hk]
        · intro j fd' hj
          obtain ⟨es, e1, e2⟩ := hper j fd' hj
          by_cases hji : j = i
          · subst hji
            rw [hi] at hj; injection hj with hj; subst hj
            refine ⟨es ++ es1, ?_, ?_⟩
            · have hocc : occurrences (fs ++ [(f.1, f.2.toVal b)]) fd.number
                  = occurrences fs fd.number ++ [f.2.toVal b] := by
                simp [occurrences, hnumk]
              have hsh : md.shape fd.number = fd.shape := by
                rw [hnumk]; simp [MsgDesc.shape, hk]
              rw [hocc]
              rw [hsh] at e1 ⊢
              exact Shape.elements_append e1 g1
            · have hlt : j < buckets.size := by rw [hsz]; exact lt_of_getElem? hi
              have hb : ((buckets.modify j (· ++ vals))[j]?.getD #[]).toList
                  = (buckets[j]?.getD #[]).toList ++ vals := by
                simp [hlt, Array.getElem_modify]
              rw [hb]; exact e2.append g2
          · refine ⟨es, ?_, ?_⟩
            · have hne : ¬ f.1 = fd'.number := fun e =>
                hji (numbers_inj hnum hj hi (by rw [hnumk]; exact e.symm))
              have hocc : occurrences (fs ++ [(f.1, f.2.toVal b)]) fd'.number
                  = occurrences fs fd'.number := by
                simp [occurrences, hne]
              rw [hocc]; exact e1
            · have hb : (buckets.modify i (· ++ vals))[j]? = buckets[j]? := by
                simp [Array.getElem?_modify, Ne.symm hji]
              rw [hb]; exact e2

theorem foldlM_sound {ds : Descriptors} {b : ByteArray} {md : MsgDesc} {path : List String}
    {sub : Nat → List String → Nat → Nat → Except DecodeError Msg}
    {R : Nat → Msg → List UInt8 → Prop} (hwf : ds.wf = true)
    (hnum : Descriptor.firstDupNat (md.fields.toList.map (·.number)) = none)
    (hsub : ∀ j path s e m, sub j path s e = .ok m → R j m (seg b s e)) :
    ∀ (wire : List (Nat × Item)) (fs : List (Nat × WireVal)) (buckets buckets' : Array (Array Val)),
      BucketsOk ds R md fs buckets →
      wire.foldlM (decodeField ds b md path sub) buckets = .ok buckets' →
      BucketsOk ds R md (fs ++ wire.map (fun f => (f.1, f.2.toVal b))) buckets' := by
  intro wire
  induction wire with
  | nil =>
    intro fs buckets buckets' hinv h
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    simpa using hinv
  | cons f wire ih =>
    intro fs buckets buckets' hinv h
    simp only [List.foldlM_cons, bind, Except.bind] at h
    cases hstep : decodeField ds b md path sub buckets f with
    | error e => rw [hstep] at h; cases h
    | ok bk1 =>
      rw [hstep] at h
      dsimp only at h
      have := ih _ _ _ (decodeField_sound hwf hnum hsub hinv hstep) h
      simpa [List.append_assoc] using this

theorem finishMsg_sound {md : MsgDesc} {path : List String} {buckets : Array (Array Val)} :
    ∀ (i : Nat) (seen : List Nat) (acc : List (String × List Val)) (m : Msg),
      finishMsg md path buckets i seen acc = .ok m →
      m = .mk md.name ((List.range i).filterMap
        (md.listedAt (fun j => (buckets[j]?.getD #[]).toList)) ++ acc) := by
  intro i
  induction i with
  | zero =>
    intro seen acc m h
    simp only [finishMsg, Except.ok.injEq] at h
    subst h
    simp
  | succ i ih =>
    intro seen acc m h
    rw [finishMsg] at h
    split at h
    · rename_i fd vs hfd hvs
      have hg : (buckets[i]?.getD #[]).toList = vs.toList := by rw [hvs]; rfl
      rw [List.range_succ, List.filterMap_append]
      by_cases hemp : vs.isEmpty = true
      · simp only [hemp, ↓reduceIte] at h
        split at h
        · cases h
        · rw [ih _ _ _ h]
          have : md.listedAt (fun j => (buckets[j]?.getD #[]).toList) i = none := by
            simp [MsgDesc.listedAt, hfd, hg, hemp]
          simp [this]
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
        have : md.listedAt (fun j => (buckets[j]?.getD #[]).toList) i
            = some (fd.name, vs.toList) := by
          simp [MsgDesc.listedAt, hfd, hg, hemp]
        split at h
        · split at h
          · cases h
          · rw [ih _ _ _ h]; simp [this]
        · rw [ih _ _ _ h]; simp [this]
    · cases h

theorem decodeMsg_encodes {ds : Descriptors} (hwf : ds.wf = true) (b : ByteArray) :
    ∀ (fuel i : Nat) (path : List String) (s e : Nat) (m : Msg),
      decodeMsg ds b fuel i path s e = .ok m → EncodesN ds fuel i m (seg b s e) := by
  intro fuel
  induction fuel with
  | zero => intro i path s e m h; simp [decodeMsg] at h
  | succ fuel ih =>
    intro i path s e m h
    rw [decodeMsg] at h
    cases hm : ds.messages[i]? with
    | none => rw [hm] at h; cases h
    | some md =>
      rw [hm] at h
      dsimp only at h
      split at h
      · cases h
      · cases hp : parseRange b s e with
        | error er => rw [hp] at h; cases h
        | ok wire =>
          rw [hp] at h
          dsimp only at h
          cases hf : wire.foldlM (decodeField ds b md path (decodeMsg ds b fuel))
              (Array.replicate md.fields.size (#[] : Array Val)) with
          | error er => rw [hf] at h; cases h
          | ok buckets =>
            rw [hf] at h
            dsimp only at h
            obtain ⟨_, _, hfs⟩ := parseRange_sound hp
            have hinit : BucketsOk ds (EncodesN ds fuel) md []
                (Array.replicate md.fields.size (#[] : Array Val)) := by
              refine ⟨by simp, by simp, fun j fd hj => ⟨[], Shape.elements_nil _, ?_⟩⟩
              have : ((Array.replicate md.fields.size (#[] : Array Val))[j]?.getD #[]).toList = [] := by
                rw [Array.getElem?_replicate]
                split <;> rfl
              rw [this]; exact Aligned.nil
            have hinv := foldlM_sound hwf (wf_message hwf hm).1
              (fun j path s e m h => ih j path s e m h) wire [] _ _ hinit hf
            simp only [List.nil_append] at hinv
            have hfin := finishMsg_sound _ _ _ _ h
            rw [EncodesN]
            exact ⟨md, _, _, hm, hfs, hinv.2.1, hinv.2.2, by simpa [MsgDesc.listed] using hfin⟩

/-- 題名: 重複の無い型の表で復号が答えたメッセージについて、入力のバイト列はそのメッセージの符号化である

**`decode` が答えたメッセージについて、入力のバイト列はそのメッセージの符号化である。
入力のどのバイトも、どのレコードも、答えたメッセージのどれかの値に対応しており、読み飛ばされた
ものは無い。**

変数:
* `ds` — 型の表。フィールドの番号・名前と列挙値の名前に重複が無い（`Descriptors.wf`）。
* `type` — メッセージ型の完全修飾名。
* `b` — 入力のバイト列。
* `m` — `decode` が答えたメッセージ。 -/
theorem decode_encodes {ds : Descriptors} (hwf : ds.wf = true) {type : String} {b : ByteArray}
    {m : Msg} (h : decode ds type b = .ok m) : Encodes ds type m b := by
  unfold decode decodeWith at h
  cases hi : ds.messageIndex? type with
  | none => rw [hi] at h; cases h
  | some i =>
    rw [hi] at h
    dsimp only at h
    have := decodeMsg_encodes hwf b _ _ _ _ _ _ h
    rw [seg_whole] at this
    exact ⟨i, _, hi, this⟩

/-! ## Two encodings of one message carry the same content -/

theorem listed_mem {md : MsgDesc} {g : Nat → List Val} {nm : String} {vs : List Val} :
    (nm, vs) ∈ md.listed g ↔
      ∃ (j : Nat) (fd : FieldDesc), md.fields[j]? = some fd ∧ (g j).isEmpty = false ∧
        nm = fd.name ∧ vs = g j := by
  unfold MsgDesc.listed
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨j, _, h⟩
    unfold MsgDesc.listedAt at h
    cases hf : md.fields[j]? with
    | none => rw [hf] at h; cases h
    | some fd =>
      rw [hf] at h
      dsimp only at h
      by_cases he : (g j).isEmpty = true
      · simp only [he, ↓reduceIte] at h; cases h
      · simp only [he, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨j, fd, hf, by simpa using he, h.1.symm, h.2.symm⟩
  · rintro ⟨j, fd, hf, he, rfl, rfl⟩
    exact ⟨j, lt_of_getElem? hf, by simp [MsgDesc.listedAt, hf, he]⟩

theorem listed_inj {md : MsgDesc}
    (hnd : Descriptor.firstDup (md.fields.toList.map (·.name)) = none) {g g' : Nat → List Val}
    (h : md.listed g = md.listed g') (j : Nat) (fd : FieldDesc) (hj : md.fields[j]? = some fd) :
    g j = g' j := by
  by_cases he : (g j).isEmpty = true
  · by_cases he' : (g' j).isEmpty = true
    · rw [List.isEmpty_iff.mp he, List.isEmpty_iff.mp he']
    · have hm : (fd.name, g' j) ∈ md.listed g' :=
        listed_mem.mpr ⟨j, fd, hj, by simpa using he', rfl, rfl⟩
      rw [← h] at hm
      obtain ⟨j2, fd2, hj2, hne, hn, _⟩ := listed_mem.mp hm
      have := names_inj hnd hj hj2 hn
      subst this
      rw [he] at hne; cases hne
  · have hm : (fd.name, g j) ∈ md.listed g :=
      listed_mem.mpr ⟨j, fd, hj, by simpa using he, rfl, rfl⟩
    rw [h] at hm
    obtain ⟨j2, fd2, hj2, _, hn, hv⟩ := listed_mem.mp hm
    have := names_inj hnd hj hj2 hn
    subst this
    exact hv

theorem ValEnc.same {ds : Descriptors} {n n' : Nat} {fd : FieldDesc} {v : Val} {e e' : WireVal}
    (ih : ∀ (i : Nat) (m : Msg) (bs bs' : List UInt8),
      EncodesN ds n i m bs → EncodesN ds n' i m bs' → WireEquivN ds n i bs bs')
    (p : ValEnc ds (EncodesN ds n) fd v e) (q : ValEnc ds (EncodesN ds n') fd v e') :
    fd.shape.sameElement (WireEquivN ds n) e e' := by
  unfold ValEnc at p q
  unfold FieldDesc.shape
  cases ht : fd.type with
  | scalar s =>
    rw [ht] at p q
    dsimp only at p q ⊢
    rw [p] at q
    injection q with q
    split <;> exact q
  | enum j =>
    rw [ht] at p q
    dsimp only at p q ⊢
    obtain ⟨ed, he, p⟩ := p
    obtain ⟨ed', he', q⟩ := q
    rw [he] at he'; injection he' with he'; subst he'
    rw [p] at q
    injection q with q
    split <;> exact q
  | message j =>
    rw [ht] at p q
    dsimp only at p q ⊢
    obtain ⟨sub, p1, hv, he, hp⟩ := p
    obtain ⟨sub', p1', hv', he', hq⟩ := q
    rw [hv] at hv'; injection hv' with hv'; subst hv'
    exact ⟨p1, p1', he, he', ih _ _ _ _ hp hq⟩
  | group =>
    rw [ht] at p
    exact p.elim

theorem EncodesN.wireEquivN {ds : Descriptors} (hwf : ds.wf = true) :
    ∀ (n n' i : Nat) (m : Msg) (bs bs' : List UInt8),
      EncodesN ds n i m bs → EncodesN ds n' i m bs' → WireEquivN ds n i bs bs' := by
  intro n
  induction n with
  | zero => intro n' i m bs bs' h; rw [EncodesN] at h; exact h.elim
  | succ n ih =>
    intro n' i m bs bs' h h'
    cases n' with
    | zero => rw [EncodesN] at h'; exact h'.elim
    | succ n' =>
      rw [EncodesN] at h h'
      obtain ⟨md, fs, g, hm, hfs, hall, hper, hmsg⟩ := h
      obtain ⟨md', fs', g', hm', hfs', hall', hper', hmsg'⟩ := h'
      rw [hm] at hm'; injection hm' with hm'; subst hm'
      rw [hmsg] at hmsg'
      have hl : md.listed g = md.listed g' := by injection hmsg'
      have hg := listed_inj (wf_message hwf hm).2 hl
      rw [WireEquivN]
      refine ⟨md, fs, fs', hm, hfs, hfs', fun k => ?_⟩
      cases hk : md.fieldByNumber? k with
      | none =>
        have e1 : occurrences fs k = [] := by
          unfold occurrences
          rw [List.filterMap_eq_nil_iff]
          intro f hf
          by_cases hfk : f.1 = k
          · exact absurd (hfk ▸ hk) (hall f hf)
          · simp [hfk]
        have e2 : occurrences fs' k = [] := by
          unfold occurrences
          rw [List.filterMap_eq_nil_iff]
          intro f hf
          by_cases hfk : f.1 = k
          · exact absurd (hfk ▸ hk) (hall' f hf)
          · simp [hfk]
        rw [e1, e2]
        exact ⟨[], [], Shape.elements_nil _, Shape.elements_nil _, Aligned.nil⟩
      | some r =>
        obtain ⟨j, fd⟩ := r
        obtain ⟨hj, hnum⟩ := fieldByNumber?_some hk
        obtain ⟨es, a1, a2⟩ := hper j fd hj
        obtain ⟨es', a1', a2'⟩ := hper' j fd hj
        rw [hnum] at a1 a1'
        rw [hg j fd hj] at a2
        have hsh : md.shape k = fd.shape := by simp [MsgDesc.shape, hk]
        refine ⟨es, es', a1, a1', ?_⟩
        rw [hsh]
        exact Aligned.join (P := ValEnc ds (EncodesN ds n) fd) (Q := ValEnc ds (EncodesN ds n') fd)
          (S := fd.shape.sameElement (WireEquivN ds n))
          (fun _ _ _ p q => ValEnc.same (ih n') p q) a2 a2'

/-- **同じメッセージの 2 つの符号化は、同じ内容を運ぶ：フィールド番号ごとに、同じ要素を同じ順に
運び、違い得るのは可変長整数の長さ、番号の異なるレコードの前後、packed 形式の使い方だけである。**

変数:
* `ds` — 型の表。フィールドの番号・名前と列挙値の名前に重複が無い（`Descriptors.wf`）。
* `type` — メッセージ型の完全修飾名。
* `m` — メッセージ。
* `b`、`b'` — `m` の 2 つの符号化。 -/
theorem Encodes.wireEquiv {ds : Descriptors} (hwf : ds.wf = true) {type : String} {m : Msg}
    {b b' : ByteArray} (h : Encodes ds type m b) (h' : Encodes ds type m b') :
    WireEquiv ds type b b' := by
  obtain ⟨i, n, hi, hn⟩ := h
  obtain ⟨i', n', hi', hn'⟩ := h'
  rw [hi] at hi'; injection hi' with hi'; subst hi'
  exact ⟨i, n, hi, EncodesN.wireEquivN hwf n n' i m _ _ hn hn'⟩

/-- 題名: 重複の無い型の表で2つの入力が同じメッセージに復号されるなら、2つの入力は同じ内容を運ぶ

**`decode` は情報を失わない：2 つの入力から同じメッセージが答えられたなら、2 つの入力は同じ
内容を運ぶ（`WireEquiv`）。すなわち、内容の異なる 2 つの入力が同じメッセージに読まれることは
無い。**

変数:
* `ds` — 型の表。フィールドの番号・名前と列挙値の名前に重複が無い（`Descriptors.wf`；
  `Descriptors.ofFileDescriptorSet` が答える表は必ずそうである）。
* `type` — メッセージ型の完全修飾名。
* `b`、`b'` — 2 つの入力のバイト列。
* `m` — どちらの入力からも `decode` が答えたメッセージ。 -/
theorem decode_injective {ds : Descriptors} (hwf : ds.wf = true) {type : String}
    {b b' : ByteArray} {m : Msg} (h : decode ds type b = .ok m) (h' : decode ds type b' = .ok m) :
    WireEquiv ds type b b' :=
  Encodes.wireEquiv hwf (decode_encodes hwf h) (decode_encodes hwf h')

/-- 題名: 記述子集合から読んだ表での復号では、入力は答えたメッセージの符号化で、同じメッセージに読まれる2つの入力は同じ内容を運ぶ

**記述子集合から読んだ表で `decode` が答えたメッセージについて、入力はそのメッセージの符号化で
あり、同じメッセージに読まれる 2 つの入力は同じ内容を運ぶ。表についての前提は要らない。**

変数:
* `d` — 直列化された記述子集合。
* `ds` — そこから読んだ型の表。
* `type` — メッセージ型の完全修飾名。
* `b`、`b'` — 2 つの入力のバイト列。
* `m` — どちらの入力からも `decode` が答えたメッセージ。 -/
theorem decode_faithful {d : ByteArray} {ds : Descriptors}
    (hd : Descriptors.ofFileDescriptorSet d = .ok ds) {type : String} {b b' : ByteArray} {m : Msg}
    (h : decode ds type b = .ok m) (h' : decode ds type b' = .ok m) :
    Encodes ds type m b ∧ WireEquiv ds type b b' :=
  ⟨decode_encodes (Descriptors.ofFileDescriptorSet_wf hd) h,
    decode_injective (Descriptors.ofFileDescriptorSet_wf hd) h h'⟩

/-! ## The equivalence is tight -/

theorem Aligned.eq_of_eq {α : Type} {l l' : List α} (h : Aligned (fun a b => a = b) l l') :
    l = l' := by
  induction h with
  | nil => rfl
  | cons r _ ih => rw [r, ih]

/-- 題名: 同じ内容を運ぶ2つの入力は、入れ子のメッセージでないどのフィールド番号でも同じ要素の並びを運ぶ

**同じ内容を運ぶ 2 つの入力は、入れ子のメッセージでないどのフィールド番号についても、
`Wire.parse` が読むレコードからちょうど同じ要素の並びを運ぶ。`WireEquiv` は、値の違う入力を
同じとはみなさない。**（入れ子のメッセージのフィールドについては、要素どうしが再帰的に同じ内容で
あることが `WireEquiv` の定義そのものである。）

変数:
* `ds` — 型の表。
* `type` — メッセージ型の完全修飾名。`i` はその表の中の位置、`md` はその記述。
* `b`、`b'` — 同じ内容を運ぶ 2 つの入力。
* `fs`、`fs'` — `Wire.parse` が 2 つの入力から読んだフィールドの並び。
* `k` — フィールド番号。メッセージ型のフィールドの番号ではない（型が宣言していない番号でもよい）。 -/
theorem WireEquiv.same_elements {ds : Descriptors} {type : String} {b b' : ByteArray}
    (h : WireEquiv ds type b b') {i : Nat} {md : MsgDesc} (hi : ds.messageIndex? type = some i)
    (hm : ds.messages[i]? = some md) {fs fs' : List (Nat × WireVal)} (hp : parse b = .ok fs)
    (hp' : parse b' = .ok fs') (k : Nat) (hk : ∀ j, md.shape k ≠ .message j) :
    ∃ es, (md.shape k).elements (occurrences fs k) es ∧
      (md.shape k).elements (occurrences fs' k) es := by
  obtain ⟨i0, n, hi0, hn⟩ := h
  rw [hi] at hi0; injection hi0 with hi0; subst hi0
  cases n with
  | zero => rw [WireEquivN] at hn; exact hn.elim
  | succ n =>
    rw [WireEquivN] at hn
    obtain ⟨md0, fs0, fs0', hm0, hf, hf', hall⟩ := hn
    rw [hm] at hm0; injection hm0 with hm0; subst hm0
    have e1 := (parse_sound hp).unique hf
    have e2 := (parse_sound hp').unique hf'
    subst e1; subst e2
    obtain ⟨es, es', a1, a2, a3⟩ := hall k
    refine ⟨es, a1, ?_⟩
    have : es = es' := by
      cases hsh : md.shape k with
      | plain => rw [hsh] at a3; exact Aligned.eq_of_eq a3
      | packable wt => rw [hsh] at a3; exact Aligned.eq_of_eq a3
      | message j => exact absurd hsh (hk j)
    rw [this]; exact a2

end Flowtract.Proto
