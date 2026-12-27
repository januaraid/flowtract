import Flowtract.Proto.Descriptor

/-!
# Flowtract.Proto.Decode — messages read and written by field name, with the descriptors

`decode` turns the bytes of a message of a named type into a tree `Msg` that lists, by
**field name**, exactly the fields present on the wire; `encode` turns such a tree into
bytes. Both work from the `Descriptors` of the analyzer build and know no message type
themselves. The rules that interpret the answer of the analyzer are written over `Msg` and
therefore over field names.

The point of decoding here, and not in the protobuf library of the analyzer: nothing in the
bytes is skipped. Whatever `decode` cannot account for with the descriptors is refused.

## What `decode` refuses

Each refusal is a `DecodeError` with a kind, the path (message type, then field names from
the outside in) and a text.

* `unknownMessageType` — the named type is not in the descriptors.
* `malformedWire` — the bytes of the message or of a nested message are not a well-formed
  sequence of fields (`Flowtract.Proto.Wire.parseRange`: groups, wire types 6 and 7, field number
  0 or above 2^29 - 1, a varint that is too long or overflows 64 bits, a length that exceeds
  the buffer, truncated input); the content of a packed field that is not a sequence of
  values of the element's wire type.
* `unknownField` — a field number that the message type does not declare. An extension is
  accepted exactly when the descriptor set declares it for that message (it is then a field
  named `[fully.qualified.name]`); every other number in an extension range is unknown.
* `duplicateField` — a field that is not repeated occurs more than once. The protobuf rule
  "the last one wins" (and the merging of repeated occurrences of a message field) is not
  accepted.
* `wireTypeMismatch` — the wire type is not the one of the declared type. For a repeated
  field of a scalar number type or of an enum type both forms are accepted, as protobuf
  accepts them, whatever the `packed` option says: one value per occurrence, and the packed
  form; the two may be mixed.
* `valueOutOfRange` — a varint that is not a value of the declared type as an encoder
  writes it: a `bool` other than 0 and 1; an `int32` or enum number that is not the
  sign-extended 64-bit form of a 32-bit value; a `uint32` or `sint32` at or above 2^32.
  (Protobuf libraries truncate such values silently.)
* `unknownEnumNumber` — an enum number for which the enum type declares no name, also for
  proto3 enums.
* `invalidUtf8` — a `string` field whose bytes are not UTF-8 (proto2 and proto3 alike).
* `tooDeep` — messages nested deeper than the bound: the smaller of `size / 2 + 1` (no
  well-formed input of that size nests deeper) and `maxDepth`.
* `oneofConflict` — two members of one oneof are present.
* `missingRequired` — a `required` field is absent.
* `unsupported` — a group field occurs, or the message type uses `message_set_wire_format`.

## What a decoded message is

`Msg.type` is the fully qualified type name. `Msg.fields` lists the fields that occurred, in
the order of the fields in the descriptor (declaration order, extensions after them), each
with its values in the order of the wire; a field that is not repeated has exactly one
value. Absent and present-with-the-default-value are different: no default is ever filled
in. A repeated field is listed exactly when it has at least one value (an empty packed
field contributes no value and is not listed). A map field is the repeated entry message
that it is on the wire (`key`, `value`); the entries are neither deduplicated nor sorted.

Values: the signed integer types are `Val.int` (`int32` and `int64` in two's complement,
`sint32` / `sint64` ZigZag-decoded, `sfixed32` / `sfixed64`), the unsigned ones `Val.nat`;
`float` and `double` keep their raw bits and are never interpreted as numbers; an enum
value is the declared name (the first declared name where several names share a number).

## What `encode` writes and refuses

Fields in ascending order of field number (extensions included), the values of a repeated
field in their order; a repeated field whose descriptor says `packed` as one packed field,
any other as one occurrence per value; varints in the shortest form. The result is
determined by the message and the descriptors. `encode` checks the message against the
descriptors and refuses: an unknown type or field name, a field listed twice or without a
value, several values for a field that is not repeated, a value of the wrong kind or
outside the range of the declared type, an enum name that is not declared, two members of
one oneof, a missing required field, a nested message of another type than the declared
one, a group field, a message-set type, nesting deeper than `maxDepth`. It accepts the
fields of a message in any order, and any declared name of an enum value (where several
names share a number, `decode` answers the first one).

## What is proved and what is not

Proved: `DecidableEq` of `Val` and `Msg` is a decision of equality (`Val.eq_of_beq`,
`Val.beq_refl`). Proved one layer down: `Wire.parse_emit`, and for every accepted input
`Wire.parseRange_sound` (`Flowtract.Proto.WireSound`: the accepted bytes are exactly the
records of the fields read). Proved about `decode` itself, in `Flowtract.Proto.Faithful`, for
every input and every table that `Descriptors.ofFileDescriptorSet` answers: when `decode`
answers a message, the input is an encoding of that message in which every byte and every
record is accounted for (`decode_encodes`), and two inputs with the same answer carry the same
content — they differ at most in the length of varints, in the order of records of different
field numbers and in the use of the packed form (`decode_injective`). So `decode` drops
nothing: a field on the wire is in the answer or the input is refused.

**Not proved**: that `decode` reads back what `encode` wrote (`decode ds t (encode ds m) =
.ok m`), and that the bytes `encode` writes are what a protobuf library writes or accepts.
These are checked on examples only (`Flowtract.Proto.Examples`), including bytes written by
the protobuf library.

The reading of one message is written in named steps (`oneOrPacked`, `valuesOfWire`,
`fieldValues`, `decodeField`, `decodeMsg`) so that the statements above can be made about
each of them.
-/

namespace Flowtract.Proto

open Wire

mutual
/-- 意味: フィールドの 1 つの値。符号付き整数、符号なし整数、真偽値、列挙値の名前、文字列、
バイト列、`float` のビット列、`double` のビット列、入れ子のメッセージのいずれか。浮動小数点数は
数として解釈しない。 -/
inductive Val where
  | int (i : Int)
  | nat (n : Nat)
  | bool (b : Bool)
  | enum (name : String)
  | str (s : String)
  | bytes (b : ByteArray)
  | float (bits : UInt32)
  | double (bits : UInt64)
  | msg (m : Msg)
/-- 意味: 1 つのメッセージ。型の完全修飾名と、ワイヤ上に現れたフィールドだけの並び（名前と値の
並び）。現れなかったフィールドは並びに無い。 -/
inductive Msg where
  | mk (type : String) (fields : List (String × List Val))
end

instance : Inhabited Msg := ⟨.mk "" []⟩
instance : Inhabited Val := ⟨.nat 0⟩

/-- 意味: メッセージの型の完全修飾名。 -/
def Msg.type : Msg → String
  | .mk t _ => t

/-- 意味: メッセージの、現れたフィールドの並び（記述の順）。 -/
def Msg.fields : Msg → List (String × List Val)
  | .mk _ fs => fs

/-- 意味: 名前 `name` のフィールドの値の並び。現れなかったフィールドは「なし」。 -/
def Msg.get? (m : Msg) (name : String) : Option (List Val) :=
  m.fields.lookup name

/-! ## Equality of messages is decidable -/

mutual
def Val.beq : Val → Val → Bool
  | .int a, .int b => a == b
  | .nat a, .nat b => a == b
  | .bool a, .bool b => a == b
  | .enum a, .enum b => a == b
  | .str a, .str b => a == b
  | .bytes a, .bytes b => a == b
  | .float a, .float b => a == b
  | .double a, .double b => a == b
  | .msg a, .msg b => Msg.beq a b
  | _, _ => false
def Msg.beq : Msg → Msg → Bool
  | .mk t fs, .mk t' fs' => t == t' && Msg.beqFields fs fs'
def Msg.beqVals : List Val → List Val → Bool
  | [], [] => true
  | a :: as, b :: bs => Val.beq a b && Msg.beqVals as bs
  | _, _ => false
def Msg.beqFields : List (String × List Val) → List (String × List Val) → Bool
  | [], [] => true
  | (n, vs) :: r, (n', vs') :: r' => n == n' && Msg.beqVals vs vs' && Msg.beqFields r r'
  | _, _ => false
end

mutual
theorem Val.eq_of_beq : ∀ a b : Val, a.beq b = true → a = b
  | .int _, .int _, h | .nat _, .nat _, h | .bool _, .bool _, h | .enum _, .enum _, h
  | .str _, .str _, h | .bytes _, .bytes _, h | .float _, .float _, h
  | .double _, .double _, h => by simp [Val.beq] at h; simp [h]
  | .msg a, .msg b, h => by simp [Val.beq] at h; simp [Msg.eq_of_beq a b h]
  | .int _, .nat _, h | .int _, .bool _, h | .int _, .enum _, h | .int _, .str _, h
  | .int _, .bytes _, h | .int _, .float _, h | .int _, .double _, h | .int _, .msg _, h
  | .nat _, .int _, h | .nat _, .bool _, h | .nat _, .enum _, h | .nat _, .str _, h
  | .nat _, .bytes _, h | .nat _, .float _, h | .nat _, .double _, h | .nat _, .msg _, h
  | .bool _, .int _, h | .bool _, .nat _, h | .bool _, .enum _, h | .bool _, .str _, h
  | .bool _, .bytes _, h | .bool _, .float _, h | .bool _, .double _, h | .bool _, .msg _, h
  | .enum _, .int _, h | .enum _, .nat _, h | .enum _, .bool _, h | .enum _, .str _, h
  | .enum _, .bytes _, h | .enum _, .float _, h | .enum _, .double _, h | .enum _, .msg _, h
  | .str _, .int _, h | .str _, .nat _, h | .str _, .bool _, h | .str _, .enum _, h
  | .str _, .bytes _, h | .str _, .float _, h | .str _, .double _, h | .str _, .msg _, h
  | .bytes _, .int _, h | .bytes _, .nat _, h | .bytes _, .bool _, h | .bytes _, .enum _, h
  | .bytes _, .str _, h | .bytes _, .float _, h | .bytes _, .double _, h | .bytes _, .msg _, h
  | .float _, .int _, h | .float _, .nat _, h | .float _, .bool _, h | .float _, .enum _, h
  | .float _, .str _, h | .float _, .bytes _, h | .float _, .double _, h | .float _, .msg _, h
  | .double _, .int _, h | .double _, .nat _, h | .double _, .bool _, h | .double _, .enum _, h
  | .double _, .str _, h | .double _, .bytes _, h | .double _, .float _, h | .double _, .msg _, h
  | .msg _, .int _, h | .msg _, .nat _, h | .msg _, .bool _, h | .msg _, .enum _, h
  | .msg _, .str _, h | .msg _, .bytes _, h | .msg _, .float _, h
  | .msg _, .double _, h => by simp [Val.beq] at h
theorem Msg.eq_of_beq : ∀ a b : Msg, a.beq b = true → a = b
  | .mk t fs, .mk t' fs', h => by
    simp [Msg.beq] at h; simp [h.1, Msg.fields_eq_of_beq fs fs' h.2]
theorem Msg.vals_eq_of_beq : ∀ a b : List Val, Msg.beqVals a b = true → a = b
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp [Msg.beqVals] at h; simp [Val.eq_of_beq a b h.1, Msg.vals_eq_of_beq as bs h.2]
  | [], _ :: _, h => by simp [Msg.beqVals] at h
  | _ :: _, [], h => by simp [Msg.beqVals] at h
theorem Msg.fields_eq_of_beq :
    ∀ a b : List (String × List Val), Msg.beqFields a b = true → a = b
  | [], [], _ => rfl
  | (n, vs) :: r, (n', vs') :: r', h => by
    simp [Msg.beqFields] at h
    simp [h.1.1, Msg.vals_eq_of_beq vs vs' h.1.2, Msg.fields_eq_of_beq r r' h.2]
  | [], _ :: _, h => by simp [Msg.beqFields] at h
  | _ :: _, [], h => by simp [Msg.beqFields] at h
end

mutual
theorem Val.beq_refl : ∀ a : Val, a.beq a = true
  | .int _ | .nat _ | .bool _ | .enum _ | .str _ | .bytes _ | .float _ | .double _ => by
    simp [Val.beq]
  | .msg m => by simp [Val.beq, Msg.beq_refl m]
theorem Msg.beq_refl : ∀ a : Msg, a.beq a = true
  | .mk _ fs => by simp [Msg.beq, Msg.beqFields_refl fs]
theorem Msg.beqVals_refl : ∀ a : List Val, Msg.beqVals a a = true
  | [] => by simp [Msg.beqVals]
  | a :: as => by simp [Msg.beqVals, Val.beq_refl a, Msg.beqVals_refl as]
theorem Msg.beqFields_refl : ∀ a : List (String × List Val), Msg.beqFields a a = true
  | [] => by simp [Msg.beqFields]
  | (_, vs) :: r => by simp [Msg.beqFields, Msg.beqVals_refl vs, Msg.beqFields_refl r]
end

instance : DecidableEq Val := fun a b =>
  if h : a.beq b = true then isTrue (Val.eq_of_beq a b h)
  else isFalse (fun e => h (e ▸ Val.beq_refl a))

instance : DecidableEq Msg := fun a b =>
  if h : a.beq b = true then isTrue (Msg.eq_of_beq a b h)
  else isFalse (fun e => h (e ▸ Msg.beq_refl a))

/-! ## Errors -/

/-- 意味: `decode` が拒否する理由の種類（冒頭の一覧のとおり）。 -/
inductive DecodeErrorKind where
  | unknownMessageType
  | malformedWire
  | unknownField
  | duplicateField
  | wireTypeMismatch
  | valueOutOfRange
  | unknownEnumNumber
  | invalidUtf8
  | tooDeep
  | oneofConflict
  | missingRequired
  | unsupported
  /-- A failure of the tables themselves (an index outside the descriptors); never the
  input's fault. -/
  | internal
  deriving DecidableEq, Repr, Inhabited

/-- 意味: `decode` の拒否。種類、場所（メッセージ型の名前に続けて、外側から順のフィールド名）、
説明の文。 -/
structure DecodeError where
  kind : DecodeErrorKind
  path : List String
  detail : String
  deriving DecidableEq, Repr, Inhabited

deriving instance DecidableEq for Except

/-- 意味: 入れ子の深さの上限の既定値。これより深い入れ子のメッセージは拒否する。 -/
def maxDepth : Nat := 512

/-! ## Scalar values -/

/-- An `int32` (or enum number) written as a varint: the sign-extended 64-bit form. -/
def int32OfVarint (n : Nat) : Option Int :=
  if n < 2147483648 then some n
  else if 18446744071562067968 ≤ n then some ((n : Int) - 18446744073709551616)
  else none

/-- 意味: 宣言された型 `s` の値として、ワイヤ上の値 `w` を読む。wire type が型と合わない、
または値が型の範囲にないときは拒否する。 -/
def scalarOfWire (b : ByteArray) (s : Scalar) (w : Item) :
    Except (DecodeErrorKind × String) Val :=
  match s, w with
  | .int64, .varint v => .ok (.int (signed64 v.toNat))
  | .uint64, .varint v => .ok (.nat v.toNat)
  | .int32, .varint v =>
    match int32OfVarint v.toNat with
    | some i => .ok (.int i)
    | none => .error (.valueOutOfRange, "varint is not an int32")
  | .uint32, .varint v =>
    if v.toNat < 4294967296 then .ok (.nat v.toNat)
    else .error (.valueOutOfRange, "varint is not a uint32")
  | .sint32, .varint v =>
    if v.toNat < 4294967296 then .ok (.int (unzigzag v.toNat))
    else .error (.valueOutOfRange, "varint is not a sint32")
  | .sint64, .varint v => .ok (.int (unzigzag v.toNat))
  | .bool, .varint v =>
    if v.toNat = 0 then .ok (.bool false)
    else if v.toNat = 1 then .ok (.bool true)
    else .error (.valueOutOfRange, "varint is not a bool (0 or 1)")
  | .fixed64, .fixed64 v => .ok (.nat v.toNat)
  | .sfixed64, .fixed64 v => .ok (.int (signed64 v.toNat))
  | .double, .fixed64 v => .ok (.double v)
  | .fixed32, .fixed32 v => .ok (.nat v.toNat)
  | .sfixed32, .fixed32 v => .ok (.int (signed32 v.toNat))
  | .float, .fixed32 v => .ok (.float v)
  | .string, .span start stop =>
    match String.fromUTF8? (b.extract start stop) with
    | some str => .ok (.str str)
    | none => .error (.invalidUtf8, "string is not UTF-8")
  | .bytes, .span start stop => .ok (.bytes (b.extract start stop))
  | _, _ => .error (.wireTypeMismatch, "wire type does not match the declared type")

/-- 意味: 列挙型 `ed` の値として、ワイヤ上の値を読む。宣言された名前の無い番号は拒否する。 -/
def enumOfWire (ed : EnumDesc) (w : Item) : Except (DecodeErrorKind × String) Val :=
  match w with
  | .varint v =>
    match int32OfVarint v.toNat with
    | none => .error (.valueOutOfRange, "varint is not an enum number (int32)")
    | some i =>
      match ed.name? i with
      | some n => .ok (.enum n)
      | none => .error (.unknownEnumNumber, s!"enum {ed.name} declares no name for number {i}")
  | _ => .error (.wireTypeMismatch, "wire type does not match the declared type")

/-- 意味: 数値・列挙・文字列・バイト列のフィールドの 1 回の出現 `w` から、値の並びを読む。
wire type が要素のもの（`elemWire`）なら値 1 つ。そうでなく、繰り返しのフィールド（`repeated`）で
packed にできる型（`packable`）で、長さ付きの値なら、その中身を packed 形式として要素ごとに読む。
それ以外は拒否する。`read` は要素 1 つの読み方。 -/
def oneOrPacked (b : ByteArray) (repeated : Bool) (elemWire : Nat) (packable : Bool)
    (read : Item → Except (DecodeErrorKind × String) Val) (w : Item) :
    Except (DecodeErrorKind × String) (List Val) :=
  if w.wireType = elemWire then
    match read w with
    | .ok v => .ok [v]
    | .error e => .error e
  else
    match w with
    | .span start stop =>
      if repeated && packable then
        match parsePackedRange elemWire b start stop with
        | .ok ws => ws.mapM read
        | .error e => .error (.malformedWire, s!"packed field: {e}")
      else .error (.wireTypeMismatch, "wire type does not match the declared type")
    | _ => .error (.wireTypeMismatch, "wire type does not match the declared type")

/-- 意味: メッセージ以外の型のフィールドの 1 回の出現から、値の並びを読む。繰り返しの数値・
列挙のフィールドでは、値 1 つの形と packed 形式の両方を受け付ける。 -/
def valuesOfWire (ds : Descriptors) (b : ByteArray) (fd : FieldDesc) (w : Item) :
    Except (DecodeErrorKind × String) (List Val) :=
  match fd.type with
  | .scalar s => oneOrPacked b (fd.label == .repeated) s.wireType s.packable (scalarOfWire b s) w
  | .enum j =>
    match ds.enums[j]? with
    | some ed => oneOrPacked b (fd.label == .repeated) 0 true (enumOfWire ed) w
    | none => .error (.internal, "enum index outside the descriptors")
  | .group => .error (.unsupported, "group fields are not supported")
  | .message _ => .error (.internal, "message field read as a scalar")

/-! ## Decoding -/

/-- The last step of decoding a message: required fields, oneofs, and the list of the
fields that occurred, in descriptor order. Walks the fields from the last to the first. -/
def finishMsg (md : MsgDesc) (path : List String) (buckets : Array (Array Val)) :
    (i : Nat) → (seen : List Nat) → List (String × List Val) → Except DecodeError Msg
  | 0, _, acc => .ok (.mk md.name acc)
  | i + 1, seen, acc =>
    match md.fields[i]?, buckets[i]? with
    | some fd, some vs =>
      if vs.isEmpty then
        if fd.label == .required then
          .error ⟨.missingRequired, path.reverse, s!"required field {fd.name} of {md.name} is absent"⟩
        else finishMsg md path buckets i seen acc
      else
        match fd.oneof with
        | some k =>
          if seen.contains k then
            .error ⟨.oneofConflict, path.reverse,
              s!"two members of oneof {md.oneofs[k]?.getD ""} of {md.name} are present"⟩
          else finishMsg md path buckets i (k :: seen) ((fd.name, vs.toList) :: acc)
        | none => finishMsg md path buckets i seen ((fd.name, vs.toList) :: acc)
    | _, _ => .error ⟨.internal, path.reverse, "field index outside the message"⟩

/-- 意味: フィールド `fd` の 1 回の出現 `w` から、値の並びを読む。メッセージ型のフィールドは
長さ付きの値でなければならず、その範囲を `sub`（入れ子のメッセージの読み方）で読んだメッセージ
1 つ。それ以外の型は `valuesOfWire`。`path` は場所（内側が先）。 -/
def fieldValues (ds : Descriptors) (b : ByteArray) (path : List String)
    (sub : Nat → List String → Nat → Nat → Except DecodeError Msg) (fd : FieldDesc) (w : Item) :
    Except DecodeError (List Val) :=
  match fd.type with
  | .message j =>
    match w with
    | .span s e =>
      match sub j (fd.name :: path) s e with
      | .ok m => .ok [Val.msg m]
      | .error err => .error err
    | _ =>
      .error ⟨.wireTypeMismatch, (fd.name :: path).reverse,
        "wire type does not match the declared type"⟩
  | _ =>
    match valuesOfWire ds b fd w with
    | .ok vs => .ok vs
    | .error (k, d) => .error ⟨k, (fd.name :: path).reverse, d⟩

/-- 意味: メッセージ型 `md` のメッセージを読む途中の 1 歩。ワイヤ上の 1 つのフィールド `f`（番号と
値）を、その番号のフィールドの値の入れ物（`buckets` の、記述の中の位置の要素）の後ろに足す。型が
宣言していない番号、繰り返しでないフィールドの 2 回目の出現、読めない値は拒否する。読み飛ばす
分岐は無い。 -/
def decodeField (ds : Descriptors) (b : ByteArray) (md : MsgDesc) (path : List String)
    (sub : Nat → List String → Nat → Nat → Except DecodeError Msg)
    (buckets : Array (Array Val)) (f : Nat × Item) : Except DecodeError (Array (Array Val)) :=
  match md.fieldByNumber? f.1 with
  | none =>
    .error ⟨.unknownField, path.reverse, s!"{md.name} declares no field with number {f.1}"⟩
  | some (i, fd) =>
    match fieldValues ds b path sub fd f.2 with
    | .error e => .error e
    | .ok vals =>
      if fd.label != .repeated && !(buckets[i]?.getD #[]).isEmpty then
        .error ⟨.duplicateField, (fd.name :: path).reverse,
          s!"field {fd.name} of {md.name} occurs more than once"⟩
      else .ok (buckets.modify i (· ++ vals))

/-- 意味: 表の `index` 番目の型のメッセージとして、バイト列 `b` の範囲 `start … stop` を読む。
`fuel` は入れ子の深さの残り、`path` は場所（内側が先）。入れ子のメッセージは、同じバイト列の中の
範囲として、複写せずに読む。 -/
def decodeMsg (ds : Descriptors) (b : ByteArray) :
    (fuel : Nat) → (index : Nat) → (path : List String) → (start stop : Nat) →
      Except DecodeError Msg
  | 0, _, path, _, _ => .error ⟨.tooDeep, path.reverse, "messages are nested too deeply"⟩
  | fuel + 1, index, path, start, stop =>
    match ds.messages[index]? with
    | none => .error ⟨.internal, path.reverse, "message index outside the descriptors"⟩
    | some md =>
      if md.messageSet then
        .error ⟨.unsupported, path.reverse, s!"{md.name} uses message_set_wire_format"⟩
      else
        match parseRange b start stop with
        | .error e => .error ⟨.malformedWire, path.reverse, e⟩
        | .ok wire =>
          match wire.foldlM (decodeField ds b md path (decodeMsg ds b fuel))
              (Array.replicate md.fields.size (#[] : Array Val)) with
          | .error e => .error e
          | .ok buckets => finishMsg md path buckets md.fields.size [] []

/-- 意味: `decode` と同じ。入れ子の深さの上限を `depth` にする。 -/
def decodeWith (depth : Nat) (ds : Descriptors) (type : String) (b : ByteArray) :
    Except DecodeError Msg :=
  match ds.messageIndex? type with
  | none => .error ⟨.unknownMessageType, [type], s!"message type {type} is not in the descriptors"⟩
  | some i => decodeMsg ds b (min (b.size / 2 + 1) depth) i [type] 0 b.size

/-- 意味: 完全修飾名 `type` の型のメッセージとして、バイト列を読む。結果は、ワイヤ上に現れた
フィールドだけを名前で並べた木。記述で説明できない内容（未知のフィールド番号、繰り返しでない
フィールドの重複、型と合わない wire type、名前の無い列挙の番号、UTF-8 でない文字列、深すぎる
入れ子、oneof の複数のメンバー、欠けた必須フィールドなど。冒頭の一覧のとおり）は拒否する。

例: `optional int32 a = 1;` だけを持つ型 `T` について、バイト列 `08 05` は
`Msg.mk "T" [("a", [Val.int 5])]`、空のバイト列は `Msg.mk "T" []`。 -/
def decode (ds : Descriptors) (type : String) (b : ByteArray) : Except DecodeError Msg :=
  decodeWith maxDepth ds type b

/-! ## Encoding -/

/-- 意味: 宣言された型 `s` の値 `v` の、ワイヤ上の値。値の種類が型と合わない、または型の範囲に
ないときは拒否する。 -/
def wireOfScalar (s : Scalar) (v : Val) : Except String WireVal :=
  let range := Except.error "value outside the range of the declared type"
  match s, v with
  | .int64, .int i =>
    match unsigned64? i with
    | some n => .ok (.varint n.toUInt64)
    | none => range
  | .uint64, .nat n => if n < 18446744073709551616 then .ok (.varint n.toUInt64) else range
  | .int32, .int i =>
    match unsigned32? i, unsigned64? i with
    | some _, some n => .ok (.varint n.toUInt64)
    | _, _ => range
  | .uint32, .nat n => if n < 4294967296 then .ok (.varint n.toUInt64) else range
  | .sint32, .int i =>
    match unsigned32? i with
    | some _ => .ok (.varint (zigzag i).toUInt64)
    | none => range
  | .sint64, .int i =>
    match unsigned64? i with
    | some _ => .ok (.varint (zigzag i).toUInt64)
    | none => range
  | .bool, .bool b => .ok (.varint (if b then 1 else 0))
  | .fixed64, .nat n => if n < 18446744073709551616 then .ok (.fixed64 n.toUInt64) else range
  | .sfixed64, .int i =>
    match unsigned64? i with
    | some n => .ok (.fixed64 n.toUInt64)
    | none => range
  | .double, .double bits => .ok (.fixed64 bits)
  | .fixed32, .nat n => if n < 4294967296 then .ok (.fixed32 n.toUInt32) else range
  | .sfixed32, .int i =>
    match unsigned32? i with
    | some n => .ok (.fixed32 n.toUInt32)
    | none => range
  | .float, .float bits => .ok (.fixed32 bits)
  | .string, .str str => .ok (.bytes str.toUTF8)
  | .bytes, .bytes b => .ok (.bytes b)
  | _, _ => .error "value of a kind other than the declared type"

/-- 意味: 列挙型 `ed` の値（名前）の、ワイヤ上の値。宣言されていない名前は拒否する。 -/
def wireOfEnum (ed : EnumDesc) (v : Val) : Except String WireVal :=
  match v with
  | .enum name =>
    match ed.number? name with
    | none => .error s!"enum {ed.name} declares no value named {name}"
    | some i =>
      match unsigned64? i with
      | some n => .ok (.varint n.toUInt64)
      | none => .error "enum number outside int32"
  | _ => .error "value of a kind other than the declared type"

/-- Writes the occurrences of one field of scalar or enum values. -/
def emitValues (fd : FieldDesc) (ws : List WireVal) : ByteArray :=
  if fd.packed then emitField ByteArray.empty (fd.number, .bytes (emitPacked ws))
  else ws.foldl (fun acc w => emitField acc (fd.number, w)) ByteArray.empty

/-- The checks of `encodeMsg` over all fields of the type: required fields and oneofs. -/
def checkSlots (md : MsgDesc) (slots : Array (Option ByteArray)) :
    (i : Nat) → (seen : List Nat) → Except String Unit
  | 0, _ => .ok ()
  | i + 1, seen =>
    match md.fields[i]?, slots[i]? with
    | some fd, some slot =>
      if slot.isNone then
        if fd.label == .required then .error s!"required field {fd.name} of {md.name} is absent"
        else checkSlots md slots i seen
      else
        match fd.oneof with
        | some k =>
          if seen.contains k then
            .error s!"two members of oneof {md.oneofs[k]?.getD ""} of {md.name} are present"
          else checkSlots md slots i (k :: seen)
        | none => checkSlots md slots i seen
    | _, _ => .error "internal: field index outside the message"

/-- 意味: 表の `index` 番目の型のメッセージとして、`m` をバイト列に書く。`fuel` は入れ子の深さの
残り。 -/
def encodeMsg (ds : Descriptors) : (fuel : Nat) → (index : Nat) → Msg → Except String ByteArray
  | 0, _, _ => .error "messages are nested too deeply"
  | fuel + 1, index, .mk type fields =>
    match ds.messages[index]? with
    | none => .error "internal: message index outside the descriptors"
    | some md =>
      if md.messageSet then .error s!"{md.name} uses message_set_wire_format"
      else if type ≠ md.name then .error s!"a message of type {type} where {md.name} is declared"
      else do
        let slots ← fields.foldlM (init := Array.replicate md.fields.size (none : Option ByteArray))
          fun slots (name, vals) =>
            match md.fieldByName? name with
            | none => .error s!"{md.name} declares no field named {name}"
            | some (i, fd) =>
              let listed := (slots[i]?.getD none).isSome
              if listed then .error s!"field {name} of {md.name} is listed twice"
              else if vals.isEmpty then .error s!"field {name} of {md.name} is listed without a value"
              else if fd.label != .repeated && vals.length ≠ 1 then
                .error s!"field {name} of {md.name} is not repeated and has several values"
              else do
                let bytes ←
                  match fd.type with
                  | .message j =>
                    vals.foldlM (init := ByteArray.empty) fun acc v =>
                      match v with
                      | .msg sub => do
                        let sb ← encodeMsg ds fuel j sub
                        pure (emitField acc (fd.number, .bytes sb))
                      | _ => .error s!"field {name} of {md.name}: a value that is not a message"
                  | .scalar s =>
                    match vals.mapM (wireOfScalar s) with
                    | .ok ws => pure (emitValues fd ws)
                    | .error e => .error s!"field {name} of {md.name}: {e}"
                  | .enum j =>
                    match ds.enums[j]? with
                    | none => .error "internal: enum index outside the descriptors"
                    | some ed =>
                      match vals.mapM (wireOfEnum ed) with
                      | .ok ws => pure (emitValues fd ws)
                      | .error e => .error s!"field {name} of {md.name}: {e}"
                  | .group => .error s!"field {name} of {md.name} is a group"
                pure (slots.setIfInBounds i (some bytes))
        checkSlots md slots md.fields.size []
        pure (md.byNumber.foldl (init := ByteArray.empty) fun acc i =>
          match slots[i]?.getD none with
          | some bytes => acc ++ bytes
          | none => acc)

/-- 意味: メッセージをバイト列に書く。フィールドはフィールド番号の小さい順、繰り返しの値は並びの
順で、同じメッセージと記述からは常に同じバイト列になる。`decode` が返し得ないメッセージ（未知の
型・フィールド名、値の無いフィールド、型と合わない値、範囲外の値、宣言されていない列挙の名前、
oneof の複数のメンバー、欠けた必須フィールド、深すぎる入れ子）は拒否する。フィールドの並びの順は
問わない。

例: `optional int32 a = 1;` だけを持つ型 `T` について、`Msg.mk "T" [("a", [Val.int 5])]` は
バイト列 `08 05`。 -/
def encode (ds : Descriptors) (m : Msg) : Except String ByteArray :=
  match ds.messageIndex? m.type with
  | none => .error s!"message type {m.type} is not in the descriptors"
  | some i => encodeMsg ds maxDepth i m

end Flowtract.Proto
