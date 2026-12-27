import Flowtract.Proto.Wire

/-!
# Flowtract.Proto.Descriptor — the message types of an analyzer build, read from its descriptor set

A serialized message says nothing about its own type: field numbers and raw values only.
What a field number means is told by the descriptors that the build of the analyzer emits
next to the module (`protoc --descriptor_set_out --include_imports`, a serialized
`google.protobuf.FileDescriptorSet`). This module reads that descriptor set into a lookup
table `Descriptors`: every message type with its fields (name, number, label, type, packed
or not, oneof membership) and every enum type with its values, by fully qualified name
(`package.Outer.Inner`, without a leading dot).

The descriptor set is itself a protobuf message, of the types of `descriptor.proto`. Its
field numbers are the only ones transcribed here by hand; everything else is read by name
through the table this module builds.

What is refused (`Descriptors.ofFileDescriptorSet` answers with an error text):

* bytes that are not a well-formed message (`Flowtract.Proto.Wire.parseRange`), a field of a
  descriptor message with the wrong wire type, a non-repeated field of a descriptor message
  that occurs twice, a text that is not UTF-8;
* a field number that this reader does not know in `FileDescriptorSet`,
  `FileDescriptorProto`, `DescriptorProto`, `FieldDescriptorProto`, `EnumDescriptorProto`,
  `EnumValueDescriptorProto`, `OneofDescriptorProto` and `ExtensionRange` (a newer
  `descriptor.proto` may say something this reader would otherwise miss);
* a file whose syntax is neither proto2 (also when not stated) nor proto3, and `features`
  in the options of a field or of a message (editions can change the wire encoding);
* a file with an `edition` (syntax `editions`) in which a message — nested ones included —
  declares a field or an extension, or which declares an extension at file level. A file
  with an edition is accepted exactly when it declares **no field at all**: then it
  contributes type names (empty messages, enums) only, and no feature of an edition can
  change the encoding of anything this reader describes. (The descriptor set of the
  analyzer has one such file, with one empty message and one enum.) In such a file, and
  only there, the `visibility` of a message or an enum (edition 2024; who may refer to the
  name, nothing about the encoding) is accepted and ignored;
* a message, enum, field or oneof without a name, a field without number, label or type, an
  unknown label or type number, a field number outside 1 … 2^29 - 1;
* a type name that is not fully qualified (no leading dot) or names no message / enum of
  the set, a type name on a scalar field, a missing type name on a message, enum or group
  field;
* two types (messages or enums) with the same fully qualified name;
* two fields of a message — extensions included — with the same number or the same name;
* two values of an enum with the same name (two names for one number are accepted);
* `packed = true` on a field that is not a repeated scalar number or enum;
* a oneof index outside the oneofs of the message, or on a field that is not optional;
* an extension whose extendee is no message of the set, whose number lies in no extension
  range of the extendee, or that is a member of a oneof.

Read and kept without refusing, because only messages that are actually decoded matter: a
group field (`FieldType.group`) and a message with `message_set_wire_format`; decoding or
encoding a message of such a type is refused in `Flowtract.Proto.Decode`.

Ignored, and why this is sound for decoding: `dependency`, `public_dependency`,
`weak_dependency`, services, source code info, file options, `json_name`, reserved ranges
and names, enum and enum-value options, oneof options and extension-range options do not
change the wire encoding of a message; `default_value` is not applied because a decoded
message lists exactly the fields present on the wire; the other options of fields and
messages (`deprecated`, `lazy`, custom options, …) do not change the encoding under proto2
and proto3. `map_entry` is recorded; a map field is read as the repeated entry message it
is.

Extensions that the set declares become fields of the message they extend, after its own
fields, under the name `[fully.qualified.extension_name]` (the notation of the protobuf
text format).

Trust boundary: that the descriptor set describes the module that wrote the messages is not
checked here and cannot be; both come from the same pinned build. A descriptor set of
another build shows itself, where it differs, as unknown field numbers or wrong wire types,
which are refused; two fields of the same wire type swapped in a wrong descriptor set would
not be noticed.
-/

namespace Flowtract.Proto

open Wire

/-- 意味: スカラー型（メッセージ・列挙・グループ以外のフィールドの型）。 -/
inductive Scalar where
  | double | float | int64 | uint64 | int32 | fixed64 | fixed32 | bool | string | bytes
  | uint32 | sfixed32 | sfixed64 | sint32 | sint64
  deriving DecidableEq, Repr, Inhabited

/-- 意味: `descriptor.proto` の型番号に対応するスカラー型。メッセージ（11）、列挙（14）、
グループ（10）、未知の番号は「なし」。 -/
def Scalar.ofNumber? : Nat → Option Scalar
  | 1 => some .double | 2 => some .float | 3 => some .int64 | 4 => some .uint64
  | 5 => some .int32 | 6 => some .fixed64 | 7 => some .fixed32 | 8 => some .bool
  | 9 => some .string | 12 => some .bytes | 13 => some .uint32 | 15 => some .sfixed32
  | 16 => some .sfixed64 | 17 => some .sint32 | 18 => some .sint64 | _ => none

/-- 意味: 1 つの値の wire type の番号（packed でない形）。 -/
def Scalar.wireType : Scalar → Nat
  | .double | .fixed64 | .sfixed64 => 1
  | .float | .fixed32 | .sfixed32 => 5
  | .string | .bytes => 2
  | _ => 0

/-- 意味: 繰り返しフィールドを packed 形式で書ける型か（文字列とバイト列以外のスカラー）。 -/
def Scalar.packable : Scalar → Bool
  | .string | .bytes => false
  | _ => true

/-- 意味: フィールドの型。メッセージと列挙は、`Descriptors` の表の中の位置で指す。 -/
inductive FieldType where
  | scalar (s : Scalar)
  | message (index : Nat)
  | enum (index : Nat)
  /-- A group field: recorded, never decoded. -/
  | group
  deriving DecidableEq, Repr, Inhabited

/-- 意味: フィールドのラベル。 -/
inductive Label where
  | optional | required | repeated
  deriving DecidableEq, Repr, Inhabited

/-- 意味: 1 つのフィールドの記述。`typeName` はメッセージ・列挙・グループの型の完全修飾名
（スカラーでは空）。`packed` は書くときに packed 形式を使うか。`oneof` は属する oneof の番号。
`extension` は、他の場所で宣言された拡張フィールドか。 -/
structure FieldDesc where
  name : String
  number : Nat
  label : Label
  type : FieldType
  typeName : String
  packed : Bool
  oneof : Option Nat
  proto3Optional : Bool
  extension : Bool
  deriving DecidableEq, Repr, Inhabited

/-- 意味: 1 つのメッセージ型の記述。`fields` は宣言の順（拡張はその後）。`byNumber` は、
`fields` の位置をフィールド番号の小さい順に並べたもの。 -/
structure MsgDesc where
  name : String
  fields : Array FieldDesc
  byNumber : Array Nat
  oneofs : Array String
  proto3 : Bool
  mapEntry : Bool
  messageSet : Bool
  deriving DecidableEq, Repr, Inhabited

/-- 意味: 1 つの列挙型の記述。値は名前と番号の組で、宣言の順。 -/
structure EnumDesc where
  name : String
  values : Array (String × Int)
  deriving DecidableEq, Repr, Inhabited

/-- 意味: 1 つのビルドのすべてのメッセージ型と列挙型の表。 -/
structure Descriptors where
  messages : Array MsgDesc
  enums : Array EnumDesc
  deriving DecidableEq, Repr, Inhabited

namespace Descriptors

/-- 意味: 完全修飾名（先頭のドットなし）のメッセージ型の、表の中の位置。 -/
def messageIndex? (ds : Descriptors) (name : String) : Option Nat :=
  ds.messages.findIdx? (·.name == name)

/-- 意味: 完全修飾名のメッセージ型の記述。 -/
def message? (ds : Descriptors) (name : String) : Option MsgDesc :=
  ds.messages.find? (·.name == name)

/-- 意味: 完全修飾名の列挙型の記述。 -/
def enum? (ds : Descriptors) (name : String) : Option EnumDesc :=
  ds.enums.find? (·.name == name)

end Descriptors

/-- 意味: フィールド番号 `number` のフィールドの、`fields` の中の位置と記述。 -/
def MsgDesc.fieldByNumber? (md : MsgDesc) (number : Nat) : Option (Nat × FieldDesc) :=
  match md.fields.findIdx? (·.number == number) with
  | some i => md.fields[i]?.map (fun f => (i, f))
  | none => none

/-- 意味: 名前 `name` のフィールドの、`fields` の中の位置と記述。 -/
def MsgDesc.fieldByName? (md : MsgDesc) (name : String) : Option (Nat × FieldDesc) :=
  match md.fields.findIdx? (·.name == name) with
  | some i => md.fields[i]?.map (fun f => (i, f))
  | none => none

/-- 意味: 番号 `number` の値の名前（同じ番号の値が複数あれば、最初に宣言されたもの）。 -/
def EnumDesc.name? (ed : EnumDesc) (number : Int) : Option String :=
  (ed.values.find? (·.2 == number)).map (·.1)

/-- 意味: 名前 `name` の値の番号。 -/
def EnumDesc.number? (ed : EnumDesc) (name : String) : Option Int :=
  (ed.values.find? (·.1 == name)).map (·.2)

/-! ## Reading the messages of `descriptor.proto` by hand -/

namespace Descriptor

/-- The declared nesting depth of messages beyond which a descriptor set is refused. -/
def maxNesting : Nat := 64

/-- A field as the descriptor states it, before type names are resolved. -/
structure RawField where
  name : String
  number : Nat
  label : Label
  type : Nat
  typeName : Option String
  extendee : Option String
  packed : Option Bool
  oneofIndex : Option Nat
  proto3Optional : Bool

/-- A message as the descriptor states it, with its fully qualified name. -/
structure RawMsg where
  name : String
  fields : List RawField
  oneofs : List String
  ranges : List (Nat × Nat)
  proto3 : Bool
  mapEntry : Bool
  messageSet : Bool

/-- An extension with the scope (package or message) that declares it. -/
structure RawExt where
  scope : String
  proto3 : Bool
  field : RawField

/-- Everything a descriptor set declares, flat. -/
structure Raw where
  msgs : Array RawMsg := #[]
  enums : Array EnumDesc := #[]
  exts : Array RawExt := #[]

def qualify (scope name : String) : String :=
  if scope = "" then name else scope ++ "." ++ name

/-- Refuses a field number the reader of message `what` does not know. -/
def checkKnown (what : String) (known : List Nat) (fs : List (Nat × Item)) :
    Except String Unit :=
  match fs.find? (fun f => !known.contains f.1) with
  | some f => .error s!"{what}: field number {f.1} is not known to the descriptor reader"
  | none => .ok ()

def all (fs : List (Nat × Item)) (n : Nat) : List Item :=
  fs.filterMap (fun f => if f.1 = n then some f.2 else none)

def one? (what : String) (fs : List (Nat × Item)) (n : Nat) : Except String (Option Item) :=
  match all fs n with
  | [] => .ok none
  | [v] => .ok (some v)
  | _ => .error s!"{what}: field number {n} occurs more than once"

/-- A length-delimited value, as its range in the buffer. -/
def asSpan (what : String) (n : Nat) : Item → Except String (Nat × Nat)
  | .span start stop => .ok (start, stop)
  | _ => .error s!"{what}: field number {n} has the wrong wire type"

def asNat (what : String) (n : Nat) : Item → Except String Nat
  | .varint v => .ok v.toNat
  | _ => .error s!"{what}: field number {n} has the wrong wire type"

def asStr (b : ByteArray) (what : String) (n : Nat) (v : Item) : Except String String := do
  let r ← asSpan what n v
  match String.fromUTF8? (b.extract r.1 r.2) with
  | some s => .ok s
  | none => .error s!"{what}: field number {n} is not UTF-8"

def str? (b : ByteArray) (what : String) (fs : List (Nat × Item)) (n : Nat) :
    Except String (Option String) := do
  match ← one? what fs n with
  | none => pure none
  | some v => some <$> asStr b what n v

def nat? (what : String) (fs : List (Nat × Item)) (n : Nat) : Except String (Option Nat) := do
  match ← one? what fs n with
  | none => pure none
  | some v => some <$> asNat what n v

def bool? (what : String) (fs : List (Nat × Item)) (n : Nat) : Except String (Option Bool) := do
  match ← nat? what fs n with
  | none => pure none
  | some 0 => pure (some false)
  | some 1 => pure (some true)
  | some _ => .error s!"{what}: field number {n} is not a boolean"

def span? (what : String) (fs : List (Nat × Item)) (n : Nat) :
    Except String (Option (Nat × Nat)) := do
  match ← one? what fs n with
  | none => pure none
  | some v => some <$> asSpan what n v

def spans (what : String) (fs : List (Nat × Item)) (n : Nat) : Except String (List (Nat × Nat)) :=
  (all fs n).mapM (asSpan what n)

def name! (b : ByteArray) (what : String) (fs : List (Nat × Item)) : Except String String := do
  match ← str? b what fs 1 with
  | some s => if s = "" then .error s!"{what}: empty name" else pure s
  | none => .error s!"{what}: no name"

/-- An `int32` written as a varint (negative values are sign-extended to 64 bits). -/
def int32OfVarint (what : String) (n : Nat) : Except String Int :=
  if n < 2147483648 then .ok n
  else if 18446744071562067968 ≤ n then .ok ((n : Int) - 18446744073709551616)
  else .error s!"{what}: number outside int32"

/-! Every reader below reads the range `r` of the buffer `b` as one message. -/

def readField (b : ByteArray) (r : Nat × Nat) : Except String RawField := do
  let what := "FieldDescriptorProto"
  let fs ← parseRange b r.1 r.2
  checkKnown what [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17] fs
  let name ← name! b what fs
  let some number ← nat? what fs 3 | .error s!"{what} {name}: no number"
  let label ←
    match ← nat? what fs 4 with
    | some 1 => pure Label.optional
    | some 2 => pure Label.required
    | some 3 => pure Label.repeated
    | some _ => .error s!"{what} {name}: unknown label"
    | none => .error s!"{what} {name}: no label"
  let some type ← nat? what fs 5 | .error s!"{what} {name}: no type"
  let packed ←
    match ← span? what fs 8 with
    | none => pure none
    | some o => do
      let os ← parseRange b o.1 o.2
      if (all os 21).isEmpty then bool? "FieldOptions" os 2
      else .error s!"{what} {name}: features (editions) are not supported"
  pure {
    name, number, label, type
    typeName := ← str? b what fs 6
    extendee := ← str? b what fs 2
    packed
    oneofIndex := ← nat? what fs 9
    proto3Optional := (← bool? what fs 17).getD false }

def readEnumValue (b : ByteArray) (r : Nat × Nat) : Except String (String × Int) := do
  let what := "EnumValueDescriptorProto"
  let fs ← parseRange b r.1 r.2
  checkKnown what [1, 2, 3] fs
  let name ← name! b what fs
  let some n ← nat? what fs 2 | .error s!"{what} {name}: no number"
  pure (name, ← int32OfVarint s!"{what} {name}" n)

def readEnum (b : ByteArray) (edition : Bool) (scope : String) (r : Nat × Nat) :
    Except String EnumDesc := do
  let what := "EnumDescriptorProto"
  let fs ← parseRange b r.1 r.2
  checkKnown what (if edition then [1, 2, 3, 4, 5, 6] else [1, 2, 3, 4, 5]) fs
  let name ← name! b what fs
  let values ← (← spans what fs 2).mapM (readEnumValue b)
  pure { name := qualify scope name, values := values.toArray }

def readRange (b : ByteArray) (r : Nat × Nat) : Except String (Nat × Nat) := do
  let what := "ExtensionRange"
  let fs ← parseRange b r.1 r.2
  checkKnown what [1, 2, 3] fs
  let some s ← nat? what fs 1 | .error s!"{what}: no start"
  let some e ← nat? what fs 2 | .error s!"{what}: no end"
  pure (s, e)

def readOneof (b : ByteArray) (r : Nat × Nat) : Except String String := do
  let what := "OneofDescriptorProto"
  let fs ← parseRange b r.1 r.2
  checkKnown what [1, 2] fs
  name! b what fs

/-- The fields that are declared `string` and that the analyzer fills with bytes. The parse tree has the value of a BYTES literal as it is, and `b'\xff'` is no UTF-8.
A string and bytes are written the same way, so such a field is read as bytes, and nothing of it is lost. -/
def bytesInText : List (String × String) := [("googlesql.ASTBytesLiteralProto", "bytes_value")]

/-- The field `f` of the message `message`, as bytes if it is one of `bytesInText`. -/
def RawField.asWritten (message : String) (f : RawField) : RawField :=
  if f.type = 9 && bytesInText.contains (message, f.name) then { f with type := 12 } else f

/-- Reads one `DescriptorProto` and the messages nested in it into `raw`. `edition`: the
file has an edition; its messages must not declare a field or an extension. -/
def readMsg (b : ByteArray) (proto3 edition : Bool) :
    (fuel : Nat) → (scope : String) → Raw → (r : Nat × Nat) → Except String Raw
  | 0, _, _, _ => .error "messages are nested too deeply in the descriptor set"
  | fuel + 1, scope, raw, r => do
    let what := "DescriptorProto"
    let fs ← parseRange b r.1 r.2
    checkKnown what (if edition then [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
      else [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) fs
    let name := qualify scope (← name! b what fs)
    if edition && !((all fs 2).isEmpty && (all fs 6).isEmpty) then
      .error s!"{what} {name}: a field or an extension in a file with an edition is not supported"
    let fields := (← (← spans what fs 2).mapM (readField b)).map (RawField.asWritten name)
    let oneofs ← (← spans what fs 8).mapM (readOneof b)
    let ranges ← (← spans what fs 5).mapM (readRange b)
    let (mapEntry, messageSet) ←
      match ← span? what fs 7 with
      | none => pure (false, false)
      | some o => do
        let os ← parseRange b o.1 o.2
        if (all os 12).isEmpty then
          pure ((← bool? "MessageOptions" os 7).getD false,
                (← bool? "MessageOptions" os 1).getD false)
        else .error s!"{what} {name}: features (editions) are not supported"
    let enums ← (← spans what fs 4).mapM (readEnum b edition name)
    let exts ← (← spans what fs 6).mapM (readField b)
    let raw : Raw := {
      msgs := raw.msgs.push { name, fields, oneofs, ranges, proto3, mapEntry, messageSet }
      enums := raw.enums ++ enums
      exts := raw.exts ++ exts.map (fun f => ({ scope := name, proto3, field := f } : RawExt)) }
    (← spans what fs 3).foldlM (fun raw nr => readMsg b proto3 edition fuel name raw nr) raw

def readFile (b : ByteArray) (raw : Raw) (r : Nat × Nat) : Except String Raw := do
  let what := "FileDescriptorProto"
  let fs ← parseRange b r.1 r.2
  checkKnown what [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] fs
  let package := (← str? b what fs 2).getD ""
  let hasEdition := (← nat? what fs 14).isSome
  let (proto3, edition) ←
    match ← str? b what fs 12 with
    | none => pure (false, false)
    | some "proto2" => pure (false, false)
    | some "proto3" => pure (true, false)
    | some "editions" => pure (false, true)
    | some s => .error s!"{what}: syntax {s} is not supported"
  if hasEdition != edition then
    .error s!"{what}: an edition without syntax editions, or syntax editions without an edition"
  if edition && !(all fs 7).isEmpty then
    .error s!"{what}: an extension in a file with an edition is not supported"
  let enums ← (← spans what fs 5).mapM (readEnum b edition package)
  let exts ← (← spans what fs 7).mapM (readField b)
  let raw : Raw := {
    msgs := raw.msgs
    enums := raw.enums ++ enums
    exts := raw.exts ++ exts.map (fun f => ({ scope := package, proto3, field := f } : RawExt)) }
  (← spans what fs 4).foldlM (fun raw mr => readMsg b proto3 edition maxNesting package raw mr) raw

def readSet (b : ByteArray) : Except String Raw := do
  let what := "FileDescriptorSet"
  let fs ← parseRange b 0 b.size
  checkKnown what [1] fs
  (← spans what fs 1).foldlM (readFile b) {}

/-! ## Resolving names and checking the table -/

/-- The first entry that occurs again later in the list. -/
def firstDup : List String → Option String
  | [] => none
  | x :: xs => if xs.contains x then some x else firstDup xs

/-- The first number that occurs again later in the list. -/
def firstDupNat : List Nat → Option Nat
  | [] => none
  | x :: xs => if xs.contains x then some x else firstDupNat xs

/-- A fully qualified type name as descriptors write it (`.pkg.Name`) without the dot. -/
def absolute (where_ : String) (s : String) : Except String String :=
  match s.toList with
  | '.' :: cs => .ok (String.ofList cs)
  | _ => .error s!"{where_}: type name {s} is not fully qualified"

def resolveField (raw : Raw) (owner : String) (proto3 : Bool) (oneofCount : Nat)
    (extension : Bool) (f : RawField) : Except String FieldDesc := do
  let where_ := s!"field {owner}.{f.name}"
  if f.number = 0 ∨ maxFieldNumber < f.number then
    .error s!"{where_}: field number {f.number} is out of range"
  let (type, typeName) ←
    match Scalar.ofNumber? f.type, f.typeName with
    | some s, none => pure (FieldType.scalar s, "")
    | some _, some _ => .error s!"{where_}: type name on a scalar field"
    | none, none => .error s!"{where_}: unknown type number or missing type name"
    | none, some tn => do
      let tn ← absolute where_ tn
      match f.type with
      | 11 =>
        match raw.msgs.findIdx? (·.name == tn) with
        | some i => pure (FieldType.message i, tn)
        | none => .error s!"{where_}: message type {tn} is not in the descriptor set"
      | 14 =>
        match raw.enums.findIdx? (·.name == tn) with
        | some i => pure (FieldType.enum i, tn)
        | none => .error s!"{where_}: enum type {tn} is not in the descriptor set"
      | 10 => pure (FieldType.group, tn)
      | _ => .error s!"{where_}: unknown type number"
  let packable :=
    f.label == .repeated &&
      (match type with
       | .scalar s => s.packable
       | .enum _ => true
       | _ => false)
  let packed ←
    match f.packed with
    | some true =>
      if packable then pure true
      else .error s!"{where_}: packed on a field that cannot be packed"
    | some false => pure false
    | none => pure (proto3 && packable)
  let oneof ←
    match f.oneofIndex with
    | none => pure none
    | some i =>
      if extension then .error s!"{where_}: an extension in a oneof"
      else if f.label != .optional then .error s!"{where_}: a oneof member that is not optional"
      else if i < oneofCount then pure (some i)
      else .error s!"{where_}: oneof index out of range"
  pure {
    name := if extension then "[" ++ owner ++ "." ++ f.name ++ "]" else f.name
    number := f.number, label := f.label, type, typeName, packed, oneof
    proto3Optional := f.proto3Optional, extension }

/-- Inserts position `i` into positions sorted by field number. -/
def insertByNumber (fields : Array FieldDesc) (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j :: js =>
    if (fields[i]?.map (·.number)).getD 0 < (fields[j]?.map (·.number)).getD 0 then i :: j :: js
    else j :: insertByNumber fields i js

/-- The positions of `fields` in ascending order of field number. -/
def sortByNumber (fields : Array FieldDesc) : Array Nat :=
  ((List.range fields.size).foldr (insertByNumber fields) []).toArray

def resolveMsg (raw : Raw) (m : RawMsg) : Except String MsgDesc := do
  let fields ← m.fields.mapM (resolveField raw m.name m.proto3 m.oneofs.length false)
  pure {
    name := m.name, fields := fields.toArray, byNumber := #[], oneofs := m.oneofs.toArray
    proto3 := m.proto3, mapEntry := m.mapEntry, messageSet := m.messageSet }

/-- Adds one declared extension to the message it extends. -/
def addExtension (raw : Raw) (msgs : Array MsgDesc) (e : RawExt) : Except String (Array MsgDesc) := do
  let where_ := s!"extension {qualify e.scope e.field.name}"
  let some ext := e.field.extendee | .error s!"{where_}: no extendee"
  let ext ← absolute where_ ext
  let some i := raw.msgs.findIdx? (·.name == ext)
    | .error s!"{where_}: extended message {ext} is not in the descriptor set"
  let some rm := raw.msgs[i]? | .error "internal: message index"
  if !rm.ranges.any (fun r => r.1 ≤ e.field.number && e.field.number < r.2) then
    .error s!"{where_}: number {e.field.number} is in no extension range of {ext}"
  let f ← resolveField raw e.scope e.proto3 0 true e.field
  let f : FieldDesc := { f with name := "[" ++ qualify e.scope e.field.name ++ "]" }
  pure (msgs.modify i (fun md => { md with fields := md.fields.push f }))

def finishMsg (md : MsgDesc) : Except String MsgDesc := do
  let fs := md.fields.toList
  if let some n := firstDupNat (fs.map (·.number)) then
    .error s!"message {md.name}: field number {n} is declared twice"
  if let some n := firstDup (fs.map (·.name)) then
    .error s!"message {md.name}: field name {n} is declared twice"
  pure ({ md with byNumber := sortByNumber md.fields } : MsgDesc)

end Descriptor

/-- 意味: 型の表が「名前と番号で取り違えが起きない」形か。どのメッセージ型でも 2 つのフィールドが
同じ番号や同じ名前を持たず、どの列挙型でも 2 つの値が同じ名前を持たない。`decode` が何も失わない
こと（`Flowtract.Proto.decode_injective`）は、この形の表について述べる。
`Descriptors.ofFileDescriptorSet` が答える表は必ずこの形である（`ofFileDescriptorSet_wf`）。

例: `optional int32 a = 1; optional int32 a = 2;` を持つ型のある表は、この形でない。 -/
def Descriptors.wf (ds : Descriptors) : Bool :=
  ds.messages.all (fun md =>
    (Descriptor.firstDupNat (md.fields.toList.map (·.number))).isNone &&
      (Descriptor.firstDup (md.fields.toList.map (·.name))).isNone) &&
    ds.enums.all (fun ed => (Descriptor.firstDup (ed.values.toList.map (·.1))).isNone)

open Descriptor in
/-- 意味: 直列化された `google.protobuf.FileDescriptorSet` から、型の表を作る。説明できない内容
（未知のフィールド、proto2・proto3 以外の構文、解決できない型名、重複する型名・フィールド番号・
フィールド名・列挙値の名前など。冒頭の一覧のとおり）があれば、理由を付けて拒否する。答える表は
必ず `Descriptors.wf` を満たす。 -/
def Descriptors.ofFileDescriptorSet (b : ByteArray) : Except String Descriptors := do
  let raw ← readSet b
  if let some n := firstDup (raw.msgs.toList.map (·.name) ++ raw.enums.toList.map (·.name)) then
    .error s!"type {n} is declared twice"
  let msgs ← raw.msgs.mapM (resolveMsg raw)
  let msgs ← raw.exts.foldlM (addExtension raw) msgs
  let msgs ← msgs.mapM finishMsg
  let ds : Descriptors := { messages := msgs, enums := raw.enums }
  if ds.wf then pure ds
  else
    match raw.enums.toList.findSome? (fun ed =>
        (firstDup (ed.values.toList.map (·.1))).map (fun n => (ed.name, n))) with
    | some (e, n) => .error s!"enum {e}: value name {n} is declared twice"
    | none => .error "internal: a field number or a field name is declared twice"

/-- 題名: 記述子集合から読んだ型の表では、フィールドの番号と名前、列挙値の名前が重複しない

**`Descriptors.ofFileDescriptorSet` が答える表では、どのメッセージ型でもフィールドの番号と名前が
重複せず、どの列挙型でも値の名前が重複しない。**

変数:
* `b` — 直列化された記述子集合。
* `ds` — 答えられた型の表。 -/
theorem Descriptors.ofFileDescriptorSet_wf {b : ByteArray} {ds : Descriptors}
    (h : Descriptors.ofFileDescriptorSet b = .ok ds) : ds.wf = true := by
  unfold Descriptors.ofFileDescriptorSet at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' (split at h <;> try (first | cases h | contradiction))
  assumption

/-- A list without a repeated entry: equal entries are at equal positions. -/
theorem Descriptor.firstDup_none {l : List String} (h : Descriptor.firstDup l = none) :
    ∀ (i j : Nat) (x : String), l[i]? = some x → l[j]? = some x → i = j := by
  induction l with
  | nil => intro i j x hi; simp at hi
  | cons a as ih =>
    intro i j x hi hj
    rw [Descriptor.firstDup] at h
    by_cases ha : a ∈ as
    · simp [ha] at h
    · simp only [List.contains_eq_mem, ha, decide_false, Bool.false_eq_true, ite_false] at h
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          simp only [List.getElem?_cons_succ] at hj
          exact absurd (hi ▸ List.mem_of_getElem? hj) ha
      | succ i =>
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
          simp only [List.getElem?_cons_succ] at hi
          exact absurd (hj ▸ List.mem_of_getElem? hi) ha
        | succ j =>
          simp only [List.getElem?_cons_succ] at hi hj
          rw [ih h i j x hi hj]

/-- A list without a repeated number: equal numbers are at equal positions. -/
theorem Descriptor.firstDupNat_none {l : List Nat} (h : Descriptor.firstDupNat l = none) :
    ∀ (i j : Nat) (x : Nat), l[i]? = some x → l[j]? = some x → i = j := by
  induction l with
  | nil => intro i j x hi; simp at hi
  | cons a as ih =>
    intro i j x hi hj
    rw [Descriptor.firstDupNat] at h
    by_cases ha : a ∈ as
    · simp [ha] at h
    · simp only [List.contains_eq_mem, ha, decide_false, Bool.false_eq_true, ite_false] at h
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          simp only [List.getElem?_cons_succ] at hj
          exact absurd (hi ▸ List.mem_of_getElem? hj) ha
      | succ i =>
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
          simp only [List.getElem?_cons_succ] at hi
          exact absurd (hj ▸ List.mem_of_getElem? hi) ha
        | succ j =>
          simp only [List.getElem?_cons_succ] at hi hj
          rw [ih h i j x hi hj]

end Flowtract.Proto
