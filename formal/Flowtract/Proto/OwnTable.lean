import Flowtract.Proto.Decode

/-!
# Flowtract.Proto.OwnTable — the descriptor set read by its own names

`Descriptors.ofFileDescriptorSet` has to know the field numbers of `descriptor.proto` before any table exists: they are written by hand. But the descriptor set of the analyzer holds
`descriptor.proto` itself. So the set can be decoded once more, by the table that was made of it, as a message of the type `google.protobuf.FileDescriptorSet`, and
the table can be made a second time from that message, by the official names of the fields and of the enum values, without a number (`rawOf`). `Descriptors.checked` demands that both agree.
-/

namespace Flowtract.Proto

namespace Descriptor

deriving instance DecidableEq for RawField, RawMsg, RawExt, Raw

/-- 意味: `descriptor.proto` の `FieldDescriptorProto.Type` の名前、`RawField.type` での番号、スカラー型。 -/
def typeNames : List (String × Nat × Option Scalar) :=
  [("TYPE_DOUBLE", 1, some .double), ("TYPE_FLOAT", 2, some .float), ("TYPE_INT64", 3, some .int64), ("TYPE_UINT64", 4, some .uint64), ("TYPE_INT32", 5, some .int32),
    ("TYPE_FIXED64", 6, some .fixed64), ("TYPE_FIXED32", 7, some .fixed32), ("TYPE_BOOL", 8, some .bool), ("TYPE_STRING", 9, some .string), ("TYPE_GROUP", 10, none),
    ("TYPE_MESSAGE", 11, none), ("TYPE_BYTES", 12, some .bytes), ("TYPE_UINT32", 13, some .uint32), ("TYPE_ENUM", 14, none), ("TYPE_SFIXED32", 15, some .sfixed32),
    ("TYPE_SFIXED64", 16, some .sfixed64), ("TYPE_SINT32", 17, some .sint32), ("TYPE_SINT64", 18, some .sint64)]

/-- 題名: 型の番号は、公式の名前のとおりのスカラー型を指す -/
theorem typeNames_right : ∀ t ∈ typeNames, Scalar.ofNumber? t.2.1 = t.2.2 := by decide

/-! ## Values by the name of the field -/

def msgs (f : String) (m : Msg) : List Msg := ((m.get? f).getD []).filterMap fun | .msg x => some x | _ => none

def text? (f : String) (m : Msg) : Option String := match m.get? f with | some [.str s] => some s | _ => none

def number? (f : String) (m : Msg) : Option Nat := match m.get? f with | some [.int n] => some n.toNat | _ => none

def flag? (f : String) (m : Msg) : Option Bool := match m.get? f with | some [.bool b] => some b | _ => none

def label? (m : Msg) : Option Label :=
  match m.get? "label" with
  | some [.enum "LABEL_OPTIONAL"] => some .optional
  | some [.enum "LABEL_REQUIRED"] => some .required
  | some [.enum "LABEL_REPEATED"] => some .repeated
  | _ => none

def type? (m : Msg) : Option Nat := match m.get? "type" with | some [.enum n] => (typeNames.lookup n).map (·.1) | _ => none

/-! ## The table, by names -/

def fieldOf (m : Msg) : Option RawField := do
  pure {
    name := ← text? "name" m, number := ← number? "number" m, label := ← label? m, type := ← type? m, typeName := text? "type_name" m, extendee := text? "extendee" m
    packed := (msgs "options" m).head?.bind (flag? "packed"), oneofIndex := number? "oneof_index" m, proto3Optional := (flag? "proto3_optional" m).getD false }

def enumOf (scope : String) (m : Msg) : Option EnumDesc := do
  let vs ← (msgs "value" m).mapM fun v => do
    match v.get? "number" with
    | some [.int n] => pure (← text? "name" v, n)
    | _ => none
  pure { name := qualify scope (← text? "name" m), values := vs.toArray }

def messageOf (proto3 : Bool) : (fuel : Nat) → (scope : String) → Raw → Msg → Option Raw
  | 0, _, _, _ => none
  | fuel + 1, scope, raw, m => do
    let name := qualify scope (← text? "name" m)
    let options := (msgs "options" m).head?
    let raw : Raw := {
      msgs := raw.msgs.push {
        name, fields := (← (msgs "field" m).mapM fieldOf).map (RawField.asWritten name), oneofs := ← (msgs "oneof_decl" m).mapM (text? "name")
        ranges := ← (msgs "extension_range" m).mapM fun r => do pure (← number? "start" r, ← number? "end" r)
        proto3, mapEntry := (options.bind (flag? "map_entry")).getD false, messageSet := (options.bind (flag? "message_set_wire_format")).getD false }
      enums := raw.enums ++ (← (msgs "enum_type" m).mapM (enumOf name))
      exts := raw.exts ++ (← (msgs "extension" m).mapM fieldOf).map fun f => ({ scope := name, proto3, field := f } : RawExt) }
    (msgs "nested_type" m).foldlM (messageOf proto3 fuel name) raw

def fileOf (raw : Raw) (m : Msg) : Option Raw := do
  let package := (text? "package" m).getD ""
  let proto3 := text? "syntax" m == some "proto3"
  let raw : Raw := {
    msgs := raw.msgs
    enums := raw.enums ++ (← (msgs "enum_type" m).mapM (enumOf package))
    exts := raw.exts ++ (← (msgs "extension" m).mapM fieldOf).map fun f => ({ scope := package, proto3, field := f } : RawExt) }
  (msgs "message_type" m).foldlM (messageOf proto3 maxNesting package) raw

/-- 意味: `google.protobuf.FileDescriptorSet` のメッセージ `m` が述べる、すべての型の宣言。項目と列挙値の公式の名前だけで読み、番号を使わない。 -/
def rawOf (m : Msg) : Option Raw := (msgs "file" m).foldlM fileOf {}

/-- The messages whose options say how a type is written: `packed`, `map_entry`, `message_set_wire_format`. -/
def optionsRead : List String := ["google.protobuf.FieldDescriptorProto", "google.protobuf.DescriptorProto"]

/-- 意味: 型を述べない項目を、中を見ないバイト列として読む形にした項目。`options` のうち `optionsRead` にあるメッセージのもの以外と、拡張された（ほかのファイルが付け加えた）
項目が、それに当たる。protoc は、1 つの付け加えた項目を、いくつかに分けて書くことがある。 -/
def unopened (owner : String) (f : FieldDesc) : FieldDesc :=
  if (f.name = "options" ∧ !optionsRead.contains owner) ∨ f.extension then
    { f with label := .repeated, type := match f.type with | .message _ => .scalar .bytes | t => t }
  else f

end Descriptor

/-- 意味: 記述子集合そのものを読むための表。型を述べない項目を、中を見ないで読む（`Descriptor.unopened`）。 -/
def Descriptors.forItself (ds : Descriptors) : Descriptors := { ds with messages := ds.messages.map fun m => { m with fields := m.fields.map (Descriptor.unopened m.name) } }

open Descriptor in
/-- 意味: 記述子集合から読んだ型の表 `ds` が、記述子集合が自分について述べることと合うこと。同じバイト列 `b` を、`ds` を使って（型を述べない項目は開かずに） `google.protobuf.FileDescriptorSet` として復号し、
公式の名前だけで読んだ宣言が、番号で読んだ宣言と同じである。 -/
def Descriptors.SaysItself (b : ByteArray) (ds : Descriptors) : Prop :=
  ∃ m raw, decode ds.forItself "google.protobuf.FileDescriptorSet" b = .ok m ∧ rawOf m = some raw ∧ readSet b = .ok raw

open Descriptor in
/-- 意味: 記述子集合を型の表にし、それが自分について述べることと合うことを確かめる（`SaysItself`）。合わなければ、手で書いた番号が違うか、別の形の集合なので、断る。 -/
def Descriptors.checked (b : ByteArray) : Except String Descriptors :=
  match Descriptors.ofFileDescriptorSet b with
  | .error e => .error e
  | .ok ds =>
    match decode ds.forItself "google.protobuf.FileDescriptorSet" b with
    | .error e => .error ("the descriptor set cannot be read by its own table: " ++ e.detail)
    | .ok m =>
      match rawOf m, readSet b with
      | some r, .ok r' => if r = r' then .ok ds else .error "the descriptor set, read by its own names, declares other types than by the numbers of this reader"
      | _, _ => .error "the descriptor set does not describe itself"

/-- 題名: 確かめた型の表は、記述子集合が自分について述べることと合う

変数:
* `b` — 記述子集合
* `ds` — 型の表 -/
theorem Descriptors.checked_says {b : ByteArray} {ds : Descriptors} (h : Descriptors.checked b = .ok ds) :
    Descriptors.ofFileDescriptorSet b = .ok ds ∧ ds.SaysItself b := by
  unfold Descriptors.checked at h
  split at h
  · cases h
  rename_i ds' h1
  split at h
  · cases h
  rename_i m h2
  split at h
  · rename_i r r' h3 h4
    split at h
    · rename_i e
      cases h
      exact ⟨h1, m, r, h2, h3, e ▸ h4⟩
    · cases h
  · cases h

end Flowtract.Proto
