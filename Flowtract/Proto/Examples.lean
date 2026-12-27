import Flowtract.Proto.ExampleVectors
import Flowtract.Proto.Faithful

/-!
# Flowtract.Proto.Examples — the protobuf reader on concrete bytes

Statements about concrete inputs, each checked by the kernel (`decide +kernel`: the
definitions are evaluated as they are; no axiom is added). They are examples, not a proof
of the general properties: what is proved in general is stated in `Flowtract.Proto.Wire`
(`parse_emit`), `Flowtract.Proto.WireSound` and `Flowtract.Proto.Faithful` (`decode` loses
nothing of its input) and in the head of `Flowtract.Proto.Decode`.

1. **Against the protobuf library.** For the five invented schemas of
   `formal/scripts/proto-vectors` (`Flowtract.Proto.ExampleVectors`, generated): the reader
   of descriptor sets builds exactly the expected table from the bytes protoc wrote;
   `decode` returns exactly the expected tree for the bytes the library wrote; `encode`
   writes exactly those bytes again. Together the schemas cover every scalar type, enums
   (with a negative number), nested and repeated messages, unpacked and packed repeated
   fields, a oneof, a map, a required field, an extension, and proto3 (implicit presence,
   `optional`, packed by default).
2. **Each refusal** of `Wire.parse`, of `decode`, of `encode` and of the reader of
   descriptor sets, on hand-made bytes; and the cases that are deliberately accepted
   (both forms of a repeated number field, a longer varint, fields in any order).

The examples are kept small on purpose: the kernel reads a byte of a literal array by
walking the list in front of it, so the cost of checking grows with the square of the
size.
-/

namespace Flowtract.Proto.Examples

open Wire

/-! ## 1. Against the protobuf library -/

theorem t1_table : Descriptors.ofFileDescriptorSet t1Set = .ok t1Ds := by decide +kernel
theorem t2_table : Descriptors.ofFileDescriptorSet t2Set = .ok t2Ds := by decide +kernel
theorem t3_table : Descriptors.ofFileDescriptorSet t3Set = .ok t3Ds := by decide +kernel
theorem t4_table : Descriptors.ofFileDescriptorSet t4Set = .ok t4Ds := by decide +kernel
theorem t5_table : Descriptors.ofFileDescriptorSet t5Set = .ok t5Ds := by decide +kernel

theorem t1a_decode : decode t1Ds "t1.S" t1aBytes = .ok t1aMsg := by decide +kernel
theorem t1b_decode : decode t1Ds "t1.S" t1bBytes = .ok t1bMsg := by decide +kernel
theorem t2a_decode : decode t2Ds "t2.S" t2aBytes = .ok t2aMsg := by decide +kernel
theorem t2b_decode : decode t2Ds "t2.S" t2bBytes = .ok t2bMsg := by decide +kernel
theorem t3a_decode : decode t3Ds "t3.M" t3aBytes = .ok t3aMsg := by decide +kernel
theorem t3b_decode : decode t3Ds "t3.M" t3bBytes = .ok t3bMsg := by decide +kernel
theorem t4a_decode : decode t4Ds "t4.M" t4aBytes = .ok t4aMsg := by decide +kernel
theorem t5a_decode : decode t5Ds "t5.P" t5aBytes = .ok t5aMsg := by decide +kernel

theorem t1a_encode : encode t1Ds t1aMsg = .ok t1aBytes := by decide +kernel
theorem t1b_encode : encode t1Ds t1bMsg = .ok t1bBytes := by decide +kernel
theorem t2a_encode : encode t2Ds t2aMsg = .ok t2aBytes := by decide +kernel
theorem t2b_encode : encode t2Ds t2bMsg = .ok t2bBytes := by decide +kernel
theorem t3a_encode : encode t3Ds t3aMsg = .ok t3aBytes := by decide +kernel
theorem t3b_encode : encode t3Ds t3bMsg = .ok t3bBytes := by decide +kernel
theorem t4a_encode : encode t4Ds t4aMsg = .ok t4aBytes := by decide +kernel
theorem t5a_encode : encode t5Ds t5aMsg = .ok t5aBytes := by decide +kernel

/-! ## 2. The wire format -/

theorem wire_fields :
    parse ⟨#[0x08, 0x01, 0x12, 0x02, 0x61, 0x62, 0x1d, 1, 0, 0, 0, 0x21, 2, 0, 0, 0, 0, 0, 0, 0]⟩
      = .ok [(1, .varint 1), (2, .bytes ⟨#[0x61, 0x62]⟩), (3, .fixed32 1), (4, .fixed64 2)] := by
  decide +kernel

/-- A varint that is longer than necessary is accepted; `emit` writes the shortest form. -/
theorem wire_long_varint :
    parse ⟨#[0x08, 0x81, 0x80, 0x00]⟩ = .ok [(1, .varint 1)]
      ∧ emit [(1, .varint 1)] = ⟨#[0x08, 0x01]⟩ := by decide +kernel

/-- The largest 64-bit value is ten bytes. -/
theorem wire_max_varint :
    parse ⟨#[0x08, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01]⟩
      = .ok [(1, .varint 18446744073709551615)] := by decide +kernel

theorem wire_refuses_overflow :
    parse ⟨#[0x08, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x02]⟩
      = .error "varint overflows 64 bits" := by decide +kernel

theorem wire_refuses_long_varint :
    parse ⟨#[0x08, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00]⟩
      = .error "varint longer than 10 bytes" := by decide +kernel

theorem wire_refuses_truncated_varint :
    parse ⟨#[0x08, 0x80]⟩ = .error "truncated varint" ∧ parse ⟨#[0x08]⟩ = .error "truncated varint" := by
  decide +kernel

theorem wire_refuses_truncated_fixed :
    parse ⟨#[0x0d, 1, 0, 0]⟩ = .error "truncated fixed32"
      ∧ parse ⟨#[0x09, 1, 0, 0, 0, 0, 0, 0]⟩ = .error "truncated fixed64" := by decide +kernel

theorem wire_refuses_length :
    parse ⟨#[0x0a, 0x03, 0x61, 0x62]⟩ = .error "length exceeds the buffer" := by decide +kernel

theorem wire_refuses_groups :
    parse ⟨#[0x0b, 0x0c]⟩ = .error "group (wire type 3) is not supported"
      ∧ parse ⟨#[0x0c]⟩ = .error "group (wire type 4) is not supported" := by decide +kernel

theorem wire_refuses_wire_types :
    parse ⟨#[0x0e, 0x00]⟩ = .error "invalid wire type"
      ∧ parse ⟨#[0x0f, 0x00]⟩ = .error "invalid wire type" := by decide +kernel

/-- Field number 0, and field number 2^29 (the tag is 2^32). -/
theorem wire_refuses_field_numbers :
    parse ⟨#[0x00, 0x00]⟩ = .error "field number 0"
      ∧ parse ⟨#[0x80, 0x80, 0x80, 0x80, 0x10, 0x00]⟩ = .error "field number above 2^29 - 1"
      ∧ parse ⟨#[0xf8, 0xff, 0xff, 0xff, 0x0f, 0x00]⟩ = .ok [(536870911, .varint 0)] := by
  decide +kernel

theorem wire_packed :
    parsePacked 0 ⟨#[0x01, 0xac, 0x02]⟩ = .ok [.varint 1, .varint 300]
      ∧ parsePacked 5 ⟨#[1, 0, 0, 0, 2, 0, 0, 0]⟩ = .ok [.fixed32 1, .fixed32 2]
      ∧ parsePacked 1 ⟨#[1, 0, 0, 0, 0, 0, 0, 0]⟩ = .ok [.fixed64 1]
      ∧ parsePacked 5 ⟨#[1, 0, 0, 0, 2, 0]⟩ = .error "packed fixed-width values end inside a value"
      ∧ parsePacked 2 ⟨#[]⟩ = .error "values of this wire type cannot be packed"
      ∧ emitPacked [.fixed32 1, .fixed32 2] = ⟨#[1, 0, 0, 0, 2, 0, 0, 0]⟩ := by decide +kernel

/-! ## 3. `decode`: presence, accepted forms, refusals -/

/-- The kind and the place of a refusal, without its text. -/
def outcome (r : Except DecodeError Msg) : Except (DecodeErrorKind × List String) Msg :=
  match r with
  | .ok m => .ok m
  | .error e => .error (e.kind, e.path)

/-- Absent and present-with-the-default-value are different. -/
theorem presence :
    decode t1Ds "t1.S" ⟨#[]⟩ = .ok (.mk "t1.S" [])
      ∧ decode t1Ds "t1.S" ⟨#[0x28, 0x00]⟩ = .ok (.mk "t1.S" [("i32", [.int 0])]) := by
  decide +kernel

/-- Fields are listed in the order of the descriptor, whatever the order of the bytes. -/
theorem descriptor_order :
    decode t1Ds "t1.S" ⟨#[0x40, 0x01, 0x28, 0x05]⟩
      = .ok (.mk "t1.S" [("i32", [.int 5]), ("b", [.bool true])]) := by decide +kernel

/-- A repeated number field is accepted unpacked and packed, also mixed, whatever the
descriptor says: `n` is declared unpacked, `pn` packed. An empty packed field adds nothing. -/
theorem packed_and_unpacked :
    decode t3Ds "t3.M" ⟨#[0x1a, 0x02, 0x01, 0x02, 0x18, 0x03]⟩
        = .ok (.mk "t3.M" [("n", [.int 1, .int 2, .int 3])])
      ∧ decode t3Ds "t3.M" ⟨#[0x20, 0x01, 0x22, 0x01, 0x02]⟩
        = .ok (.mk "t3.M" [("pn", [.int (-1), .int 1])])
      ∧ decode t3Ds "t3.M" ⟨#[0x22, 0x00]⟩ = .ok (.mk "t3.M" []) := by decide +kernel

theorem refuses_unknown_type :
    outcome (decode t1Ds "t1.X" ⟨#[]⟩) = .error (.unknownMessageType, ["t1.X"]) := by
  decide +kernel

theorem refuses_malformed :
    outcome (decode t1Ds "t1.S" ⟨#[0x28]⟩) = .error (.malformedWire, ["t1.S"])
      ∧ outcome (decode t3Ds "t3.M" ⟨#[0x0a, 0x02, 0x08]⟩) = .error (.malformedWire, ["t3.M"])
      ∧ outcome (decode t3Ds "t3.M" ⟨#[0x0a, 0x01, 0x08]⟩) = .error (.malformedWire, ["t3.M", "i"])
      ∧ outcome (decode t3Ds "t3.M" ⟨#[0x22, 0x01, 0x80]⟩) = .error (.malformedWire, ["t3.M", "pn"]) := by
  decide +kernel

/-- A field number the type does not declare — the reason for decoding here. -/
theorem refuses_unknown_field :
    outcome (decode t1Ds "t1.S" ⟨#[0x48, 0x01]⟩) = .error (.unknownField, ["t1.S"])
      ∧ outcome (decode t3Ds "t3.M" ⟨#[0x0a, 0x02, 0x18, 0x01]⟩)
        = .error (.unknownField, ["t3.M", "i"]) := by decide +kernel

/-- An extension is accepted exactly when the descriptor set declares it: number 100 of
`t4.M` is declared, number 101 lies in the extension range and is not. -/
theorem extensions :
    decode t4Ds "t4.M" ⟨#[0xa2, 0x06, 0x01, 0x61]⟩ = .ok (.mk "t4.M" [("[t4.note]", [.str "a"])])
      ∧ outcome (decode t4Ds "t4.M" ⟨#[0xaa, 0x06, 0x01, 0x61]⟩)
        = .error (.unknownField, ["t4.M"]) := by decide +kernel

/-- "The last one wins" is not accepted. -/
theorem refuses_duplicate :
    outcome (decode t1Ds "t1.S" ⟨#[0x28, 0x01, 0x28, 0x02]⟩)
        = .error (.duplicateField, ["t1.S", "i32"])
      ∧ outcome (decode t3Ds "t3.M" ⟨#[0x0a, 0x00, 0x0a, 0x00]⟩)
        = .error (.duplicateField, ["t3.M", "i"]) := by decide +kernel

/-- An `int32` as fixed32, an `int32` that is not repeated in packed form, a message as a
varint. -/
theorem refuses_wire_type :
    outcome (decode t1Ds "t1.S" ⟨#[0x2d, 1, 0, 0, 0]⟩) = .error (.wireTypeMismatch, ["t1.S", "i32"])
      ∧ outcome (decode t1Ds "t1.S" ⟨#[0x2a, 0x01, 0x01]⟩)
        = .error (.wireTypeMismatch, ["t1.S", "i32"])
      ∧ outcome (decode t3Ds "t3.M" ⟨#[0x08, 0x01]⟩)
        = .error (.wireTypeMismatch, ["t3.M", "i"]) := by decide +kernel

/-- A `bool` that is 2; an `int32` that is 2^32; a `uint32` that is 2^32. -/
theorem refuses_range :
    outcome (decode t1Ds "t1.S" ⟨#[0x40, 0x02]⟩) = .error (.valueOutOfRange, ["t1.S", "b"])
      ∧ outcome (decode t1Ds "t1.S" ⟨#[0x28, 0x80, 0x80, 0x80, 0x80, 0x10]⟩)
        = .error (.valueOutOfRange, ["t1.S", "i32"])
      ∧ outcome (decode t2Ds "t2.S" ⟨#[0x68, 0x80, 0x80, 0x80, 0x80, 0x10]⟩)
        = .error (.valueOutOfRange, ["t2.S", "u32"]) := by decide +kernel

theorem refuses_enum_number :
    outcome (decode t2Ds "t2.S" ⟨#[0x98, 0x01, 0x05]⟩)
      = .error (.unknownEnumNumber, ["t2.S", "c"]) := by decide +kernel

theorem refuses_utf8 :
    outcome (decode t2Ds "t2.S" ⟨#[0x4a, 0x01, 0xff]⟩) = .error (.invalidUtf8, ["t2.S", "s"])
      ∧ decode t2Ds "t2.S" ⟨#[0x62, 0x01, 0xff]⟩ = .ok (.mk "t2.S" [("y", [.bytes ⟨#[0xff]⟩])]) := by
  decide +kernel

/-- `t4.M` with `n { id: 1 nx { id: 2 nx { id: 3 } } }` is four messages deep. -/
theorem refuses_depth :
    outcome (decodeWith 3 t4Ds "t4.M" ⟨#[0x22, 0x0a, 0x08, 0x01, 0x12, 0x06, 0x08, 0x02, 0x12, 0x02, 0x08, 0x03]⟩)
        = .error (.tooDeep, ["t4.M", "n", "nx", "nx"])
      ∧ (decodeWith 4 t4Ds "t4.M" ⟨#[0x22, 0x0a, 0x08, 0x01, 0x12, 0x06, 0x08, 0x02, 0x12, 0x02, 0x08, 0x03]⟩).isOk
        = true := by decide +kernel

theorem refuses_oneof :
    outcome (decode t3Ds "t3.M" ⟨#[0x28, 0x01, 0x32, 0x01, 0x78]⟩)
      = .error (.oneofConflict, ["t3.M"]) := by decide +kernel

theorem refuses_missing_required :
    outcome (decode t4Ds "t4.M" ⟨#[0x22, 0x00]⟩) = .error (.missingRequired, ["t4.M", "n"]) := by
  decide +kernel

/-- A hand-made table with a group field and with a message-set type. -/
def groupDs : Descriptors :=
  { messages := #[
      { name := "G"
        fields := #[fld "g" 1 .optional .group "G.Grp" false none false false,
                    fld "s" 2 .optional (.message 1) "S" false none false false]
        byNumber := #[0, 1]
        oneofs := #[]
        proto3 := false
        mapEntry := false
        messageSet := false },
      { name := "S"
        fields := #[]
        byNumber := #[]
        oneofs := #[]
        proto3 := false
        mapEntry := false
        messageSet := true }]
    enums := #[] }

theorem refuses_group_and_message_set :
    outcome (decode groupDs "G" ⟨#[0x0a, 0x00]⟩) = .error (.unsupported, ["G", "g"])
      ∧ outcome (decode groupDs "G" ⟨#[0x0b, 0x0c]⟩) = .error (.malformedWire, ["G"])
      ∧ outcome (decode groupDs "G" ⟨#[0x12, 0x00]⟩) = .error (.unsupported, ["G", "s"])
      ∧ decode groupDs "G" ⟨#[]⟩ = .ok (.mk "G" []) := by decide +kernel

/-! ## 4. `encode`: what it accepts and refuses -/

/-- Fields may be listed in any order; the bytes are in the order of the field numbers. -/
theorem encode_any_order :
    encode t1Ds (.mk "t1.S" [("b", [.bool true]), ("i32", [.int 5])])
      = .ok ⟨#[0x28, 0x05, 0x40, 0x01]⟩ := by decide +kernel

/-- A negative `int32` is ten bytes. -/
theorem encode_negative_int32 :
    encode t1Ds (.mk "t1.S" [("i32", [.int (-1)])])
      = .ok ⟨#[0x28, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01]⟩ := by
  decide +kernel

theorem encode_refuses :
    encode t1Ds (.mk "t1.X" []) = .error "message type t1.X is not in the descriptors"
      ∧ encode t1Ds (.mk "t1.S" [("zz", [.int 1])]) = .error "t1.S declares no field named zz"
      ∧ encode t1Ds (.mk "t1.S" [("b", [.bool true]), ("b", [.bool true])])
        = .error "field b of t1.S is listed twice"
      ∧ encode t1Ds (.mk "t1.S" [("b", [])]) = .error "field b of t1.S is listed without a value"
      ∧ encode t1Ds (.mk "t1.S" [("b", [.bool true, .bool false])])
        = .error "field b of t1.S is not repeated and has several values"
      ∧ encode t1Ds (.mk "t1.S" [("b", [.int 1])])
        = .error "field b of t1.S: value of a kind other than the declared type"
      ∧ encode t1Ds (.mk "t1.S" [("i32", [.int 2147483648])])
        = .error "field i32 of t1.S: value outside the range of the declared type"
      ∧ encode t2Ds (.mk "t2.S" [("c", [.enum "X"])])
        = .error "field c of t2.S: enum t2.C declares no value named X"
      ∧ encode t3Ds (.mk "t3.M" [("oi", [.int 1]), ("os", [.str "x"])])
        = .error "two members of oneof o of t3.M are present"
      ∧ encode t3Ds (.mk "t3.M" [("i", [.msg (.mk "t3.M" [])])])
        = .error "a message of type t3.M where t3.I is declared"
      ∧ encode t4Ds (.mk "t4.M" [("n", [.msg (.mk "t4.M.N" [])])])
        = .error "required field id of t4.M.N is absent"
      ∧ encodeMsg t4Ds 1 0 (.mk "t4.M" [("n", [.msg (.mk "t4.M.N" [("id", [.int 1])])])])
        = .error "messages are nested too deeply"
      ∧ encode groupDs (.mk "G" [("g", [.int 1])]) = .error "field g of G is a group"
      ∧ encode groupDs (.mk "S" []) = .error "S uses message_set_wire_format" := by
  decide +kernel

/-! ## 5. The reader of descriptor sets: refusals

The descriptor sets are written here with `Wire.emit`, by the field numbers of
`descriptor.proto`. -/

def str (s : String) : WireVal := .bytes s.toUTF8

def sub (fs : List (Nat × WireVal)) : WireVal := .bytes (emit fs)

/-- A `FieldDescriptorProto`: name, number, label, type and further fields. -/
def fieldD (name : String) (number label type : UInt64) (more : List (Nat × WireVal) := []) :
    WireVal :=
  sub ([(1, str name), (3, .varint number), (4, .varint label), (5, .varint type)] ++ more)

/-- A `DescriptorProto` with the given name. -/
def msgD (name : String) (items : List (Nat × WireVal)) : WireVal :=
  sub ((1, str name) :: items)

/-- A `FileDescriptorSet` of one file with the given content. -/
def setOf (items : List (Nat × WireVal)) : ByteArray :=
  emit [(1, sub items)]

/-- The text of a refusal, or the empty text. -/
def refusal (b : ByteArray) : String :=
  match Descriptors.ofFileDescriptorSet b with
  | .ok _ => ""
  | .error e => e

/-- A hand-made set is read: one message with an `int32` field, in package `p`. -/
theorem set_minimal :
    Descriptors.ofFileDescriptorSet (setOf [(2, str "p"), (4, msgD "M" [(2, fieldD "a" 1 1 5)])])
      = .ok { messages := #[
                { name := "p.M"
                  fields := #[fld "a" 1 .optional (.scalar .int32) "" false none false false]
                  byNumber := #[0]
                  oneofs := #[]
                  proto3 := false
                  mapEntry := false
                  messageSet := false }]
              enums := #[] } := by decide +kernel

theorem set_refuses_unknown_descriptor_fields :
    refusal (setOf [(15, str "x")])
        = "FileDescriptorProto: field number 15 is not known to the descriptor reader"
      ∧ refusal (setOf [(4, msgD "M" [(11, .varint 1)])])
        = "DescriptorProto: field number 11 is not known to the descriptor reader"
      ∧ refusal (emit [(2, .varint 1)])
        = "FileDescriptorSet: field number 2 is not known to the descriptor reader" := by
  decide +kernel

theorem set_refuses_editions :
    refusal (setOf [(14, .varint 1000)])
        = "FileDescriptorProto: an edition without syntax editions, or syntax editions without an edition"
      ∧ refusal (setOf [(12, str "editions")])
        = "FileDescriptorProto: an edition without syntax editions, or syntax editions without an edition"
      ∧ refusal (setOf [(12, str "editions"), (14, .varint 1001),
          (4, msgD "M" [(2, fieldD "a" 1 1 5)])])
        = "DescriptorProto M: a field or an extension in a file with an edition is not supported"
      ∧ refusal (setOf [(12, str "editions"), (14, .varint 1001), (7, fieldD "a" 1 1 5)])
        = "FileDescriptorProto: an extension in a file with an edition is not supported"
      ∧ refusal (setOf [(4, msgD "M" [(2, fieldD "a" 1 1 5 [(8, sub [(21, sub [])])])])])
        = "FieldDescriptorProto a: features (editions) are not supported"
      ∧ refusal (setOf [(4, msgD "M" [(7, sub [(12, sub [])])])])
        = "DescriptorProto M: features (editions) are not supported" := by decide +kernel

/-- A file with an edition that declares no field is read: its empty message and its enum
(with the `visibility` of edition 2024, field 11 of the message and field 6 of the enum)
become type names. -/
theorem set_reads_fieldless_edition_file :
    Descriptors.ofFileDescriptorSet (setOf [(2, str "p"), (12, str "editions"), (14, .varint 1001),
        (4, msgD "M" [(4, sub [(1, str "E"), (2, sub [(1, str "A"), (2, .varint 0)]),
                                (6, .varint 2)]),
                       (11, .varint 1)])])
      = .ok { messages := #[
                { name := "p.M", fields := #[], byNumber := #[], oneofs := #[], proto3 := false
                  mapEntry := false, messageSet := false }]
              enums := #[{ name := "p.M.E", values := #[("A", 0)] }] } := by decide +kernel

theorem set_refuses_malformed :
    refusal ⟨#[0x0a, 0x05, 0x00]⟩ = "length exceeds the buffer"
      ∧ refusal (setOf [(4, msgD "M" [(1, str "N")])])
        = "DescriptorProto: field number 1 occurs more than once"
      ∧ refusal (setOf [(4, sub [(1, .varint 1)])])
        = "DescriptorProto: field number 1 has the wrong wire type"
      ∧ refusal (setOf [(4, sub [(1, .bytes ⟨#[0xff]⟩)])])
        = "DescriptorProto: field number 1 is not UTF-8"
      ∧ refusal (setOf [(4, sub [])]) = "DescriptorProto: no name" := by decide +kernel

theorem set_refuses_duplicates :
    refusal (setOf [(4, msgD "M" []), (4, msgD "M" [])]) = "type M is declared twice"
      ∧ refusal (setOf [(4, msgD "M" [(2, fieldD "a" 1 1 5), (2, fieldD "b" 1 1 5)])])
        = "message M: field number 1 is declared twice"
      ∧ refusal (setOf [(4, msgD "M" [(2, fieldD "a" 1 1 5), (2, fieldD "a" 2 1 5)])])
        = "message M: field name a is declared twice" := by decide +kernel

theorem set_refuses_fields :
    refusal (setOf [(4, msgD "M" [(2, fieldD "a" 0 1 5)])])
        = "field M.a: field number 0 is out of range"
      ∧ refusal (setOf [(4, msgD "M" [(2, fieldD "a" 1 4 5)])])
        = "FieldDescriptorProto a: unknown label"
      ∧ refusal (setOf [(4, msgD "M" [(2, fieldD "a" 1 1 19)])])
        = "field M.a: unknown type number or missing type name"
      ∧ refusal (setOf [(4, msgD "M" [(2, fieldD "a" 1 1 11 [(6, str ".X")])])])
        = "field M.a: message type X is not in the descriptor set"
      ∧ refusal (setOf [(4, msgD "M" [(2, fieldD "a" 1 1 14 [(6, str ".X")])])])
        = "field M.a: enum type X is not in the descriptor set"
      ∧ refusal (setOf [(4, msgD "M" [(2, fieldD "a" 1 1 11 [(6, str "M")])])])
        = "field M.a: type name M is not fully qualified"
      ∧ refusal (setOf [(4, msgD "M" [(2, fieldD "a" 1 1 5 [(6, str ".M")])])])
        = "field M.a: type name on a scalar field"
      ∧ refusal (setOf [(4, msgD "M" [(2, fieldD "a" 1 3 9 [(8, sub [(2, .varint 1)])])])])
        = "field M.a: packed on a field that cannot be packed"
      ∧ refusal (setOf [(4, msgD "M" [(2, fieldD "a" 1 1 5 [(9, .varint 0)])])])
        = "field M.a: oneof index out of range" := by decide +kernel

/-- An extension must extend a message of the set, inside one of its extension ranges. -/
theorem set_refuses_extensions :
    refusal (setOf [(7, fieldD "e" 100 1 5 [(2, str ".X")])])
        = "extension e: extended message X is not in the descriptor set"
      ∧ refusal (setOf [(4, msgD "M" [(5, sub [(1, .varint 100), (2, .varint 200)])]),
                         (7, fieldD "e" 200 1 5 [(2, str ".M")])])
        = "extension e: number 200 is in no extension range of M"
      ∧ refusal (setOf [(4, msgD "M" [(5, sub [(1, .varint 100), (2, .varint 200)])]),
                         (7, fieldD "e" 199 1 5 [(2, str ".M")])])
        = "" := by decide +kernel

/-- Two values of an enum with the same name are refused (the name could not say which
number was on the wire); two names for one number are accepted. -/
theorem set_refuses_duplicate_enum_value_names :
    refusal (setOf [(5, sub [(1, str "E"), (2, sub [(1, str "A"), (2, .varint 0)]),
                              (2, sub [(1, str "A"), (2, .varint 1)])])])
        = "enum E: value name A is declared twice"
      ∧ refusal (setOf [(5, sub [(1, str "E"), (2, sub [(1, str "A"), (2, .varint 0)]),
                                  (2, sub [(1, str "B"), (2, .varint 0)])])])
        = "" := by decide +kernel

/-- A group field is recorded in the table (`FieldType.group`); the message is refused only
when it is decoded with that field present (`refuses_group_and_message_set`). -/
theorem set_keeps_group :
    (Descriptors.ofFileDescriptorSet
        (setOf [(4, msgD "G" [(2, fieldD "g" 1 1 10 [(6, str ".G.Grp")])])])).toOption.bind
        (fun ds => ds.messages[0]?.map (fun m => m.fields.map (·.type)))
      = some #[.group] := by decide +kernel

end Flowtract.Proto.Examples
