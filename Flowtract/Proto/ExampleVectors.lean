import Flowtract.Proto.Decode

/-!
# Flowtract.Proto.ExampleVectors — test vectors written by the protobuf library

**Generated** by `formal/scripts/proto-vectors/make_vectors.py` from the schemas
`t1.proto` … `t5.proto` of that directory (invented, no real data), with protobuf
(Python) 7.37.0 and the protoc of grpcio-tools; not edited by hand. For each schema: the
serialized `FileDescriptorSet` written by protoc; the table of types expected from it,
computed by the script from the descriptor messages as the protobuf library parses
them; messages serialized by the library, and the tree expected for each, computed by
the script with the reflection of the library. Nothing here was computed by the Lean
definitions under test. The statements about these values are in
`Flowtract.Proto.Examples`.
-/

namespace Flowtract.Proto.Examples

/-- A field description, written compactly. -/
def fld (name : String) (number : Nat) (label : Label) (type : FieldType)
    (typeName : String) (packed : Bool) (oneof : Option Nat) (proto3Optional : Bool)
    (extension : Bool) : FieldDesc :=
  { name, number, label, type, typeName, packed, oneof, proto3Optional, extension }

/-- The `FileDescriptorSet` of `t1.proto`, as protoc wrote it (155 bytes). -/
def t1Set : ByteArray :=
  ⟨#[10, 152, 1, 10, 8, 116, 49, 46, 112, 114, 111, 116, 111, 18, 2, 116, 49, 34, 135, 1,
    10, 1, 83, 18, 12, 10, 1, 100, 24, 1, 32, 1, 40, 1, 82, 1, 100, 18, 12, 10,
    1, 102, 24, 2, 32, 1, 40, 2, 82, 1, 102, 18, 16, 10, 3, 105, 54, 52, 24, 3,
    32, 1, 40, 3, 82, 3, 105, 54, 52, 18, 16, 10, 3, 117, 54, 52, 24, 4, 32, 1,
    40, 4, 82, 3, 117, 54, 52, 18, 16, 10, 3, 105, 51, 50, 24, 5, 32, 1, 40, 5,
    82, 3, 105, 51, 50, 18, 16, 10, 3, 120, 54, 52, 24, 6, 32, 1, 40, 6, 82, 3,
    120, 54, 52, 18, 16, 10, 3, 120, 51, 50, 24, 7, 32, 1, 40, 7, 82, 3, 120, 51,
    50, 18, 12, 10, 1, 98, 24, 8, 32, 1, 40, 8, 82, 1, 98]⟩

/-- The table of types expected from `t1Set`. -/
def t1Ds : Descriptors :=
  { messages := #[
      { name := "t1.S"
        fields := #[
          fld "d" 1 .optional (.scalar .double) "" false (none) false false,
          fld "f" 2 .optional (.scalar .float) "" false (none) false false,
          fld "i64" 3 .optional (.scalar .int64) "" false (none) false false,
          fld "u64" 4 .optional (.scalar .uint64) "" false (none) false false,
          fld "i32" 5 .optional (.scalar .int32) "" false (none) false false,
          fld "x64" 6 .optional (.scalar .fixed64) "" false (none) false false,
          fld "x32" 7 .optional (.scalar .fixed32) "" false (none) false false,
          fld "b" 8 .optional (.scalar .bool) "" false (none) false false]
        byNumber := #[0, 1, 2, 3, 4, 5, 6, 7]
        oneofs := #[]
        proto3 := false
        mapEntry := false
        messageSet := false }]
    enums := #[] }

/-- The `FileDescriptorSet` of `t2.proto`, as protoc wrote it (201 bytes). -/
def t2Set : ByteArray :=
  ⟨#[10, 198, 1, 10, 8, 116, 50, 46, 112, 114, 111, 116, 111, 18, 2, 116, 50, 34, 146, 1,
    10, 1, 83, 18, 12, 10, 1, 115, 24, 9, 32, 1, 40, 9, 82, 1, 115, 18, 12, 10,
    1, 121, 24, 12, 32, 1, 40, 12, 82, 1, 121, 18, 16, 10, 3, 117, 51, 50, 24, 13,
    32, 1, 40, 13, 82, 3, 117, 51, 50, 18, 18, 10, 4, 115, 120, 51, 50, 24, 15, 32,
    1, 40, 15, 82, 4, 115, 120, 51, 50, 18, 18, 10, 4, 115, 120, 54, 52, 24, 16, 32,
    1, 40, 16, 82, 4, 115, 120, 54, 52, 18, 16, 10, 3, 115, 51, 50, 24, 17, 32, 1,
    40, 17, 82, 3, 115, 51, 50, 18, 16, 10, 3, 115, 54, 52, 24, 18, 32, 1, 40, 18,
    82, 3, 115, 54, 52, 18, 19, 10, 1, 99, 24, 19, 32, 1, 40, 14, 50, 5, 46, 116,
    50, 46, 67, 82, 1, 99, 42, 33, 10, 1, 67, 18, 5, 10, 1, 82, 16, 0, 18, 5,
    10, 1, 71, 16, 1, 18, 14, 10, 1, 66, 16, 255, 255, 255, 255, 255, 255, 255, 255, 255,
    1]⟩

/-- The table of types expected from `t2Set`. -/
def t2Ds : Descriptors :=
  { messages := #[
      { name := "t2.S"
        fields := #[
          fld "s" 9 .optional (.scalar .string) "" false (none) false false,
          fld "y" 12 .optional (.scalar .bytes) "" false (none) false false,
          fld "u32" 13 .optional (.scalar .uint32) "" false (none) false false,
          fld "sx32" 15 .optional (.scalar .sfixed32) "" false (none) false false,
          fld "sx64" 16 .optional (.scalar .sfixed64) "" false (none) false false,
          fld "s32" 17 .optional (.scalar .sint32) "" false (none) false false,
          fld "s64" 18 .optional (.scalar .sint64) "" false (none) false false,
          fld "c" 19 .optional (.enum 0) "t2.C" false (none) false false]
        byNumber := #[0, 1, 2, 3, 4, 5, 6, 7]
        oneofs := #[]
        proto3 := false
        mapEntry := false
        messageSet := false }]
    enums := #[{ name := "t2.C", values := #[("R", 0), ("G", 1), ("B", -1)] }] }

/-- The `FileDescriptorSet` of `t3.proto`, as protoc wrote it (282 bytes). -/
def t3Set : ByteArray :=
  ⟨#[10, 151, 2, 10, 8, 116, 51, 46, 112, 114, 111, 116, 111, 18, 2, 116, 51, 34, 31, 10,
    1, 73, 18, 12, 10, 1, 97, 24, 1, 32, 1, 40, 5, 82, 1, 97, 18, 12, 10, 1,
    115, 24, 2, 32, 1, 40, 9, 82, 1, 115, 34, 229, 1, 10, 1, 77, 18, 19, 10, 1,
    105, 24, 1, 32, 1, 40, 11, 50, 5, 46, 116, 51, 46, 73, 82, 1, 105, 18, 21, 10,
    2, 105, 115, 24, 2, 32, 3, 40, 11, 50, 5, 46, 116, 51, 46, 73, 82, 2, 105, 115,
    18, 12, 10, 1, 110, 24, 3, 32, 3, 40, 5, 82, 1, 110, 18, 18, 10, 2, 112, 110,
    24, 4, 32, 3, 40, 18, 66, 2, 16, 1, 82, 2, 112, 110, 18, 16, 10, 2, 111, 105,
    24, 5, 32, 1, 40, 5, 72, 0, 82, 2, 111, 105, 18, 16, 10, 2, 111, 115, 24, 6,
    32, 1, 40, 9, 72, 0, 82, 2, 111, 115, 18, 23, 10, 2, 111, 109, 24, 7, 32, 1,
    40, 11, 50, 5, 46, 116, 51, 46, 73, 72, 0, 82, 2, 111, 109, 18, 26, 10, 1, 109,
    24, 8, 32, 3, 40, 11, 50, 12, 46, 116, 51, 46, 77, 46, 77, 69, 110, 116, 114, 121,
    82, 1, 109, 26, 52, 10, 6, 77, 69, 110, 116, 114, 121, 18, 16, 10, 3, 107, 101, 121,
    24, 1, 32, 1, 40, 9, 82, 3, 107, 101, 121, 18, 20, 10, 5, 118, 97, 108, 117, 101,
    24, 2, 32, 1, 40, 5, 82, 5, 118, 97, 108, 117, 101, 58, 2, 56, 1, 66, 3, 10,
    1, 111]⟩

/-- The table of types expected from `t3Set`. -/
def t3Ds : Descriptors :=
  { messages := #[
      { name := "t3.I"
        fields := #[
          fld "a" 1 .optional (.scalar .int32) "" false (none) false false,
          fld "s" 2 .optional (.scalar .string) "" false (none) false false]
        byNumber := #[0, 1]
        oneofs := #[]
        proto3 := false
        mapEntry := false
        messageSet := false },
      { name := "t3.M"
        fields := #[
          fld "i" 1 .optional (.message 0) "t3.I" false (none) false false,
          fld "is" 2 .repeated (.message 0) "t3.I" false (none) false false,
          fld "n" 3 .repeated (.scalar .int32) "" false (none) false false,
          fld "pn" 4 .repeated (.scalar .sint64) "" true (none) false false,
          fld "oi" 5 .optional (.scalar .int32) "" false (some 0) false false,
          fld "os" 6 .optional (.scalar .string) "" false (some 0) false false,
          fld "om" 7 .optional (.message 0) "t3.I" false (some 0) false false,
          fld "m" 8 .repeated (.message 2) "t3.M.MEntry" false (none) false false]
        byNumber := #[0, 1, 2, 3, 4, 5, 6, 7]
        oneofs := #["o"]
        proto3 := false
        mapEntry := false
        messageSet := false },
      { name := "t3.M.MEntry"
        fields := #[
          fld "key" 1 .optional (.scalar .string) "" false (none) false false,
          fld "value" 2 .optional (.scalar .int32) "" false (none) false false]
        byNumber := #[0, 1]
        oneofs := #[]
        proto3 := false
        mapEntry := true
        messageSet := false }]
    enums := #[] }

/-- The `FileDescriptorSet` of `t4.proto`, as protoc wrote it (230 bytes). -/
def t4Set : ByteArray :=
  ⟨#[10, 227, 1, 10, 8, 116, 52, 46, 112, 114, 111, 116, 111, 18, 2, 116, 52, 34, 148, 1,
    10, 1, 77, 18, 25, 10, 2, 99, 115, 24, 1, 32, 3, 40, 14, 50, 5, 46, 116, 52,
    46, 67, 66, 2, 16, 1, 82, 2, 99, 115, 18, 20, 10, 3, 112, 51, 50, 24, 2, 32,
    3, 40, 7, 66, 2, 16, 1, 82, 3, 112, 51, 50, 18, 18, 10, 2, 112, 100, 24, 3,
    32, 3, 40, 1, 66, 2, 16, 1, 82, 2, 112, 100, 18, 21, 10, 1, 110, 24, 4, 32,
    1, 40, 11, 50, 7, 46, 116, 52, 46, 77, 46, 78, 82, 1, 110, 26, 44, 10, 1, 78,
    18, 14, 10, 2, 105, 100, 24, 1, 32, 2, 40, 5, 82, 2, 105, 100, 18, 23, 10, 2,
    110, 120, 24, 2, 32, 1, 40, 11, 50, 7, 46, 116, 52, 46, 77, 46, 78, 82, 2, 110,
    120, 42, 5, 8, 100, 16, 200, 1, 42, 33, 10, 1, 67, 18, 5, 10, 1, 82, 16, 0,
    18, 5, 10, 1, 71, 16, 1, 18, 14, 10, 1, 66, 16, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 1, 58, 25, 10, 4, 110, 111, 116, 101, 18, 5, 46, 116, 52, 46, 77, 24, 100,
    32, 1, 40, 9, 82, 4, 110, 111, 116, 101]⟩

/-- The table of types expected from `t4Set`. -/
def t4Ds : Descriptors :=
  { messages := #[
      { name := "t4.M"
        fields := #[
          fld "cs" 1 .repeated (.enum 0) "t4.C" true (none) false false,
          fld "p32" 2 .repeated (.scalar .fixed32) "" true (none) false false,
          fld "pd" 3 .repeated (.scalar .double) "" true (none) false false,
          fld "n" 4 .optional (.message 1) "t4.M.N" false (none) false false,
          fld "[t4.note]" 100 .optional (.scalar .string) "" false (none) false true]
        byNumber := #[0, 1, 2, 3, 4]
        oneofs := #[]
        proto3 := false
        mapEntry := false
        messageSet := false },
      { name := "t4.M.N"
        fields := #[
          fld "id" 1 .required (.scalar .int32) "" false (none) false false,
          fld "nx" 2 .optional (.message 1) "t4.M.N" false (none) false false]
        byNumber := #[0, 1]
        oneofs := #[]
        proto3 := false
        mapEntry := false
        messageSet := false }]
    enums := #[{ name := "t4.C", values := #[("R", 0), ("G", 1), ("B", -1)] }] }

/-- The `FileDescriptorSet` of `t5.proto`, as protoc wrote it (167 bytes). -/
def t5Set : ByteArray :=
  ⟨#[10, 164, 1, 10, 8, 116, 53, 46, 112, 114, 111, 116, 111, 18, 2, 116, 53, 34, 121, 10,
    1, 80, 18, 12, 10, 1, 120, 24, 1, 32, 1, 40, 5, 82, 1, 120, 18, 14, 10, 2,
    120, 115, 24, 2, 32, 3, 40, 5, 82, 2, 120, 115, 18, 19, 10, 2, 111, 120, 24, 3,
    32, 1, 40, 5, 72, 0, 82, 2, 111, 120, 136, 1, 1, 18, 14, 10, 2, 110, 115, 24,
    4, 32, 3, 40, 9, 82, 2, 110, 115, 18, 19, 10, 1, 101, 24, 5, 32, 1, 40, 14,
    50, 5, 46, 116, 53, 46, 69, 82, 1, 101, 18, 21, 10, 2, 101, 115, 24, 6, 32, 3,
    40, 14, 50, 5, 46, 116, 53, 46, 69, 82, 2, 101, 115, 66, 5, 10, 3, 95, 111, 120,
    42, 17, 10, 1, 69, 18, 5, 10, 1, 90, 16, 0, 18, 5, 10, 1, 79, 16, 1, 98,
    6, 112, 114, 111, 116, 111, 51]⟩

/-- The table of types expected from `t5Set`. -/
def t5Ds : Descriptors :=
  { messages := #[
      { name := "t5.P"
        fields := #[
          fld "x" 1 .optional (.scalar .int32) "" false (none) false false,
          fld "xs" 2 .repeated (.scalar .int32) "" true (none) false false,
          fld "ox" 3 .optional (.scalar .int32) "" false (some 0) true false,
          fld "ns" 4 .repeated (.scalar .string) "" false (none) false false,
          fld "e" 5 .optional (.enum 0) "t5.E" false (none) false false,
          fld "es" 6 .repeated (.enum 0) "t5.E" true (none) false false]
        byNumber := #[0, 1, 2, 3, 4, 5]
        oneofs := #["_ox"]
        proto3 := true
        mapEntry := false
        messageSet := false }]
    enums := #[{ name := "t5.E", values := #[("Z", 0), ("O", 1)] }] }

/-- `t1.S` with every field set; negative `int32` and `int64` (63 bytes, written by the protobuf library). -/
def t1aBytes : ByteArray :=
  ⟨#[9, 0, 0, 0, 0, 0, 0, 248, 63, 21, 0, 0, 16, 192, 24, 253, 255, 255, 255, 255,
    255, 255, 255, 255, 1, 32, 255, 255, 255, 255, 255, 255, 255, 255, 255, 1, 40, 254, 255, 255,
    255, 255, 255, 255, 255, 255, 1, 49, 254, 255, 255, 255, 255, 255, 255, 255, 61, 7, 0, 0,
    0, 64, 1]⟩

/-- The tree expected for `t1aBytes`. -/
def t1aMsg : Msg :=
  .mk "t1.S" [("d", [.double 4609434218613702656]), ("f", [.float 3222274048]), ("i64", [.int (-3)]), ("u64", [.nat 18446744073709551615]), ("i32", [.int (-2)]), ("x64", [.nat 18446744073709551614]), ("x32", [.nat 7]), ("b", [.bool true])]

/-- `t1.S` with fields set to their default values, and the least `int64` (24 bytes, written by the protobuf library). -/
def t1bBytes : ByteArray :=
  ⟨#[9, 0, 0, 0, 0, 0, 0, 0, 0, 24, 128, 128, 128, 128, 128, 128, 128, 128, 128, 1,
    40, 0, 64, 0]⟩

/-- The tree expected for `t1bBytes`. -/
def t1bMsg : Msg :=
  .mk "t1.S" [("d", [.double 0]), ("i64", [.int (-9223372036854775808)]), ("i32", [.int (0)]), ("b", [.bool false])]

/-- `t2.S` with every field set; a negative enum number (55 bytes, written by the protobuf library). -/
def t2aBytes : ByteArray :=
  ⟨#[74, 10, 104, 195, 169, 108, 108, 111, 32, 226, 156, 147, 98, 2, 0, 255, 104, 255, 255, 255,
    255, 15, 125, 250, 255, 255, 255, 129, 1, 249, 255, 255, 255, 255, 255, 255, 255, 136, 1, 7,
    144, 1, 9, 152, 1, 255, 255, 255, 255, 255, 255, 255, 255, 255, 1]⟩

/-- The tree expected for `t2aBytes`. -/
def t2aMsg : Msg :=
  .mk "t2.S" [("s", [.str "héllo ✓"]), ("y", [.bytes ⟨#[0, 255]⟩]), ("u32", [.nat 4294967295]), ("sx32", [.int (-6)]), ("sx64", [.int (-7)]), ("s32", [.int (-4)]), ("s64", [.int (-5)]), ("c", [.enum "B"])]

/-- `t2.S` with an empty string and extreme ZigZag values (24 bytes, written by the protobuf library). -/
def t2bBytes : ByteArray :=
  ⟨#[74, 0, 136, 1, 254, 255, 255, 255, 15, 144, 1, 255, 255, 255, 255, 255, 255, 255, 255, 255,
    1, 152, 1, 0]⟩

/-- The tree expected for `t2bBytes`. -/
def t2bMsg : Msg :=
  .mk "t2.S" [("s", [.str ""]), ("s32", [.int (2147483647)]), ("s64", [.int (-9223372036854775808)]), ("c", [.enum "R"])]

/-- `t3.M`: nested and repeated messages, unpacked and packed numbers, a oneof, a map (58 bytes, written by the protobuf library). -/
def t3aBytes : ByteArray :=
  ⟨#[10, 4, 8, 0, 18, 0, 18, 2, 8, 1, 18, 0, 24, 1, 24, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 1, 24, 172, 2, 34, 9, 1, 0, 2, 128, 128, 128, 128, 128, 64, 50,
    1, 120, 66, 6, 10, 2, 107, 49, 16, 1, 66, 6, 10, 2, 107, 50, 16, 2]⟩

/-- The tree expected for `t3aBytes`. -/
def t3aMsg : Msg :=
  .mk "t3.M" [("i", [.msg (.mk "t3.I" [("a", [.int (0)]), ("s", [.str ""])])]), ("is", [.msg (.mk "t3.I" [("a", [.int (1)])]), .msg (.mk "t3.I" [])]), ("n", [.int (1), .int (-1), .int (300)]), ("pn", [.int (-1), .int (0), .int (1), .int (1099511627776)]), ("os", [.str "x"]), ("m", [.msg (.mk "t3.M.MEntry" [("key", [.str "k1"]), ("value", [.int (1)])]), .msg (.mk "t3.M.MEntry" [("key", [.str "k2"]), ("value", [.int (2)])])])]

/-- `t3.M` with the message member of the oneof (4 bytes, written by the protobuf library). -/
def t3bBytes : ByteArray :=
  ⟨#[58, 2, 8, 7]⟩

/-- The tree expected for `t3bBytes`. -/
def t3bMsg : Msg :=
  .mk "t3.M" [("om", [.msg (.mk "t3.I" [("a", [.int (7)])])])]

/-- `t4.M`: packed enums, packed fixed-width values, a required field, an extension (47 bytes, written by the protobuf library). -/
def t4aBytes : ByteArray :=
  ⟨#[10, 11, 1, 255, 255, 255, 255, 255, 255, 255, 255, 255, 1, 18, 8, 1, 0, 0, 0, 255,
    255, 255, 255, 26, 8, 0, 0, 0, 0, 0, 0, 224, 63, 34, 6, 8, 1, 18, 2, 8,
    2, 162, 6, 3, 101, 120, 116]⟩

/-- The tree expected for `t4aBytes`. -/
def t4aMsg : Msg :=
  .mk "t4.M" [("cs", [.enum "G", .enum "B"]), ("p32", [.nat 1, .nat 4294967295]), ("pd", [.double 4602678819172646912]), ("n", [.msg (.mk "t4.M.N" [("id", [.int (1)]), ("nx", [.msg (.mk "t4.M.N" [("id", [.int (2)])])])])]), ("[t4.note]", [.str "ext"])]

/-- `t5.P` (proto3): `x = 0` is not written, `ox = 0` is; packed by default (19 bytes, written by the protobuf library). -/
def t5aBytes : ByteArray :=
  ⟨#[18, 4, 1, 2, 172, 2, 24, 0, 34, 1, 97, 34, 0, 40, 1, 50, 2, 1, 0]⟩

/-- The tree expected for `t5aBytes`. -/
def t5aMsg : Msg :=
  .mk "t5.P" [("xs", [.int (1), .int (2), .int (300)]), ("ox", [.int (0)]), ("ns", [.str "a", .str ""]), ("e", [.enum "O"]), ("es", [.enum "O", .enum "Z"])]

end Flowtract.Proto.Examples
