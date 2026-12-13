#!/usr/bin/env python3
"""Writes formal/Flowtract/Proto/ExampleVectors.lean: test vectors for Flowtract.Proto.

For each schema t1.proto ... t5.proto of this directory (invented, no real data):

* the serialized FileDescriptorSet, written by protoc (--descriptor_set_out);
* the table of message and enum types that Flowtract.Proto.Descriptors.ofFileDescriptorSet
  is expected to build from it, computed here from the descriptor messages as the protobuf
  library parses them (not by the Lean reader);
* messages serialized by the protobuf library (deterministic serialization) and the tree
  that Flowtract.Proto.decode is expected to return for each, computed here by walking the
  message with the reflection of the protobuf library (not by the Lean decoder).

The Lean file Flowtract/Proto/Examples.lean states, as theorems checked by the kernel, that
the Lean definitions give exactly these results, and that encode gives back exactly these
bytes.

Usage (in an environment outside the repository):

    python -m venv venv
    venv/bin/pip install protobuf==7.37.0 grpcio-tools==1.86.0     (Windows: venv\\Scripts\\pip)
    venv/bin/python make_vectors.py <empty work directory outside the repository>

The script runs protoc (the one inside grpcio-tools) on the schemas, writes its
intermediate files into the work directory and overwrites ExampleVectors.lean. Nothing here
is used by the product or by the build; the Lean file is committed.
"""
import importlib, os, struct, sys

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "..", "Flowtract", "Proto", "ExampleVectors.lean")
SCHEMAS = ["t1", "t2", "t3", "t4", "t5"]

SCALARS = {1: "double", 2: "float", 3: "int64", 4: "uint64", 5: "int32", 6: "fixed64",
           7: "fixed32", 8: "bool", 9: "string", 12: "bytes", 13: "uint32", 15: "sfixed32",
           16: "sfixed64", 17: "sint32", 18: "sint64"}
LABELS = {1: "optional", 2: "required", 3: "repeated"}


def lean_bytes(b):
    rows = [", ".join(str(x) for x in b[i:i + 20]) for i in range(0, len(b), 20)]
    return "⟨#[" + ",\n    ".join(rows) + "]⟩"


def lean_str(s):
    out = '"'
    for ch in s:
        if ch == '"':
            out += '\\"'
        elif ch == "\\":
            out += "\\\\"
        elif ord(ch) < 32:
            out += "\\x%02x" % ord(ch)
        else:
            out += ch
    return out + '"'


def lean_bool(b):
    return "true" if b else "false"


# ---- the expected table of types, from the descriptor messages ---------------------------

def expected_table(fds):
    """Messages and enums in the order of the Lean reader: per file the enums of the file,
    then each message before the messages nested in it; the enums of a message when the
    message is reached."""
    msgs, enums, exts = [], [], []

    def walk(m, scope, proto3):
        name = scope + "." + m.name if scope else m.name
        msgs.append((name, m, proto3))
        for e in m.enum_type:
            enums.append((name + "." + e.name, e))
        for x in m.extension:
            exts.append((name, proto3, x))
        for n in m.nested_type:
            walk(n, name, proto3)

    for f in fds.file:
        proto3 = f.syntax == "proto3"
        for e in f.enum_type:
            enums.append((f.package + "." + e.name if f.package else e.name, e))
        for x in f.extension:
            exts.append((f.package, proto3, x))
        for m in f.message_type:
            walk(m, f.package, proto3)

    msg_index = {name: i for i, (name, _, _) in enumerate(msgs)}
    enum_index = {name: i for i, (name, _) in enumerate(enums)}

    def field(f, proto3, name, ext):
        tn = f.type_name[1:] if f.type_name else ""
        if f.type in SCALARS:
            ty, packable = ".scalar ." + SCALARS[f.type], f.type not in (9, 12)
        elif f.type == 11:
            ty, packable = ".message %d" % msg_index[tn], False
        elif f.type == 14:
            ty, packable = ".enum %d" % enum_index[tn], True
        else:
            raise Exception("type")
        packable = packable and f.label == 3
        packed = f.options.packed if f.options.HasField("packed") else (proto3 and packable)
        oneof = "some %d" % f.oneof_index if f.HasField("oneof_index") else "none"
        return "fld %s %d .%s (%s) %s %s (%s) %s %s" % (
            lean_str(name), f.number, LABELS[f.label], ty, lean_str(tn), lean_bool(packed),
            oneof, lean_bool(f.proto3_optional), lean_bool(ext))

    fields = {name: [(f.number, field(f, proto3, f.name, False)) for f in m.field]
              for name, m, proto3 in msgs}
    for scope, proto3, x in exts:
        full = scope + "." + x.name if scope else x.name
        fields[x.extendee[1:]].append((x.number, field(x, proto3, "[" + full + "]", True)))

    out = []
    for name, m, proto3 in msgs:
        fs = fields[name]
        by_number = sorted(range(len(fs)), key=lambda i: fs[i][0])
        out.append(
            "{ name := %s\n        fields := #[\n          %s]\n        byNumber := #[%s]\n"
            "        oneofs := #[%s]\n        proto3 := %s\n        mapEntry := %s\n"
            "        messageSet := false }" % (
                lean_str(name), ",\n          ".join(f for _, f in fs),
                ", ".join(str(i) for i in by_number),
                ", ".join(lean_str(o.name) for o in m.oneof_decl),
                lean_bool(proto3), lean_bool(m.options.map_entry)))
    eout = ["{ name := %s, values := #[%s] }" % (
        lean_str(name), ", ".join("(%s, %d)" % (lean_str(v.name), v.number) for v in e.value))
        for name, e in enums]
    return "{ messages := #[\n      %s]\n    enums := #[%s] }" % (
        ",\n      ".join(out), ",\n      ".join(eout))


# ---- the expected tree of a message, from the reflection of the library -------------------

def val(f, v):
    from google.protobuf.descriptor import FieldDescriptor as FD
    t = f.type
    if t in (FD.TYPE_INT32, FD.TYPE_INT64, FD.TYPE_SINT32, FD.TYPE_SINT64, FD.TYPE_SFIXED32,
             FD.TYPE_SFIXED64):
        return ".int (%d)" % v
    if t in (FD.TYPE_UINT32, FD.TYPE_UINT64, FD.TYPE_FIXED32, FD.TYPE_FIXED64):
        return ".nat %d" % v
    if t == FD.TYPE_BOOL:
        return ".bool " + lean_bool(v)
    if t == FD.TYPE_ENUM:
        return ".enum " + lean_str(f.enum_type.values_by_number[v].name)
    if t == FD.TYPE_STRING:
        return ".str " + lean_str(v)
    if t == FD.TYPE_BYTES:
        return ".bytes ⟨#[" + ", ".join(str(x) for x in v) + "]⟩"
    if t == FD.TYPE_FLOAT:
        return ".float %d" % struct.unpack("<I", struct.pack("<f", v))[0]
    if t == FD.TYPE_DOUBLE:
        return ".double %d" % struct.unpack("<Q", struct.pack("<d", v))[0]
    if t == FD.TYPE_MESSAGE:
        return ".msg (" + tree(v) + ")"
    raise Exception("type")


def tree(m):
    d = m.DESCRIPTOR
    fields = []

    def add(name, f):
        v = m.Extensions[f] if f.is_extension else getattr(m, f.name)
        if f.message_type is not None and f.message_type.GetOptions().map_entry:
            e = f.message_type
            entries = [".msg (.mk %s [(\"key\", [%s]), (\"value\", [%s])])" % (
                lean_str(e.full_name), val(e.fields_by_name["key"], k),
                val(e.fields_by_name["value"], v[k])) for k in sorted(v)]
            if entries:
                fields.append("(%s, [%s])" % (lean_str(name), ", ".join(entries)))
        elif f.is_repeated:
            if len(v):
                fields.append("(%s, [%s])" % (lean_str(name), ", ".join(val(f, x) for x in v)))
        else:
            if f.is_extension:
                present = m.HasExtension(f)
            elif f.has_presence:
                present = m.HasField(f.name)
            else:
                present = v != f.default_value
            if present:
                fields.append("(%s, [%s])" % (lean_str(name), val(f, v)))

    for f in d.fields:
        add(f.name, f)
    for f, _ in m.ListFields():
        if f.is_extension:
            add("[" + f.full_name + "]", f)
    return ".mk %s [%s]" % (lean_str(d.full_name), ", ".join(fields))


def main():
    work = os.path.abspath(sys.argv[1])
    from grpc_tools import protoc
    import google.protobuf
    from google.protobuf import descriptor_pb2
    sys.path.insert(0, work)
    out = []
    w = out.append
    w("import Flowtract.Proto.Decode\n")
    w("/-!\n# Flowtract.Proto.ExampleVectors — test vectors written by the protobuf library\n\n"
      "**Generated** by `formal/scripts/proto-vectors/make_vectors.py` from the schemas\n"
      "`t1.proto` … `t5.proto` of that directory (invented, no real data), with protobuf\n"
      "(Python) %s and the protoc of grpcio-tools; not edited by hand. For each schema: the\n"
      "serialized `FileDescriptorSet` written by protoc; the table of types expected from it,\n"
      "computed by the script from the descriptor messages as the protobuf library parses\n"
      "them; messages serialized by the library, and the tree expected for each, computed by\n"
      "the script with the reflection of the library. Nothing here was computed by the Lean\n"
      "definitions under test. The statements about these values are in\n"
      "`Flowtract.Proto.Examples`.\n-/\n" % google.protobuf.__version__)
    w("namespace Flowtract.Proto.Examples\n")
    w("/-- A field description, written compactly. -/\n"
      "def fld (name : String) (number : Nat) (label : Label) (type : FieldType)\n"
      "    (typeName : String) (packed : Bool) (oneof : Option Nat) (proto3Optional : Bool)\n"
      "    (extension : Bool) : FieldDesc :=\n"
      "  { name, number, label, type, typeName, packed, oneof, proto3Optional, extension }\n")
    mods = {}
    for s in SCHEMAS:
        desc = os.path.join(work, s + ".desc")
        rc = protoc.main(["protoc", "-I" + HERE, "--descriptor_set_out=" + desc,
                          "--python_out=" + work, os.path.join(HERE, s + ".proto")])
        if rc != 0:
            raise SystemExit("protoc failed")
        data = open(desc, "rb").read()
        fds = descriptor_pb2.FileDescriptorSet.FromString(data)
        w("/-- The `FileDescriptorSet` of `%s.proto`, as protoc wrote it (%d bytes). -/\n"
          "def %sSet : ByteArray :=\n  %s\n" % (s, len(data), s, lean_bytes(data)))
        w("/-- The table of types expected from `%sSet`. -/\n"
          "def %sDs : Descriptors :=\n  %s\n" % (s, s, expected_table(fds)))
        mods[s] = importlib.import_module(s + "_pb2")

    def emit(name, doc, m):
        b = m.SerializeToString(deterministic=True)
        w("/-- %s (%d bytes, written by the protobuf library). -/\n"
          "def %sBytes : ByteArray :=\n  %s\n" % (doc, len(b), name, lean_bytes(b)))
        w("/-- The tree expected for `%sBytes`. -/\ndef %sMsg : Msg :=\n  %s\n" % (
            name, name, tree(m)))

    T1, T2, T3, T4, T5 = (mods[s] for s in SCHEMAS)

    a = T1.S(d=1.5, f=-2.25, i64=-3, u64=2**64 - 1, i32=-2, x64=2**64 - 2, x32=7, b=True)
    emit("t1a", "`t1.S` with every field set; negative `int32` and `int64`", a)
    a = T1.S(i64=-2**63, i32=0, b=False, d=0.0)
    emit("t1b", "`t1.S` with fields set to their default values, and the least `int64`", a)

    a = T2.S(s="héllo ✓", y=b"\x00\xff", u32=2**32 - 1, sx32=-6, sx64=-7, s32=-4, s64=-5, c=T2.B)
    emit("t2a", "`t2.S` with every field set; a negative enum number", a)
    a = T2.S(s="", s32=2**31 - 1, s64=-2**63, c=T2.R)
    emit("t2b", "`t2.S` with an empty string and extreme ZigZag values", a)

    a = T3.M()
    a.i.a = 0
    a.i.s = ""
    a.__getattribute__("is").add().a = 1
    a.__getattribute__("is").add()
    a.n.extend([1, -1, 300])
    a.pn.extend([-1, 0, 1, 2**40])
    a.os = "x"
    a.m["k2"] = 2
    a.m["k1"] = 1
    emit("t3a", "`t3.M`: nested and repeated messages, unpacked and packed numbers, a oneof, a map", a)
    a = T3.M()
    a.om.a = 7
    emit("t3b", "`t3.M` with the message member of the oneof", a)

    a = T4.M()
    a.cs.extend([T4.G, T4.B])
    a.p32.extend([1, 2**32 - 1])
    a.pd.extend([0.5])
    a.n.id = 1
    a.n.nx.id = 2
    a.Extensions[T4.note] = "ext"
    emit("t4a", "`t4.M`: packed enums, packed fixed-width values, a required field, an extension", a)

    a = T5.P(x=0, ox=0, e=T5.O)
    a.xs.extend([1, 2, 300])
    a.ns.extend(["a", ""])
    a.es.extend([T5.O, T5.Z])
    emit("t5a", "`t5.P` (proto3): `x = 0` is not written, `ox = 0` is; packed by default", a)

    w("end Flowtract.Proto.Examples")
    with open(OUT, "w", encoding="utf8", newline="\n") as f:
        f.write("\n".join(out) + "\n")


if __name__ == "__main__":
    main()
