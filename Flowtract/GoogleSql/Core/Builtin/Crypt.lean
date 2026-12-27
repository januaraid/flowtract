import Flowtract.GoogleSql.Core.Builtin.Says

/-!
# Flowtract.GoogleSql.Core.Builtin.Crypt — encryption with keysets

Source: the pages "AEAD encryption functions" and "Format-preserving encryption functions" of the documentation. No value is known, and a result says nothing about
the argument: that decryption gives the plain text back, and that different plain texts have different ciphertexts, is not stated here. Every function may fail:
a keyset can be invalid, and permission for a Cloud KMS key can be missing. "Returns NULL if any input is NULL" stands only at `AEAD.ENCRYPT` and
`DETERMINISTIC_ENCRYPT` and, in other words, at the FPE functions; what the others do with a NULL is open, and
so is whether they can give NULL for arguments that are not NULL: only the pages of `KEYS.NEW_KEYSET` and of the functions that encrypt, and the FPE
page, name the cases that give NULL.

The same keyset and plain text give the same ciphertext with `DETERMINISTIC_ENCRYPT` and `FPE_ENCRYPT`. `AEAD.ENCRYPT` and the functions that make or wrap a key
give another result at every evaluation: like `ST_LINELOCATEPOINT` they take one more argument here (`Tree.drawnNames`).
-/

namespace Flowtract.GoogleSql.Core

open Says (notNeg full)

/-- 意味: 鍵の束と暗号の関数。値は定めていない。 -/
inductive CryptFact where
  | newKeyset | addKey | keysetFromJson | keysetToJson | keysetLength | rotateKeyset | newWrappedKeyset | rewrapKeyset | rotateWrappedKeyset
  | keysetChain | encrypt | decryptString | decryptBytes | sealEqual | openEqualString | openEqualBytes | fpeEncrypt | fpeDecrypt
  deriving DecidableEq, Repr

namespace CryptFact

/-- 意味: 関数ごとの、分かっていること。 -/
def facts : CryptFact → Says
  | .newKeyset => { Says.of "KEYS.NEW_KEYSET" [[.string, .string]] .bytes with nonNull := true, strict := false }
  | .addKey => { Says.of "KEYS.ADD_KEY_FROM_RAW_BYTES" [[.bytes, .string, .bytes, .string]] .bytes with nonNull := false, strict := false }
  | .keysetFromJson => { Says.of "KEYS.KEYSET_FROM_JSON" [[.string]] .bytes with nonNull := false, strict := false }
  | .keysetToJson => { Says.of "KEYS.KEYSET_TO_JSON" [[.bytes]] .string with nonNull := false, strict := false }
  | .keysetLength => { Says.of "KEYS.KEYSET_LENGTH" [[.bytes]] .int64 with nonNull := false, strict := false, fact := notNeg }
  | .rotateKeyset => { Says.of "KEYS.ROTATE_KEYSET" [[.bytes, .string, .string]] .bytes with nonNull := false, strict := false }
  | .newWrappedKeyset => { Says.of "KEYS.NEW_WRAPPED_KEYSET" [[.string, .string, .string]] .bytes with nonNull := false, strict := false }
  | .rewrapKeyset => { Says.of "KEYS.REWRAP_KEYSET" [[.string, .string, .bytes, .string]] .bytes with nonNull := false, strict := false }
  | .rotateWrappedKeyset => { Says.of "KEYS.ROTATE_WRAPPED_KEYSET" [[.string, .bytes, .string, .string]] .bytes with nonNull := false, strict := false }
  | .keysetChain => { Says.of "KEYS.KEYSET_CHAIN" [[.string, .bytes]] (.struct [("kms_resource_name", .string), ("first_level_keyset", .bytes)]) with nonNull := false, strict := false }
  | .encrypt => { Says.of "AEAD.ENCRYPT" [.bytes :: [.string, .string, .string], (.struct [("kms_resource_name", .string), ("first_level_keyset", .bytes)]) :: [.string, .string, .string], .bytes :: [.bytes, .bytes, .string], (.struct [("kms_resource_name", .string), ("first_level_keyset", .bytes)]) :: [.bytes, .bytes, .string]] .bytes with strict := true, nonNull := true }
  | .decryptString => { Says.of "AEAD.DECRYPT_STRING" [.bytes :: [.bytes, .string], (.struct [("kms_resource_name", .string), ("first_level_keyset", .bytes)]) :: [.bytes, .string]] .string with nonNull := false, strict := false }
  | .decryptBytes => { Says.of "AEAD.DECRYPT_BYTES" [.bytes :: [.bytes, .bytes], (.struct [("kms_resource_name", .string), ("first_level_keyset", .bytes)]) :: [.bytes, .bytes]] .bytes with nonNull := false, strict := false }
  | .sealEqual => { Says.of "DETERMINISTIC_ENCRYPT" [.bytes :: [.string, .string], (.struct [("kms_resource_name", .string), ("first_level_keyset", .bytes)]) :: [.string, .string], .bytes :: [.bytes, .bytes], (.struct [("kms_resource_name", .string), ("first_level_keyset", .bytes)]) :: [.bytes, .bytes]] .bytes with strict := true, nonNull := true }
  | .openEqualString => { Says.of "DETERMINISTIC_DECRYPT_STRING" [.bytes :: [.bytes, .string], (.struct [("kms_resource_name", .string), ("first_level_keyset", .bytes)]) :: [.bytes, .string]] .string with nonNull := false, strict := false }
  | .openEqualBytes => { Says.of "DETERMINISTIC_DECRYPT_BYTES" [.bytes :: [.bytes, .bytes], (.struct [("kms_resource_name", .string), ("first_level_keyset", .bytes)]) :: [.bytes, .bytes]] .bytes with nonNull := false, strict := false }
  | .fpeEncrypt => { Says.of "FPE_ENCRYPT" [.bytes :: [.array .int64], (.struct [("kms_resource_name", .string), ("first_level_keyset", .bytes)]) :: [.array .int64], .bytes :: [.array .int64, .bytes], (.struct [("kms_resource_name", .string), ("first_level_keyset", .bytes)]) :: [.array .int64, .bytes]] (.array .int64) with strict := true, nonNull := true, fact := full }
  | .fpeDecrypt => { Says.of "FPE_DECRYPT" [.bytes :: [.array .int64], (.struct [("kms_resource_name", .string), ("first_level_keyset", .bytes)]) :: [.array .int64], .bytes :: [.array .int64, .bytes], (.struct [("kms_resource_name", .string), ("first_level_keyset", .bytes)]) :: [.array .int64, .bytes]] (.array .int64) with strict := true, nonNull := true, fact := full }

/-- A key in Cloud KMS is used with the permissions of the user who runs the query, and can be disabled or destroyed.

意味: 結果が、引数のほかに依るもの。Cloud KMS の鍵を使う呼び出し（鍵を包む関数と、鍵の束の代わりに STRUCT を渡すもの）は、権限と鍵の状態に依る。 -/
def rests : CryptFact → RestsOn
  | .newWrappedKeyset | .rewrapKeyset | .rotateWrappedKeyset | .keysetChain => .always [.keys]
  | _ => .when (fun | some (.struct _) :: _ => true | _ => false) [.keys]

theorem facts_ok (f : CryptFact) : f.facts.Ok := by cases f <;> exact .of (by decide +kernel)

def all : List CryptFact :=
  [.newKeyset, .addKey, .keysetFromJson, .keysetToJson, .keysetLength, .rotateKeyset, .newWrappedKeyset, .rewrapKeyset, .rotateWrappedKeyset,
   .keysetChain, .encrypt, .decryptString, .decryptBytes, .sealEqual, .openEqualString, .openEqualBytes, .fpeEncrypt, .fpeDecrypt]

theorem all_get (f : CryptFact) : all[f.ctorIdx]? = some f := by cases f <;> rfl

def name : CryptFact → String
  | .newKeyset => "newKeyset" | .addKey => "addKey" | .keysetFromJson => "keysetFromJson" | .keysetToJson => "keysetToJson"
  | .keysetLength => "keysetLength" | .rotateKeyset => "rotateKeyset" | .newWrappedKeyset => "newWrappedKeyset" | .rewrapKeyset => "rewrapKeyset"
  | .rotateWrappedKeyset => "rotateWrappedKeyset" | .keysetChain => "keysetChain" | .encrypt => "encrypt" | .decryptString => "decryptString"
  | .decryptBytes => "decryptBytes" | .sealEqual => "sealEqual" | .openEqualString => "openEqualString" | .openEqualBytes => "openEqualBytes"
  | .fpeEncrypt => "fpeEncrypt" | .fpeDecrypt => "fpeDecrypt"

end CryptFact

instance : Partly CryptFact where
  entry f := f.facts.entry
  rests := CryptFact.rests
  code f := [f.ctorIdx]
  ctor f := .mk f.name []
  all := CryptFact.all
  code_inj {f g} h := by
    simp only [List.cons.injEq, and_true] at h
    have := CryptFact.all_get f
    rw [h, CryptFact.all_get g] at this
    exact (Option.some.inj this).symm
  ok f := f.facts_ok.entry

end Flowtract.GoogleSql.Core
