import Flowtract.GoogleSql.Core.Builtin.Cast
import Flowtract.GoogleSql.Core.Builtin.Distance

/-!
# Flowtract.GoogleSql.Core.Builtin.Other — addresses as text, compression, the caller, ML.DISTANCE, and ERROR

Sources: the pages "Net functions", "Compression functions", "Security functions" and "Debugging functions" of the
documentation. The bytes a compression gives depend on the library, and a public suffix on a list that changes: both stay open.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 分かっていることだけを定めた、ほかの仲間に入らない関数。 -/
inductive OtherFact where
  /-- `ERROR(message)`: always an error, also for a message that is NULL (the source: `reference_impl/function.cc`). -/
  | raise
  | sessionUser
  | host
  | publicSuffix
  | regDomain
  | ipFromString
  | safeIpFromString
  | ipToString
  | compress
  | decompressToBytes
  | decompressToString
  /-- `ML.DISTANCE` (`Core/Builtin/Distance.lean`). -/
  | mlDistance
  deriving DecidableEq, Repr

namespace OtherFact

/-- 意味: 4 バイトの住所を、4 つの数を点でつないで書いたもの。 -/
def ipv4Chars (a b c d : UInt8) : List Char :=
  natChars a.toNat ++ '.' :: natChars b.toNat ++ '.' :: natChars c.toNat ++ '.' :: natChars d.toNat

/-- 意味: 4 つの数を点でつないだ住所の、4 バイト。余分な 0 を付けた書き方は、含まない。 -/
def ipv4Of? (s : String) : Option (List UInt8) :=
  match (splitChars '.' s.toList).mapM natOf? with
  | some [a, b, c, d] =>
    let v := [a, b, c, d].map UInt8.ofNat
    if a < 256 ∧ b < 256 ∧ c < 256 ∧ d < 256 ∧ ipv4Chars (.ofNat a) (.ofNat b) (.ofNat c) (.ofNat d) = s.toList then some v else none
  | _ => none

def addressLength (bs : List UInt8) : Bool := bs.length = 4 || bs.length = 16

/-- An IPv4 address as text; the others are open. -/
def knownAddress : List Value → Option (Except Err Value)
  | [some (.str s)] => (ipv4Of? s).map fun bs => .ok (some (.bytes bs))
  | _ => none

/-- 意味: 関数ごとの、分かっていること。 -/
def entry : OtherFact → Entry
  | .raise => .sure { Entry.table "ERROR" [[.string]] .int64 .int64 with nonNull := true, strict := false } fun _ => some (.error .argument)
  | .sessionUser => .sure { Entry.table "SESSION_USER" [[]] .string .string with strict := true, nonNull := true, total := true } fun _ => none
  | .host => .sure { Entry.table "NET.HOST" [[.string]] .string .string with strict := true, total := true, nonNull := false } fun _ => none
  | .publicSuffix => .sure { Entry.table "NET.PUBLIC_SUFFIX" [[.string]] .string .string with strict := true, total := true, nonNull := false } fun _ => none
  | .regDomain => .sure { Entry.table "NET.REG_DOMAIN" [[.string]] .string .string with strict := true, total := true, nonNull := false } fun _ => none
  | .ipFromString => .sure { Entry.table "NET.IP_FROM_STRING" [[.string]] .bytes .bytes with
      strict := true, nonNull := true, fails := Entry.outside knownAddress, fact := address, sample := fun _ => .bytes [0, 0, 0, 0] } knownAddress
  | .safeIpFromString => .sure { Entry.table "NET.SAFE_IP_FROM_STRING" [[.string]] .bytes .bytes with
      strict := true, total := true, nonNull := false, fact := address, sample := fun _ => .bytes [0, 0, 0, 0] } knownAddress
  | .ipToString => .sure { Entry.table "NET.IP_TO_STRING" [[.bytes]] .string .string with
      strict := true, nonNull := true, fails := fun | [some (.bytes bs)] => !addressLength bs | _ => true }
      fun
        | [some (.bytes [a, b, c, d])] => some (.ok (some (.str (String.ofList (ipv4Chars a b c d)))))
        | [some (.bytes bs)] => if addressLength bs then none else some (.error .argument)
        | _ => none
  | .compress => .sure { Entry.table "ZSTD_COMPRESS" [[.string], [.bytes], [.string, .int64], [.bytes, .int64]] .bytes .bytes with strict := true, nonNull := true } fun _ => none
  | .decompressToBytes => .sure { Entry.table "ZSTD_DECOMPRESS_TO_BYTES" [[.bytes], [.bytes, .int64]] .bytes .bytes with strict := true, nonNull := true } fun _ => none
  | .decompressToString => .sure { Entry.table "ZSTD_DECOMPRESS_TO_STRING" [[.bytes], [.bytes, .int64]] .string .string with strict := true, nonNull := true } fun _ => none
  | .mlDistance => DistanceKind.entry
where
  /-- An address has 4 or 16 bytes. -/
  address (_ : List Value) : Datum → Bool
    | .bytes bs => addressLength bs
    | _ => false

/-- `SESSION_USER` gives the user who runs the query, so a reader of a view gets another value than the one who built the tables. The list of
public suffixes is changed from time to time, and the bytes of a compression are not documented.

意味: 結果が、引数のほかに依るもの。SESSION_USER は実行した利用者に、変わりうる一覧、圧縮の結果のバイト列、計算した距離の下の桁は BigQuery の版に依る。 -/
def rests : OtherFact → RestsOn
  | .sessionUser => .always [.session]
  | .publicSuffix | .regDomain | .compress | .mlDistance => .always [.engine]
  | .raise | .host | .ipFromString | .safeIpFromString | .ipToString | .decompressToBytes | .decompressToString => []

theorem entry_ok (f : OtherFact) : f.entry.Ok := by
  have h (a : SqlType) (x : Datum) (hx : x.HasType a) (vs : List Value) : x.HasType (byFirst a a vs) := by
    unfold byFirst; split <;> exact hx
  cases f
  case mlDistance => exact DistanceKind.entry_ok
  case ipFromString => exact Entry.table_ok (by exact .inl rfl) fun vs => ⟨by exact h .bytes (.bytes [0, 0, 0, 0]) trivial vs, by rfl⟩
  case safeIpFromString => exact Entry.table_ok (by exact .inl rfl) fun vs => ⟨by exact h .bytes (.bytes [0, 0, 0, 0]) trivial vs, by rfl⟩
  case raise => exact Entry.table_ok (known := fun _ => some (.error .argument)) (by exact .inl rfl) fun vs => ⟨byFirst_some vs, by rfl⟩
  case ipToString => exact Entry.table_ok (by exact .inl rfl) fun vs => ⟨byFirst_some vs, by rfl⟩
  all_goals exact Entry.table_ok (known := fun _ => none) (by exact .inl rfl) fun vs => ⟨byFirst_some vs, by rfl⟩

def all : List OtherFact :=
  [.raise, .sessionUser, .host, .publicSuffix, .regDomain, .ipFromString, .safeIpFromString, .ipToString, .compress, .decompressToBytes,
   .decompressToString, .mlDistance]

theorem all_get (f : OtherFact) : all[f.ctorIdx]? = some f := by cases f <;> rfl

def name : OtherFact → String
  | .raise => "raise" | .sessionUser => "sessionUser" | .host => "host" | .publicSuffix => "publicSuffix" | .regDomain => "regDomain"
  | .ipFromString => "ipFromString" | .safeIpFromString => "safeIpFromString" | .ipToString => "ipToString"
  | .compress => "compress" | .decompressToBytes => "decompressToBytes" | .decompressToString => "decompressToString"
  | .mlDistance => "mlDistance"

end OtherFact

instance : Partly OtherFact where
  entry := OtherFact.entry
  rests := OtherFact.rests
  code f := [f.ctorIdx]
  ctor f := .mk f.name []
  all := OtherFact.all
  code_inj {f g} h := by
    simp only [List.cons.injEq, and_true] at h
    have := OtherFact.all_get f
    rw [h, OtherFact.all_get g] at this
    exact (Option.some.inj this).symm
  ok := OtherFact.entry_ok

section
private def gives (f : OtherFact) (v w : Value) : Bool := match f.entry.known [v] with
  | some (.ok r) => decide (r = w)
  | _ => false
private def bad (f : OtherFact) (v : Value) : Bool := match f.entry.known [v] with
  | some (.error _) => true
  | _ => false

example : bad .raise (some (.str "m")) ∧ bad .raise none ∧ gives .ipFromString (some (.str "48.49.50.51")) (some (.bytes [48, 49, 50, 51])) ∧
    gives .ipToString (some (.bytes [48, 49, 50, 51])) (some (.str "48.49.50.51")) ∧ bad .ipToString (some (.bytes [48])) ∧
    (OtherFact.ipv4Of? "48.49.50").isNone ∧ (OtherFact.ipv4Of? "048.49.50.51").isNone ∧ (OtherFact.ipv4Of? "256.0.0.1").isNone := by decide +kernel
end

end Flowtract.GoogleSql.Core
