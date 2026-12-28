import Flowtract.GoogleSql.Tree.Names.Op
import Flowtract.GoogleSql.Tree.Syntax

/-! # Flowtract.GoogleSql.Tree.Names.Other — names of the functions that belong to no other family

Not here, because their value is another one at every call: `GENERATE_UUID` and `RAND` (`Tree.freshNames`). Not here either: `TYPEOF`, whose value
depends on the type of the argument alone, which a value of the model does not carry.
-/

namespace Flowtract.GoogleSql.Tree

/-- 意味: ほかの仲間に入らない関数の表。 -/
def otherOps : List ((String × List Int) × Op) :=
  (([("$is_distinct_from", .lib (.other (.distinct false))), ("$is_not_distinct_from", .lib (.other (.distinct true))),
    ("net.ip_net_mask", .lib (.other .ipNetMask)), ("net.ip_trunc", .lib (.other .ipTrunc)),
    ("net.ipv4_from_int64", .lib (.other .ipv4FromInt)), ("net.ipv4_to_int64", .lib (.other .ipv4ToInt)),
    ("pi", .lib (.other .pi)), ("array_is_distinct", .lib (.other .allDistinct)),
    ("error", .builtin (.other .raise)), ("session_user", .builtin (.other .sessionUser)),
    ("net.host", .builtin (.other .host)), ("net.public_suffix", .builtin (.other .publicSuffix)),
    ("net.reg_domain", .builtin (.other .regDomain)), ("net.ip_from_string", .builtin (.other .ipFromString)),
    ("net.safe_ip_from_string", .builtin (.other .safeIpFromString)), ("net.ip_to_string", .builtin (.other .ipToString)),
    ("zstd_compress", .builtin (.other .compress)), ("zstd_decompress_to_bytes", .builtin (.other .decompressToBytes)),
    ("zstd_decompress_to_string", .builtin (.other .decompressToString)), ("ml.distance", .builtin (.other .mlDistance))] : List (String × Core.Fn)).map
    fun (n, f) => (("GoogleSQL:" ++ n, []), .fn f)) ++ [((groupKeyName, []), .fn (.lib (.other .groupKey))), ((signedName, []), .fn (.lib (.other .signed)))]

end Flowtract.GoogleSql.Tree
