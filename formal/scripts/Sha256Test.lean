import FlowtractTools

/-! FIPS 180-4 / NIST CAVP test vectors for `FlowtractTools.Sha256` (F0-RV-04). Fails on
any mismatch. The 1,000,000-byte vector exercises multi-block messages. -/

open FlowtractTools

def vectors : List (String × String) := [
  ("", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
  ("abc", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
  ("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
    "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"),
  ("abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu",
    "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1"),
  ("".pushn 'a' 1000000, "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0")]

#eval show IO Unit from do
  let mut bad := 0
  for (m, d) in vectors do
    let got := Sha256.ofString m
    if got != d then
      bad := bad + 1
      IO.println s!"MISMATCH len {m.length}: {got} != {d}"
  IO.println s!"sha256 vectors {vectors.length}, mismatches {bad}"
  if bad != 0 then throw (IO.userError "SHA-256 TEST FAILED")
