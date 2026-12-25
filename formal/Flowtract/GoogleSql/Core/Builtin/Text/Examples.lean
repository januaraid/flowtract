import Flowtract.GoogleSql.Core.Builtin.Text

/-!
# Flowtract.GoogleSql.Core.Builtin.Text.Examples — values of the documentation

The values the entries of `Core.Builtin.Text` define, for the examples of the page "String functions" of the
GoogleSQL reference and for a few ends of the ranges; and what is left open. The
proofs are by `decide +kernel`: on these functions `decide` alone, which reduces without sharing, does not come to an end.
-/

namespace Flowtract.GoogleSql.Core.TextFact

open Value (str int bool)

private abbrev b (s : List UInt8) : Value := some (.bytes s)
private abbrev arr (l : List Value) : Value := some (.arr l)

/-- What is defined for these arguments: nothing, an error, or a value. -/
private inductive Known where
  | nothing
  | error
  | is (v : Value)
  deriving DecidableEq

private def known (f : TextFact) (vs : List Value) : Known :=
  match f.entry.known vs with
  | none => .nothing
  | some (.error _) => .error
  | some (.ok v) => .is v

example : known .upper [str "foo"] = .is (str "FOO") ∧ known .upper [str "é"] = .nothing ∧ known .upper [b [97, 0xe9]] = .is (b [65, 0xe9]) ∧
    known .lower [str "FOO"] = .is (str "foo") := by decide +kernel
example : known .initcap [str "Hello World-everyone!"] = .is (str "Hello World-Everyone!") ∧
    known .initcap [str "tHe dog BARKS loudly+friendly"] = .is (str "The Dog Barks Loudly+Friendly") ∧
    known .initcap [str "apples1oranges2pears", str "12"] = .is (str "Apples1Oranges2Pears") := by decide +kernel
example : known (.normalize .nfc) [str "abc"] = .is (str "abc") ∧ known (.normalizeAndCasefold .nfkc) [str "The"] = .is (str "the") ∧
    known (.normalize .nfd) [str "é"] = .nothing := by decide +kernel
example : known .soundex [str "Ashcraft"] = .is (str "A261") ∧ known .soundex [str "Raven"] = .is (str "R150") ∧
    known .soundex [str "Ribbon"] = .is (str "R150") ∧ known .soundex [str ""] = .is (str "") ∧
    known .soundex [str "Jackson"] = .is (str "J500") ∧ known .soundex [str "Tymczak"] = .is (str "T520") ∧
    known .soundex [str "éa"] = .is (str "a000") := by decide +kernel
example : known .ascii [str "abcd"] = .is (int 97) ∧ known .ascii [str "a"] = .is (int 97) ∧ known .ascii [str ""] = .is (int 0) ∧
    known .ascii [str "é"] = .nothing := by decide +kernel
example : known .chr [int 65] = .is (str "A") ∧ known .chr [int 255] = .is (str "ÿ") ∧ known .chr [int 1024] = .is (str "Ѐ") ∧
    known .chr [int 0xD800] = .error ∧ known .chr [int 0x110000] = .error ∧ known .chr [int (-1)] = .error ∧ known .chr [int 0] = .nothing := by
  decide +kernel
example : known .codePointsToString [arr [int 65, int 255, int 513, int 1024]] = .is (str "AÿȁЀ") ∧
    known .codePointsToString [arr [int 65, int 255, none, int 1024]] = .is none ∧ known .codePointsToString [arr []] = .is (str "") ∧
    known .codePointsToString [arr [int (-1)]] = .error ∧ known .codePointsToString [arr [int (-1), none]] = .is none ∧
    known .codePointsToString [arr [int 97, int 0]] = .nothing ∧ codePointsToStringFails [arr [int 97, int 0]] = false := by decide +kernel
example : known .instr [str "banana", str "an"] = .is (int 2) ∧ known .instr [str "banana", str "an", int 1, int 2] = .is (int 4) ∧
    known .instr [str "banana", str "an", int 1, int 3] = .is (int 0) ∧ known .instr [str "banana", str "an", int 3, int 1] = .is (int 4) ∧
    known .instr [str "banana", str "an", int (-1), int 1] = .is (int 4) ∧ known .instr [str "banana", str "an", int (-3), int 1] = .is (int 4) ∧
    known .instr [str "banana", str "ann", int 1, int 1] = .is (int 0) ∧ known .instr [str "helloooo", str "oo", int 1, int 1] = .is (int 5) ∧
    known .instr [str "helloooo", str "oo", int 1, int 2] = .is (int 6) ∧ known .instr [str "a", str "a", int 0] = .error := by decide +kernel
example : known .safeConvertBytesToString [b [0xe6, 0x97, 0xa5]] = .is (str "日") ∧ known .safeConvertBytesToString [b [0xc2]] = .nothing ∧
    safeConvertFact [b [0xc2]] (.str "a") = false := by decide +kernel
example : known .fromBase64 [str "/+A="] = .is (b [0xff, 0xe0]) ∧ known .fromBase32 [str "MFRGGZDF74======"] = .is (b [97, 98, 99, 100, 101, 0xff]) ∧
    known .fromBase64 [str "*"] = .nothing := by decide +kernel
example : known .format [str "%d", int 10] = .is (str "10") ∧ known .format [str "|%10d|", int 11] = .is (str "|        11|") ∧
    known .format [str "+%010d+", int 12] = .is (str "+0000000012+") ∧ known .format [str "%'d", int 123456789] = .is (str "123,456,789") ∧
    known .format [str "-%s-", str "abcd efg"] = .is (str "-abcd efg-") ∧
    known .format [str "%t", some (.date 16679)] = .is (str "2015-09-01") ∧ known .format [str "%-5d|%+d|100%%", int (-7), int 7] = .is (str "-7   |+7|100%") ∧
    known .format [str "%f", int 1] = .nothing ∧ known .format [str "[%s]", str "a\x00b"] = .nothing ∧
    known .format [none, int 1] = .is none := by decide +kernel
example : formatFails [str "%5.2f %t", some (.float (.ofInt 1)), none] = false ∧ formatFails [str "%d", str "a"] = true ∧
    formatFails [str "%d"] = true ∧ formatFails [str "a", int 1] = true := by decide +kernel
example : formatFails [str "%.*f", int 2, some (.float (.ofInt 1))] = false ∧ formatFails [str "%*d", int 5, int 42] = false ∧
    known .format [str "%*d", int 5, int 42] = .nothing ∧ formatFails [str "%*d", int 42] = true ∧
    formatFails [str "%*d", int (-1), int 1] = true := by decide +kernel
example : known .like [str "abcd", str "a%d"] = .is (bool true) ∧ known .like [str "abcd", str "a_d"] = .is (bool false) ∧
    known .like [str "a\nb", str "a_b"] = .is (bool true) ∧ known .like [str "50%", str "50\\%"] = .is (bool true) ∧
    known .like [str "50x", str "50\\%"] = .is (bool false) ∧ known .like [str "a", str "a\\"] = .error ∧
    known .like [b [1, 2, 3], b [1, 0x25]] = .is (bool true) := by decide +kernel
example : known .likeAny [str "Intend with clarity.", str "Intend%", str "%intention%"] = .is (bool true) ∧
    known .likeAny [str "x", str "a%", none] = .is none ∧ known .likeAll [str "x", str "a%", none] = .is (bool false) ∧
    known .notLikeAny [str "ab", str "a%", str "b%"] = .is (bool true) ∧ known .notLikeAll [str "ab", str "a%", str "b%"] = .is (bool false) ∧
    known .notLikeAll [str "ab", str "c%", none] = .is none ∧ known .likeAny [none, str "a%"] = .is none := by decide +kernel
example : known .likeAnyArray [str "abc", arr [str "x%", str "a%"]] = .is (bool true) ∧ known .likeAllArray [str "abc", arr [str "x%", none]] = .is (bool false) ∧
    known .likeAnyArray [str "abc", arr []] = .is (bool false) ∧ known .notLikeAllArray [none, arr []] = .is (bool true) ∧
    known .likeAnyArray [str "abc", none] = .is (bool false) ∧ known .likeAnyArray [none, arr [str "a\\"]] = .is none ∧
    known .likeAnyArray [str "abc", arr [str "a\\"]] = .error := by decide +kernel

-- Regular expressions.
example : known .regexpContains [str "foo@example.com", str "@[a-zA-Z0-9-]+\\.[a-zA-Z0-9-.]+"] = .is (bool true) ∧
    known .regexpContains [str "www.example.net", str "@[a-zA-Z0-9-]+\\.[a-zA-Z0-9-.]+"] = .is (bool false) ∧
    known .regexpContains [str "a@foo.com", str "^([\\w.+-]+@foo\\.com|[\\w.+-]+@bar\\.org)$"] = .is (bool true) ∧
    known .regexpContains [str "b@bar.org", str "^[\\w.+-]+@foo\\.com|[\\w.+-]+@bar\\.org$"] = .is (bool true) ∧
    known .regexpContains [str "a", str "(?i)A"] = .nothing := by decide +kernel
example : known .regexpExtract [str "foo@example.com", str "^[a-zA-Z0-9_.+-]+"] = .is (str "foo") ∧
    known .regexpExtract [str "foo@example.com", str "^[a-zA-Z0-9_.+-]+@[a-zA-Z0-9-]+\\.([a-zA-Z0-9-.]+$)"] = .is (str "com") ∧
    known .regexpExtract [str "ab", str ".b"] = .is (str "ab") ∧ known .regexpExtract [str "ab", str "(.)b"] = .is (str "a") ∧
    known .regexpExtract [str "xyztb", str "(.)+b"] = .is (str "t") ∧ known .regexpExtract [str "ab", str "(z)?b"] = .is none := by decide +kernel
example : known .regexpExtract [str "Hello Helloo and Hellooo", str "H?ello+", int 1, int 1] = .is (str "Hello") ∧
    known .regexpExtract [str "Hello Helloo and Hellooo", str "H?ello+", int 1, int 2] = .is (str "Helloo") ∧
    known .regexpExtract [str "Hello Helloo and Hellooo", str "H?ello+", int 1, int 4] = .is none ∧
    known .regexpExtract [str "Hello Helloo and Hellooo", str "H?ello+", int 2, int 1] = .is (str "ello") ∧
    known .regexpExtract [str "Hello Helloo and Hellooo", str "H?ello+", int 3, int 3] = .is none ∧
    known .regexpExtract [str "Hello Helloo and Hellooo", str "H?ello+", int 50] = .is none ∧
    known .regexpExtract [str "a", str "a", int 0] = .error := by decide +kernel
example : known .regexpExtractAll [str "Try `func(x)` or `func(y)`", str "`(.+?)`"] = .is (arr [str "func(x)", str "func(y)"]) ∧
    known .regexpExtractAll [str "123456", str "\\d(\\d)\\d"] = .is (arr [str "2", str "5"]) ∧ known .regexpExtractAll [str "a", str "b"] = .is (arr []) ∧
    known .regexpExtractAll [str "ab", str "x*"] = .nothing := by decide +kernel
example : known .regexpInstr [str "ab@cd-ef", str "@[^-]*"] = .is (int 3) ∧ known .regexpInstr [str "a@cd-ef b@cd-ef", str "@[^-]*", int 1, int 2] = .is (int 10) ∧
    known .regexpInstr [str "a@cd-ef b@cd-ef", str "@[^-]*", int 3] = .is (int 10) ∧
    known .regexpInstr [str "a@cd-ef", str "@[^-]*", int 1, int 1, int 0] = .is (int 2) ∧
    known .regexpInstr [str "a@cd-ef", str "@[^-]*", int 1, int 1, int 1] = .is (int 5) ∧ known .regexpInstr [str "a", str "b"] = .is (int 0) ∧
    known .regexpInstr [str "a", str "b", int 1, int 1, int 2] = .error := by decide +kernel
example : known .regexpReplace [str "# Heading", str "^# ([a-zA-Z0-9\\s]+$)", str "<h1>\\1</h1>"] = .is (str "<h1>Heading</h1>") ∧
    known .regexpReplace [str "aXbXc", str "X", str "\\\\\\0"] = .is (str "a\\Xb\\Xc") ∧ known .regexpReplace [str "ab", str "x*", str "-"] = .nothing ∧
    known .regexpReplace [b [1, 2, 3], b [2], b []] = .is (b [1, 3]) := by decide +kernel
example : regexpFails [str "a", str "(?i)a|\\bfoo\\b"] = false ∧ regexpFails [str "a", str "(a"] = true ∧
    regexpExtractFails [str "a", str "(a)(b)"] = true ∧ regexpReplaceFails [str "a", str "(a)", str "\\2"] = true := by decide +kernel

end Flowtract.GoogleSql.Core.TextFact
