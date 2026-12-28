/-!
# Flowtract.NameLetters — characters of a name that cannot be seen or told from others

Two column names can differ and look the same. The report (`Flowtract.Verify`) and the page of the catalog (`Flowtract.Viewer`) say which
characters these are, both by the definitions here; the page computes them from the two names it shows.
-/

namespace Flowtract

/-- 意味: 文字の符号位置を、`U+` と 4 桁以上の 16 進数で書いた文。例: 空白は `U+0020`。 -/
def codePoint (c : Char) : String :=
  let d := (Nat.toDigits 16 c.toNat).map Char.toUpper
  "U+" ++ String.ofList (List.replicate (4 - d.length) '0' ++ d)

/-- 意味: 画面で見えない文字かどうか。空白、制御文字、書式のための文字、前の文字に重なる記号。 -/
def invisible (c : Char) : Bool :=
  let n := c.toNat
  [(0, 0x20), (0x7F, 0xA0), (0xAD, 0xAD), (0x300, 0x36F), (0x61C, 0x61C), (0x115F, 0x1160), (0x1680, 0x1680),
    (0x17B4, 0x17B5), (0x180B, 0x180F), (0x2000, 0x200F), (0x2028, 0x202F), (0x205F, 0x206F), (0x3000, 0x3000),
    (0x3099, 0x309A), (0x3164, 0x3164), (0xFE00, 0xFE0F), (0xFEFF, 0xFEFF), (0xFFA0, 0xFFA0),
    (0xE0000, 0xE0FFF)].any fun r => r.1 ≤ n && n ≤ r.2

/-- 意味: 英字と見間違えうる文字かどうか。ASCII でも、漢字・かな・ハングルでもない文字（ギリシア文字、キリル文字、
全角の英数字など）。 -/
def likeLatin (c : Char) : Bool :=
  126 < c.toNat && (c.toNat < 0x2E80 || (0xFF01 ≤ c.toNat && c.toNat ≤ 0xFF5E))

/-- 意味: 列の名前 `name` を別の名前 `other` と並べて見たとき、目では違いが分からないかもしれない文字を、
何文字目か（先頭を 1 と数える）と符号位置で書いた文。挙げるのは、見えない文字と、同じ位置の文字と違っていて
英字と見間違えうる文字だけである。2 つの名前が同じか、そのような文字が無ければ、空の文字列。 -/
def unusualCharacters (name other : String) : String :=
  if name = other then "" else
    ", ".intercalate ((name.toList.zipIdx.filter fun x =>
        invisible x.1 || (likeLatin x.1 && other.toList[x.2]?.any fun o => o != x.1 && (o.toNat ≤ 126 || likeLatin o))).map
      fun x => "character " ++ toString (x.2 + 1) ++ ": " ++ codePoint x.1)

end Flowtract
