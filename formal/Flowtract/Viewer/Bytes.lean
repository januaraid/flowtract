import Flowtract.Adapter.Json

/-!
# Flowtract.Viewer.Bytes — reading JSON from the bytes of a part of the page

The parts of a page are UTF-8 texts written by the command line. `value` reads one value, `skip` finds where one ends without
building it, so that one declaration can be taken out of a part of many megabytes.
-/

namespace Flowtract.Viewer.Bytes

open Flowtract.Adapter (Json)

@[inline] def at' (b : ByteArray) (i : Nat) : UInt8 := if h : i < b.size then b[i] else 0

/-- The place after white space. -/
partial def ws (b : ByteArray) (i : Nat) : Nat :=
  let c := at' b i
  if c == 32 || c == 10 || c == 13 || c == 9 then ws b (i + 1) else i

/-- The place of the quotation mark that ends the string whose content starts at `i`, and whether it has an escape. -/
partial def strEnd (b : ByteArray) (i : Nat) (esc : Bool) : Nat × Bool :=
  if i ≥ b.size then (i, esc) else
  let c := at' b i
  if c == 34 then (i, esc) else if c == 92 then strEnd b (i + 2) true else strEnd b (i + 1) esc

def hex (c : UInt8) : Nat :=
  if c ≥ 97 then c.toNat - 87 else if c ≥ 65 then c.toNat - 55 else c.toNat - 48

def hex4 (b : ByteArray) (i : Nat) : Nat :=
  ((hex (at' b i) * 16 + hex (at' b (i+1))) * 16 + hex (at' b (i+2))) * 16 + hex (at' b (i+3))

partial def unescape (b : ByteArray) (i e : Nat) (acc : ByteArray) : ByteArray :=
  if i ≥ e then acc else
  let c := at' b i
  if c != 92 then unescape b (i + 1) e (acc.push c) else
  let d := at' b (i + 1)
  if d == 117 then
    let u := hex4 b (i + 2)
    if 0xD800 ≤ u && u < 0xDC00 then
      let l := hex4 b (i + 8)
      unescape b (i + 12) e (acc ++ (String.singleton (Char.ofNat (0x10000 + (u - 0xD800) * 1024 + (l - 0xDC00)))).toUTF8)
    else unescape b (i + 6) e (acc ++ (String.singleton (Char.ofNat u)).toUTF8)
  else
    let r : UInt8 := if d == 110 then 10 else if d == 116 then 9 else if d == 114 then 13 else if d == 98 then 8
      else if d == 102 then 12 else d
    unescape b (i + 2) e (acc.push r)

def text (b : ByteArray) : String := (String.fromUTF8? b).getD ""

/-- The string whose content starts at `i`, and the place after it. -/
def str (b : ByteArray) (i : Nat) : String × Nat :=
  let (e, esc) := strEnd b i false
  (text (if esc then unescape b i e ByteArray.empty else b.extract i e), e + 1)

partial def numEnd (b : ByteArray) (i : Nat) : Nat :=
  let c := at' b i
  if (c ≥ 48 && c ≤ 57) || c == 45 || c == 43 || c == 46 || c == 101 || c == 69 then numEnd b (i + 1) else i

mutual
/-- The value at `i` and the place after it. -/
partial def value (b : ByteArray) (i : Nat) : Json × Nat :=
  let i := ws b i
  let c := at' b i
  if c == 34 then let (s, j) := str b (i + 1); (.str s, j)
  else if c == 123 then
    let j := ws b (i + 1)
    if at' b j == 125 then (.obj [], j + 1) else fields b j #[]
  else if c == 91 then
    let j := ws b (i + 1)
    if at' b j == 93 then (.arr [], j + 1) else items b j #[]
  else if c == 116 then (.bool true, i + 4)
  else if c == 102 then (.bool false, i + 5)
  else if c == 110 then (.null, i + 4)
  else let e := numEnd b i; (.num (text (b.extract i e)), max e (i + 1))
partial def items (b : ByteArray) (i : Nat) (acc : Array Json) : Json × Nat :=
  let (v, j) := value b i
  let j := ws b j
  let acc := acc.push v
  if at' b j == 44 then items b (j + 1) acc else (.arr acc.toList, j + 1)
partial def fields (b : ByteArray) (i : Nat) (acc : Array (String × Json)) : Json × Nat :=
  let (k, j) := str b (ws b i + 1)
  let (v, j) := value b (ws b j + 1)
  let j := ws b j
  let acc := acc.push (k, v)
  if at' b j == 44 then fields b (j + 1) acc else (.obj acc.toList, j + 1)
end

/-- The place after the value at `i`: strings are jumped over, brackets are counted. -/
partial def skip (b : ByteArray) (i : Nat) (depth : Nat) : Nat :=
  if i ≥ b.size then i else
  let c := at' b i
  if c == 34 then
    let j := (strEnd b (i + 1) false).1 + 1
    if depth == 0 then j else skip b j depth
  else if c == 123 || c == 91 then skip b (i + 1) (depth + 1)
  else if c == 125 || c == 93 then if depth ≤ 1 then i + 1 else skip b (i + 1) (depth - 1)
  else if depth == 0 then
    if c == 32 || c == 10 || c == 13 || c == 9 then skip b (i + 1) 0
    else if c == 116 || c == 110 then i + 4 else if c == 102 then i + 5 else numEnd b i
  else skip b (i + 1) depth

/-- The value of the member `k` of the object at `i`. -/
partial def member (b : ByteArray) (i : Nat) (k : String) : Option Nat :=
  let i := ws b i
  if at' b i != 123 then none else
  let rec go (i : Nat) : Option Nat :=
    let i := ws b i
    if at' b i != 34 then none else
    let (n, j) := str b (i + 1)
    let j := ws b j + 1
    if n == k then some j else
    let j := ws b (skip b j 0)
    if at' b j == 44 then go (j + 1) else none
  go (i + 1)

/-- The place of the first object of the list at `i` whose member `name` is `k`. -/
partial def named (b : ByteArray) (i : Nat) (k : String) : Option Nat :=
  let i := ws b i
  if at' b i != 91 then none else
  let rec go (i : Nat) : Option Nat :=
    let i := ws b i
    if at' b i != 123 then none else
    if (member b i "name").any (fun j => (value b j).1.str? == some k) then some i else
    let j := ws b (skip b i 0)
    if at' b j == 44 then go (j + 1) else none
  go (i + 1)

end Flowtract.Viewer.Bytes
