import Flowtract.Adapter.Json

/-!
# Flowtract.Viewer.Bytes — reading JSON from the bytes of a part of the page

The parts of a page are UTF-8 texts written by the command line. `value` reads one value; `skip` finds where one ends without
building it, so that one declaration can be taken out of a part of many megabytes; `Index` finds an entry of the list of
names without building the names. Every function ends on any bytes: what is not JSON gives some value, never a loop.
-/

namespace Flowtract.Viewer.Bytes

open Flowtract.Adapter (Json)

@[inline] def at' (b : ByteArray) (i : Nat) : UInt8 := if h : i < b.size then b[i] else 0

/-- The place after white space. -/
def ws (b : ByteArray) (i : Nat) : Nat :=
  if _h : i < b.size then
    let c := b[i]
    if c == 32 || c == 10 || c == 13 || c == 9 then ws b (i + 1) else i
  else i
termination_by b.size - i

/-- The place of the quotation mark that ends the string whose content starts at `i`, and whether it has an escape. -/
def strEnd (b : ByteArray) (i : Nat) (esc : Bool) : Nat × Bool :=
  if _h : i < b.size then
    let c := b[i]
    if c == 34 then (i, esc) else if c == 92 then strEnd b (i + 2) true else strEnd b (i + 1) esc
  else (i, esc)
termination_by b.size - i

def hex (c : UInt8) : Nat :=
  if c ≥ 97 then c.toNat - 87 else if c ≥ 65 then c.toNat - 55 else c.toNat - 48

def hex4 (b : ByteArray) (i : Nat) : Nat :=
  ((hex (at' b i) * 16 + hex (at' b (i+1))) * 16 + hex (at' b (i+2))) * 16 + hex (at' b (i+3))

def unescape (b : ByteArray) (i e : Nat) (acc : ByteArray) : ByteArray :=
  if _h : i < e then
    let c := at' b i
    if c != 92 then unescape b (i + 1) e (acc.push c) else
    let d := at' b (i + 1)
    if d == 117 then
      let u := hex4 b (i + 2)
      let l := if at' b (i + 6) == 92 && at' b (i + 7) == 117 then hex4 b (i + 8) else 0
      if 0xD800 ≤ u && u < 0xDC00 && 0xDC00 ≤ l && l < 0xE000 then
        unescape b (i + 12) e (acc ++ (String.singleton (Char.ofNat (0x10000 + (u - 0xD800) * 1024 + (l - 0xDC00)))).toUTF8)
      -- half of a pair is no character: the replacement character, as a browser shows it
      else unescape b (i + 6) e (acc ++ (String.singleton (Char.ofNat (if 0xD800 ≤ u && u < 0xE000 then 0xFFFD else u))).toUTF8)
    else
      let r : UInt8 := if d == 110 then 10 else if d == 116 then 9 else if d == 114 then 13 else if d == 98 then 8
        else if d == 102 then 12 else d
      unescape b (i + 2) e (acc.push r)
  else acc
termination_by e - i

def text (b : ByteArray) : String := (String.fromUTF8? b).getD ""

/-- The string whose content starts at `i`, and the place after it. -/
def str (b : ByteArray) (i : Nat) : String × Nat :=
  let (e, esc) := strEnd b i false
  (text (if esc then unescape b i e ByteArray.empty else b.extract i e), e + 1)

def numEnd (b : ByteArray) (i : Nat) : Nat :=
  if _h : i < b.size then
    let c := b[i]
    if (c ≥ 48 && c ≤ 57) || c == 45 || c == 43 || c == 46 || c == 101 || c == 69 then numEnd b (i + 1) else i
  else i
termination_by b.size - i

mutual
/-- The value at `i` and the place after it; the first argument bounds the number of steps. -/
def valueAt : Nat → ByteArray → Nat → Json × Nat
  | 0, _, i => (.null, i)
  | n + 1, b, i =>
    let i := ws b i
    let c := at' b i
    if c == 34 then let (s, j) := str b (i + 1); (.str s, j)
    else if c == 123 then
      let j := ws b (i + 1)
      if at' b j == 125 then (.obj [], j + 1) else fields n b j #[]
    else if c == 91 then
      let j := ws b (i + 1)
      if at' b j == 93 then (.arr [], j + 1) else items n b j #[]
    else if c == 116 then (.bool true, i + 4)
    else if c == 102 then (.bool false, i + 5)
    else if c == 110 then (.null, i + 4)
    else let e := numEnd b i; (.num (text (b.extract i e)), max e (i + 1))
def items : Nat → ByteArray → Nat → Array Json → Json × Nat
  | 0, _, i, acc => (.arr acc.toList, i)
  | n + 1, b, i, acc =>
    let (v, j) := valueAt n b i
    let j := ws b j
    let acc := acc.push v
    if at' b j == 44 then items n b (j + 1) acc else (.arr acc.toList, j + 1)
def fields : Nat → ByteArray → Nat → Array (String × Json) → Json × Nat
  | 0, _, i, acc => (.obj acc.toList, i)
  | n + 1, b, i, acc =>
    let (k, j) := str b (ws b i + 1)
    let (v, j) := valueAt n b (ws b j + 1)
    let j := ws b j
    let acc := acc.push (k, v)
    if at' b j == 44 then fields n b (j + 1) acc else (.obj acc.toList, j + 1)
end

/-- The value at `i`. No value has more parts than the part has bytes. -/
def value (b : ByteArray) (i : Nat) : Json := (valueAt (b.size + 1) b i).1

/-- The place after the value at `i`: strings are jumped over, brackets are counted. -/
def skipFrom : Nat → ByteArray → Nat → Nat → Nat
  | 0, _, i, _ => i
  | n + 1, b, i, depth =>
    if i ≥ b.size then i else
    let c := at' b i
    if c == 34 then
      let j := (strEnd b (i + 1) false).1 + 1
      if depth == 0 then j else skipFrom n b j depth
    else if c == 123 || c == 91 then skipFrom n b (i + 1) (depth + 1)
    else if c == 125 || c == 93 then if depth ≤ 1 then i + 1 else skipFrom n b (i + 1) (depth - 1)
    else if depth == 0 then
      if c == 32 || c == 10 || c == 13 || c == 9 then skipFrom n b (i + 1) 0
      else if c == 116 || c == 110 then i + 4 else if c == 102 then i + 5 else numEnd b i
    else skipFrom n b (i + 1) depth

def skip (b : ByteArray) (i : Nat) : Nat := skipFrom (b.size + 1) b i 0

/-- The members of the object at `i` before the one named `last`: for each its name and the place of its value. -/
def membersTo (last : String) (b : ByteArray) (i : Nat) : List (String × Nat) :=
  let i := ws b i
  if at' b i != 123 then [] else go (b.size + 1) (i + 1) #[]
where
  go : Nat → Nat → Array (String × Nat) → List (String × Nat)
    | 0, _, acc => acc.toList
    | n + 1, i, acc =>
      let i := ws b i
      if at' b i != 34 then acc.toList else
      let (k, j) := str b (i + 1)
      if k == last then acc.toList else
      let j := ws b j + 1
      let e := ws b (skip b j)
      let acc := acc.push (k, j)
      if at' b e == 44 then go n (e + 1) acc else acc.toList

/-- All members of the object at `i`; no member of a part has an empty name. -/
def members (b : ByteArray) (i : Nat) : List (String × Nat) := membersTo "" b i

/-- The place of the value of the member `k` of the object at `i`; what follows it is not looked at. -/
def member (b : ByteArray) (i : Nat) (k : String) : Option Nat :=
  let i := ws b i
  if at' b i != 123 then none else go (b.size + 1) (i + 1)
where
  go : Nat → Nat → Option Nat
    | 0, _ => none
    | n + 1, i =>
      let i := ws b i
      if at' b i != 34 then none else
      let (m, j) := str b (i + 1)
      let j := ws b j + 1
      if m == k then some j else
      let j := ws b (skip b j)
      if at' b j == 44 then go n (j + 1) else none

/-- The places of the elements of the list at `i`. -/
def elements (b : ByteArray) (i : Nat) : List Nat :=
  let i := ws b i
  if at' b i != 91 then [] else go (b.size + 1) (i + 1) #[]
where
  go : Nat → Nat → Array Nat → List Nat
    | 0, _, acc => acc.toList
    | n + 1, i, acc =>
      let i := ws b i
      if at' b i == 93 || i ≥ b.size then acc.toList else
      let j := ws b (skip b i)
      if at' b j == 44 then go n (j + 1) (acc.push i) else (acc.push i).toList

/-- A list of entries `["name", …]` with a table of their places, by the name. -/
structure Index where
  bytes : ByteArray
  /-- 0, or one more than the place of an entry; the first free or right place from the hash on. -/
  slots : Array Nat

namespace Index

/-- A number made of the bytes from `i` up to `e`. -/
def hash (b : ByteArray) (i e : Nat) (h : UInt32) : UInt32 :=
  if _h : i < e then hash b (i + 1) e ((h ^^^ (at' b i).toUInt32) * 16777619) else h
termination_by e - i

def size : Nat := 131072

def seat : Nat → Array Nat → Nat → Nat → Array Nat
  | 0, slots, _, _ => slots
  | n + 1, slots, k, at' =>
    if h : k < slots.size then
      if slots[k] == 0 then slots.set k (at' + 1) h else seat n slots (if k + 1 < slots.size then k + 1 else 0) at'
    else slots

def fill : Nat → ByteArray → Nat → Array Nat → Array Nat
  | 0, _, _, slots => slots
  | n + 1, b, i, slots =>
    let i := ws b i
    if at' b i != 91 then slots else
    let s := ws b (i + 1) + 1
    let e := (strEnd b s false).1
    let slots := seat 4096 slots ((hash b s e 2166136261).toNat % size) i
    let j := ws b (skip b i)
    if at' b j == 44 then fill n b (j + 1) slots else slots

/-- The index of the list of entries at `i`. -/
def make (b : ByteArray) (i : Nat) : Index :=
  let i := ws b i
  { bytes := b, slots := if at' b i == 91 then fill (b.size + 1) b (i + 1) (Array.replicate size 0) else #[] }

def search (x : Index) (name : String) : Nat → Nat → Option Json
  | 0, _ => none
  | n + 1, k =>
    if h : k < x.slots.size then
      if x.slots[k] == 0 then none else
      let i := x.slots[k] - 1
      if (str x.bytes (ws x.bytes (i + 1) + 1)).1 == name then some (value x.bytes i)
      else search x name n (if k + 1 < x.slots.size then k + 1 else 0)
    else none

/-- The first entry with the name. -/
def find (x : Index) (name : String) : Option Json :=
  let u := name.toUTF8
  search x name 4096 ((hash u 0 u.size 2166136261).toNat % size)

end Index

end Flowtract.Viewer.Bytes
