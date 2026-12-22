/-!
# What the hand-written primitives answer at their boundaries

The traces of the page reach only the values the page happens to have. This program calls the primitives the generated
JavaScript uses with values at the boundaries of their representations; its output is compared between the native
program and the generated one. The values are arguments, so that the compiler computes nothing beforehand.
-/

namespace UiStudy.Probe

def nats : List Nat :=
  [0, 1, 2, 15, 16, 255, 256, 2 ^ 31 - 1, 2 ^ 31, 2 ^ 32 - 1, 2 ^ 32, 2 ^ 53 - 2, 2 ^ 53 - 1, 2 ^ 53, 2 ^ 53 + 1, 2 ^ 63 - 1,
   2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 10 ^ 30]

/-- Characters of one to four bytes, at both ends of every length. -/
def chars : List Nat :=
  [0, 0x1f, 0x22, 0x41, 0x7f, 0x80, 0xe9, 0x7ff, 0x800, 0x3042, 0x7fff, 0x8000, 0x9589, 0xd7ff, 0xe000, 0xfeff, 0xffff,
   0x10000, 0x1f600, 0x3ffff, 0x40000, 0x10ffff]

@[noinline] def pair (a b : Nat) : List Nat :=
  [a + b, a - b, a * b, a / b, a % b, a ^ (b % 5), if a = b then 1 else 0, if a ≤ b then 1 else 0, if a < b then 1 else 0]

@[noinline] def word (a : Nat) : Nat := a.toUInt32.toNat

/-- The characters of a text are looked into one by one, as the page's reader does: the pieces between those that are `c`. -/
@[noinline] def pieces (s : String) (c : Char) : List String := (s.split (· == c)).toList.map (·.copy)

@[noinline] def below (s : String) (c : Char) : List String := (s.split (· ≤ c)).toList.map (·.copy)

@[noinline] def text (s : String) (cs : List Char) : List String :=
  [toString s.utf8ByteSize, s, String.ofList cs, cs.foldl String.push "", s ++ s, toString (s == String.ofList cs),
   toString (s ++ "x" == s)]

@[noinline] def arrays (xs : List Nat) : List Nat :=
  let a := xs.foldl Array.push #[]
  let b := a.push 7
  let c := a.push 8   -- `a` again: the push above must not be seen here
  b.toList ++ c.toList ++ [a.size, b.size, c.size, b[a.size]?.getD 99, c[a.size]?.getD 99, a[a.size]?.getD 99]

def probe (_ : String) (ns : List Nat := nats) (cs : List Nat := chars) : String :=
  let ds := cs.map Char.ofNat
  let s := String.ofList ds
  "\n".intercalate <|
    (ns.flatMap fun a => ns.map fun b => toString (pair a b)) ++ ns.map (fun a => toString (word a)) ++
    text s ds ++ text "aあ閉じる閉b" ['a', 'あ', '閉'] ++ text "" [] ++ [toString (arrays ns), toString (arrays [])] ++
    ds.map (fun c => "|".intercalate (pieces s c)) ++ ds.map fun c => "|".intercalate (below s c)

def run (x : String) : String := probe x

end UiStudy.Probe
