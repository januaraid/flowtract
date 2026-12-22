import Flowtract.Viewer.Dom

/-!
# Flowtract.Viewer.Encode — a change of the page as JSON

What the shell receives. `JSON.parse` of the browser reads it: `null` nothing changes; a string a text; a list
`[tag, attributes, children]` an element; `{"r": …}`, `{"t": …}`, `{"a": …, "k": [i, …], "n": …, "m": …}` the changes.
-/

namespace Flowtract.Viewer

/-- The character `n` (0–15) as a digit of base 16. -/
def hexDigit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def quoteChar (acc : String) (c : Char) : String :=
  if c = '"' then acc ++ "\\\"" else if c = '\\' then acc ++ "\\\\"
  else if c.toNat < 32 then ((acc ++ "\\u00").push (hexDigit (c.toNat / 16))).push (hexDigit (c.toNat % 16))
  else acc.push c

/-- A text as a JSON string, appended. -/
def quoteTo (acc s : String) : String :=
  if s.any fun c => c = '"' || c = '\\' || c.toNat < 32 then (s.foldl quoteChar (acc.push '"')).push '"'
  else ((acc.push '"') ++ s).push '"'

def attrsTo : String → List (String × String) → String
  | acc, [] => acc
  | acc, [(k, v)] => quoteTo ((quoteTo acc k).push ',') v
  | acc, (k, v) :: x :: xs => attrsTo ((quoteTo ((quoteTo acc k).push ',') v).push ',') (x :: xs)

variable {β : Type}

mutual
def Node.encode : String → Node β → String
  | acc, .text s => quoteTo acc s
  | acc, .el t as _ ks => (Node.encodes ((attrsTo ((acc ++ "[\"" ++ t.name).append "\",[") as).append "],[") ks).append "]]"
def Node.encodes : String → List (Node β) → String
  | acc, [] => acc
  | acc, k :: ks => match ks with
    | [] => k.encode acc
    | _ :: _ => Node.encodes ((k.encode acc).push ',') ks
end

mutual
def Patch.encode : String → Patch β → String
  | acc, .keep => acc ++ "null"
  | acc, .text s => (quoteTo (acc ++ "{\"t\":") s).push '}'
  | acc, .replace n => (n.encode (acc ++ "{\"r\":")).push '}'
  | acc, .el as ks stay more =>
    let acc := match as with
      | none => acc ++ "{"
      | some as => (attrsTo (acc ++ "{\"a\":[") as) ++ "],"
    let acc := (Patch.encodes (acc ++ "\"k\":[") 0 true ks) ++ "],\"n\":" ++ toString stay
    if more.isEmpty then acc.push '}' else (Node.encodes (acc ++ ",\"m\":[") more) ++ "]}"
def Patch.encodes : String → Nat → Bool → List (Patch β) → String
  | acc, _, _, [] => acc
  | acc, i, first, p :: ps => if p.isKeep then Patch.encodes acc (i + 1) first ps else
    let acc := if first then acc else acc.push ','
    Patch.encodes (p.encode ((acc ++ toString i).push ',')) (i + 1) false ps
end

end Flowtract.Viewer
