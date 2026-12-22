import Flowtract.Viewer.Entry

/-!
# ViewerMain — the page of the catalog as a native program, for a check only

Answers recorded messages with the very functions the WebAssembly module is made from (`Viewer.start`, `Viewer.step`), so
that `scripts/check_viewer_module.py` can compare what the module answered in a browser with what the same definitions
answer in Lean's native code. No part of the product.

    flowtract-viewer <file of messages> <directory of parts>

One message per line: `[message as text, number of the part whose bytes it brings or null, whether the page is asked for]`.
One line per answer, and after it one with the page if it is asked for: `0`, a text, or `[tag, [name, value, …], [child, …]]`
with the attributes in the order of their names.
-/

open Flowtract.Viewer
open Flowtract.Adapter (Json)

mutual
def canon : String → Node → String
  | acc, .text s => quoteTo acc s
  | acc, .wait _ => acc.push '0'
  | acc, .el t as _ ks =>
    let as := (as.map Attr.pair).toArray.qsort (·.1 < ·.1)
    let acc := as.foldl (fun (acc, first) a => (quoteTo ((quoteTo (if first then acc else acc.push ',') a.1).push ',') a.2, false))
      ((acc ++ "[\"" ++ t.name) ++ "\",[", true) |>.1
    (canons (acc ++ "],[") true ks) ++ "]]"
def canons : String → Bool → List Node → String
  | acc, _, [] => acc
  | acc, first, k :: ks => canons (canon (if first then acc else acc.push ',') k) false ks
end

def main (args : List String) : IO UInt32 := do
  let [file, dir] := args | do IO.eprintln "usage: flowtract-viewer <messages> <parts>"; return 2
  let out ← IO.getStdout
  let mut a := start ()
  for line in ← IO.FS.lines file do
    let j := Bytes.value line.toUTF8 0
    let bytes ← if (J.at' j 1).isNull then pure ByteArray.empty else IO.FS.readBinFile (System.FilePath.mk dir / J.ats j 1)
    let (a', r) := step a (J.ats j 0).toUTF8 bytes
    a := a'
    out.putStr (r.push '\n')
    if J.some? (J.at' j 2) then out.putStr ((canon "" a.shown).push '\n')
  return 0
