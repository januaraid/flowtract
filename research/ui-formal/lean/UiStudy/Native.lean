import UiStudy.Decl
import UiStudy.Probe

/-! The same definitions run natively: `ui-native css` prints the style sheet, `ui-native doc <data>` the
document of rival C; `ui-native run <data> <trace>` prints the
view after every line of a trace (`e <path> <kind> <x>` or `w <0|1>`), as the reference of the comparison. -/

open UiStudy UiStudy.Wire

def main : List String → IO UInt32
  | ["doc", data] => do IO.print (Decl.docText (Decl.pageDoc (decode (← IO.FS.readFile data)))); return 0
  | ["css"] => do IO.print Css.text; return 0
  | ["probe"] => do IO.println (Probe.run ""); return 0
  | ["run", data, trace, width] => do
    let d ← IO.FS.readFile data
    let out ← IO.getStdout
    let mut a := uiStart d (width.toNat!.toUInt32) 1
    out.putStrLn (uiView a)
    for line in (← IO.FS.lines trace) do
      match (line.split (· == ' ')).toList.map (·.copy) with
      | ["e", p, k, x] => a := uiEvent a p k.toNat!.toUInt32 x.toNat!.toUInt32
      | ["w", b] => a := uiEnv a (if b = "0" then 0 else 1)
      | _ => pure ()
      out.putStrLn (uiView a)
    return 0
  | _ => return 2
