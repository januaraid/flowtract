import Reader.Transport

/-!
# flowtract-read — the entry point

Reads the input document from the standard input, applies
`Flowtract.Adapter.readAnswer` and writes the answer document. Everything else is in
`Reader/Transport.lean`.
-/

open Flowtract Flowtract.Adapter

def main : IO UInt32 := do
  let bytes ← Reader.readAll (← IO.getStdin) ByteArray.empty
  let fail (msg : String) : IO UInt32 := do
    (← IO.getStderr).putStrLn ("flowtract-read: " ++ msg)
    pure 1
  match String.fromUTF8? bytes with
  | none => fail "the input document is not valid UTF-8"
  | some text =>
    match Lean.Json.parse text with
    | .error e => fail ("the input document is not valid JSON: " ++ e)
    | .ok j =>
      match Reader.readInput j with
      | .error e => fail e
      | .ok input =>
        let out ← IO.getStdout
        out.putStr (Reader.answerJ input (readAnswer input)).compress
        out.putStr "\n"
        out.flush
        pure 0
