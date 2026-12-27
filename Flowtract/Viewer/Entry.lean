import Flowtract.Viewer.Encode

/-!
# Flowtract.Viewer.Entry — what the shell of the page calls

Two functions of the WebAssembly module: the first state, and the answer to one message.
-/

namespace Flowtract.Viewer

@[export flowtract_viewer_start] def start (_ : Unit) : App := {}

/-- One message as JSON, with the bytes of a part if it brings one. -/
@[export flowtract_viewer_step] def step (a : App) (message bytes : ByteArray) : App × String :=
  match Msg.read (Bytes.value message 0) bytes with
  | some m => let (a, r) := update a m; (a, r.encode a)
  | none => let r : Answer := { patch := .keep }; (a, r.encode a)

end Flowtract.Viewer
