import Flowtract.Viewer.Encode
import Flowtract.Viewer.Bytes
namespace Bench
open Flowtract.Viewer Flowtract.Adapter
def tree (j : Json) : Node Unit := match j with
  | .arr xs => .el .ul [] () (xs.map fun x => .el .li [("class", "x")] () [.text x.render])
  | j => .text j.render
@[export bench_start] def start (_ : Unit) : Node Unit := .text ""
@[export bench_call] def call (st : Node Unit) (_op _arg : String) (b : ByteArray) : Node Unit × String :=
  let v := tree (Bytes.value b 0).1
  (v, (diff st v).encode "")
end Bench
