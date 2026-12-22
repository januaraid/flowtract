import Flowtract.Viewer.Encode
import Flowtract.Viewer.Bytes
import Flowtract.Verify.Status

namespace Bench
open Flowtract.Viewer Flowtract.Adapter

structure St where
  cat : Json := .null
  names : Std.HashMap String (Nat × Nat) := {}
  reading : Json := .null
  doc : Json := .null
  hot : String := ""
  view : Node Unit := .text ""

def el (t : Tag) (cls : String) (ks : List (Node Unit)) (as : List (String × String) := []) : Node Unit :=
  .el t (if cls = "" then as else ("class", cls) :: as) () ks
def items (j : Json) : List Json := j.items?.getD []
def get (j : Json) (k : String) : Json := (j.get? k).getD .null
def s (j : Json) : String := match j with | .str s => s | .num s => s | _ => ""

/-- A reading as the page draws it: one element per line, one per part, with its place. -/
def readingView (r : Json) (hot : String) : Node Unit :=
  let nodes := (items (get r "nodes")).toArray
  el .div "rd" ((items (get r "lines")).map fun l =>
    let xs := items l
    el .div "rl" [el .span "rh" [.text (s xs.head!)], el .span "rb" (xs.tail.map fun g =>
      let gs := items g
      let n := s (gs.getD 1 .null)
      let nd := items (nodes.getD (n.toNat?.getD 0) .null)
      let place := s (nd.getD 2 .null)
      el .span ("sg k-" ++ s (nd.getD 1 .null) ++ (if hot ≠ "" && place.startsWith hot then " hl" else ""))
        [.text (s (gs.getD 0 .null))] [("data-n", n), ("data-p", place)])])

def catView (c : Json) : Node Unit :=
  el .div "" ((items (get c "requirements")).map fun r =>
    let it := get r "item"
    el .section "req" ([el .h2 "" [.text (s (get it "id") ++ " " ++ s (get it "title"))]] ++
      (items (get it "parts")).map fun p => el .section "cond" [el .h3 "" [.text (s (get p "title"))],
        el .ul "" ((items (get p "statements")).map fun x => el .li "" [el .code "" [.text (s x)]])]))

/-- Rows of text differences: `[kind, old, new]`. -/
def diffView (d : Json) : Node Unit :=
  el .div "" ((get d "text").fields.map fun (n, rows) =>
    el .section "" [el .h3 "" [.text n], el .table "df" ((items rows).map fun r =>
      el .tr "" ((items r).map fun c => el .td "" [.text (c.render)]))])

def show' (st : St) (v : Node Unit) : St × String :=
  let p := diff st.view v
  ({ st with view := v }, p.encode "")

@[export bench_start] def start (_ : Unit) : St := {}
@[export bench_call] def call (st : St) (op arg : String) (b : ByteArray) : St × String :=
  match op with
  | "catalog" =>
    let c := (Bytes.value b 0).1
    let names := (items (get c "index")).foldl (fun m e => match items e with
      | n :: p :: k :: _ => m.insert (s n) ((s p).toNat?.getD 0, (s k).toNat?.getD 0) | _ => m) st.names
    let c := c.without ["index", "modules"]
    ({ st with cat := c, names }, "\"" ++ toString names.size ++ "\"")
  | "member" =>
    let r := match Bytes.member b 0 arg with | some i => (Bytes.value b i).1 | none => .null
    ({ st with reading := r, hot := "" }, "\"" ++ toString r.fields.length ++ "\"")
  | "decl" =>
    let r := match Bytes.member b 0 "generated" with
      | some i => (Bytes.named b i arg).map (fun i => (Bytes.value b i).1) | none => (Bytes.named b 0 arg).map fun i => (Bytes.value b i).1
    (st, "\"" ++ toString ((r.getD .null).fields.length) ++ "\"")
  | "parse" => let r := (Bytes.value b 0).1; ({ st with doc := r }, "\"" ++ toString r.fields.length ++ "\"")
  | "vcat" => show' st (catView st.cat)
  | "vread" => show' st (readingView st.reading "")
  | "hot" => show' st (readingView st.reading arg)
  | "vdiff" => show' st (diffView st.doc)
  | "same" => show' st st.view
  | _ => (st, "null")
end Bench
