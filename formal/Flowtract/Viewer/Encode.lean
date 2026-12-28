import Flowtract.Viewer.Update

/-!
# Flowtract.Viewer.Encode — the answers as JSON, the messages from JSON

What the shell receives; `JSON.parse` of the browser reads it. A page: a string is a text, `0` a place that waits,
`[tag, [name, value, …], [child, …]]` an element. A change: `null` nothing, `{"t": text}`, `{"r": page}`, or
`{"a": attributes if they differ, "k": [i, change of child i, …], "n": children that stay, "m": children that follow}`.
-/

namespace Flowtract.Viewer

open Flowtract.Adapter (Json)

/-- A text as a JSON string (`Json.quote`), appended. -/
def quoteTo (acc s : String) : String :=
  if s.any fun c => c = '"' || c = '\\' || c.toNat < 32 then acc ++ Json.quote s else ((acc.push '"') ++ s).push '"'

def attrsTo : String → List Attr → String
  | acc, [] => acc
  | acc, a :: rest =>
    let acc := quoteTo ((quoteTo acc a.pair.1).push ',') a.pair.2
    match rest with
    | [] => acc
    | _ :: _ => attrsTo (acc.push ',') rest

mutual
def Node.encode : String → Node → String
  | acc, .text s => quoteTo acc s
  | acc, .wait _ => acc.push '0'
  | acc, .el t as _ ks => (Node.encodes ((attrsTo ((quoteTo (acc.push '[') t.name) ++ ",[") as) ++ "],[") ks) ++ "]]"
def Node.encodes : String → List Node → String
  | acc, [] => acc
  | acc, k :: ks => match ks with
    | [] => k.encode acc
    | _ :: _ => Node.encodes ((k.encode acc).push ',') ks
end

mutual
def Patch.encode : String → Patch → String
  | acc, .keep => acc ++ "null"
  | acc, .text s => (quoteTo (acc ++ "{\"t\":") s).push '}'
  | acc, .replace n => (n.encode (acc ++ "{\"r\":")).push '}'
  | acc, .el as ks stay more =>
    let acc := match as with
      | none => acc ++ "{"
      | some as => (attrsTo (acc ++ "{\"a\":[") as) ++ "],"
    let acc := (Patch.encodes (acc ++ "\"k\":[") 0 true ks) ++ "],\"n\":" ++ toString stay
    if more.isEmpty then acc.push '}' else (Node.encodes (acc ++ ",\"m\":[") more) ++ "]}"
def Patch.encodes : String → Nat → Bool → List Patch → String
  | acc, _, _, [] => acc
  | acc, i, first, p :: ps => if p.isKeep then Patch.encodes acc (i + 1) first ps else
    let acc := if first then acc else acc.push ','
    Patch.encodes (p.encode ((acc ++ toString i).push ',')) (i + 1) false ps
end

def num (n : Int) : Json := .num (toString n)
def pathJson (p : Path) : Json := .arr (p.map fun (i : Nat) => num i)

/-- A command: its name first. -/
def Cmd.json : Cmd → Json
  | .load p => .arr [.str "load", .str p]
  | .again => .arr [.str "again"]
  | .later => .arr [.str "later"]
  | .scroll y => .arr [.str "scroll", num y]
  | .shift dy => .arr [.str "shift", num dy]
  | .into p c => .arr [.str "into", pathJson p, .bool c]
  | .focus p => .arr [.str "focus", pathJson p]
  | .refocus => .arr [.str "refocus"]
  | .top p => .arr [.str "top", pathJson p]
  | .remember h o => .arr [.str "remember", .str h, .arr (o.map fun x => .arr [.str x.1, .bool x.2])]
  | .store tab k v => .arr [.str "store", .bool tab, .str k, .str v]
  | .capture => .arr [.str "capture"]

/-- What an answer says beside the change of the page. -/
def Answer.rest (r : Answer) (cls : String) (side : Nat) (title : String) : Json :=
  .obj [("c", .arr (r.cmds.map Cmd.json)), ("d", .bool r.prevent), ("h", (r.hold.map pathJson).getD .null), ("m", .bool r.measure), ("r", (r.reading.map pathJson).getD .null),
    ("b", .str cls), ("w", num side), ("t", .str title)]

/-- The answer to one message: the change, the commands, and what the browser shows beside the page. -/
def Answer.encode (a : App) (r : Answer) : String :=
  let (cls, side, title) := a.frame
  (((r.patch.encode "{\"p\":") ++ ",\"q\":") ++ (r.rest cls side title).render).push '}'

/-! ## Messages -/

def J.int (j : Json) (k : String) : Int := (J.s j k).toInt?.getD 0
def J.path (j : Json) (k : String) : Path := (J.l j k).map J.nat

/-- A message of the shell; the bytes are those of a part. -/
def Msg.read (j : Json) (bytes : ByteArray) : Option Msg :=
  match J.s j "e" with
  | "start" => some (.start (J.strs (J.get j "parts")) (J.s j "hash") (J.get j "state") (J.n j "window")
      ((J.l j "kept").map fun x => (J.ats x 0, J.ats x 1)))
  | "part" => some (.part (J.s j "path") bytes)
  | "fail" => some (.fail (J.s j "path"))
  | "again" => some .again
  | "click" => some (.click (J.path j "at"))
  | "toggle" => some (.toggle (J.path j "at") (J.has j "open"))
  | "key" => some (.key (J.path j "at") (J.s j "key") (J.has j "plain"))
  | "look" => some (.look (J.path j "at"))
  | "away" => some .away
  | "press" => some (.press (J.path j "at") (J.int j "x"))
  | "move" => some (.move (J.int j "x"))
  | "release" => some .release
  | "resize" => some (.resize (J.n j "window"))
  | "rest" => some .rest
  | "hand" => some .hand
  | "address" => some (.address (J.s j "hash") (J.get j "state") (J.n j "y"))
  | "held" => some (.held (J.int j "before") (J.int j "top") (J.int j "bottom") (if J.null? j "sheet" then none else some (J.int j "sheet")))
  | "moved" => some (.moved (J.int j "before") (J.int j "top"))
  | _ => none

end Flowtract.Viewer
