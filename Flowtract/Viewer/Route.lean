/-!
# Flowtract.Viewer.Route — the addresses of the page

Every address the page can lead to is a value of `Route`; its text always begins with `#/`, a place inside this page.
-/

namespace Flowtract.Viewer

/-- Where the overview begins to be read. -/
inductive Spot where
  | top
  /-- The row of a purpose, goal or means in the tree. -/
  | goal (id : String)
  /-- What is said about a verification target. -/
  | target (name : String)
  /-- A section by its name. -/
  | part (name : String)
  deriving DecidableEq, Repr

/-- The pages of a project. -/
inductive Page where
  | overview (at' : Spot)
  | reqs
  /-- A requirement by its place in the catalog, and one of its conditions (from 1). -/
  | req (n : Nat) (cond : Option Nat)
  /-- A requirement by its identifier: the stable address. -/
  | named (id : String) (cond : Option Nat)
  | change (n : Nat)
  | diff
  | words
  | symbols
  | modules
  | decl (name : String)
  | unknown
  deriving DecidableEq, Repr

inductive Route where
  | home
  | project (id : String) (page : Page)
  | lost
  deriving DecidableEq, Repr

namespace Route

def plain (c : UInt8) : Bool :=
  (c ≥ 65 && c ≤ 90) || (c ≥ 97 && c ≤ 122) || (c ≥ 48 && c ≤ 57) || c == 45 || c == 95 || c == 46 || c == 33 || c == 126
    || c == 42 || c == 39 || c == 40 || c == 41

def digit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (55 + n)

/-- A text as one segment of an address (as `encodeURIComponent`). -/
def enc (s : String) : String :=
  let u := s.toUTF8
  if u.data.all plain then s else
  u.data.foldl (init := "") fun acc c =>
    if plain c then acc.push (Char.ofNat c.toNat) else ((acc.push '%').push (digit (c.toNat / 16))).push (digit (c.toNat % 16))

def undigit (c : UInt8) : Option Nat :=
  if c ≥ 48 && c ≤ 57 then some (c.toNat - 48) else if c ≥ 65 && c ≤ 70 then some (c.toNat - 55)
  else if c ≥ 97 && c ≤ 102 then some (c.toNat - 87) else none

/-- The text of a segment; nothing if it is not one. -/
def dec (s : String) : Option String :=
  let rec go : List UInt8 → ByteArray → Option ByteArray
    | [], acc => some acc
    | 37 :: a :: b :: rest, acc => do go rest (acc.push (UInt8.ofNat ((← undigit a) * 16 + (← undigit b))))
    | c :: rest, acc => if c == 37 then none else go rest (acc.push c)
  (go s.toUTF8.data.toList ByteArray.empty).bind String.fromUTF8?

/-- The segments after the project, and what follows a question mark. -/
def segments : Page → List String × String
  | .overview .top => ([], "")
  | .overview (.goal id) => ([], "?g=" ++ enc id)
  | .overview (.target t) => ([], "?t=" ++ enc t)
  | .overview (.part s) => ([], "?s=" ++ enc s)
  | .reqs => (["reqs"], "")
  | .req n none => (["r", toString n], "")
  | .req n (some c) => (["r", toString n, toString c], "")
  | .named id none => (["req", id], "")
  | .named id (some c) => (["req", id, toString c], "")
  | .change n => (["r", toString n, "diff"], "")
  | .diff => (["diff"], "")
  | .words => (["ref"], "")
  | .symbols => (["ref", "sym"], "")
  | .modules => (["ref", "mod"], "")
  | .decl d => (["d", d], "")
  | .unknown => (["-"], "")

/-- What follows `#/` in the text of an address. -/
def rest : Route → String
  | .home => ""
  | .lost => "-"
  | .project id pg => "p/" ++ enc id ++ (segments pg).1.foldl (fun a s => a ++ "/" ++ enc s) "" ++ (segments pg).2

/-- The text of an address. -/
def address (r : Route) : String := "#/" ++ r.rest

def digits (s : String) : Bool := s != "" && s.all Char.isDigit

/-- A number as `toString` writes it. -/
def number? (s : String) : Option Nat := if digits s then s.toNat?.filter (toString · == s) else none

/-- The number of a condition; anything else names none. -/
def cond? (s : String) : Option Nat := if digits s then s.toNat? else none

def spot (q : String) : Spot :=
  if q.startsWith "g=" then ((dec (q.drop 2).toString).map Spot.goal).getD .top
  else if q.startsWith "t=" then ((dec (q.drop 2).toString).map Spot.target).getD .top
  else if q.startsWith "s=" then .part (q.drop 2).toString
  else .top

/-- The page that segments name. -/
def page (q : String) : List String → Page
  | [] => .overview (spot q)
  | ["reqs"] => .reqs
  | ["req", id] => .named id none
  | ["req", id, c] => .named id (cond? c)
  | ["r", n] => match number? n with | some n => .req n none | none => .unknown
  | ["r", n, c] => match number? n with
    | some n => if c = "diff" then .change n else .req n (cond? c)
    | none => .unknown
  | ["diff"] => .diff
  | ["ref"] => .words
  | ["ref", "sym"] => .symbols
  | ["ref", "mod"] => .modules
  | ["d", name] => .decl name
  | _ => .unknown

def projectId (s : String) : Bool := s != "" && s.all fun c => c.isDigit || (c ≥ 'a' && c ≤ 'z') || c = '-'

/-- The address a text names, the text as the browser gives it (from the number sign on). -/
def parse (hash : String) : Route :=
  let s := if hash.startsWith "#" then (hash.drop 1).toString else hash
  let s := if s.startsWith "/" then (s.drop 1).toString else s
  let (s, q) := match s.splitOn "?" with
    | [] => ("", "")
    | a :: more => (a, "?".intercalate more)
  if s = "" then .home else
  match (s.splitOn "/").map (fun x => (dec x).getD "") with
  | "p" :: id :: more => if projectId id then .project id (page q more) else .lost
  | _ => .lost

end Route

end Flowtract.Viewer
