import Flowtract.Viewer.Frame

/-!
# Flowtract.Viewer.Light — what is marked and where the keyboard stands, drawn over a finished page

The reading, the table, the formula and the printed Lean of one proposition show the same places. The place looked at is
marked in all of them, by the places the generator recorded and never by the text. Each display has one stop for the keyboard.
-/

namespace Flowtract.Viewer

/-! ## Attributes of an element -/

def Attr.place? : Attr → Option String | .place p => some p | _ => none
def Attr.alias? : Attr → Option String | .alias p => some p | _ => none
def Attr.aliasName? : Attr → Option Nat | .aliasName n => some n | _ => none
def Attr.disp? : Attr → Option Disp | .disp d => some d | _ => none
def Attr.line? : Attr → Option Nat | .mark .line v => v.toNat? | _ => none
def Attr.isTab : Attr → Bool | .tab _ => true | _ => false
def Attr.isOpened : Attr → Bool | .opened => true | _ => false
def Attr.isHide : Attr → Bool | .hide => true | _ => false

/-! ## Places -/

/-- A part of a display that carries a place. -/
structure Spotted where
  disp : Disp
  place : String
  /-- The place an alias around it stands for. -/
  within : Option String
  /-- The alias it names. -/
  names : Option Nat

mutual
/-- The parts with a place in the displays of one proposition; those of a proposition inside it are its own. -/
def spotted (d : Option Disp) : Node → List Spotted → List Spotted
  | .el _ as _ ks, acc =>
    let d := (as.findSome? Attr.disp?).or d
    let acc := match d, as.findSome? Attr.place? with
      | some d, some p => { disp := d, place := p, within := as.findSome? Attr.alias?, names := as.findSome? Attr.aliasName? } :: acc
      | _, _ => acc
    spotteds d ks acc
  | _, acc => acc
def spotteds (d : Option Disp) : List Node → List Spotted → List Spotted
  | [], acc => acc
  | k :: ks, acc =>
    let acc := match k with
      | .el _ _ on _ => if on.group.isSome then acc else spotted d k acc
      | _ => acc
    spotteds d ks acc
end

/-- The place that is marked in one display for a place looked at: the place itself if the display has parts inside it,
otherwise the smallest place around it that the display shows. `exact`: only that place, not what is inside it. -/
structure Lit where
  place : String
  exact : Bool

/-- A part inside an alias shows the content of the alias: it belongs to a place only from the alias on. -/
def Spotted.counts (s : Spotted) (p : String) : Bool := match s.within with | some a => p.startsWith a | none => true

def litIn (xs : List Spotted) (d : Disp) (p : String) : Option Lit :=
  if p.startsWith "=" && (d == .formula || d == .lean) then none else
  let mine := xs.filter fun s => s.disp == d && s.counts p
  if mine.any (·.place.startsWith p) then some ⟨p, false⟩ else
  let around := (mine.filter fun s => s.place != "" && p.startsWith s.place).map (·.place)
  (around.foldl (fun best q => match best with | some b => if q.length > b.length then some q else some b | none => some q) none).map (⟨·, true⟩)

/-- The places looked at: one, or every place an alias names in the reading. -/
def targets (xs : List Spotted) (p : String) : Option Nat → List String
  | none => [p]
  | some n => ((xs.filter fun s => s.disp == .reading && s.names == some n).map (·.place)).eraseDups

/-- For a display and a part of it, whether it is marked. -/
def marked (xs : List Spotted) (p : String) (al : Option Nat) : Disp → String → Option String → Bool :=
  let ps := targets xs p al
  let lits := [Disp.reading, .table, .formula, .lean].map fun d => (d, ps.filterMap fun p => (litIn xs d p).map (p, ·))
  fun d q a => ((lits.lookup d).getD []).any fun (p, l) =>
    (match a with | some a => p.startsWith a | none => true) && if l.exact then q == l.place else q.startsWith l.place

/-! ## Drawing the marks -/

def light : List Attr → List Attr
  | [] => [.cls "" true false]
  | .cls s _ sel :: as => .cls s true sel :: as
  | a :: as => a :: light as

def spanned (head : Bool) : List Attr → List Attr
  | [] => []
  | .cls s l sel :: as => .cls (s ++ " span" ++ if head then " spanhead" else "") l sel :: as
  | a :: as => a :: spanned head as

/-- What is drawn inside the element being walked through. -/
structure Lamp where
  /-- Which parts of the displays of this proposition are marked. -/
  on : Option (Disp → String → Option String → Bool) := none
  disp : Option Disp := none
  /-- The lines of this reading that a button spans, its own first. -/
  lines : List Nat := []
  /-- Inside a display that is walked with the keys: where its stop is. -/
  stop : Option Nat := none

def stopHere : List Attr → List Attr := List.map fun | .tab _ => .tab true | a => a

/-- The lamp inside an element: a proposition and a display have marks of their own. -/
def Lamp.into (l : Lamp) (u : Ui) (as : List Attr) (on : On) (ks : List Node) : Lamp :=
  let l := match on.group with
    | none => l
    | some g =>
      let look := match u.look with
        | some (.place g' p al) => if g' = g then some (p, al) else none
        | _ => none
      { on := (look.or (u.sticks.lookup g)).map fun (p, al) => marked (spotteds none ks []) p al }
  { l with disp := (as.findSome? Attr.disp?).or l.disp }

/-- Whether the place an element shows is marked. -/
def Lamp.lights (l : Lamp) (as : List Attr) : Bool :=
  match l.on, l.disp, as.findSome? Attr.place? with
  | some f, some d, some p => f d p (as.findSome? Attr.alias?)
  | _, _, _ => false

/-- The attributes of an element with its marks; `stop`: it is the stop of its display. -/
def Lamp.attrs (l : Lamp) (stop : Bool) (as : List Attr) : List Attr :=
  let as := if l.lights as then light as else as
  let as := match l.lines, as.findSome? Attr.line? with
    | h :: ls, some i => if i = h then spanned true as else if ls.contains i then spanned false as else as
    | _, _ => as
  if stop then stopHere as else as

mutual
/-- A page with its marks. The number counts the stops passed inside the display around it. -/
def dress (u : Ui) (l : Lamp) (n : Nat) : Node → Node × Nat
  | .text s => (.text s, n)
  | .wait x => (.wait x, n)
  | .el t as on ks =>
    let l := l.into u as on ks
    match on.walk with
    | some (k, _) =>
      let lines := match u.look with
        | some (.lines k' ls) => if k' = k then ls else []
        | _ => []
      let (ks, _) := dresses u { l with lines, stop := some ((u.walks.lookup k).getD 0) } 0 ks
      (.el t (l.attrs false as) on ks, n)
    | none =>
      if as.any Attr.isHide then (.el t (l.attrs false as) on ks, n) else
      let mine := l.stop.isSome && as.any Attr.isTab
      let (ks, m) := dresses u l (if mine then n + 1 else n) ks
      (.el t (l.attrs (mine && l.stop == some n) as) on ks, m)
def dresses (u : Ui) (l : Lamp) (n : Nat) : List Node → List Node × Nat
  | [] => ([], n)
  | k :: ks =>
    let (k, n) := dress u l n k
    let (ks, n) := dresses u l n ks
    (k :: ks, n)
end

/-! As they run: no step of the stack per element beside another. -/

mutual
def dressRun (u : Ui) (l : Lamp) (n : Nat) : Node → Node × Nat
  | .text s => (.text s, n)
  | .wait x => (.wait x, n)
  | .el t as on ks =>
    let l := l.into u as on ks
    match on.walk with
    | some (k, _) =>
      let lines := match u.look with
        | some (.lines k' ls) => if k' = k then ls else []
        | _ => []
      let (ks, _) := dressesRun u { l with lines, stop := some ((u.walks.lookup k).getD 0) } 0 ks []
      (.el t (l.attrs false as) on ks, n)
    | none =>
      if as.any Attr.isHide then (.el t (l.attrs false as) on ks, n) else
      let mine := l.stop.isSome && as.any Attr.isTab
      let (ks, m) := dressesRun u l (if mine then n + 1 else n) ks []
      (.el t (l.attrs (mine && l.stop == some n) as) on ks, m)
def dressesRun (u : Ui) (l : Lamp) (n : Nat) : List Node → List Node → List Node × Nat
  | [], acc => (acc.reverse, n)
  | k :: ks, acc =>
    let (k, n) := dressRun u l n k
    dressesRun u l n ks (k :: acc)
end

mutual
theorem dressRun_eq (u : Ui) : ∀ (k : Node) (l : Lamp) (n : Nat), dressRun u l n k = dress u l n k
  | .text _, _, _ => by simp only [dressRun, dress]
  | .wait _, _, _ => by simp only [dressRun, dress]
  | .el _ _ _ ks, _, _ => by simp only [dressRun, dress, dressesRun_eq u ks, List.reverse_nil, List.nil_append]
theorem dressesRun_eq (u : Ui) : ∀ (ks : List Node) (l : Lamp) (n : Nat) (acc : List Node),
    dressesRun u l n ks acc = (acc.reverse ++ (dresses u l n ks).1, (dresses u l n ks).2)
  | [], _, _, _ => by simp [dressesRun, dresses]
  | k :: ks, _, _, _ => by simp [dressesRun, dresses, dressRun_eq u k, dressesRun_eq u ks]
end

@[csimp] theorem dress_run : @dress = @dressRun := by funext u l n k; exact (dressRun_eq u k l n).symm

/-! ## Walking a display with the keys -/

/-- A stop of a display: the way to it, and the line it stands in. -/
structure Stop where
  path : List Nat
  line : Option Nat
  deriving Inhabited

mutual
def stopsIn (at' : List Nat) (line : Option Nat) : Node → List Stop
  | .el _ as _ ks =>
    if as.any Attr.isHide then [] else
    let line := (as.findSome? Attr.line?).or line
    (if as.any Attr.isTab then [⟨at'.reverse, line⟩] else []) ++ stopsOf at' 0 line ks
  | _ => []
def stopsOf (at' : List Nat) (i : Nat) (line : Option Nat) : List Node → List Stop
  | [] => []
  | k :: ks => stopsIn (i :: at') line k ++ stopsOf at' (i + 1) line ks
end

mutual
def stopsInRun (at' : List Nat) (line : Option Nat) : Node → List Stop → List Stop
  | .el _ as _ ks, acc =>
    if as.any Attr.isHide then acc else
    let line := (as.findSome? Attr.line?).or line
    stopsOfRun at' 0 line ks (if as.any Attr.isTab then ⟨at'.reverse, line⟩ :: acc else acc)
  | _, acc => acc
def stopsOfRun (at' : List Nat) (i : Nat) (line : Option Nat) : List Node → List Stop → List Stop
  | [], acc => acc
  | k :: ks, acc => stopsOfRun at' (i + 1) line ks (stopsInRun (i :: at') line k acc)
end

mutual
theorem stopsInRun_eq : ∀ (k : Node) (p : List Nat) (l : Option Nat) (acc : List Stop), stopsInRun p l k acc = (stopsIn p l k).reverse ++ acc
  | .text _, _, _, _ => by simp [stopsInRun, stopsIn]
  | .wait _, _, _, _ => by simp [stopsInRun, stopsIn]
  | .el _ as _ ks, _, _, _ => by
    simp only [stopsInRun, stopsIn]; split
    · simp
    · rw [stopsOfRun_eq ks]; split <;> simp
theorem stopsOfRun_eq : ∀ (ks : List Node) (p : List Nat) (i : Nat) (l : Option Nat) (acc : List Stop),
    stopsOfRun p i l ks acc = (stopsOf p i l ks).reverse ++ acc
  | [], _, _, _, _ => by simp [stopsOfRun, stopsOf]
  | k :: ks, _, _, _, _ => by simp [stopsOfRun, stopsOf, stopsInRun_eq k, stopsOfRun_eq ks]
end

def stopsRun (at' : List Nat) (i : Nat) (line : Option Nat) (ks : List Node) : List Stop := (stopsOfRun at' i line ks []).reverse
@[csimp] theorem stops_run : @stopsOf = @stopsRun := by funext p i l ks; simp [stopsRun, stopsOfRun_eq]

/-- The keys that walk. -/
inductive Key where
  | left | right | up | down | home | last
  deriving DecidableEq, Repr

/-- Where a key leads from stop `i`: along the stops, or, up and down in a reading, to the first stop of the next line. -/
def walkTo (stops : Array Stop) (byLine : Bool) (i : Nat) (k : Key) : Option Nat :=
  let n := stops.size
  let line (j : Nat) : Option Nat := (stops[j]?).bind (·.line)
  let j : Option Nat := match k with
    | .right => some (i + 1)
    | .left => if i = 0 then none else some (i - 1)
    | .home => some 0
    | .last => some (n - 1)
    | .down => if !byLine then some (i + 1) else (List.range n).find? fun j => j > i && line j != line i
    | .up => if !byLine then (if i = 0 then none else some (i - 1)) else
      match (List.range i).reverse.find? fun j => line j != line i with
      | none => none
      | some e => (List.range (e + 1)).find? fun j => line j == line e
  j.filter (· < n)

end Flowtract.Viewer
