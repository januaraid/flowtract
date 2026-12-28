import Flowtract.GoogleSql.Tree.Script.Followed

/-!
# Flowtract.GoogleSql.Tree.Script.Checked — that the statements written for a script are those `written_permits` speaks about

`written_permits` asks for `Control.Op.All`: what every statement of the list has to be, given what is known before it. `checkOps` decides it for the statements that were read,
and `checkOps_ok` says that the answer can be relied on. What is known between two statements (`Stand`) is kept as lists; it starts with what is known before the script, and every
statement says what is known behind it (`Stand.after`).

An element of the list may have several statements, or none (a CALL of a procedure of the script, an EXECUTE IMMEDIATE, a statement that is passed over). So the script that is
compared is one whose statements are the statements that were read (`Control.Flow.Fills`), and `flat_fills` says that its list is the one that was checked.
-/

namespace Flowtract.GoogleSql.Tree

open Control (Flow World Out Flags)

deriving instance DecidableEq for Target

/-- 意味: 読んだ文 1 つ。`types` は、読める変数のテーブルの名前と型、`defs` は、呼ぶ関数の定義。 -/
structure ReadStmt where
  types : List (String × Ty)
  defs : List (String × FunDef)
  stmt : Original

def ReadStmt.vars (e : ReadStmt) : VarTypes := typesOf e.types e.defs

/-- 意味: `Place` を、検査のために並びで持つもの。 -/
structure Stand where
  flags : List Nat := []
  vars : List (String × Ty) := []
  made : List String := []
  tables : KnownTables := {}

def Stand.place (p : Stand) : Place := ⟨p.flags, typesOf p.vars, p.made, p.tables⟩

/-- 意味: 並びのために加えた変数の名前。`name` は、条件の変数の名前、`flag` は、名前がその形であること、`declared` は、条件の下で宣言する変数。 -/
structure Added.Names where
  name : Nat → String
  flag : String → Bool
  declared : List String

def Added.Names.added (N : Added.Names) (n : String) : Bool := N.flag n || N.declared.contains n

/-! ## The checks of one statement -/

def Assign.blankB (a : Assign) : Bool :=
  a.scan.nulls && a.values.all (fun e => e.isNull || match e with | .col c false => a.scan.blanks.contains c.id | _ => false) &&
    a.cols.all (·.type.sql?.isSome) && decide (a.values.length = a.cols.length) && decide (a.tables.length = a.cols.length)

def Dml.wholeB (t : Target) : Dml → Bool
  | .insert src => src.all fun s => decide (s.2.length = t.cols.length)
  | .update _ sets => decide (sets.length = t.cols.length)
  | .merge _ _ cs => cs.all fun c => c.act.all fun es => decide (es.length = t.cols.length)
  | _ => true

def Command.writesB (t : Target) : Command → Bool
  | .dml u d => decide (u.name = t.name) && decide (u.cols.length = t.cols.length) && decide (u.types = t.types) && d.wholeB u
  | .create n m _ q => decide (n = t.name) && decide (m ≠ .keep) && decide (q.types = t.types) && decide (q.output.length = t.cols.length)
  | .empty n m _ _ => decide (n = t.name) && decide (m ≠ .keep)
  | .gated _ c => c.writesB t
  | _ => false

def Command.keepsB (t : Target) : Command → Bool
  | .create n .keep _ q => decide (n = t.name) && decide (q.types = t.types) && decide (q.output.length = t.cols.length)
  | .empty n .keep _ _ => decide (n = t.name)
  | _ => false

def Original.readiesB (before : KnownTables) (w : Original) (t : Target) : Bool := t.sound && match w with
  | .set a | .setIf _ a => decide (t ∈ before.fits) && !a.tables.contains t.name
  | .other c => (decide (t ∈ before.fits) && !c.writes.contains t.name && !c.dropped.contains t.name) || c.writesB t ||
      c.keepsB t && (decide (t ∈ before.fits) || before.absent.contains t.name)

def Original.holdsB : Original → Bool
  | .set a | .setIf _ a => a.cols.all (·.type.sql?.isSome)
  | .other _ => true

/-- 意味: 文 `e` の後に分かっていること。`tables` は、行の型が合うと分かれば役に立つテーブル。文が読む変数に値があると分からなければ「なし」。 -/
def Stand.after (tables : List Target) (p : Stand) (e : ReadStmt) : Option Stand :=
  if (e.types.all fun v => decide ((typesOf p.vars) v.1 = some v.2)) && e.stmt.holdsB && e.stmt.knownB (typesOf p.vars) then
    let gives := match e.stmt with
      | .set a | .setIf _ a => a.tables.zip (a.cols.map (·.type))
      | .other _ => []
    some { p with
      vars := (gives ++ p.vars.filter fun v => !gives.any (·.1 == v.1)).filter fun v => e.stmt.keeps (typesOf p.vars) v.1 v.2
      tables := ⟨tables.filter (e.stmt.readiesB p.tables), e.stmt.drops ++ p.tables.absent.filter fun n => !e.stmt.touches.contains n⟩ }
  else none

/-- 意味: 文が、加えた変数のうち、`made` にあるもの以外に触れないこと。 -/
def Original.apartB (N : Added.Names) (made : List String) : Original → Bool
  | .set a => a.tables.all fun n => !N.flag n && (!N.declared.contains n || made.contains n)
  | .setIf .. => false
  | .other c => (c.writes ++ c.dropped).all fun n => !N.added n

def Original.targets : Original → List String
  | .set a | .setIf _ a => a.tables
  | .other _ => []

/-- 意味: 文から、変数 `f` の条件を除いたもの。その条件が付いていなければ「なし」。 -/
def Original.ungate (f : String) : Original → Option Original
  | .setIf g a => if g = f then some (.set a) else none
  | .other (.gated g c) => if g = f then some (.other c) else none
  | _ => none

def Original.staysB (p : Stand) : Original → Bool
  | .set a => decide (a.tables.length = a.cols.length)
  | .other (.dml t _) => decide (t ∈ p.tables.fits)
  | .other (.assert _) | .other (.query ..) => true
  | _ => false

/-! ## The checks of one element of the list -/

variable (N : Added.Names) (tables : List Target)

/-- 意味: 条件の無い文の検査。 -/
def checkPlain (p : Stand) : List ReadStmt → Option Stand
  | [] => some p
  | e :: es => do
    let q ← p.after tables e
    let q := { q with made := e.stmt.targets ++ p.made }
    guard (e.stmt.apartB N q.made)
    checkPlain q es

/-- 意味: 条件の下で宣言する変数に、いつも NULL を入れる文の検査。 -/
def checkBlank (p : Stand) (e : ReadStmt) : Option Stand := match e.stmt with
  | .set b => do
    guard (b.blankB && b.tables.all fun n => N.declared.contains n && !N.flag n && !p.made.contains n)
    let q ← p.after tables e
    some { q with made := b.tables ++ p.made }
  | _ => none

/-- 意味: 条件 `g` の付いた文の検査。 -/
def checkGated (g : Nat) (p : Stand) (e : ReadStmt) : Option Stand := do
  let w ← e.stmt.ungate (N.name g)
  guard (decide (g ∈ p.flags) && w.staysB p)
  let q ← p.after tables e
  let q := { q with made := w.targets ++ p.made }
  guard (w.apartB N q.made)
  some q

/-- 意味: 2 つの文が、DEFAULT のある DECLARE 1 つのために書いたもの（NULL を入れる文と、条件の付いた、値を入れる文）であること。 -/
def declares (e e' : ReadStmt) : Bool := match e.stmt, e'.stmt with
  | .set b, .setIf _ a => decide (a.tables = b.tables)
  | _, _ => false

/-- 意味: 条件 `g` の下の文の並びの検査。 -/
def checkUnder (g : Nat) : Stand → List ReadStmt → Option Stand
  | p, [] => some p
  | p, [e] => (checkBlank N tables p e).orElse fun _ => checkGated N tables g p e
  | p, e :: e' :: es =>
    if declares e e' then do
      let m ← checkBlank N tables p e
      let q ← checkGated N tables g m e'
      checkUnder g q es
    else do
      let q ← (checkBlank N tables p e).orElse fun _ => checkGated N tables g p e
      checkUnder g q (e' :: es)

/-- 意味: 読んだ文から、条件の変数 `g` を除いたもの。`g` が「なし」なら、文のまま。その条件が付いていないか、変数の値が分かっていなければ「なし」。 -/
def ReadStmt.gate (g : Option Nat) (p : Stand) (e : ReadStmt) : Option Original := match g with
  | none => some e.stmt
  | some g => if g ∈ p.flags then e.stmt.ungate (N.name g) else none

/-- 意味: 条件か RAISE のために書いた文の検査。2 つ目は、条件を除いた文と、条件の式。 -/
def checkAim (g : Option Nat) (a : Aim) (p : Stand) (e : ReadStmt) : Option (Stand × Original × Expr) := do
  let w ← e.gate N g p
  let c ← w.aimed a
  let q ← p.after tables e
  some (q, w, c)

/-- 意味: 条件の値を変数 `n` に入れる文の検査。2 つ目は、条件を除いた文と、条件の式。 -/
def checkAssign (g : Option Nat) (n : String) (a : Aim) (p : Stand) (e : ReadStmt) : Option (Stand × Assign × Expr) := do
  let x ← checkAim N tables g a p e
  match x.2.1 with
  | .set b => if b.tables = [n] then some (x.1, b, x.2.2) else none
  | _ => none

/-- 意味: 変数 `n` に NULL を入れる文の検査。 -/
def checkNull (n : String) (p : Stand) (e : ReadStmt) : Option Stand := match e.stmt with
  | .set d => if d.blankB && decide (d.tables = [n]) then p.after tables e else none
  | _ => none

/-- 意味: 条件 `k` の値を変数に入れる文 2 つの検査。条件の下では、その前に、変数に NULL を入れる。 -/
def checkPair (k : Nat) (p : Stand) : Option Nat → List ReadStmt → Option Stand
  | none, [a, b] => do
    guard (decide (b.vars (N.name k) = some boolTy))
    let m ← checkAssign N tables none (N.name k) .flag p a
    let q ← checkAssign N tables none (N.name (k + 1)) (.otherwise (N.name k)) m.1 b
    some q.1
  | some g, [d, a, d', b] => do
    guard (decide (b.vars (N.name k) = some boolTy))
    let m1 ← checkNull tables (N.name k) p d
    let m2 ← checkAssign N tables (some g) (N.name k) .flag m1 a
    let m3 ← checkNull tables (N.name (k + 1)) m2.1 d'
    let q ← checkAssign N tables (some g) (N.name (k + 1)) (.otherwise (N.name k)) m3 b
    some q.1
  | _, _ => none

/-- 意味: 条件 `k` のために書いた文の検査。後では、条件の変数 `k` と `k + 1` の値が分かっている。 -/
def checkFlag (g : Option Nat) (k : Nat) (p : Stand) (es : List ReadStmt) : Option Stand := do
  guard (!p.flags.contains k && !p.flags.contains (k + 1))
  let q ← checkPair N tables k p g es
  some { q with flags := k :: (k + 1) :: p.flags }

variable {α : Type}

/-- 意味: 並びの要素 1 つと、そのために書いた文を読んだものの検査。 -/
def checkOp (p : Stand) (es : List ReadStmt) : Control.Op α → Option Stand
  | .run none _ => checkPlain N tables p es
  | .run (some g) _ => checkUnder N tables g p es
  | .skip _ => if es.isEmpty then some p else none
  | .ask g _ want => match es with
    | [e] => (checkAim N tables g (.ask want) p e).map (·.1)
    | _ => none
  | .raise g _ => match es with
    | [e] => (checkAim N tables g .raise p e).map (·.1)
    | _ => none
  | .flag g k _ => checkFlag N tables g k p es

/-- **The statements of the list are those `written_permits` asks for.**

意味: 並び `ops` と、その要素ごとに読んだ文 `gs` を、分かっていること `p` から順に確かめる。後に分かっていることか、確かめられなければ「なし」。 -/
def checkOps : Stand → List (Control.Op α) → List (List ReadStmt) → Option Stand
  | p, [], [] => some p
  | p, op :: ops, es :: gs => (checkOp N tables p es op).bind fun q => checkOps q ops gs
  | _, _, _ => none

/-! ## The script that is compared -/

/-- 意味: 書かれた部分 `part` の、読んだ文 1 つか、条件。`on` が偽なら、読まない部分である。`meaning` は使う関数の意味、`vars` は読める変数、`stmt` は文、`cond` は条件の式。 -/
structure Reading (α : Type) where
  part : α
  on : Bool
  meaning : Meaning
  vars : VarTypes
  stmt : Original
  cond : Expr

/-- 意味: 読んだ部分から作る、スクリプトの部分の読み方。 -/
def readings (α : Type) : Parts (Reading α) := ⟨fun l => l.on = true, (·.meaning), (·.vars), (·.stmt), (·.cond)⟩

/-- 意味: 読まない部分。 -/
def Reading.off (M : Meaning) (a : α) : Reading α := ⟨a, false, M, ⟨fun _ => none, []⟩, .other (.drop "" true), .lit boolTy .null false 0⟩

/-- 意味: スクリプトの部分のそれぞれを、`f` で写したもの。 -/
def Control.Flow.map {β : Type} (f : α → β) : Flow α → Flow β
  | .done => .done
  | .stmt a r => .stmt (f a) (r.map f)
  | .raise a r => .raise (f a) (r.map f)
  | .ifs c y n yes no r => .ifs (f c) (f y) (f n) (yes.map f) (no.map f) (r.map f)
  | .guarded b h hd r => .guarded (b.map f) (f h) (hd.map f) (r.map f)

/-- 意味: 読んだ文 `e` を、関数の意味 `M` で読む部分。`w` は、条件を除いた文、`c` は、条件の式。 -/
def ReadStmt.told (e : ReadStmt) (M : Meaning) (a : α) (w : Original) (c : Expr := .lit boolTy .null false 0) : Reading α := ⟨a, true, M, e.vars, w, c⟩

/-- 意味: 読んだ文から、`u` が真なら（分岐の中なら）、並びのために付けた条件を除いたもの。偽なら、文のまま。 -/
def ReadStmt.bare (u : Bool) (e : ReadStmt) : Original := if u then e.stmt.free else e.stmt

/-- **What a statement of the script is, by the statements that were read for it.**

意味: スクリプトの文 `a` のために読んだ文の並び（それぞれに、関数の意味を付けたもの）を、`a` のすることとして順に並べたもの。`u` は、分岐の中であること。分岐の中では、文から条件を除き、
値のある DECLARE の前に NULL を入れておく文（`declares`）は、並びのために加えたものなので、除く。 -/
def partsRead (u : Bool) (a : α) : List (Meaning × ReadStmt) → List (Reading α)
  | [] => []
  | [x] => [x.2.told x.1 a (x.2.bare u)]
  | x :: y :: es => if u && declares x.2 y.2 then y.2.told y.1 a (y.2.bare u) :: partsRead u a es else x.2.told x.1 a (x.2.bare u) :: partsRead u a (y :: es)

/-- 意味: 条件か RAISE である部分 `c` のために読んだ文のうち、`n` 番目（先頭が 0）の文が計算する式の中の、条件の式（`Original.aimed`）。役目は `aim` である。 -/
def condRead (M : Meaning) (u : Bool) (aim : Aim) (n : Nat) (c : α) (es : List (Meaning × ReadStmt)) : Reading α := match es[n]? with
  | some x => x.2.told x.1 c (x.2.bare u) (((x.2.bare u).aimed aim).getD (.lit boolTy .null false 0))
  | none => .off M c

/-- **The script whose statements are the statements that were read for them.** `u`: inside a branch that has a flag. The lists are the ones the elements of the list of the script
have, in its order.

意味: `r` が、スクリプト `p` の文のそれぞれを、その文のために読んだ文（`partsRead`）に、条件のそれぞれを、その条件のために読んだ文の中の条件の式（`condRead`）に、置き換えたものであること。
`gs` は、分岐の無い並びの要素ごとに読んだ文で、`p` の部分の順に並ぶ。必ず失敗する分岐とハンドラーの中は、読まない。`p` と `gs` から、`r` は 1 つに決まる（`Control.Flow.Reads.unique`）。 -/
inductive Control.Flow.Reads (M : Meaning) : Bool → Flow α → List (List (Meaning × ReadStmt)) → Flow (Reading α) → Prop
  | done {u} : Control.Flow.Reads M u .done [] .done
  | stmt {u a r es gs r'} : Control.Flow.Reads M u r gs r' → Control.Flow.Reads M u (.stmt a r) (es :: gs) ((partsRead u a es).foldr .stmt r')
  | raise {u a r es gs r'} : Control.Flow.Reads M u r gs r' → Control.Flow.Reads M u (.raise a r) (es :: gs) (.raise (condRead M u .raise 0 a es) r')
  | ifs {u c y n yes no r es g1 g2 g3 yes' no' r'} : yes.fails = false → no.fails = false → Control.Flow.Reads M true yes g1 yes' → Control.Flow.Reads M true no g2 no' →
      Control.Flow.Reads M u r g3 r' →
      Control.Flow.Reads M u (.ifs c y n yes no r) (es :: (g1 ++ g2) ++ g3) (.ifs (condRead M u .flag (if u then 1 else 0) c es) (.off M y) (.off M n) yes' no' r')
  | failsYes {u c y n yes no r es e' g2 g3 no' r'} : yes.fails = true → Control.Flow.Reads M u no g2 no' → Control.Flow.Reads M u r g3 r' →
      Control.Flow.Reads M u (.ifs c y n yes no r) (es :: e' :: g2 ++ g3) (.ifs (condRead M u (.ask false) 0 c es) (.off M y) (.off M n) (yes.map (.off M)) no' r')
  | failsNo {u c y n yes no r es e' g1 g3 yes' r'} : yes.fails = false → no.fails = true → Control.Flow.Reads M u yes g1 yes' → Control.Flow.Reads M u r g3 r' →
      Control.Flow.Reads M u (.ifs c y n yes no r) (es :: (g1 ++ [e']) ++ g3) (.ifs (condRead M u (.ask true) 0 c es) (.off M y) (.off M n) yes' (no.map (.off M)) r')
  | guarded {u b h hd r e' g1 g3 b' r'} : hd.fails = true → Control.Flow.Reads M u b g1 b' → Control.Flow.Reads M u r g3 r' →
      Control.Flow.Reads M u (.guarded b h hd r) ((g1 ++ [e']) ++ g3) (.guarded b' (.off M h) (hd.map (.off M)) r')

/-- 意味: 並びの要素 1 つの文を、そのために読んだ文に置き換えたもの。 -/
def Control.Op.reads (M : Meaning) (es : List (Meaning × ReadStmt)) : Control.Op α → List (Control.Op (Reading α))
  | .run g a => (partsRead g.isSome a es).map (.run g)
  | .ask g c want => [.ask g (condRead M g.isSome (.ask want) 0 c es) want]
  | .raise g a => [.raise g (condRead M g.isSome .raise 0 a es)]
  | .flag g k c => [.flag g k (condRead M g.isSome .flag (if g.isSome then 1 else 0) c es)]
  | .skip a => [.skip (.off M a)]

/-- 意味: 並びの要素のそれぞれの文を、そのために読んだ文に置き換えたもの。 -/
def allReads (M : Meaning) : List (Control.Op α) → List (List (Meaning × ReadStmt)) → List (Control.Op (Reading α))
  | op :: ops, es :: gs => op.reads M es ++ allReads M ops gs
  | _, _ => []

theorem allReads_app {M : Meaning} : ∀ {as bs : List (Control.Op α)} {gs hs}, gs.length = as.length → allReads M (as ++ bs) (gs ++ hs) = allReads M as gs ++ allReads M bs hs
  | [], _, [], _, _ => rfl
  | _ :: _, _, _ :: _, _, h => by simp only [List.cons_append, allReads, allReads_app (Nat.succ.inj h), List.append_assoc]
  | [], _, _ :: _, _, h | _ :: _, _, [], _, h => by cases h

theorem length_app {β γ : Type} {gs : List β} {as bs : List γ} (h : gs.length = (as ++ bs).length) : ∃ g1 g2, gs = g1 ++ g2 ∧ g1.length = as.length ∧ g2.length = bs.length :=
  ⟨gs.take as.length, gs.drop as.length, (List.take_append_drop ..).symm, by rw [List.length_append] at h; rw [List.length_take]; omega, by rw [List.length_append] at h; rw [List.length_drop]; omega⟩

theorem length_one {β : Type} {gs : List β} (h : gs.length = 1) : ∃ e, gs = [e] := List.length_eq_one_iff.1 h

theorem map_fails {β : Type} (f : α → β) : ∀ p : Flow α, (p.map f).fails = p.fails
  | .done => rfl
  | .stmt _ r => map_fails f r
  | .raise .. => rfl
  | .ifs _ _ _ yes no r => by simp only [Control.Flow.map, Flow.fails, map_fails f yes, map_fails f no, map_fails f r]
  | .guarded b _ hd r => by simp only [Control.Flow.map, Flow.fails, map_fails f b, map_fails f hd, map_fails f r]

theorem stmts_fails {β : Type} (r : Flow β) : ∀ ls : List β, (ls.foldr Flow.stmt r).fails = r.fails
  | [] => rfl
  | _ :: ls => stmts_fails r ls

theorem Control.Flow.Reads.fails {M : Meaning} {u : Bool} {p : Flow α} {gs} {r : Flow (Reading α)} (h : p.Reads M u gs r) : r.fails = p.fails := by
  induction h with
  | done => rfl
  | stmt _ ih => rw [stmts_fails, ih]; rfl
  | raise => rfl
  | ifs _ _ _ _ _ h1 h2 h3 => simp only [Flow.fails, h1, h2, h3]
  | failsYes _ _ _ h2 h3 => simp only [Flow.fails, map_fails, h2, h3]
  | failsNo _ _ _ _ h1 h3 => simp only [Flow.fails, map_fails, h1, h3]
  | guarded _ _ _ h1 h2 => simp only [Flow.fails, map_fails, h1, h2]

theorem Control.Flow.Reads.unique_app {M : Meaning} {u : Bool} {p : Flow α} {gs} {r : Flow (Reading α)} (h : p.Reads M u gs r) :
    ∀ {gs' r' hs hs'}, p.Reads M u gs' r' → gs ++ hs = gs' ++ hs' → gs = gs' ∧ r = r' ∧ hs = hs' := by
  induction h with
  | done => intro _ _ _ _ h' e; cases h'; exact ⟨rfl, rfl, e⟩
  | stmt _ ih | raise _ ih =>
    intro _ _ _ _ h' e
    cases h'
    rename_i h'
    simp only [List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, e⟩ := e
    obtain ⟨rfl, rfl, rfl⟩ := ih h' e
    exact ⟨rfl, rfl, rfl⟩
  | ifs hy hn _ _ _ i1 i2 i3 =>
    intro _ _ _ _ h' e
    cases h' with
    | ifs _ _ h1 h2 h3 =>
      simp only [List.cons_append, List.append_assoc, List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      obtain ⟨rfl, rfl, e⟩ := i1 h1 e
      obtain ⟨rfl, rfl, e⟩ := i2 h2 e
      obtain ⟨rfl, rfl, rfl⟩ := i3 h3 e
      exact ⟨rfl, rfl, rfl⟩
    | failsYes h => rw [hy] at h; cases h
    | failsNo _ h => rw [hn] at h; cases h
  | failsYes hy _ _ i2 i3 =>
    intro _ _ _ _ h' e
    cases h' with
    | ifs h => rw [hy] at h; cases h
    | failsYes _ h2 h3 =>
      simp only [List.cons_append, List.append_assoc, List.cons.injEq] at e
      obtain ⟨rfl, rfl, e⟩ := e
      obtain ⟨rfl, rfl, e⟩ := i2 h2 e
      obtain ⟨rfl, rfl, rfl⟩ := i3 h3 e
      exact ⟨rfl, rfl, rfl⟩
    | failsNo h => rw [hy] at h; cases h
  | failsNo hy hn _ _ i1 i3 =>
    intro _ _ _ _ h' e
    cases h' with
    | ifs _ h => rw [hn] at h; cases h
    | failsYes h => rw [hy] at h; cases h
    | failsNo _ _ h1 h3 =>
      simp only [List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      obtain ⟨rfl, rfl, e⟩ := i1 h1 e
      obtain ⟨rfl, e'⟩ := List.cons.inj e
      obtain ⟨rfl, rfl, rfl⟩ := i3 h3 e'
      exact ⟨rfl, rfl, rfl⟩
  | guarded _ _ _ i1 i3 =>
    intro _ _ _ _ h' e
    cases h' with
    | guarded _ h1 h3 =>
      simp only [List.cons_append, List.nil_append, List.append_assoc] at e
      obtain ⟨rfl, rfl, e⟩ := i1 h1 e
      obtain ⟨rfl, e'⟩ := List.cons.inj e
      obtain ⟨rfl, rfl, rfl⟩ := i3 h3 e'
      exact ⟨rfl, rfl, rfl⟩

/-- **The script and the statements read for its parts determine the script of what was read.**

題名: スクリプトと、部分ごとに読んだ文から、文と条件を、そのために読んだものに置き換えたスクリプトは、1 つに決まる -/
theorem Control.Flow.Reads.unique {M : Meaning} {u : Bool} {p : Flow α} {gs} {r r' : Flow (Reading α)} (h : p.Reads M u gs r) (h' : p.Reads M u gs r') : r = r' :=
  (h.unique_app (hs := []) (hs' := []) h' rfl).2.1

theorem stmts_flat {β : Type} {r : Flow β} {g : Option Nat} {k n : Nat} {ops : List (Control.Op β)} (h : r.flat g k = .ok (ops, n)) :
    ∀ ls : List β, (ls.foldr Flow.stmt r).flat g k = .ok (ls.map (.run g) ++ ops, n)
  | [] => h
  | _ :: ls => by simp only [List.foldr_cons, Flow.flat, stmts_flat h ls]; rfl

theorem then_ok {β γ : Type} (a : β) (f : β → V γ) : ((.ok a : V β) >>= f) = f a := rfl

/-- **The list of the statements that were read is the list of a script whose statements they are.**

題名: 並びの文を、そのために読んだ文に置き換えたものは、文を、そのために読んだ文に置き換えたスクリプトから作った並びである

変数:
* `M` — 読まない部分に付ける、関数の意味
* `p` — スクリプト
* `g` — 部分に付いた条件の変数の番号
* `k` — 次に使える番号
* `n` — 並びの後で、次に使える番号
* `ops` — `p` から作った並び
* `gs` — 並びの要素ごとに読んだ文 -/
theorem flat_reads (M : Meaning) : ∀ {p : Flow α} {g : Option Nat} {k n : Nat} {ops : List (Control.Op α)} {gs : List (List (Meaning × ReadStmt))},
    p.flat g k = .ok (ops, n) → gs.length = ops.length → ∃ r, p.Reads M g.isSome gs r ∧ r.flat g k = .ok (allReads M ops gs, n)
  | .done, _, _, _, _, gs, h, hl => by cases h; cases List.length_eq_zero_iff.1 hl; exact ⟨_, .done, rfl⟩
  | .stmt a r, g, k, n, ops, gs, h, hl => by
    simp only [Flow.flat] at h
    obtain ⟨x, h1, h⟩ := bind_ok.1 h
    cases h
    obtain ⟨g1, g2, rfl, h2, h3⟩ := length_app hl
    obtain ⟨e, rfl⟩ := length_one h2
    obtain ⟨r', h4, h5⟩ := flat_reads M h1 h3
    exact ⟨_, .stmt h4, by rw [stmts_flat h5, allReads_app h2]; simp [allReads, Control.Op.reads]⟩
  | .raise a r, g, k, n, ops, gs, h, hl => by
    simp only [Flow.flat] at h
    obtain ⟨x, h1, h⟩ := bind_ok.1 h
    cases h
    obtain ⟨g1, g2, rfl, h2, h3⟩ := length_app hl
    obtain ⟨e, rfl⟩ := length_one h2
    obtain ⟨r', h4, h5⟩ := flat_reads M h1 h3
    exact ⟨_, .raise h4, by rw [allReads_app h2]; simp only [Flow.flat, h5]; rfl⟩
  | .ifs c y m yes no r, g, k, n, ops, gs, h, hl => by
    simp only [Flow.flat] at h
    split at h
    · rename_i hy
      obtain ⟨b, h1, h⟩ := bind_ok.1 h
      obtain ⟨x, h2, h⟩ := bind_ok.1 h
      cases h
      obtain ⟨g1, g3, rfl, h3, h4⟩ := length_app hl
      obtain ⟨r', h5, h6⟩ := flat_reads M h2 h4
      match g1, h3 with
      | es :: e' :: g2, h3 =>
      obtain ⟨no', h9, h10⟩ := flat_reads M (gs := g2) h1 (by simpa using h3)
      exact ⟨_, .failsYes hy h9 h5, by rw [allReads_app h3]; simp only [Flow.flat, map_fails, hy, ite_true, h10, then_ok, h6]; rfl⟩
    · rename_i hy
      rw [Bool.not_eq_true] at hy
      split at h
      · rename_i hn
        obtain ⟨b, h1, h⟩ := bind_ok.1 h
        obtain ⟨x, h2, h⟩ := bind_ok.1 h
        cases h
        obtain ⟨g1, g3, rfl, h3, h4⟩ := length_app hl
        obtain ⟨r', h5, h6⟩ := flat_reads M h2 h4
        match g1, h3 with
        | es :: g2, h3 =>
        obtain ⟨g2, e, rfl, h7, h8⟩ := length_app (gs := g2) (as := b.1) (bs := [Control.Op.skip m]) (by simpa using h3)
        obtain ⟨e', rfl⟩ := length_one h8
        obtain ⟨yes', h9, h10⟩ := flat_reads M h1 h7
        refine ⟨_, .failsNo hy hn h9 h5, ?_⟩
        rw [allReads_app h3]
        simp only [Flow.flat, h9.fails, map_fails, hy, hn, Bool.false_eq_true, ite_false, ite_true, h10, then_ok, h6]
        have e2 : allReads M ([Control.Op.ask g c true] ++ (b.1 ++ [Control.Op.skip m])) (es :: (g2 ++ [e'])) =
            Control.Op.reads M es (.ask g c true) ++ (allReads M b.1 g2 ++ allReads M [Control.Op.skip m] [e']) := by
          rw [← allReads_app h7]; rfl
        rw [e2]; rfl
      · rename_i hn
        rw [Bool.not_eq_true] at hn
        obtain ⟨a, h0, h⟩ := bind_ok.1 h
        obtain ⟨b, h1, h⟩ := bind_ok.1 h
        obtain ⟨x, h2, h⟩ := bind_ok.1 h
        cases h
        obtain ⟨g1, g3, rfl, h3, h4⟩ := length_app hl
        obtain ⟨r', h5, h6⟩ := flat_reads M h2 h4
        match g1, h3 with
        | es :: g2, h3 =>
        obtain ⟨g1, g2, rfl, h7, h8⟩ := length_app (gs := g2) (as := a.1) (bs := b.1) (by simpa using h3)
        obtain ⟨yes', h9, h10⟩ := flat_reads M h0 h7
        obtain ⟨no', h11, h12⟩ := flat_reads M h1 h8
        refine ⟨_, .ifs hy hn h9 h11 h5, ?_⟩
        rw [allReads_app h3]
        simp only [Flow.flat, h9.fails, h11.fails, hy, hn, Bool.false_eq_true, ite_false, h10, then_ok, h12, h6]
        have e2 : allReads M (Control.Op.flag g k c :: (a.1 ++ b.1)) (es :: (g1 ++ g2)) = Control.Op.reads M es (.flag g k c) ++ (allReads M a.1 g1 ++ allReads M b.1 g2) := by
          rw [← allReads_app h7]; rfl
        rw [e2]; rfl
  | .guarded b h0 hd r, g, k, n, ops, gs, h, hl => by
    simp only [Flow.flat] at h
    split at h
    · rename_i hf
      obtain ⟨a, h1, h⟩ := bind_ok.1 h
      obtain ⟨x, h2, h⟩ := bind_ok.1 h
      cases h
      obtain ⟨g1, g3, rfl, h3, h4⟩ := length_app hl
      obtain ⟨r', h5, h6⟩ := flat_reads M h2 h4
      obtain ⟨g1, e, rfl, h7, h8⟩ := length_app h3
      obtain ⟨e', rfl⟩ := length_one h8
      obtain ⟨b', h9, h10⟩ := flat_reads M h1 h7
      refine ⟨_, .guarded hf h9 h5, ?_⟩
      rw [allReads_app h3, allReads_app h7]
      simp only [Flow.flat, map_fails, hf, ite_true, h10, then_ok, h6]; rfl
    · cases h

/-! ## The answer can be relied on -/

theorem guarded {b : Bool} {u : Unit} (h : (guard (b = true) : Option Unit) = some u) : b = true := by
  by_cases hb : b = true
  · exact hb
  · simp [guard, hb] at h

theorem assign_blankB {a : Assign} (h : a.blankB = true) : a.Blank := by
  simp only [Assign.blankB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, fun e he => (h2 e he).imp id fun h => ?_, h3, h4, h5⟩
  split at h
  · rename_i c; exact ⟨c, rfl, by simpa using h⟩
  · cases h

theorem dml_wholeB {t : Target} {d : Dml} (h : d.wholeB t = true) : d.Whole t := by
  cases d with
  | insert src => exact fun s hs => of_decide_eq_true (List.all_eq_true.1 h s hs)
  | update c sets => exact (of_decide_eq_true h : sets.length = t.cols.length)
  | merge _ _ cs =>
    intro c hc es he
    have := List.all_eq_true.1 h c hc
    rw [he] at this
    exact of_decide_eq_true this
  | _ => trivial

theorem command_writesB {t : Target} : ∀ {c : Command}, c.writesB t = true → c.Writes t := by
  intro c
  induction c with
  | gated f c ih => exact ih
  | dml u d =>
    intro h
    simp only [Command.writesB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, dml_wholeB h.2⟩
  | create n m _ q =>
    intro h
    simp only [Command.writesB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  | empty n m _ _ =>
    intro h
    simp only [Command.writesB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h
  | _ => intro h; cases h

theorem command_keepsB {t : Target} {c : Command} (h : c.keepsB t = true) : c.Keeps t := by
  unfold Command.keepsB at h
  unfold Command.Keeps
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1.1, h.1.2, h.2⟩
  · exact of_decide_eq_true h
  · cases h

theorem original_readiesB {before : KnownTables} {w : Original} {t : Target} (h : w.readiesB before t = true) : w.Readies before t := by
  simp only [Original.readiesB, Bool.and_eq_true] at h
  refine ⟨Target.sound_iff.1 h.1, ?_⟩
  have h := h.2
  cases w with
  | other c =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.elim (fun h => h.imp (fun h => ⟨h.1.1, by simpa using h.1.2, by simpa using h.2⟩) fun h => .inl (command_writesB h)) fun h =>
      .inr (.inr ⟨command_keepsB h.1, h.2.imp_right List.contains_iff_mem.1⟩)
  | _ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, by simpa using h.2⟩

theorem original_holdsB {w : Original} (h : w.holdsB = true) : w.Holds := by
  cases w <;> first | trivial | exact List.all_eq_true.1 h

theorem Stand.after_ok {tables : List Target} {p q : Stand} {e : ReadStmt} (h : p.after tables e = some q) :
    e.stmt.Goes p.place e.vars q.place.vars q.place.tables ∧ q.flags = p.flags ∧ q.made = p.made := by
  unfold Stand.after at h
  split at h
  · rename_i h1
    simp only [Bool.and_eq_true] at h1
    cases h
    refine ⟨⟨fun n t hn => ?_, original_holdsB h1.1.2, Original.knownB_ok h1.2, Original.keeps_ok (List.all_eq_true.2 fun v hv => (List.mem_filter.1 hv).2),
      fun t ht => original_readiesB (List.mem_filter.1 ht).2, fun n hn => (List.mem_append.1 hn).imp_right fun h => ?_⟩, rfl, rfl⟩
    rotate_left
    · have := List.mem_filter.1 h; exact ⟨this.1, by simpa using this.2⟩
    exact of_decide_eq_true (List.all_eq_true.1 h1.1.1 _ (typesOf_mem (vs := e.types) hn))
  · cases h

/-- 意味: 加えた変数の名前が、検査の使うとおりであること。 -/
structure Added.Names.Fine (N : Added.Names) : Prop where
  flag : ∀ i, N.flag (N.name i) = true
  inj : ∀ i j, N.name i = N.name j → i = j

variable {β : Type} {N : Added.Names} {tables : List Target}

theorem Added.Names.Fine.other (hN : N.Fine) {n : String} (h : N.flag n = false) (i : Nat) : n ≠ N.name i := fun e => by
  rw [e, hN.flag i] at h; cases h

theorem original_apartB {p q : Place} {made : List String} {w : Original} (hN : N.Fine) (h : w.apartB N made = true) (hf : q.flags = p.flags) (hq : q.made = made)
    (hm : ∀ n ∈ p.made, n ∈ made) : w.Apart N.name N.added p q := by
  refine ⟨fun i hi => hf ▸ hi, fun n hn => hq ▸ hm n hn, ?_⟩
  cases w with
  | set a =>
    intro n hn
    have := List.all_eq_true.1 h n hn
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at this
    refine ⟨hN.other this.1, fun hp => hq ▸ ?_⟩
    simp only [Added.Names.added, this.1, Bool.false_or] at hp
    rcases this.2 with h2 | h2
    · rw [h2] at hp; cases hp
    · simpa using h2
  | setIf => cases h
  | other c => intro n hn; simpa using List.all_eq_true.1 h n hn

theorem original_ungate {f : String} {e w : Original} (h : e.ungate f = some w) : e = w.under f := by
  unfold Original.ungate at h
  split at h
  · split at h <;> cases h; rename_i h; rw [h]; rfl
  · split at h <;> cases h; rename_i h; rw [h]; rfl
  · cases h

theorem ungate_free {f : String} {e w : Original} (h : e.ungate f = some w) : e.free = w := by
  unfold Original.ungate at h
  split at h
  · split at h <;> cases h; rfl
  · split at h <;> cases h; rfl
  · cases h

theorem original_staysB {p : Stand} {w : Original} (h : w.staysB p = true) : w.Stays p.place := by
  unfold Original.staysB at h
  unfold Original.Stays
  split at h
  · exact of_decide_eq_true h
  · exact of_decide_eq_true h
  · trivial
  · trivial
  · cases h

/-- 意味: 読んだ文 `e` を、関数の意味 `M` で読んだもの。 -/
def ReadStmt.entry (M : Meaning) (e : ReadStmt) : Meaning × VarTypes × Original := (M, e.vars, e.stmt)

/-- 意味: 文の並び `es` のそれぞれの意味 `Ms` を付けたもの。 -/
def entries (Ms : List Meaning) (es : List ReadStmt) : List (Meaning × VarTypes × Original) := List.zipWith ReadStmt.entry Ms es

abbrev AllOf (N : Added.Names) (α : Type) := Control.Op.All (readings α) N.name N.added

theorem partsRead_plain (a : α) (x : Meaning × ReadStmt) : ∀ es, partsRead false a (x :: es) = x.2.told x.1 a x.2.stmt :: partsRead false a es
  | [] => rfl
  | _ :: _ => rfl

theorem more_refl (τ : VarTypes) : τ.More τ := ⟨fun _ _ h => h, rfl⟩

theorem checkPlain_ok (hN : N.Fine) {a : α} : ∀ {es : List ReadStmt} {Ms : List Meaning} {p q : Stand}, checkPlain N tables p es = some q → Ms.length = es.length →
    AllOf N α p.place ((partsRead false a (Ms.zip es)).map (.run none)) (entries Ms es) q.place
  | [], Ms, p, q, h, _ => by cases h; cases Ms <;> exact .nil
  | e :: es, [], _, _, _, hl => by cases hl
  | e :: es, M :: Ms, p, q, h, hl => by
    simp only [checkPlain, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨m, h1, _, h2, h3⟩ := h
    obtain ⟨h4, h5, h6⟩ := Stand.after_ok h1
    have h8 := checkPlain_ok hN (a := a) h3 (by simpa using hl)
    rw [List.zip_cons_cons, partsRead_plain]
    refine Control.Op.All.cons (m := { m with made := e.stmt.targets ++ p.made : Stand }.place) (ws := [e.entry M]) (.plain (a := e.told M a e.stmt) rfl (more_refl _) h4 ?_) h8
    exact original_apartB hN (guarded h2) h5 rfl fun n hn => List.mem_append_right _ hn

theorem checkBlank_ok (hN : N.Fine) {e : ReadStmt} {p q : Stand} (h : checkBlank N tables p e = some q) :
    ∃ b, e.stmt = .set b ∧ Fresh N.added p.place b ∧ (∀ n ∈ b.tables, ∀ i, n ≠ N.name i) ∧ (Original.set b).Goes p.place e.vars q.place.vars q.place.tables ∧
      q.flags = p.flags ∧ q.made = b.tables ++ p.made := by
  unfold checkBlank at h
  split at h
  · rename_i b hb
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, h1, m, h2, h3⟩ := h
    cases h3
    have h1 := guarded h1
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h1
    obtain ⟨h4, h5, h6⟩ := Stand.after_ok h2
    rw [hb] at h4
    refine ⟨b, hb, ⟨assign_blankB h1.1, fun n hn => ?_⟩, fun n hn => hN.other (h1.2 n hn).1.2, h4, h5, rfl⟩
    have := h1.2 n hn
    exact ⟨by rw [Added.Names.added, this.1.1, Bool.or_true], fun h => by rw [show p.made.contains n = true from List.contains_iff_mem.2 h] at this; cases this.2⟩
  · cases h

theorem checkGated_ok (hN : N.Fine) {g : Nat} {e : ReadStmt} {p q : Stand} {M : Meaning} {a : α} (h : checkGated N tables g p e = some q) :
    Control.Op.For (readings α) N.name N.added p.place (.run (some g) (e.told M a (e.bare true))) [e.entry M] q.place := by
  simp only [checkGated, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨w, h1, _, h2, m, h3, _, h4, h5⟩ := h
  cases h5
  have h2 := guarded h2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  obtain ⟨h5, h6, h7⟩ := Stand.after_ok h3
  have e1 := original_ungate h1
  rw [show e.bare true = w from ungate_free h1, ReadStmt.entry, e1]
  rw [e1] at h5
  exact .gated (R := readings α) (a := e.told M a w) rfl (original_staysB h2.2) h2.1 (more_refl _) h5
    (original_apartB hN (guarded h4) h6 rfl fun n hn => List.mem_append_right _ hn)

theorem checkNullStmt_ok (hN : N.Fine) {g : Nat} {e : ReadStmt} {p q : Stand} {M : Meaning} {a : α} (h : checkBlank N tables p e = some q) :
    Control.Op.For (readings α) N.name N.added p.place (.run (some g) (e.told M a (e.bare true))) [e.entry M] q.place := by
  obtain ⟨b, h1, h2, h3, h4, h5, h6⟩ := checkBlank_ok hN h
  rw [show e.bare true = .set b by simp only [ReadStmt.bare, h1]; rfl, ReadStmt.entry, h1]
  refine .null (R := readings α) (a := e.told M a (.set b)) rfl rfl h2 (more_refl _) h4 ⟨fun i hi => (show i ∈ p.flags from h5 ▸ hi), fun n hn => ?_, fun n hn => ⟨h3 n hn, fun _ => ?_⟩⟩
  · show n ∈ q.made
    rw [h6]; exact List.mem_append_right _ hn
  · show n ∈ q.made
    rw [h6]; exact List.mem_append_left _ hn

theorem checkUnder_ok (hN : N.Fine) {g : Nat} {a : α} : ∀ {es : List ReadStmt} {Ms : List Meaning} {p q : Stand}, checkUnder N tables g p es = some q → Ms.length = es.length →
    AllOf N α p.place ((partsRead true a (Ms.zip es)).map (.run (some g))) (entries Ms es) q.place
  | [], Ms, p, q, h, _ => by simp only [checkUnder] at h; cases h; cases Ms <;> exact .nil
  | _ :: _, [], _, _, _, hl => by cases hl
  | _ :: _ :: _, [_], _, _, _, hl => by simp at hl
  | [e], M :: M' :: _, _, _, _, hl => by simp at hl
  | [e], [M], p, q, h, hl => by
    simp only [checkUnder] at h
    refine .cons (ws := [e.entry M]) (m := q.place) ?_ .nil
    cases h4 : checkBlank N tables p e with
    | some m => rw [h4] at h; cases h; exact checkNullStmt_ok hN h4
    | none => rw [h4] at h; exact checkGated_ok hN h
  | e :: e' :: es, M :: M' :: Ms, p, q, h, hl => by
    unfold checkUnder at h
    simp only [List.zip_cons_cons, partsRead, Bool.true_and]
    split at h
    · rename_i hd
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨m, h1, m', h2, h3⟩ := h
      have h5 := checkUnder_ok hN (a := a) h3 (by simpa using hl)
      have h8 := checkGated_ok hN (M := M') (a := a) h2
      obtain ⟨b, h9, h10, h11, h12, h13, h14⟩ := checkBlank_ok hN h1
      rw [ite_eq_left hd]
      refine .cons (ws := [e.entry M, e'.entry M']) (m := m'.place) ?_ h5
      rw [ReadStmt.entry, h9]
      exact .blank h10 h11 h12 (fun i hi => (show i ∈ p.flags from h13 ▸ hi)) (fun n hn => show n ∈ m.made by rw [h14]; exact List.mem_append_right _ hn) h8
    · rename_i hd
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨m, h1, h3⟩ := h
      have h5 := checkUnder_ok hN (a := a) (es := e' :: es) (Ms := M' :: Ms) h3 (by simpa using hl)
      rw [ite_eq_right hd]
      refine .cons (ws := [e.entry M]) (m := m.place) ?_ h5
      cases h4 : checkBlank N tables p e with
      | some m => rw [h4] at h1; cases h1; exact checkNullStmt_ok hN h4
      | none => rw [h4] at h1; exact checkGated_ok hN h1

theorem gate_bare {g : Option Nat} {p : Stand} {e : ReadStmt} {w : Original} (h : e.gate N g p = some w) : e.bare g.isSome = w := by
  unfold ReadStmt.gate at h
  cases g with
  | none => cases h; rfl
  | some g =>
    dsimp only at h
    split at h
    · exact ungate_free h
    · cases h

/-- 意味: 条件のために読んだ文の、条件の式は、検査が見た式である。 -/
theorem checkAim_read {g : Option Nat} {a : Aim} {p q : Stand} {e : ReadStmt} {w : Original} {x : Expr} (h : checkAim N tables g a p e = some (q, w, x))
    {M0 M : Meaning} {c : α} {n : Nat} {es : List (Meaning × ReadStmt)} (hn : es[n]? = some (M, e)) : condRead M0 g.isSome a n c es = e.told M c w x := by
  simp only [checkAim, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨w', h1, x', h2, m, h3, h4⟩ := h
  cases h4
  simp only [condRead, hn, gate_bare h1, h2, Option.getD_some]

theorem checkAssign_read {g : Option Nat} {n : String} {a : Aim} {p q : Stand} {e : ReadStmt} {b : Assign} {x : Expr} (h : checkAssign N tables g n a p e = some (q, b, x))
    {M0 M : Meaning} {c : α} {i : Nat} {es : List (Meaning × ReadStmt)} (hn : es[i]? = some (M, e)) : condRead M0 g.isSome a i c es = e.told M c (.set b) x := by
  simp only [checkAssign, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨q', w, c'⟩, h1, h2⟩ := h
  dsimp only at h2
  split at h2
  · split at h2
    · cases h2; exact checkAim_read h1 hn
    · cases h2
  · cases h2

theorem gate_ok {g : Option Nat} {p : Stand} {e : ReadStmt} {w : Original} (h : e.gate N g p = some w) : e.stmt = w.when (g.map N.name) ∧ Guards p.place g := by
  unfold ReadStmt.gate at h
  cases g with
  | none => cases h; exact ⟨rfl, nofun⟩
  | some g =>
    dsimp only at h
    split at h
    · rename_i hg; exact ⟨original_ungate h, fun i hi => by cases hi; exact hg⟩
    · cases h

theorem checkAim_ok {g : Option Nat} {a : Aim} {p q : Stand} {e : ReadStmt} {w : Original} {c : Expr} (h : checkAim N tables g a p e = some (q, w, c)) :
    e.stmt = w.when (g.map N.name) ∧ Guards p.place g ∧ w.aimed a = some c ∧ (w.when (g.map N.name)).Goes p.place e.vars q.place.vars q.place.tables ∧
      q.flags = p.flags ∧ q.made = p.made := by
  simp only [checkAim, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨w', h1, c', h2, m, h3, h4⟩ := h
  cases h4
  obtain ⟨h4, h5⟩ := gate_ok h1
  obtain ⟨h6, h7⟩ := Stand.after_ok h3
  exact ⟨h4, h5, h2, h4 ▸ h6, h7⟩

theorem checkAssign_ok {g : Option Nat} {n : String} {a : Aim} {p q : Stand} {e : ReadStmt} {b : Assign} {c : Expr} (h : checkAssign N tables g n a p e = some (q, b, c)) :
    b.tables = [n] ∧ e.stmt = (Original.set b).when (g.map N.name) ∧ Guards p.place g ∧ (Original.set b).aimed a = some c ∧
      ((Original.set b).when (g.map N.name)).Goes p.place e.vars q.place.vars q.place.tables ∧ q.flags = p.flags ∧ q.made = p.made := by
  simp only [checkAssign, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨q', w, c'⟩, h1, h2⟩ := h
  dsimp only at h2
  split at h2
  · split at h2
    · rename_i h3; cases h2; exact ⟨h3, checkAim_ok h1⟩
    · cases h2
  · cases h2

theorem checkNull_ok {n : String} {p q : Stand} {e : ReadStmt} (h : checkNull tables n p e = some q) :
    ∃ d, e.stmt = .set d ∧ d.Blank ∧ d.tables = [n] ∧ (Original.set d).Goes p.place e.vars q.place.vars q.place.tables ∧ q.flags = p.flags ∧ q.made = p.made := by
  unfold checkNull at h
  split at h
  · rename_i d hd
    split at h
    · rename_i h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨h2, h3⟩ := Stand.after_ok h
      exact ⟨d, hd, assign_blankB h1.1, h1.2, hd ▸ h2, h3⟩
    · cases h
  · cases h

theorem checkFlag_ok {g : Option Nat} {k : Nat} {c : α} {p q : Stand} {es : List ReadStmt} {Ms : List Meaning} (h : checkFlag N tables g k p es = some q) (hl : Ms.length = es.length)
    (hT : ∀ M ∈ Ms, Truths M) (M0 : Meaning) :
    Control.Op.For (readings α) N.name N.added p.place (.flag g k (condRead M0 g.isSome .flag (if g.isSome then 1 else 0) c (Ms.zip es))) (entries Ms es) q.place := by
  simp only [checkFlag, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, h1, m, h2, h3⟩ := h
  cases h3
  have h1 := guarded h1
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h1
  have marks : ∀ {l : List Nat}, l = p.flags → ∀ i ∈ (k :: (k + 1) :: p.flags), i ∈ p.flags ∨ i = k ∨ i = k + 1 := fun _ i hi => by
    simp only [List.mem_cons] at hi; rcases hi with h | h | h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact .inl h
  unfold checkPair at h2
  split at h2
  · rename_i a b
    match Ms, hl with
    | [M1, M2], _ =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h2
    obtain ⟨_, h3, ⟨m1, x1, c1⟩, h4, ⟨m2, x2, c2⟩, h5, h6⟩ := h2
    cases h6
    obtain ⟨a1, a2, -, a3, a4, a5, a6⟩ := checkAssign_ok h4
    obtain ⟨b1, b2, -, b3, b4, b5, b6⟩ := checkAssign_ok h5
    rw [show condRead M0 _ .flag _ c _ = a.told M1 c (.set x1) c1 from checkAssign_read h4 rfl]
    simp only [entries, List.zipWith_cons_cons, List.zipWith_nil_left, ReadStmt.entry, a2, b2]
    exact .flag (R := readings α) (c := a.told M1 c (.set x1) c1) (m := m1.place) rfl a3 a1 (hT M1 (by simp)) (more_refl _) a4 b3 b1 (hT _ (by simp)) (of_decide_eq_true (guarded h3)) b4 h1.1 h1.2 (marks rfl)
      fun n hn => show n ∈ m2.made by rw [b6, a6]; exact hn
  · rename_i g d a d' b
    match Ms, hl with
    | [M1, M2, M3, M4], _ =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h2
    obtain ⟨_, h3, m1, h4, ⟨m2, x1, c1⟩, h5, m3, h6, ⟨m4, x2, c2⟩, h7, h8⟩ := h2
    cases h8
    obtain ⟨y1, d1, d2, d3, d4, d5, d6⟩ := checkNull_ok h4
    obtain ⟨a1, a2, a0, a3, a4, a5, a6⟩ := checkAssign_ok h5
    obtain ⟨y2, e1, e2, e3, e4, e5, e6⟩ := checkNull_ok h6
    obtain ⟨b1, b2, -, b3, b4, b5, b6⟩ := checkAssign_ok h7
    rw [show condRead M0 _ .flag _ c _ = a.told M2 c (.set x1) c1 from checkAssign_read h5 rfl]
    simp only [entries, List.zipWith_cons_cons, List.zipWith_nil_left, ReadStmt.entry, a2, b2, d1, e1]
    exact .flagIf (R := readings α) (c := a.told M2 c (.set x1) c1) (m1 := m1.place) (m2 := m2.place) (m3 := m3.place) rfl (show g ∈ p.flags from d5 ▸ a0 g rfl) d2 d3 d4 a3 a1 (hT M2 (by simp)) (more_refl _) a4
      e2 e3 e4 b3 b1 (hT _ (by simp)) (of_decide_eq_true (guarded h3)) b4 h1.1 h1.2 (marks rfl) fun n hn => show n ∈ m4.made by rw [b6, e6, a6, d6]; exact hn
  · cases h2

theorem checkOp_ok (hN : N.Fine) (M0 : Meaning) {op : Control.Op α} {es : List ReadStmt} {Ms : List Meaning} {p q : Stand} (h : checkOp N tables p es op = some q) (hl : Ms.length = es.length)
    (hT : ∀ M ∈ Ms, Truths M) : AllOf N α p.place (op.reads M0 (Ms.zip es)) (entries Ms es) q.place := by
  cases op with
  | run g a =>
    cases g with
    | none => exact checkPlain_ok hN h hl
    | some g => exact checkUnder_ok hN h hl
  | skip a =>
    simp only [checkOp] at h
    split at h
    · rename_i he
      cases h; cases List.isEmpty_iff.1 he
      cases List.length_eq_zero_iff.1 hl
      exact .cons (ws := []) .skip .nil
    · cases h
  | ask g c want =>
    simp only [checkOp] at h
    split at h
    · rename_i e
      match Ms, hl with
      | [M], _ =>
      obtain ⟨⟨q', w, x⟩, h1, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨h2, h3, h4, h5, h6, h7⟩ := checkAim_ok h1
      simp only [Control.Op.reads, checkAim_read h1 (M0 := M0) (M := M) (c := c) (n := 0) (es := [M].zip [e]) rfl]
      simp only [entries, List.zipWith_cons_cons, List.zipWith_nil_left, ReadStmt.entry, h2]
      exact .cons (ws := [(M, e.vars, w.when (g.map N.name))]) (.ask (R := readings α) (c := e.told M c w x) rfl h4 (hT M (by simp)) h3 (more_refl _) h5 (fun i hi => show i ∈ p.flags from h6 ▸ hi) fun n hn => show n ∈ q'.made from h7 ▸ hn) .nil
    · cases h
  | raise g a =>
    simp only [checkOp] at h
    split at h
    · rename_i e
      match Ms, hl with
      | [M], _ =>
      obtain ⟨⟨q', w, x⟩, h1, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨h2, h3, h4, h5, h6, h7⟩ := checkAim_ok h1
      simp only [Control.Op.reads]
      simp only [entries, List.zipWith_cons_cons, List.zipWith_nil_left, ReadStmt.entry, h2]
      exact .cons (ws := [(M, e.vars, w.when (g.map N.name))]) (.raise (R := readings α) h4 (hT _ (by simp)) h3 h5 (fun i hi => show i ∈ p.flags from h6 ▸ hi) fun n hn => show n ∈ q'.made from h7 ▸ hn) .nil
    · cases h
  | flag g k c =>
    have := Control.Op.All.cons (checkFlag_ok (c := c) h hl hT M0) (.nil (R := readings α))
    rwa [List.append_nil] at this

/-- 意味: 要素ごとに読んだ文 `gs` のそれぞれに、文の順に、関数の意味 `Ms` を付けたもの。 -/
def withMeanings : List Meaning → List (List ReadStmt) → List (List (Meaning × ReadStmt))
  | _, [] => []
  | Ms, es :: gs => (Ms.take es.length).zip es :: withMeanings (Ms.drop es.length) gs

theorem withMeanings_length : ∀ {gs : List (List ReadStmt)} {Ms : List Meaning}, (withMeanings Ms gs).length = gs.length
  | [], _ => rfl
  | _ :: _, _ => congrArg (· + 1) withMeanings_length

theorem all_app {R : Parts β} {name : Nat → String} {P : String → Bool} {p m q : Place} {xs ys : List (Control.Op β)} {ws us : List (Meaning × VarTypes × Original)}
    (h : Control.Op.All R name P p xs ws m) (h2 : Control.Op.All R name P m ys us q) : Control.Op.All R name P p (xs ++ ys) (ws ++ us) q := by
  induction h with
  | nil => exact h2
  | cons h _ ih => rw [List.append_assoc]; exact .cons h (ih h2)

/-- **The check can be relied on.**

題名: 検査の通った並びの文を、そのために読んだ文に置き換えた並びは、`written_permits` の仮定のとおりである

変数:
* `N` — 並びのために加えた変数の名前
* `tables` — 行の型が合うと分かれば役に立つテーブル
* `ops` — 並び
* `gs` — 並びの要素ごとに、読んだ文
* `Ms` — 文ごとの、関数の意味
* `M0` — 読まない部分に付ける、関数の意味
* `p` — 始まりに分かっていること
* `q` — 終わりに分かっていること -/
theorem checkOps_ok (hN : N.Fine) (M0 : Meaning) : ∀ {ops : List (Control.Op α)} {gs : List (List ReadStmt)} {Ms : List Meaning} {p q : Stand}, checkOps N tables p ops gs = some q →
    Ms.length = gs.flatten.length → (∀ M ∈ Ms, Truths M) → AllOf N α p.place (allReads M0 ops (withMeanings Ms gs)) (entries Ms gs.flatten) q.place
  | [], [], Ms, p, q, h, _, _ => by cases h; cases Ms <;> exact .nil
  | [], _ :: _, _, _, _, h, _, _ => by cases h
  | _ :: _, [], _, _, _, h, _, _ => by cases h
  | op :: ops, es :: gs, Ms, p, q, h, hl, hT => by
    obtain ⟨m, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    rw [List.flatten_cons, List.length_append] at hl
    have l1 : (Ms.take es.length).length = es.length := by simp; omega
    have h4 := checkOp_ok hN M0 h1 l1 fun M h => hT M (List.mem_of_mem_take h)
    have h6 := checkOps_ok hN M0 h2 (Ms := Ms.drop es.length) (by rw [List.length_drop]; omega) fun M h => hT M (List.mem_of_mem_drop h)
    have e : entries Ms (es :: gs).flatten = entries (Ms.take es.length) es ++ entries (Ms.drop es.length) gs.flatten := by
      conv => lhs; rw [← List.take_append_drop es.length Ms, List.flatten_cons]
      exact List.zipWith_append l1
    rw [e]; exact all_app h4 h6

theorem checkOps_length : ∀ {ops : List (Control.Op α)} {gs : List (List ReadStmt)} {p q : Stand}, checkOps N tables p ops gs = some q → gs.length = ops.length
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | _ :: _, _ :: _, _, _, h => by obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h; exact congrArg (· + 1) (checkOps_length h)

/-! ## The jobs of a script -/

/-- 意味: スクリプトの並び `rs` を、順に実行した結果が、`o` でありうること。失敗すれば、そこで終わる。 -/
def endsAll {σ : Type} (W : World α σ) : List (Flow α) → σ → Out σ → Prop
  | [], s => fun o => o = .on s
  | r :: rs, s => Control.andThen (r.Ends W s) (endsAll W rs)

/-- **What the jobs can do, the statements written for them can do.** `P`: the names that only the list uses. `start`: what is known of the tables before the first job.

意味: 文と条件がすること `W` が、読んだものの結果であり、`P` の名前のテーブルが前に無く、テーブルについて `start` の言うとおり（`KnownTables.Hold`）なら、スクリプトの並び `rs` が成功して終わる結果は、
読んだ文の並び `ws` でも許され、`rs` が失敗しうるなら、`ws` も失敗しうること。成功した後の状態の違いは、`State.More` のとおりである。どちらでも、文と条件のそれぞれの始まる前に、
`G` の許す行が消えていてよい。`ws` が値を入れる変数の値は、`G` の許す行ではない（`SteadyValues`）。 -/
def JobsPermit (P : String → Bool) (start : KnownTables) (rs : List (Flow (Reading α))) (ws : List (Meaning × VarTypes × Original)) : Prop :=
  ∀ (E : String → Option Bool) (S : Meaning → Tables) (G : Meaning → String → List Core.Value → Prop) (W : World (Reading α) State) (s : State), (readings α).Does E S G W →
    SteadyValues G ws → (∀ M n r, P n = true → ¬ S M n r) →
    (∀ n, P n = true → s.lookup n = none) → start.Hold E S s →
    (∀ t, endsAll W rs s (.on t) → ∃ t', Original.Wears E S G s ws (t', none) ∧ t.More P E S t') ∧
      ∀ t, endsAll W rs s (.fail t) → ∃ t' e, Original.Wears E S G s ws (t', some e)

/-- 意味: ジョブごとの、並びと、その要素ごとに読んだ文。 -/
abbrev ReadJob (α : Type) := List (Control.Op α) × List (List ReadStmt)

/-- **The scripts of the jobs, with the statements that were read for each of their parts.**

意味: ジョブのスクリプト `ps` と、ジョブごとに読んだ文 `js`（文の順に、関数の意味 `Ms` を付ける）から決まる、文と条件を、そのために読んだものに置き換えたスクリプトが、順に `rs` であること（`Control.Flow.Reads`）。 -/
def JobsRead (M0 : Meaning) : List Meaning → List (Flow α) → List (ReadJob α) → List (Flow (Reading α)) → Prop
  | _, [], [], rs => rs = []
  | Ms, p :: ps, x :: js, rs => ∃ r rs', rs = r :: rs' ∧ p.Reads M0 false (withMeanings (Ms.take x.2.flatten.length) x.2) r ∧ JobsRead M0 (Ms.drop x.2.flatten.length) ps js rs'
  | _, _, _, _ => False

/-- 意味: ジョブを順に確かめる。`names` は、ジョブごとの、加えた変数の名前。ジョブの始まりには、変数も、条件の変数も無い。 -/
def checkJobs (names : Nat → Added.Names) (tables : List Target) : Nat → Stand → List (ReadJob α) → Bool
  | _, _, [] => true
  | j, p, x :: js => (p.made.all fun n => !(names j).flag n) &&
      match checkOps (names j) tables { p with flags := [], vars := [] } x.1 x.2 with
      | some q => checkJobs names tables (j + 1) q js
      | none => false

/-- 意味: 分岐の無いスクリプトの並びであること。条件の付いた文も、条件も、RAISE も無く、実行しない部分のために読んだものも無い。`gs` は、並びの要素ごとに、書いたか、読んだもの。 -/
def straight {β : Type} : List (Control.Op α) → List (List β) → Bool
  | [], [] => true
  | .run none _ :: ops, _ :: gs => straight ops gs
  | .skip _ :: ops, es :: gs => es.isEmpty && straight ops gs
  | _, _ => false

/-- 意味: ジョブが読んだ文の全体。 -/
def stmtsOf (js : List (ReadJob α)) : List ReadStmt := js.flatMap fun x => x.2.flatten

theorem entries_short {fs : List ReadStmt} : ∀ {es : List ReadStmt} {Ms : List Meaning}, Ms.length ≤ es.length → entries Ms (es ++ fs) = entries Ms es
  | _, [], _ => rfl
  | [], _ :: _, h => by simp at h
  | e :: es, M :: Ms, h => by
    show ReadStmt.entry M e :: entries Ms (es ++ fs) = ReadStmt.entry M e :: entries Ms es
    rw [entries_short (by simpa using h)]

theorem entries_app {es fs : List ReadStmt} {Ms : List Meaning} : entries Ms (es ++ fs) = entries (Ms.take es.length) es ++ entries (Ms.drop es.length) fs := by
  by_cases h : es.length ≤ Ms.length
  · conv => lhs; rw [← List.take_append_drop es.length Ms]
    exact List.zipWith_append (by simp; omega)
  · have h : Ms.length ≤ es.length := by omega
    rw [List.take_of_length_le h, List.drop_eq_nil_of_le h]
    rw [entries_short h]; exact (List.append_nil _).symm

theorem place_next {name name' : Nat → String} {P : String → Bool} {E : String → Option Bool} {S : Meaning → Tables} {p : Stand} {s s' : State} {f : Flags}
    (h : p.place.Now name P E S s s' f) (hF : ∀ i, P (name' i) = true) (hm : ∀ i, name' i ∉ p.made) :
    Place.Now name' P E S { p with flags := [], vars := [] : Stand }.place s s' fun _ => false :=
  ⟨h.more, fun i => h.fresh _ (hF i) (hm i), h.fresh, nofun, .empty fun _ => rfl, h.ready⟩

theorem checkJobs_ok {names : Nat → Added.Names} (hN : ∀ j, (names j).Fine) {P : String → Bool} (hA : ∀ j, (names j).added = P) (M0 : Meaning) {tables : List Target} :
    ∀ {js : List (ReadJob α)} {j : Nat} {p : Stand} {ps : List (Flow α)} {Ms : List Meaning}, checkJobs names tables j p js = true →
      Core.Each (fun p x => ∃ n, p.flat none 0 = .ok (x.1, n)) ps js → Ms.length = (stmtsOf js).length → (∀ M ∈ Ms, Truths M) →
      ∃ rs, JobsRead M0 Ms ps js rs ∧
        ∀ {name : Nat → String} {E : String → Option Bool} {S : Meaning → Tables} {G : Meaning → String → List Core.Value → Prop} {W : World (Reading α) State} {s s' : State} {f : Flags}, (readings α).Does E S G W →
          SteadyValues G (entries Ms (stmtsOf js)) → (∀ M n r, P n = true → ¬ S M n r) → p.place.Now name P E S s s' f →
          (∀ t, endsAll W rs s (.on t) → ∃ t', Original.Wears E S G s' (entries Ms (stmtsOf js)) (t', none) ∧ t.More P E S t') ∧
            ∀ t, endsAll W rs s (.fail t) → ∃ t' e, Original.Wears E S G s' (entries Ms (stmtsOf js)) (t', some e)
  | [], j, p, ps, Ms, _, hp, _, _ => by
    cases ps with
    | cons => exact hp.elim
    | nil =>
      refine ⟨[], rfl, fun _ _ _ hi => ⟨fun t h => ?_, fun t h => nomatch h⟩⟩
      cases h
      exact ⟨_, by cases Ms <;> exact .done, hi.more⟩
  | x :: js, j, p, ps, Ms, h, hp, hl, hT => by
    cases ps with
    | nil => exact hp.elim
    | cons p0 ps =>
      obtain ⟨⟨n, h0⟩, hp⟩ := hp
      simp only [checkJobs, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
      obtain ⟨hm, h⟩ := h
      split at h
      · rename_i q hq
        have e0 : stmtsOf (x :: js) = x.2.flatten ++ stmtsOf js := rfl
        rw [e0, List.length_append] at hl
        have l1 : (Ms.take x.2.flatten.length).length = x.2.flatten.length := by rw [List.length_take]; omega
        have a2 := checkOps_ok (hN j) M0 hq l1 fun M h => hT M (List.mem_of_mem_take h)
        obtain ⟨r, a3, a4⟩ := flat_reads M0 h0 (withMeanings_length.trans (checkOps_length hq))
        obtain ⟨rs, b1, b2⟩ := checkJobs_ok hN hA M0 h hp (Ms := Ms.drop x.2.flatten.length) (by rw [List.length_drop]; omega) fun M h => hT M (List.mem_of_mem_drop h)
        have hF : ∀ i, P ((names j).name i) = true := fun i => by rw [← hA j, Added.Names.added, (hN j).flag i]; rfl
        refine ⟨r :: rs, ⟨r, rs, rfl, a3, b1⟩, fun {name E S G W s s' f} hR hv hP hi => ?_⟩
        have hi := place_next hi hF fun i hn => by have := hm _ hn; rw [(hN j).flag i] at this; cases this
        unfold AllOf at a2; rw [hA j] at a2
        obtain ⟨c1, c2⟩ := Control.flat_permits (W := W) a4 s fun _ => false
        rw [e0, entries_app] at hv ⊢
        rw [SteadyValues, List.map_append] at hv
        have v0 : Place.vars (Stand.place { p with flags := [], vars := [] }) |>.Steady G := fun _ _ h => by cases h
        have v1 : SteadyValues G _ := fun w hw => hv w (List.mem_append_left _ hw)
        have v2 : SteadyValues G _ := fun w hw => hv w (List.mem_append_right _ hw)
        refine ⟨fun t ht => ?_, fun t ht => ?_⟩
        · obtain ⟨u, h1, h2⟩ := Control.andThen_on ht
          obtain ⟨f', h1⟩ := c1 u h1
          obtain ⟨u', d1, d2⟩ := a2.ok hP hF hR (hN j).inj v0 v1 hi h1
          obtain ⟨t', d3, d4⟩ := (b2 hR v2 hP d2).1 t h2
          exact ⟨t', wears_app d1 d3, d4⟩
        · rcases ht with ⟨u, e, h1⟩ | ⟨u, h1, h2⟩
          · obtain ⟨t', e, d1⟩ := a2.ok hP hF hR (hN j).inj v0 v1 hi (c2 ⟨u, h1⟩)
            exact ⟨t', e, wears_stop d1⟩
          · obtain ⟨f', h1⟩ := c1 u h1
            obtain ⟨u', d1, d2⟩ := a2.ok hP hF hR (hN j).inj v0 v1 hi h1
            obtain ⟨t', e, d3⟩ := (b2 hR v2 hP d2).2 t h2
            exact ⟨t', e, wears_app d1 d3⟩
      · cases h

/-- **What the scripts of the jobs become is determined.**

題名: ジョブのスクリプトと、読んだ文と、その関数の意味から、文と条件を、そのために読んだものに置き換えたスクリプトの並びは、1 つに決まる

変数:
* `M0` — 読まない部分に付ける、関数の意味
* `ps` — ジョブごとのスクリプト
* `js` — ジョブごとの、並びと、読んだ文
* `Ms` — 文ごとの、関数の意味 -/
theorem jobsRead_unique {M0 : Meaning} : ∀ {ps : List (Flow α)} {js : List (ReadJob α)} {Ms : List Meaning} {rs rs' : List (Flow (Reading α))},
    JobsRead M0 Ms ps js rs → JobsRead M0 Ms ps js rs' → rs = rs'
  | [], [], _, _, _, h, h' => h.trans h'.symm
  | _ :: _, _ :: _, _, _, _, ⟨_, _, e, h1, h2⟩, ⟨_, _, e', h1', h2'⟩ => by rw [e, e', h1.unique h1', jobsRead_unique h2 h2']
  | [], _ :: _, _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, _, h, _ => h.elim

/-! ### Without a branch the list is the script -/

/-- 意味: 分岐の無い並びの結果 `o` で、読んだ文が、同じ状態で終わりうること。 -/
def Same (E : String → Option Bool) (S : Meaning → Tables) (G : Meaning → String → List Core.Value → Prop) (s : State) (ws : List (Meaning × VarTypes × Original)) : Option (State × Flags) → Prop
  | some (t, _) => Original.Wears E S G s ws (t, none)
  | none => ∃ t e, Original.Wears E S G s ws (t, some e)

variable {E : String → Option Bool} {S : Meaning → Tables} {G : Meaning → String → List Core.Value → Prop} {W : World (Reading α) State}

theorem same_app {s : State} {ws us : List (Meaning × VarTypes × Original)} {R : Option (State × Flags) → Prop} {Q : State × Flags → Option (State × Flags) → Prop}
    (h1 : ∀ o, R o → Same E S G s ws o) (h2 : ∀ x o, Q x o → Same E S G x.1 us o) {o} (h : Control.follow R Q o) : Same E S G s (ws ++ us) o := by
  rcases h with ⟨rfl, h⟩ | ⟨x, h, h3⟩
  · obtain ⟨t, e, h⟩ := h1 _ h; exact ⟨t, e, wears_stop h⟩
  · have h4 := h2 _ _ h3
    cases o with
    | none => obtain ⟨t, e, h4⟩ := h4; exact ⟨t, e, wears_app (h1 _ h) h4⟩
    | some => exact wears_app (h1 _ h) h4

theorem straight_stmts (a : α) (k : List (Control.Op (Reading α))) (us : List (Meaning × VarTypes × Original)) : ∀ (es : List ReadStmt) (Ms : List Meaning), Ms.length = es.length →
      ∀ {E S G} {W : World (Reading α) State}, (readings α).Does E S G W → (∀ x o, Control.Op.Run W k x o → Same E S G x.1 us o) →
        ∀ x o, Control.Op.Run W ((partsRead false a (Ms.zip es)).map (.run none) ++ k) x o → Same E S G x.1 (entries Ms es ++ us) o
  | [], Ms, _ => fun _ hk => by cases Ms <;> exact hk
  | e :: es, [], hl => by cases hl
  | e :: es, M :: Ms, hl => by
    have one : (e.told M a e.stmt : Reading α).on = true := rfl
    intro hR hk x o h
    rw [List.zip_cons_cons, partsRead_plain] at h
    refine same_app (ws := [e.entry M]) (fun o ho => ?_) (straight_stmts a k us es Ms (by simpa using hl) hR hk) h
    simp only [Control.Op.Ends, Control.opened] at ho
    obtain ⟨t, ⟨y, h3, rfl⟩, rfl⟩ := ho
    cases y with
    | on t => obtain ⟨u, h4, h5⟩ := hR.on _ _ _ one h3; exact .next h4 h5 .done
    | fail t => obtain ⟨u, d, h4, h5⟩ := hR.fail _ _ _ one h3; exact ⟨u, d, .stop h4 h5⟩

theorem straight_length {β : Type} : ∀ {ops : List (Control.Op α)} {gs : List (List β)}, straight ops gs = true → gs.length = ops.length
  | [], [], _ => rfl
  | .run none _ :: _, _ :: _, h => congrArg (· + 1) (straight_length h)
  | .skip _ :: _, _ :: _, h => congrArg (· + 1) (straight_length (Bool.and_eq_true_iff.1 h).2)
  | [], _ :: _, h => by cases h
  | .run none _ :: _, [], h => by cases h
  | .run (some _) _ :: _, _, h => by cases h
  | .skip _ :: _, [], h => by cases h
  | .ask .. :: _, _, h => by cases h
  | .raise .. :: _, _, h => by cases h
  | .flag .. :: _, _, h => by cases h

theorem straight_ok (M0 : Meaning) : ∀ {ops : List (Control.Op α)} {gs : List (List ReadStmt)} {Ms : List Meaning}, straight ops gs = true → Ms.length = gs.flatten.length →
    ∀ {E S G} {W : World (Reading α) State}, (readings α).Does E S G W → ∀ x o, Control.Op.Run W (allReads M0 ops (withMeanings Ms gs)) x o → Same E S G x.1 (entries Ms gs.flatten) o
  | [], [], Ms, _, _ => fun _ x o h => by cases h; cases Ms <;> exact .done
  | [], _ :: _, _, h, _ => by cases h
  | .run none a :: ops, es :: gs, Ms, h, hl => by
    rw [List.flatten_cons, List.length_append] at hl
    intro hR x o h'
    have h2 := straight_ok M0 (ops := ops) (gs := gs) (Ms := Ms.drop es.length) h (by rw [List.length_drop]; omega) hR
    rw [List.flatten_cons, entries_app]
    exact straight_stmts a _ (entries (Ms.drop es.length) gs.flatten) es (Ms.take es.length) (by rw [List.length_take]; omega) hR h2 x o h'
  | .skip a :: ops, es :: gs, Ms, h, hl => by
    obtain ⟨h0, h⟩ := Bool.and_eq_true_iff.1 h
    cases List.isEmpty_iff.1 h0
    intro hR x o h'
    have h2 := straight_ok M0 (ops := ops) (gs := gs) (Ms := Ms) h hl hR
    rcases h' with ⟨_, h'⟩ | ⟨y, h', h3⟩
    · cases h'
    · cases h'; exact h2 _ _ h3
  | .run none _ :: _, [], _, h, _ => by cases h
  | .run (some _) _ :: _, _, _, h, _ => by cases h
  | .skip _ :: _, [], _, h, _ => by cases h
  | .ask .. :: _, _, _, h, _ => by cases h
  | .raise .. :: _, _, _, h, _ => by cases h
  | .flag .. :: _, _, _, h, _ => by cases h

theorem straightJobs_ok (M0 : Meaning) : ∀ {js : List (ReadJob α)} {ps : List (Flow α)} {Ms : List Meaning}, (js.all fun x => straight x.1 x.2) = true →
    Core.Each (fun p x => ∃ n, p.flat none 0 = .ok (x.1, n)) ps js → Ms.length = (stmtsOf js).length →
    ∃ rs, JobsRead M0 Ms ps js rs ∧ ∀ {E S G} {W : World (Reading α) State} {s : State}, (readings α).Does E S G W →
      (∀ t, endsAll W rs s (.on t) → Original.Wears E S G s (entries Ms (stmtsOf js)) (t, none)) ∧
        ∀ t, endsAll W rs s (.fail t) → ∃ t' e, Original.Wears E S G s (entries Ms (stmtsOf js)) (t', some e)
  | [], ps, Ms, _, hp, _ => by
    cases ps with
    | cons => exact hp.elim
    | nil => exact ⟨[], rfl, fun _ => ⟨fun t h => (by cases h; cases Ms <;> exact .done), fun t h => nomatch h⟩⟩
  | x :: js, ps, Ms, h, hp, hl => by
    cases ps with
    | nil => exact hp.elim
    | cons p0 ps =>
      obtain ⟨⟨n, h0⟩, hp⟩ := hp
      obtain ⟨h1, h⟩ := Bool.and_eq_true_iff.1 (List.all_cons ▸ h)
      have e0 : stmtsOf (x :: js) = x.2.flatten ++ stmtsOf js := rfl
      rw [e0, List.length_append] at hl
      have a2 := fun {E S G W} => @straight_ok _ M0 _ _ (Ms.take x.2.flatten.length) h1 (by rw [List.length_take]; omega) E S G W
      obtain ⟨r, a3, a4⟩ := flat_reads M0 h0 (withMeanings_length.trans (straight_length h1))
      obtain ⟨rs, b1, b2⟩ := straightJobs_ok M0 h hp (Ms := Ms.drop x.2.flatten.length) (by rw [List.length_drop]; omega)
      refine ⟨r :: rs, ⟨r, rs, rfl, a3, b1⟩, fun {E S G W s} hR => ?_⟩
      obtain ⟨c1, c2⟩ := Control.flat_permits (W := W) a4 s fun _ => false
      rw [e0, entries_app]
      refine ⟨fun t ht => ?_, fun t ht => ?_⟩
      · obtain ⟨u, h1, h2⟩ := Control.andThen_on ht
        obtain ⟨f', h1⟩ := c1 u h1
        exact wears_app (a2 hR _ _ h1) ((b2 hR).1 t h2)
      · rcases ht with ⟨u, e, h1⟩ | ⟨u, h1, h2⟩
        · obtain ⟨t', e, d1⟩ := a2 hR _ _ (c2 ⟨u, h1⟩)
          exact ⟨t', e, wears_stop d1⟩
        · obtain ⟨f', h1⟩ := c1 u h1
          obtain ⟨t', e, d3⟩ := (b2 hR).2 t h2
          exact ⟨t', e, wears_app (a2 hR _ _ h1) d3⟩

/-! ### Both -/

/-- **The check of the jobs can be relied on.**

題名: 分岐が無いか、検査の通ったジョブの並びについては、文と条件を、そのために読んだものに置き換えたスクリプトに許されることは、読んだ文の並びでも許される

変数:
* `names` — ジョブごとの、加えた変数の名前
* `P` — 加えた変数の名前であること
* `M0` — 読まない部分に付ける、関数の意味
* `tables` — 行の型が合うと分かれば役に立つテーブル
* `start` — 最初のジョブの前に、テーブルについて分かっていること
* `js` — ジョブごとの、並びと、読んだ文
* `ps` — ジョブごとのスクリプト
* `Ms` — 文ごとの、関数の意味 -/
theorem jobs_permit {names : Nat → Added.Names} (hN : ∀ j, (names j).Fine) {P : String → Bool} (hA : ∀ j, (names j).added = P) (M0 : Meaning) {tables : List Target} {start : KnownTables}
    {js : List (ReadJob α)} {ps : List (Flow α)} {Ms : List Meaning} (h : (js.all fun x => straight x.1 x.2) = true ∨ checkJobs names tables 0 { tables := start } js = true)
    (hp : Core.Each (fun p x => ∃ n, p.flat none 0 = .ok (x.1, n)) ps js) (hl : Ms.length = (stmtsOf js).length) (hT : ∀ M ∈ Ms, Truths M) :
    ∃ rs, JobsRead M0 Ms ps js rs ∧ JobsPermit P start rs (entries Ms (stmtsOf js)) := by
  rcases h with h | h
  · obtain ⟨rs, h1, h2⟩ := straightJobs_ok M0 h hp hl
    exact ⟨rs, h1, fun E S G W s hR _ _ _ _ => ⟨fun t ht => ⟨t, (h2 hR).1 t ht, fun _ => .inl rfl⟩, (h2 hR).2⟩⟩
  · obtain ⟨rs, h1, h2⟩ := checkJobs_ok hN hA M0 h hp hl hT
    refine ⟨rs, h1, fun E S G W s hR hv hP hs ht => h2 (name := (names 0).name) (f := fun _ => false) hR hv hP ⟨fun _ => .inl rfl, fun i => hs _ ?_, fun n hn _ => hs n hn, nofun, .empty fun _ => rfl, ht⟩⟩
    rw [← hA 0, Added.Names.added, (hN 0).flag i]; rfl

end Flowtract.GoogleSql.Tree
