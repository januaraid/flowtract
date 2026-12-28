import Flowtract.GoogleSql.Tree.Script.Said.Alike
import Flowtract.GoogleSql.Tree.Script.Said.Told

/-!
# Flowtract.GoogleSql.Tree.Script.Said.Follow — a test that a written script has the shape `Told`

`Told` relates a written script to the statements that were read for its places. `follow` computes whether it holds: it walks along the written script, the parse and what was read, and takes from both what belongs to each part. Its answer is what is
visible afterwards, what is left of both, and a list of what no shape shows (`Owed`), each with the place at which it is asked. `follow_told`: where the answer is there and every `Owed` is met, `Told` holds.

A round of a loop is not compared with the round before it: the same written condition and body are followed through each. The depth is a number of steps; to run out of them is an answer "no", like every other error of `follow`.

A procedure that the script makes is a definition `Q` of the test: `followAll` takes CREATE PROCEDURE among the statements of the script itself, and `follow` compares the body at every CALL, each time with what was read there.

Not followed: what `Told` has no form for, and ROLLBACK.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each)
open Control (Flow)

/-! ## What is visible, and what is owed -/

/-- 意味: 書かれたスクリプトのある所で見える変数と、作った関数と、呼び出しの深さ。計算できる。 -/
structure Seen where
  vars : Scope := []
  funs : List (String × FunDef) := []
  depth : Nat := 0

/-- 意味: `Γ` で見える変数と関数と、呼び出しの深さが `s` のとおりで、既定の時間帯は設定しておらず、書いたテーブルの内容について何も言わず、トランザクションが開いていることが `b` であること。 -/
structure Seen.Is (s : Seen) (b : Bool) (Γ : Scene) : Prop where
  vars : Γ.vars = s.vars
  funs : Γ.funs = s.funs
  zone : Γ.zone = none
  holds : Γ.holds = .any
  saved : Γ.saved.isSome = b
  depth : Γ.depth = s.depth

/-- 意味: `Γ` で見える変数と関数と、呼び出しの深さを、`s` のものにしたもの。 -/
def Seen.on (s : Seen) (Γ : Scene) : Scene := { Γ with vars := s.vars, funs := s.funs, depth := s.depth }

theorem Seen.Is.on {s s' : Seen} {b : Bool} {Γ : Scene} (h : s.Is b Γ) : s'.Is b (s'.on Γ) := ⟨rfl, rfl, h.zone, h.holds, h.saved, rfl⟩

theorem Seen.Is.self {s : Seen} {b : Bool} {Γ : Scene} (h : s.Is b Γ) : s.on Γ = Γ := by
  cases Γ; cases h.vars; cases h.funs; cases h.depth; rfl

/-- **What no shape shows**, with the place `s` at which it is asked.

意味: 書かれたスクリプトの形からは分からず、別に示すこと。

* `ready` — 変数に入れる式のそれぞれに、結果があること
* `weighs` — 確かめの文 `cs` に、結果があること
* `around` — 文 `cs` の前の確かめ `ks` と、後の確かめ `ls` に、結果があること
* `accepted` — 行も列も変えない文を、BigQuery が断らないこと
* `stands` — CREATE TABLE IF NOT EXISTS が作るはずのテーブル `n` が、その前に在ること
* `makes`、`defines` — 関数を作る文と、手続きを作る文を、BigQuery が断らないこと
* `total` — 外の処理に渡す式 `e` に、値かエラーのどちらかがあること
* `keeps` — 外の処理 `name` が、契約 `C` の述べるとおりにすること
* `reads` — `EXECUTE IMMEDIATE` の文字列 `t` を、BigQuery が `r` と読むこと。`s` は、文字列の中で見えるもの
* `picks` — `EXECUTE IMMEDIATE … INTO` の文字列 `t` を、BigQuery が、走査が `q` で、列の型が `us` の問い合わせと読むこと -/
inductive Owed where
  | ready (s : Seen) (b : Bool) (τ : VarTypes) (ls : List Lay)
  | weighs (s : Seen) (b : Bool) (cs : List Command)
  | around (s : Seen) (b : Bool) (ks cs ls : List Command)
  | accepted (what name : String)
  | stands (s : Seen) (b : Bool) (n : String)
  | makes (n : String) (d : FunDef)
  | defines (n : String) (d : Procedure)
  | total (s : Seen) (b : Bool) (e : Expr)
  | keeps (name : String) (C : Claims)
  | reads (s : Seen) (b : Bool) (t : String) (r : Read)
  | picks (s : Seen) (b : Bool) (t : String) (q : Scan) (us : List Ty)

/-- 意味: 別に示すことが、周り `W` で成り立つこと。`Any k M` は、`M` が、時刻 `k` に始まる文の、選べる意味であること。 -/
def Owed.Met (W : World) (S : Meaning → Tables) (P : String → Bool) (wr : String → Prop) (Any : Nat → Meaning → Prop) : Owed → Prop
  | .ready s b τ ls => ∀ Γ, s.Is b Γ → ∀ {m st} k M, Like (W.frozen S) S P wr Γ m st → Any k M → Ready M (st.values τ) (st.tables (S M)) ls
  | .weighs s b cs => ∀ Γ, s.Is b Γ → ∀ {m st} k M, Like (W.frozen S) S P wr Γ m st → Any k M → ∀ c ∈ cs, Weighs (m.meaning M) (m.tables.tables (S M)) c
  | .around s b ks cs ls => ∃ I : Meaning → Meaning → State → Prop, (∀ Γ, s.Is b Γ → ∀ {m st} k M, Like (W.frozen S) S P wr Γ m st → Any k M → I (m.meaning M) M m.tables) ∧
      (∀ M N st, I M N st → ∀ c ∈ ks, Weighs M (st.tables (S N)) c) ∧ ∀ M N st t, I M N st → Did W.there S M N st cs (.ok t) → ∀ c ∈ ls, Weighs M (t.tables (S N)) c
  | .accepted what name => ∀ m, ¬ W.refuses m (.passed what name)
  | .stands s b n => ∀ Γ, s.Is b Γ → ∀ {m st} k M, Like (W.frozen S) S P wr Γ m st → Any k M → m.tables.has W.there n false = some true
  | .makes n d => ∀ m, ¬ W.refuses m (.function n d)
  | .defines n d => ∀ m, ¬ W.refuses m (.procedure n d)
  | .total s b e => ∀ Γ, s.Is b Γ → ∀ {m st} k M, Like (W.frozen S) S P wr Γ m st → Any k M → ∃ r, (W.frozen S).Eval M m e r
  | .keeps name C => W.Keeps wr name C
  | .reads s b t r => ∀ Γ, s.Is b Γ → ∀ m st, Like (W.frozen S) S P wr Γ m st → W.read m t = r
  | .picks s b t q us => ∃ q' : Stmt, q'.scan = q ∧ q'.output.map (·.2.type) = us ∧ q'.output.map (·.2.id) = q.head.ids ∧ ∀ Γ, s.Is b Γ → ∀ m st, Like (W.frozen S) S P wr Γ m st → W.read m t = .query q'

/-- 意味: 読んだ文の定義 `ds` が、見える関数 `F` に許される結果をどれも許すことの検査。`test` が真なら、そうである。 -/
structure FunTest where
  test : List (String × FunDef) → List (String × FunDef) → Bool
  ok : ∀ {τ : VarTypes} {Γ : Scene}, test τ.defs Γ.funs = true → (∀ x ∈ Γ.vars, τ x.1 = some x.2.1) → VarTypes.Sees τ Γ

variable {α : Type} [DecidableEq α]

/-! ## Taking one place -/

/-- 意味: `c` でなければ、理由 `why` で止まること。 -/
def need {β : Type} (c : Bool) (why : String) (k : Except String β) : Except String β := if c then k else .error why

theorem need_ok {β : Type} {c : Bool} {why : String} {k : Except String β} {x : β} : need c why k = .ok x ↔ c = true ∧ k = .ok x := by
  unfold need; split <;> simp_all

theorem bind_ok {β γ : Type} {x : Except String β} {f : β → Except String γ} {y : γ} : (x >>= f) = .ok y ↔ ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x <;> simp [bind, Except.bind]

/-- 意味: 値が無ければ、理由 `why` で止まること。 -/
def orElse {β : Type} (why : String) : Option β → Except String β
  | some x => .ok x
  | none => .error why

theorem orElse_ok {β : Type} {why : String} {o : Option β} {x : β} : orElse why o = .ok x ↔ o = some x := by cases o <;> simp [orElse]

/-- 意味: 先頭の文と、その後。 -/
def oneOf {β : Type} : Flow β → Except String (β × Flow β)
  | .stmt a p => .ok (a, p)
  | _ => .error "no statement where one is written"

theorem oneOf_ok {β : Type} {p : Flow β} {x : β × Flow β} : oneOf p = .ok x ↔ p = .stmt x.1 x.2 := by
  cases p <;> simp [oneOf, Prod.ext_iff, eq_comm]

/-- 意味: 分岐 1 つ。 -/
structure Fork (β : Type) where
  test : β
  yes : β
  no : β
  p : Flow β
  q : Flow β
  rest : Flow β

/-- 意味: 先頭の分岐と、その後。 -/
def forkOf {β : Type} : Flow β → Except String (Fork β)
  | .ifs a y n p q r => .ok ⟨a, y, n, p, q, r⟩
  | _ => .error "no branch where one is written"

theorem forkOf_ok {β : Type} {p : Flow β} {x : Fork β} : forkOf p = .ok x ↔ p = .ifs x.test x.yes x.no x.p x.q x.rest := by
  cases x; cases p <;> simp [forkOf, eq_comm]

/-- 意味: 何も残っていないこと。 -/
def isDone {β : Type} : Flow β → Bool
  | .done => true
  | _ => false

theorem isDone_ok {β : Type} {p : Flow β} : isDone p = true ↔ p = .done := by cases p <;> simp [isDone]

/-- 意味: RAISE だけであること。 -/
def isRaise {β : Type} : Flow β → Option β
  | .raise a .done => some a
  | _ => none

theorem isRaise_ok {β : Type} {p : Flow β} {a : β} : isRaise p = some a ↔ p = .raise a .done := by
  unfold isRaise; split <;> simp_all

/-- 意味: 先頭から続く、場所 `a` のために読んだものと、その後。 -/
def own (a : α) : Flow (Reading α) → List (Reading α) × Flow (Reading α)
  | .stmt x r => if x.part = a then let y := own a r; (x :: y.1, y.2) else ([], .stmt x r)
  | r => ([], r)

theorem own_ok (a : α) : ∀ r : Flow (Reading α), r = (own a r).1.foldr .stmt (own a r).2
  | .stmt x r => by
    unfold own
    split
    · exact congrArg (Flow.stmt x) (own_ok a r)
    · rfl
  | .done | .raise .. | .ifs .. | .guarded .. => rfl

theorem flow_append_assoc {β : Type} {q r : Flow β} : ∀ {p : Flow β}, (p.append q).append r = p.append (q.append r)
  | .done => rfl
  | .stmt a _ => congrArg (Flow.stmt a) flow_append_assoc
  | .raise a _ => congrArg (Flow.raise a) flow_append_assoc
  | .ifs a y n p q _ => congrArg (Flow.ifs a y n p q) flow_append_assoc
  | .guarded p a q _ => congrArg (Flow.guarded p a q) flow_append_assoc

theorem run_append {β : Type} {r : Flow β} : ∀ {xs : List β}, xs.foldr Flow.stmt r = (xs.foldr Flow.stmt .done).append r
  | [] => rfl
  | x :: _ => congrArg (Flow.stmt x) run_append

/-! ## The tests of one place -/

/-- 意味: `Stands` の検査。 -/
def standsAt (T : FunTest) (s : Seen) (a : α) (x : Reading α) : Bool := decide (x.part = a) && x.on && s.vars.all (fun y => decide (x.vars y.1 = some y.2.1)) && T.test x.vars.defs s.funs

theorem standsAt_ok {T : FunTest} {s : Seen} {b : Bool} {a : α} {x : Reading α} {Γ : Scene} (h : standsAt T s a x = true) (hs : s.Is b Γ) : Stands Γ a x := by
  simp only [standsAt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, hs.zone, T.ok (hs.funs ▸ h.2) (hs.vars ▸ h.1.2)⟩

/-- 意味: 2 つの式が同じであることの検査。 -/
def sameE (a b : Expr) : Bool := Expr.same checkDepth a b

theorem sameE_ok {a b : Expr} (h : sameE a b = true) : a = b := Expr.same_eq _ _ _ h

/-- 意味: 型 `u` の、制限 `l` を当てはめる関数の名前と、長さか桁数の定数。書き方の数だけある。 -/
def sizesOf (u : Ty) : Core.Conv → List (String × List Nat)
  | .limited .chars false n 0 => if u.sql? = some .string then [(typeLengthName, [n])] else []
  | .limited .octets false n 0 => if u.sql? = some .bytes then [(typeLengthName, [n])] else []
  | .limited (.digits b) false n s => if u.sql? = some (Core.TypeLimit.digits b).type then (typeDigitsName, [n, s]) :: if s = 0 then [(typeDigitsName, [n])] else [] else []
  | _ => []

theorem sizesOf_ok {u : Ty} {l : Core.Conv} {x : String × List Nat} (h : x ∈ sizesOf u l) : Sized u l x.1 x.2 := by
  unfold sizesOf at h
  split at h
  · split at h
    · cases List.mem_singleton.1 h; exact .chars ‹_›
    · cases h
  · split at h
    · cases List.mem_singleton.1 h; exact .octets ‹_›
    · cases h
  · split at h
    · rename_i hu
      rcases List.mem_cons.1 h with rfl | h1
      · exact .scaled hu
      · clear h
        split at h1
        · rename_i e; subst e; cases List.mem_singleton.1 h1; exact .digits hu
        · cases h1
    · cases h
  · cases h

/-- 意味: 書かれた式が NULL の定数であること。 -/
def isNullLit : Expr → Bool
  | .lit _ .null _ _ => true
  | _ => false

/-- 意味: `Assigns` の検査。 -/
def assignsB (u : Ty) (l : Core.Conv) (e e' : Expr) : Bool :=
  u.sql?.isSome && Ty.steady u && (decide (e.coercion u = .same) || decide (e.coercion u = .cast)) &&
    ((decide (l = .keep) && sameE (taken u e) e') || (isNullLit e && decide (e.coercion u = .same) && sameE e e') ||
      ((decide (e.type = u) || decide (e.coercion u = .cast)) && (sizesOf u l).any fun x => sameE (writtenCall x.1 u (.cast u e false :: x.2.map fun n : Nat => typeNumber n) false) e'))

theorem assignsB_ok {u : Ty} {l : Core.Conv} {e e' : Expr} (h : assignsB u l e e' = true) : Assigns u l e e' := by
  simp only [assignsB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, h3, ?_⟩
  rcases h4 with (⟨rfl, h⟩ | ⟨⟨h, h5⟩, h6⟩) | ⟨h, x, hx, h5⟩
  · exact sameE_ok h ▸ .keep
  · cases sameE_ok h6
    unfold isNullLit at h
    split at h
    · exact .null rfl h5
    · cases h
  · exact sameE_ok h5 ▸ .sized (sizesOf_ok hx) h

/-- 意味: `Gave` の検査。 -/
def gaveAt (T : FunTest) (s : Seen) (a : α) (u : Ty) (l : Core.Conv) (e : Expr) (n : String) (x : Reading α) : Bool :=
  standsAt T s a x && (putsOf x.stmt).any fun y => decide (y.1 = n) && decide (y.2.1 = u) && assignsB u l e y.2.2

theorem gaveAt_ok {T : FunTest} {s : Seen} {b : Bool} {a : α} {u : Ty} {l : Core.Conv} {e : Expr} {n : String} {x : Reading α} {Γ : Scene} (h : gaveAt T s a u l e n x = true) (hs : s.Is b Γ) : Gave Γ a u l e n x := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨⟨n', u', e'⟩, h3, h4⟩ := (Option.any_eq_true _ _).1 h2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
  obtain ⟨⟨rfl, rfl⟩, h4⟩ := h4
  exact ⟨standsAt_ok h1 hs, e', assignsB_ok h4, putsOf_ok h3⟩

/-- 意味: 名前 `ns` のそれぞれに、順に 1 つずつ、値を入れる文があること。結果は、その後。 -/
def gaveAll (T : FunTest) (s : Seen) (a : α) (u : Ty) (l : Core.Conv) (e : Expr) : List String → Flow (Reading α) → Except String (Flow (Reading α))
  | [], r => .ok r
  | n :: ns, r => do
    let (x, r) ← oneOf r
    need (gaveAt T s a u l e n x) "DECLARE: the value that was read is not the written one, or its conversion is not covered" (gaveAll T s a u l e ns r)

theorem gaveAll_ok {T : FunTest} {s : Seen} {b : Bool} {a : α} {u : Ty} {l : Core.Conv} {e : Expr} {Γ : Scene} (hs : s.Is b Γ) : ∀ {ns : List String} {r r' : Flow (Reading α)}, gaveAll T s a u l e ns r = .ok r' →
    ∃ xs, r = xs.foldr .stmt r' ∧ Each (Gave Γ a u l e) ns xs
  | [], _, _, h => by cases h; exact ⟨[], rfl, trivial⟩
  | n :: ns, r, r', h => by
    simp only [gaveAll, bind_ok, oneOf_ok, need_ok] at h
    obtain ⟨⟨x, r1⟩, rfl, h1, h2⟩ := h
    obtain ⟨xs, rfl, h3⟩ := gaveAll_ok hs h2
    exact ⟨x :: xs, rfl, gaveAt_ok h1 hs, h3⟩

/-- 意味: 場所 `a` のために読んだ文の並びの、テーブルについての文。どれも変数のテーブルを変えない。 -/
def commandsOf (T : FunTest) (P : String → Bool) (s : Seen) (a : α) : List (Reading α) → Except String (List Command)
  | [] => .ok []
  | x :: xs => match x.stmt with
    | .other c => need (standsAt T s a x && (c.writes ++ c.dropped).all (!P ·)) "a statement that sees another scope than the written one, or writes a table of a variable" ((commandsOf T P s a xs).map (c :: ·))
    | _ => .error "an assignment where a statement on tables is written"

theorem commandsOf_ok {T : FunTest} {P : String → Bool} {s : Seen} {b : Bool} {a : α} {Γ : Scene} (hs : s.Is b Γ) : ∀ {xs : List (Reading α)} {cs : List Command}, commandsOf T P s a xs = .ok cs → Lists P Γ a xs cs
  | [], _, h => by cases h; trivial
  | x :: xs, cs, h => by
    unfold commandsOf at h
    split at h
    · rename_i c hc
      rw [need_ok] at h
      obtain ⟨h1, h2⟩ := h
      cases h3 : commandsOf T P s a xs with
      | error e => rw [h3] at h2; cases h2
      | ok ds =>
        rw [h3] at h2; cases h2
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h1
        exact ⟨⟨standsAt_ok h1.1 hs, hc, h1.2⟩, commandsOf_ok hs h3⟩
    · cases h

/-- 意味: 並びの中の、書かれた文 `cs` の前と後。無ければ「なし」。 -/
def aroundOf (cs : List Command) : List Command → Option (List Command × List Command)
  | [] => if cs.isEmpty then some ([], []) else none
  | d :: ds => if sameAll Command.same cs ((d :: ds).take cs.length) then some ([], (d :: ds).drop cs.length) else (aroundOf cs ds).map fun y => (d :: y.1, y.2)

theorem aroundOf_ok {cs : List Command} : ∀ {ds ks ls : List Command}, aroundOf cs ds = some (ks, ls) → ds = ks ++ (cs ++ ls)
  | [], _, _, h => by
    unfold aroundOf at h
    split at h
    · rename_i e; cases h; cases List.isEmpty_iff.1 e; rfl
    · cases h
  | d :: ds, ks, ls, h => by
    unfold aroundOf at h
    split at h
    · rename_i e
      cases h
      have e := sameAll_eq Command.same_eq e
      rw [List.nil_append]
      exact (List.take_append_drop cs.length (d :: ds)).symm.trans (congrArg (· ++ _) e.symm)
    · obtain ⟨y, h1, h2⟩ := Option.map_eq_some_iff.1 h
      cases h2
      rw [aroundOf_ok h1]; rfl

/-- 意味: `Holds` の検査。 -/
def holdsB (V : Scope) : List String → List Ty → Bool
  | [], [] => true
  | n :: ns, u :: us => decide ((n, u, Core.Conv.keep) ∈ V) && holdsB V ns us
  | _, _ => false

theorem holdsB_ok {V : Scope} : ∀ {ns : List String} {us : List Ty}, holdsB V ns us = true → Holds V ns (us.map fun u => (u, .keep))
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    exact ⟨of_decide_eq_true h1, holdsB_ok h2⟩

/-- 意味: 変数 `vs` が、`old` に、新しい変数を足したものであることの検査。 -/
def growsB (vs old : Scope) : Bool := decide (vs = vs.take (vs.length - old.length) ++ old)

theorem growsB_ok {vs old : Scope} (h : growsB vs old = true) : ∃ N, vs = N ++ old := ⟨_, of_decide_eq_true h⟩

/-- 意味: 見えるものが同じであることの検査。 -/
def Seen.same (s t : Seen) : Bool := (decide (s.vars = t.vars) && decide (s.depth = t.depth)) && sameAll (samePair sameAs (FunDef.sameB checkDepth)) s.funs t.funs

theorem Seen.same_ok {s t : Seen} (h : s.same t = true) : s = t := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  cases s; cases t
  rw [Seen.mk.injEq]
  exact ⟨h1.1, sameAll_eq (samePair_eq sameAs_eq fun _ _ => FunDef.sameB_eq) h2, h1.2⟩

/-! ## The steps -/

/-- 意味: 書かれた部分をたどった結果。後に見えるもの、構文木の残り、読んだものの残り、別に示すこと。 -/
abbrev Reply (α : Type) := Seen × Flow α × Flow (Reading α) × List Owed

/-- 意味: 書かれた部分をたどる関数。 -/
abbrev Goer (α : Type) := Code → Seen → Bool → Flow α → Flow (Reading α) → Except String (Reply α)

variable (T : FunTest) (P : String → Bool) (kind : α → PlaceKind)

/-- 意味: 部分を、残りの無いところまでたどること。 -/
def wholly (go : Goer α) (c : Code) (s : Seen) (b : Bool) (p : Flow α) (r : Flow (Reading α)) : Except String (Seen × List Owed) := do
  let (s', p', r', os) ← go c s b p r
  need (isDone p' && isDone r') "a part that has more statements than the written one" (.ok (s', os))

/-- 意味: 分岐の片方。必ず失敗して読まなかったものか、見えるものを変えないもの。 -/
def armOf (go : Goer α) (c : Code) (s : Seen) (b : Bool) (p : Flow α) (r : Flow (Reading α)) : Except String (List Owed) :=
  if c.raises && p.fails && shutB r then .ok [] else do
    let (s', os) ← wholly go c s b p r
    need (s'.same s) "a branch that leaves a variable or a function behind" (.ok os)

/-- 意味: テーブルか関数についての文の場所の、文の種類。 -/
def plainAt : PlaceKind → Except String StatementKind
  | .plain κ => .ok κ
  | _ => .error "a statement on tables where another one is written"

theorem plainAt_ok {k : PlaceKind} {κ : StatementKind} : plainAt k = .ok κ ↔ k = .plain κ := by cases k <;> simp [plainAt]

/-- 意味: 場所 `a` のために読んだ `xs` から、書かれた文 `cs` を見つけること。前後には、確かめだけが残る。 -/
def tablesAt (cs : List Command) (s : Seen) (b : Bool) (a : α) (xs : List (Reading α)) : Except String (List Owed) := do
  let ds ← commandsOf T P s a xs
  let (ks, ls) ← orElse "statements that were read, among which the written one is not found" (aroundOf cs ds)
  need (!xs.isEmpty && (!b || cs.all fun c => decide (c.barred = some false)) && (ks ++ ls).all fun c => (c.writes ++ c.dropped).isEmpty)
    "a statement that BigQuery does not accept inside a transaction, or a check that changes a table" (.ok (if (ks ++ ls).isEmpty then [] else [.around s b ks cs ls]))

def tablesStep (cs : List Command) (s : Seen) (b : Bool) (p : Flow α) (r : Flow (Reading α)) : Except String (Reply α) := do
  let (a, p') ← oneOf p
  let κ ← plainAt (kind a)
  need (κ.fits cs) "what was read is a statement of another kind than the written one, or about another table, or nothing" do
    let os ← tablesAt T P cs s b a (own a r).1
    .ok (s, p', (own a r).2, os)

def setStep (n : String) (e : Expr) (s : Seen) (p : Flow α) (r : Flow (Reading α)) : Except String (Reply α) := do
  let (a, p') ← oneOf p
  let (x, r') ← oneOf r
  let y ← orElse "SET of a variable that is not visible" (s.vars.find? (·.1 == n))
  need (decide (kind a = .sets n)) "SET of another variable than the written one" <| need (P n && gaveAt T s a y.2.1 y.2.2 e n x) "SET: the value that was read is not the written one, or its conversion is not covered" (.ok (s, p', r', []))

def declareStep (ns : List String) (type : Option Ty) (l : Core.Conv) (value : Option Expr) (s : Seen) (p : Flow α) (r : Flow (Reading α)) : Except String (Reply α) := do
  let (a, p') ← oneOf p
  let u ← orElse "DECLARE without a type and a value" (type.or (value.map (·.type)))
  let r' ← gaveAll T s a u l (startValue u value) ns r
  need (decide (kind a = .declares ns (type.map (·, l)))) "DECLARE of other names, or of another type, than the written ones" <| need (!ns.isEmpty && decide ns.Nodup && ns.all fun n => P n && !(s.vars.map (·.1)).contains n) "DECLARE of a name that is already visible"
    (.ok ({ s with vars := (ns.map fun n => (n, u, l)).reverse ++ s.vars }, p', r', []))

def fieldsStep (ns : List String) (e : Expr) (s : Seen) (b : Bool) (p : Flow α) (r : Flow (Reading α)) : Except String (Reply α) := do
  let (a, p') ← oneOf p
  let (x, r') ← oneOf r
  need (decide (kind a = .fields ns) && standsAt T s a x && decide ns.Nodup && ns.all P) "SET of several variables, under names that are not those of variables" <|
    match x.stmt with
    | .set z => need (decide (z.tables = ns)) "SET of several variables: other variables were read" <| match laysB z, e with
      | some ls, .makeStruct _ es => need (sameAll (Expr.same checkDepth) es (ls.map (·.written)) && holdsB s.vars ns (ls.map (·.type))) "SET of several variables: the values that were read are not the written ones" (.ok (s, p', r', [.ready s b x.vars ls]))
      | _, _ => match picksB z with
        | some (e', _, _) => need (sameE e' e && holdsB s.vars ns (z.cols.map (·.type)) && z.cols.all fun c => Ty.steady c.type && c.type.sql?.isSome) "SET of several variables: the value that was read is not the written one" (.ok (s, p', r', []))
        | none => .error "SET of several variables, in a form that is not covered"
    | _ => .error "SET of several variables: no assignment was read"

def forkStep (go : Goer α) (e : Expr) (c d : Code) (s : Seen) (b : Bool) (p : Flow α) (r : Flow (Reading α)) : Except String (Reply α) := do
  let f ← forkOf p
  let g ← forkOf r
  let os ← armOf go c s b f.p g.p
  let os' ← armOf go d s b f.q g.q
  need (decide (kind f.test = .test) && standsAt T s f.test g.test && sameE g.test.cond e) "IF or CASE: the condition that was read is not the written one, or sees another scope" (.ok (s, f.rest, g.rest, os ++ os'))

def blockStep (go : Goer α) (c : Code) (s : Seen) (b : Bool) (p : Flow α) (r : Flow (Reading α)) : Except String (Reply α) := do
  let (s', p', r', os) ← go c s b p r
  need (growsB s'.vars s.vars) "a block that ends a variable from before it" (.ok ({ s' with vars := s.vars }, p', r', os))

def guardStep (go : Goer α) (c h : Code) (s : Seen) (b : Bool) (p : Flow α) (r : Flow (Reading α)) : Except String (Reply α) :=
  match p, r with
  | .guarded p1 _ q p', .guarded r1 _ u r' => do
    let (s', os) ← wholly go c s b p1 r1
    need (growsB s'.vars s.vars && h.raises && q.fails && shutB u) "a handler that can end without an error" (.ok ({ s' with vars := s.vars }, p', r', os))
  | _, _ => .error "no handler where one is written"

def raiseStep (s : Seen) (p : Flow α) (r : Flow (Reading α)) : Except String (Reply α) :=
  match p, r with
  | .raise _ p', .raise _ r' => .ok (s, p', r', [])
  | _, _ => .error "no RAISE where one is written"

def holdStep (go : Goer α) (n : String) (e : Expr) (c : Code) (s : Seen) (b : Bool) (p : Flow α) (r : Flow (Reading α)) : Except String (Reply α) := do
  let (a, p1) ← oneOf p
  let (x, r1) ← oneOf r
  need (decide (kind a = .subject n)) "CASE x: the value was put into another variable" <| need (gaveAt T s a e.type .keep e n x && !(s.vars.map (·.1)).contains n && P n) "CASE x: the value that was read is not the written one, or its type is not covered" do
    let (s', p', r', os) ← go c { s with vars := (n, e.type, .keep) :: s.vars } b p1 r1
    need (growsB s'.vars ((n, e.type, .keep) :: s.vars)) "CASE x: a variable that ends inside it" (.ok ({ s' with vars := s.vars }, p', r', os))

def functionStep (n : String) (mode : CreateMode) (temp : Bool) (d : FunDef) (s : Seen) (b : Bool) (p : Flow α) (r : Flow (Reading α)) : Except String (Reply α) := do
  let (a, p') ← oneOf p
  let κ ← plainAt (kind a)
  let f ← orElse "a function where another statement is written" κ.function?
  need (decide (n = f) || decide (n = functionOwn f)) "a function under another name than the written one" <| need (((temp && decide (mode = .new) && (s.funs.lookup n).isNone) || (!temp && decide (mode = .replace) && !b))) "a function that is made twice, or not with OR REPLACE, or inside a transaction"
    (.ok ({ s with funs := (n, d) :: s.funs }, p', r, [.makes n d]))

/-- **Where nothing may be read.** The kind is that of the syntax tree alone.

意味: 種類 `κ` の文に、何も読まなくてよいために、別に示すこと。行も列も変えない種類の文では、無い。CREATE TABLE IF NOT EXISTS では、そのテーブルが、その前に在ること。ほかの種類の文では「なし」。 -/
def idleAt (s : Seen) (b : Bool) : StatementKind → Option (List Owed)
  | .passes => some []
  | .creates .keep false n => some [.stands s b n]
  | _ => none

theorem idleAt_ok {s : Seen} {b : Bool} {κ : StatementKind} {ws : List Owed} (h : idleAt s b κ = some ws) : κ = .passes ∨ ∃ n, κ = .creates .keep false n ∧ ws = [.stands s b n] := by
  unfold idleAt at h; split at h <;> cases h
  · exact .inl rfl
  · exact .inr ⟨_, rfl, rfl⟩

def passedStep (what name : String) (s : Seen) (b : Bool) (p : Flow α) (r : Flow (Reading α)) : Except String (Reply α) := do
  let (a, p') ← oneOf p
  let ds ← commandsOf T P s a (own a r).1
  let κ ← plainAt (kind a)
  let ws ← orElse "nothing was read for a statement that can change rows or columns" (idleAt s b κ)
  need (!b && ds.all fun c => (c.writes ++ c.dropped).isEmpty) "a statement that changes no row, inside a transaction or read as one that changes a table"
    (.ok (s, p', (own a r).2, .accepted what name :: (ws ++ if ds.isEmpty then [] else [.weighs s b ds])))

/-- 意味: 契約のある外の処理の場所の、契約の述べる効果。 -/
def outsideAt (k : PlaceKind) : Except String Effects := orElse "processing by a contract where another statement is written" k.effects?

/-- 意味: どの関数と CAST にも、結果のあることを当てにせずに、式に結果があることの検査。定数と、変数だけの式である。 -/
def surelyB (s : Seen) (e : Expr) : Bool := settledB (fun _ _ _ _ => false) (fun _ _ _ => false) (s.vars.map fun y => (y.1, y.2.1)) checkDepth e

/-- **Processing outside the script, by the contracts of the project.** What the contracts declare stands at the place; what was read is cut by it and compared with it.

意味: 外の処理 `name` を、契約の関数の呼び出しとして読んだ文から確かめること。 -/
def outsideStep (name : String) (text : Option Expr) (args : List Expr) (ts ns : List String) (s : Seen) (b : Bool) (p : Flow α) (r : Flow (Reading α)) : Except String (Reply α) := do
  let (a, p') ← oneOf p
  let E ← outsideAt (kind a)
  let y ← orElse "processing by a contract: more or fewer statements were read than the contracts declare effects" (partsOf P checkDepth E ((own a r).1.zipIdx.map fun x => ([x.2], x.1)))
  let z ← orElse "processing by a contract: what was read is in a form that is not covered, or about other values than the written ones" (servesB P checkDepth s.vars text args y.as y.xs y.ys y.zs y.ts)
  let C := claimsOf z.2.1 z.2.2.1 z.2.2.2
  need (decide (z.2.2.2.map (·.table) = ts) && decide (z.2.2.1.map (·.name) = ns) && E.fits name text.isSome args.length ts ns C) "processing by a contract: what was read has other effects than the contracts declare" <|
    need (!b && (text.isNone || decide (s.depth + 1 < depthLimit))) "processing by a contract, inside a transaction or nested too deeply" <|
    need ((y.as ++ y.xs).all fun x => standsAt T s a x.2) "processing by a contract: a value that sees another scope than the written one"
    (.ok (s, p', (own a r).2, .keeps name C :: ((text.toList ++ args).filter (!surelyB s ·)).map (.total s b)))

/-! ### EXECUTE IMMEDIATE of a text that was computed -/

/-- 意味: `EXECUTE IMMEDIATE` の場所の、USING の値の数と、INTO の変数。 -/
def textAt : PlaceKind → Except String (Nat × List String)
  | .text n ns _ => .ok (n, ns)
  | _ => .error "EXECUTE IMMEDIATE where another statement is written"

theorem textAt_ok {k : PlaceKind} {x : Nat × List String} (h : textAt k = .ok x) : ∃ E, k = .text x.1 x.2 E := by
  cases k <;> cases h; exact ⟨_, rfl⟩

/-- 意味: `s` で実行する文字列の中で見えるもの。USING の値だけが見える。 -/
def Seen.told (s : Seen) (us : List (String × Expr)) : Seen := { s with vars := us.map fun u => (u.1, u.2.type, .keep) }

theorem Seen.Is.told {s : Seen} {b : Bool} {Γ : Scene} (h : s.Is b Γ) (us : List (String × Expr)) (C : List (List Var)) : (s.told us).Is b (Γ.told us C) :=
  ⟨by simp [Seen.told, Scene.told, Scene.inside], h.funs, h.zone, h.holds, h.saved, h.depth⟩

/-- 意味: 先頭から続く、条件の ASSERT と、その後。最後の 1 つは、後のものとする。 -/
def checksOf : List (Reading α) → List (Reading α × Expr) × List (Reading α)
  | x :: y :: r => match triedB x with
    | some c => ((x, c) :: (checksOf (y :: r)).1, (checksOf (y :: r)).2)
    | none => ([], x :: y :: r)
  | r => ([], r)

omit [DecidableEq α] in
theorem checksOf_ok : ∀ {xs : List (Reading α)}, xs = (checksOf xs).1.map (·.1) ++ (checksOf xs).2 ∧ ∀ y ∈ (checksOf xs).1, triedB y.1 = some y.2
  | [] => ⟨rfl, nofun⟩
  | [_] => ⟨rfl, nofun⟩
  | x :: y :: r => by
    unfold checksOf
    split
    · rename_i c h
      obtain ⟨h1, h2⟩ := checksOf_ok (xs := y :: r)
      exact ⟨congrArg (x :: ·) h1, fun z hz => (List.mem_cons.1 hz).elim (fun e => e ▸ h) (h2 z)⟩
    · exact ⟨rfl, nofun⟩

/-- 意味: 文字列を実行する前に読んだものを、`EXECUTE IMMEDIATE` の文字列の式 `e` と USING の値 `us` に比べること。返すのは、文字列、加えた検査、文字列のために読んだもの、別に示すこと。 -/
def openStep (e : Expr) (us : List (String × Expr)) (s : Seen) (b : Bool) (a : α) : List (Reading α) → Except String (String × List (Reading α × Expr) × List (Reading α) × List Owed)
  | [] => .error "EXECUTE IMMEDIATE: nothing was read"
  | x :: r => do
    let (e', t) ← orElse "EXECUTE IMMEDIATE: what was read does not check the text" (toldB x)
    let us' ← orElse "EXECUTE IMMEDIATE: what was read gives a value of USING to no variable" ((r.take us.length).mapM (usedB P))
    let y := checksOf (r.drop us.length)
    need (sameE e' e && sameAll (samePair sameAs (Expr.same checkDepth)) us' us) "EXECUTE IMMEDIATE: the text or the values of USING that were read are not the written ones" <|
      need (((x :: r.take us.length).all fun x => standsAt T s a x) && y.1.all fun x => standsAt T (s.told us) a x.1) "EXECUTE IMMEDIATE: a value that sees another scope than the written one" <|
      need (decide ((us.map (·.1)).Nodup) && us.all (fun u => !(s.vars.map (·.1)).contains u.1) && s.vars.all (fun v => P v.1) && decide (s.depth + 1 < depthLimit)) "EXECUTE IMMEDIATE: values of USING under names that are visible, or nested too deeply"
      (.ok (t, y.1, y.2, ((e :: us.map (·.2)).filter (!surelyB s ·)).map (.total s b) ++ y.1.map fun x => .total (s.told us) b x.2))

/-- 意味: 検査（ASSERT）でないこと。 -/
def changes : Command → Bool
  | .assert _ => false
  | _ => true

/-- 意味: 文の場所のために読んだ文から、書かれた文だけを取り出したもの。前と後の検査を除く。 -/
def writtenOf (cs : List Command) : Except String (List Command) :=
  match cs with
  | [c] => .ok [c]
  | cs =>
    let inner := ((cs.dropWhile (!changes ·)).reverse.dropWhile (!changes ·)).reverse
    if inner.isEmpty then .error "only checks were read for one statement, as for a computed text that sets @@time_zone"
    else if inner.all changes then .ok inner else .error "a check between two parts of one statement"

/-- 意味: 読んだものが、結果を返すだけの問い合わせなら、それ。 -/
def queryOf : List (Reading α) → Option Stmt
  | [x] => match x.stmt with
    | .other (.query _ q) => some q
    | _ => none
  | _ => none

/-- 意味: `Receives` の検査。 -/
def receivesB (V : Scope) (n : String) (w i : Nat) (x : Reading α) (y : String × Ty × Core.Conv) : Bool :=
  x.on && P y.1 && decide (y ∈ V) && decide (heldIn y.2.1 = y.2.1) && (putsOf x.stmt).any fun z => decide (z.1 = y.1) && decide (z.2.1 = y.2.1) &&
    (scanOf z.2.2).any fun q => q.isHeld ⟨n, i, w⟩ && assignsB y.2.1 y.2.2 (.subquery y.2.1 "SCALAR" [] none q) z.2.2

/-- 意味: 文字列の問い合わせのために読んだもの `xs` を、INTO の変数 `ns` に比べること。返すのは、別に示すこと。 -/
def intoAt (ns : List String) (us : List (String × Expr)) (t : String) (s : Seen) (b : Bool) (a : α) (xs : List (Reading α)) : Except String (List Owed) := do
  let ys ← orElse "INTO a variable that is not visible" (ns.mapM fun n => s.vars.find? (·.1 == n))
  match ys, xs with
  | [y], [x] => do
    let z ← orElse "INTO: what was read gives the variable no value" (putsOf x.stmt)
    let q ← orElse "INTO: what was read gives the variable no value of a query" (scanOf z.2.2)
    need (standsAt T (s.told us) a x && P y.1 && decide (z.1 = y.1) && decide (z.2.1 = y.2.1) && assignsB y.2.1 y.2.2 (.subquery y.2.1 "SCALAR" [] none q) z.2.2) "INTO: the value that was read is not that of the query, or its conversion is not covered"
      (.ok [.picks (s.told us) b t q [y.2.1]])
  | y :: ys, x :: xs => match x.stmt with
    | .other (.create n .replace _ q) =>
      need (standsAt T (s.told us) a x && P n && !(s.vars.map (·.1)).contains n && decide (q.output.map (·.2.id) = q.scan.head.ids) && decide (q.types = ((y :: ys).map (·.2.1)).filterMap Ty.sql?) && decide (((y :: ys).map (·.1)).Nodup) &&
          decide (xs.length = (y :: ys).length) && (xs.zip (y :: ys)).zipIdx.all fun z => receivesB P s.vars n (y :: ys).length z.2 z.1.1 z.1.2) "INTO several variables: what was read does not hand on the row of the query"
        (.ok [.picks (s.told us) b t q.scan ((y :: ys).map (·.2.1))])
    | _ => .error "INTO several variables: no table for the row of the query was read"
  | _, _ => .error "INTO: more or fewer statements were read than the form has"

/-- 意味: 文字列 `t` の文のために読んだもの `xs` を確かめること。INTO がなければ、問い合わせか、テーブルについての文。返すのは、別に示すこと。 -/
def bodyAt (ns : List String) (us : List (String × Expr)) (t : String) (s : Seen) (b : Bool) (a : α) (xs : List (Reading α)) : Except String (List Owed) :=
  match ns, queryOf xs with
  | [], some q => need (xs.all (standsAt T (s.told us) a)) "EXECUTE IMMEDIATE: a query that sees another scope than the values of USING" (.ok [.reads (s.told us) b t (.query q)])
  | [], none => do
    let ds ← commandsOf T P (s.told us) a xs
    let cs ← writtenOf ds
    let os ← tablesAt T P cs (s.told us) b a xs
    .ok (.reads (s.told us) b t (.other (.tables cs)) :: os)
  | n :: ns, _ => intoAt T P (n :: ns) us t s b a xs

/-- **EXECUTE IMMEDIATE of a text that was computed.** That BigQuery reads the text as the statement that was read is owed (`Owed.reads`, `Owed.picks`), with the text as it was checked.

意味: 計算した文字列の `EXECUTE IMMEDIATE` を、その場所のために読んだ文から確かめること。 -/
def textStep (e : Expr) (ns : List String) (us : List (String × Expr)) (s : Seen) (b : Bool) (p : Flow α) (r : Flow (Reading α)) : Except String (Reply α) := do
  let (a, p') ← oneOf p
  let k ← textAt (kind a)
  need (decide (k.1 = us.length) && decide (k.2 = ns)) "EXECUTE IMMEDIATE with other values of USING, or other variables of INTO, than the written ones" do
    let y ← openStep T P e us s b a (own a r).1
    let os ← bodyAt T P ns us y.1 s b a y.2.2.1
    .ok (s, p', (own a r).2, y.2.2.2 ++ os)

/-- 意味: 繰り返しの、行わずに終わる側。`no` は、その後に何も無い、読まない場所である。 -/
def endsAt (o : α) (q : Flow α) (r : Flow (Reading α)) : Bool := (match q with | .stmt o' .done => decide (o' = o) && decide (kind o = .silent) | _ => false) && isDone r

def failsAt (o : α) (q : Flow α) (r : Flow (Reading α)) : Bool := decide (isRaise q = some o) && (isRaise r).isSome

def whilstStep (go : Goer α) (e : Expr) (c : Code) (s : Seen) (b : Bool) (p : Flow α) (r : Flow (Reading α)) : Except String (Reply α) := do
  let f ← forkOf p
  let g ← forkOf r
  need (decide (kind f.test = .turn) && standsAt T s f.test g.test && sameE g.test.cond e) "WHILE: the condition that was read is not the written one, or sees another scope" <|
    if failsAt f.yes f.p g.p && endsAt kind f.no f.q g.q then .ok (s, f.rest, g.rest, [])
    else need (failsAt f.no f.q g.q) "WHILE: a round in another form" do
      let (s1, p1, r1, os) ← go c s b f.p g.p
      let (s', os') ← wholly go (.whilst e c) { s1 with vars := s.vars } b p1 r1
      need (growsB s1.vars s.vars) "WHILE: a round that ends a variable from before it" (.ok (s', f.rest, g.rest, os ++ os'))

def repeatsStep (go : Goer α) (e : Expr) (c : Code) (s : Seen) (b : Bool) (p : Flow α) (r : Flow (Reading α)) : Except String (Reply α) := do
  let (s1, p1, r1, os) ← go c s b p r
  let f ← forkOf p1
  let g ← forkOf r1
  let s2 : Seen := { s1 with vars := s.vars }
  need (decide (kind f.test = .turn) && standsAt T s2 f.test g.test && sameE g.test.cond e && growsB s1.vars s.vars) "REPEAT: the condition that was read is not the written one, or sees another scope" <|
    if endsAt kind f.yes f.p g.p && failsAt f.no f.q g.q then .ok (s2, f.rest, g.rest, os)
    else need (failsAt f.yes f.p g.p) "REPEAT: a round in another form" do
      let (s', os') ← wholly go (.repeats c e) s2 b f.q g.q
      .ok (s', f.rest, g.rest, os ++ os')

def loopStep (go : Goer α) (e : Expr) (c d : Code) (s : Seen) (b : Bool) (p : Flow α) (r : Flow (Reading α)) : Except String (Reply α) := do
  let (s1, p1, r1, os) ← go c s b p r
  let f ← forkOf p1
  let g ← forkOf r1
  need (decide (kind f.test = .turn) && standsAt T s1 f.test g.test && sameE g.test.cond e && growsB s1.vars s.vars) "LOOP: the condition that was read is not the written one, or sees another scope" <|
    if endsAt kind f.yes f.p g.p && failsAt f.no f.q g.q then .ok ({ s1 with vars := s.vars }, f.rest, g.rest, os)
    else need (failsAt f.yes f.p g.p) "LOOP: a round in another form" do
      let (s2, p2, r2, os2) ← go d s1 b f.q g.q
      let (s', os') ← wholly go (.loop (.seq c (.seq (.ifs e .leave .skip) d))) { s2 with vars := s.vars } b p2 r2
      need (growsB s2.vars s.vars) "LOOP: a round that ends a variable from before it" (.ok (s', f.rest, g.rest, os ++ (os2 ++ os')))

/-- 意味: FOR の、行 `rows` ごとの回。 -/
def lapsStep (go : Goer α) (x : String) (fs : List (String × Ty)) (c : Code) (b : Bool) : List (List Value) → Seen → Flow α → Flow (Reading α) → Except String (Reply α)
  | [], s, p, r => .ok (s, p, r, [])
  | row :: rows, s, p, r => do
    let (a, p1) ← oneOf p
    let (y, r1) ← oneOf r
    need (decide (kind a = .row x) && decide (y.part = a) && decide (filled? x fs y.stmt = some row)) "FOR: the row that was read is not the written one" do
      let (s1, p2, r2, os) ← go c { s with vars := (x, .struct fs, .keep) :: s.vars } b p1 r1
      let (s', p', r', os') ← lapsStep go x fs c b rows { s1 with vars := s.vars } p2 r2
      need (growsB s1.vars s.vars) "FOR: a round that ends a variable from before it" (.ok (s', p', r', os ++ os'))

/-- 意味: 問い合わせの計算する列が、どれも列のフィールドを取り出すだけであること。行の無い FOR でも、問い合わせがテーブルを読まないことを確かめるため。 -/
def takesB (q : Stmt) : Bool :=
  let ok (cs : List (Col × Expr)) : Bool := cs.all fun | (_, .getField _ (.col ..) _) => true | _ => false
  match q.scan with
  | .project _ cs _ | .orderBy _ (.project _ cs _) _ => ok cs
  | _ => true

def eachStep (go : Goer α) (x : String) (q : Stmt) (sorted : Bool) (c : Code) (s : Seen) (b : Bool) (p : Flow α) (r : Flow (Reading α)) : Except String (Reply α) := do
  let rows ← orElse "FOR: the rows are not constants" q.rounds
  let vals ← orElse "FOR: a row that is no constant" (rows.mapM RoundRow.values)
  let fs := (Rows.query q sorted).fields
  need (takesB q && (sorted || decide (rows.length ≤ 1)) && (Ty.struct fs).sql?.any (·.storedAsIs) && !(s.vars.map (·.1)).contains x && P x) "FOR: a row whose type is not covered, or a variable whose name is already visible" <|
    if rows.isEmpty then do
      let (a, p') ← oneOf p
      let ds ← commandsOf T P s a (own a r).1
      need (decide (kind a = .unturned x) && !b && ds.all fun c => (c.writes ++ c.dropped).isEmpty) "FOR without rows, inside a transaction" (.ok (s, p', (own a r).2, if ds.isEmpty then [] else [.weighs s b ds]))
    else lapsStep kind go x fs c b vals s p r

def commitStep (go : Goer α) (c : Code) (s : Seen) (b : Bool) (p : Flow α) (r : Flow (Reading α)) : Except String (Reply α) := do
  let (a, p1) ← oneOf p
  let (s', p2, r', os) ← go c s true p1 r
  let (z, p') ← oneOf p2
  need (decide (kind a = .begins) && decide (kind z = .commits) && !b) "a transaction inside a transaction" (.ok (s', p', r', os))

/-! ### CREATE PROCEDURE and CALL -/

/-- 意味: `p` の最初の場所が、手続き `name` の CREATE PROCEDURE であること。 -/
def createsAt (name : String) : Flow α → Bool
  | .stmt a _ => match kind a with
    | .procedure n _ => decide (n = name)
    | _ => false
  | _ => false

/-- 意味: スクリプトが一度も呼び出さない手続きを作る文。何も読まない。 -/
def uncalledStep (what name : String) (s : Seen) (b : Bool) (p : Flow α) (r : Flow (Reading α)) : Except String (Reply α) := do
  let (_, p') ← oneOf p
  need (!b) "CREATE PROCEDURE inside a transaction" (.ok (s, p', r, [.accepted what name]))

/-- 意味: 部分を続けた数。 -/
def spine {β : Type} : Flow β → Nat
  | .done => 0
  | .stmt _ r | .raise _ r | .ifs _ _ _ _ _ r | .guarded _ _ _ r => spine r + 1

/-- 意味: 流れの最初の `n` 個の部分。 -/
def front {β : Type} : Nat → Flow β → Flow β
  | 0, _ | _, .done => .done
  | n + 1, .stmt a p => .stmt a (front n p)
  | n + 1, .raise a p => .raise a (front n p)
  | n + 1, .ifs a b c y z p => .ifs a b c y z (front n p)
  | n + 1, .guarded a b c p => .guarded a b c (front n p)

/-- 意味: CALL の前に読んだ、写す文 `cs` から、呼び出した側の変数の値を、本体の間に持つテーブルを決めたもの。引数でないテーブルに写してあれば、そのテーブル。例: 変数 `@0:x` を `@0:flowtract_arg_kept_0_0` に写してあれば、後者。 -/
def keptIn (hs : List ((String × Ty) × String)) (cs : List Copy) (x : String) : String :=
  ((cs.find? fun c => decide (c.src = x) && !(hs.map (·.2)).contains c.dst).map (·.dst)).getD x

/-- 意味: 式で渡した引数の、式。 -/
def valuesOf (args : List Argument) : List Expr := args.filterMap fun | .value e => some e | .variable _ => none

/-- 意味: 値を返す引数と、それを受け取る変数と、型。型は、本体の終わりに見える変数 `V` から取る。 -/
def outsIn (V : Scope) (ps : List Param) (args : List Argument) : List (String × String × Ty) :=
  (givesBack ps args).filterMap fun o => (V.lookup o.1).map fun t => (o.1, o.2, t.1)

/-- **CALL of a procedure that the script makes.** The body stands between two places; it is followed as it is written in CREATE PROCEDURE, whatever was read for it at another CALL.

意味: 手続き `n` の CALL を、引数の値を入れる文、本体、値を戻す文として読んだものから確かめること。`go` は、本体をたどる関数、`Q` は、ここまでに作った手続き。 -/
def callStep (go : Goer α) (Q : List (String × Procedure)) (n : String) (args : List Argument) (s : Seen) (b : Bool) (p : Flow α) (r : Flow (Reading α)) : Except String (Reply α) := do
  let (a, p1) ← oneOf p
  let d ← orElse "CALL of a procedure that the script has not made" (Q.lookup n)
  need (decide (kind a = .calls n d.params (givesBack d.params args)) && decide (d.params.length = args.length) && decide (s.depth + 1 < depthLimit)) "CALL: another procedure, other parameters or other variables than the written ones, or nested too deeply" <| do
    let y ← orElse "CALL: what was read before the body does not give the parameters the values of the arguments" (entersB P checkDepth s.vars (d.params.zip args) ((own a r).1.take args.length) ((own a r).1.drop args.length) keptIn)
    need (((own a r).1.take args.length).all (standsAt T s a)) "CALL: an argument that sees another scope than the written one" <| do
      let (s1, p2, r2, os) ← go d.body { s with vars := y.1.map fun h => (h.2, h.1.2, .keep), depth := s.depth + 1 } b p1 (own a r).2
      let (z, p') ← oneOf p2
      let _ ← orElse "CALL: what was read after the body does not give the variables of the caller their values" (leavesB P s.vars s1.vars d.params args (own z r2).1 (keptIn y.1 y.2) (outsIn s1.vars d.params args))
      let ms := touchedOf (front (spine (own a r).2 - spine r2) (own a r).2)
      need (decide (kind z = .backs n) && Seen.same { s with funs := s1.funs } s && s.vars.all fun v => !ms.contains (keptIn y.1 y.2 v.1)) "CALL: a body that makes a function, or changes a value that is kept for the caller"
        (.ok (s, p', (own z r2).2, ((valuesOf args).filter (!surelyB s ·)).map (.total s b) ++ os))

/-- **The test of the shape.** `fuel`: how many steps deep it may go, `Q`: the procedures that the script has made.

意味: 書かれた部分 `c` を、見えるもの `s` から、構文木 `p` と、読んだもの `r` の先頭に沿ってたどったもの。`b` は、トランザクションが開いていること。扱わない形か、読んだものが書かれたものと違えば、理由。 -/
def follow (Q : List (String × Procedure)) : (fuel : Nat) → Goer α
  | 0, _, _, _, _, _ => .error "a script that is nested too deeply"
  | n + 1, c, s, b, p, r => match c with
    | .skip => match p with
      | .stmt a p' => if kind a = .silent then .ok (s, p', r, []) else .ok (s, p, r, [])
      | _ => .ok (s, p, r, [])
    | .seq .start (.seq c .commit) => commitStep kind (follow Q n) c s b p r
    | .seq c d => do
      let (s1, p1, r1, os) ← follow Q n c s b p r
      let (s2, p2, r2, os') ← follow Q n d s1 b p1 r1
      .ok (s2, p2, r2, os ++ os')
    | .tables cs => tablesStep T P kind cs s b p r
    | .function m mode temp d => functionStep kind m mode temp d s b p r
    | .declare ns type l value => declareStep T P kind ns type l value s p r
    | .set m e => setStep T P kind m e s p r
    | .fields ns e => fieldsStep T P kind ns e s b p r
    | .ifs e c d => forkStep T kind (follow Q n) e c d s b p r
    | .hold m e c => holdStep T P kind (follow Q n) m e c s b p r
    | .raise _ => raiseStep s p r
    | .block c => blockStep (follow Q n) c s b p r
    | .guarded c h => guardStep (follow Q n) c h s b p r
    | .whilst e c => whilstStep T kind (follow Q n) e c s b p r
    | .repeats c e => repeatsStep T kind (follow Q n) e c s b p r
    | .loop (.seq c (.seq (.ifs e .leave .skip) d)) => loopStep T kind (follow Q n) e c d s b p r
    | .each x (.query q sorted) c => eachStep T P kind (follow Q n) x q sorted c s b p r
    | .passed what name => if createsAt kind name p then uncalledStep what name s b p r else passedStep T P kind what name s b p r
    | .loop _ => .error "LOOP in another form"
    | .execute e ns us => textStep T P kind e ns us s b p r
    | .call m args => callStep T P kind (follow Q n) Q m args s b p r
    | .outside name text args ts ns => outsideStep T P kind name text args ts ns s b p r
    | .procedure .. => .error "CREATE PROCEDURE at another place than among the statements of the script itself"
    | .zone _ => .error "SET @@time_zone"
    | .alter .. => .error "ALTER TABLE of columns"
    | .start | .commit | .rollback => .error "a transaction that is not ended with COMMIT"
    | .leave | .next | .return => .error "BREAK, CONTINUE or RETURN"

/-- 意味: 並んだ部分ごとに `follow` でたどること。CREATE PROCEDURE の後では、その手続きを呼び出せる。`Q` は、ここまでに作った手続き。 -/
def followAll (fuel : Nat) : Code → List (String × Procedure) → Seen → Flow α → Flow (Reading α) → Except String (Reply α)
  | .seq (.procedure n .replace ps body) d, Q, s, p, r => do
    let (a, p1) ← oneOf p
    need (decide (kind a = .procedure n ps)) "CREATE PROCEDURE of another procedure than the written one" <| do
      let (s', p', r', os) ← followAll fuel d ((n, ⟨ps, body⟩) :: Q) s p1 r
      .ok (s', p', r', .defines n ⟨ps, body⟩ :: os)
  | .seq .start d, Q, s, p, r => follow T P kind Q fuel (.seq .start d) s false p r
  | .seq c d, Q, s, p, r => do
    let (s1, p1, r1, os) ← follow T P kind Q fuel c s false p r
    let (s2, p2, r2, os') ← followAll fuel d Q s1 p1 r1
    .ok (s2, p2, r2, os ++ os')
  | c, Q, s, p, r => follow T P kind Q fuel c s false p r

end Flowtract.GoogleSql.Tree.Reference
