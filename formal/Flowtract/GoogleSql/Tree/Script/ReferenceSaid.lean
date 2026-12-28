import Flowtract.GoogleSql.Tree.Script.Fields
import Flowtract.GoogleSql.Tree.Script.ReferenceJoin

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceSaid — forms for which nothing is asked of the reading any more

`Matched` relates a written script to what was read for it by conditions on meanings. Here are the forms for which these conditions follow from facts that can be computed from the parse and from the statements that were read.

* `Says role P Γ code p r Γ'` — `code` is the parse: `p` is the script as `parse_script` gave it, with its loops written out, and `r` has the statements that were read at every place of `p`. `Γ` and `Γ'`: the variables before and
  after. A statement on tables has one read statement, a command on tables; a SET has one assignment; a DECLARE has one for each name; every condition is one that is written (`role`). Loops, blocks, EXECUTE IMMEDIATE, CALL,
  transactions, SET of several variables and statements read as none or as several have no rule here, so no `code` is said of them.
* `covered` — the same without `code`, so that it can be computed; `covered_said` gives a `code`.
* `said_matched` — then `Matched` holds.

**What an assignment says.** The analyzer is asked for the value as `CAST(e AS T)`, and its answer has the expression `e'` that is computed. `Assigns` says that `e'` is the written `e`, or the CAST of it where the documentation
says that the type is coerced. Not covered: a type with a length or a precision, an array (a variable may hold an empty array for a NULL one), and a constant that the analyzer has already turned into the type of the variable, unless
`code` is given with the constant that the answer has.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each)
open Control (Flow Out)

variable {α : Type} {W : World} {S : Meaning → Tables} {P : String → Bool} {rd wr : String → Prop}

/-- 意味: 書かれた文 1 つを読んだものとして、そのまま通る文。Flowtract が加える、条件の付いた文、落とす行の上の計算（`Command.query true`）と、変数への代入は、当たらない。 -/
def _root_.Flowtract.GoogleSql.Tree.Command.bare : Command → Bool
  | .dml .. | .create .. | .empty .. | .drop .. | .assert _ | .query false _ => true
  | .query true _ | .set .. | .gated .. => false

/-- 意味: スクリプトの場所の役目。

* `plain` — テーブルについての文か、条件
* `sets` — `SET x = e`
* `declares n` — 名前が `n` 個の DECLARE
* `other` — ほか -/
inductive Role where
  | plain | sets | declares (n : Nat) | other
  deriving DecidableEq

/-- 意味: 場所 `a` のために読んだものが `x` で、変数 `Γ` がどれも同じ型で見え、スクリプトの関数を呼ばないこと。 -/
def Stands (Γ : Scope) (a : α) (x : Reading α) : Prop := x.part = a ∧ x.on = true ∧ x.vars.defs = [] ∧ ∀ y ∈ Γ, x.vars y.1 = some y.2.1

/-- 意味: 型 `u` の変数に入れる値を計算する、読んだ式が `e'` で、書かれた式が `e` であること。`e'` は、`e` か、文書が暗黙に変換すると述べる組での、`e` の CAST である。`u` は、書き込んでも値の形が
変わらない型で、配列は当たらない。 -/
structure Assigns (u : Ty) (e e' : Expr) : Prop where
  type : (u.sql?.any fun s => s.storedAsIs) = true
  coerced : e.coercion u = .same ∨ e.coercion u = .cast
  value : e' = taken u e

/-- 意味: 読んだ文 `w` が、変数 `n` 1 つに、型 `u` の式 `e'` の値を入れるものであること。値は、1 行だけの走査から計算する。計算した列 `c0` を、そのまま入れるか、変数の型に CAST して入れる。 -/
inductive Puts (n : String) (u : Ty) : Expr → Original → Prop
  | same {c c0 : Col} {e' : Expr} {g : Head} : c.type = u → c0.type.sql?.isSome = true → Puts n u e' (.set ⟨[n], [c], [.col c0 false], .project ⟨[c0], false, []⟩ [(c0, e')] (.singleRow g)⟩)
  | cast {c c0 : Col} {e : Expr} {g : Head} : c.type = u → c0.type.sql?.isSome = true → e.type = c0.type →
      Puts n u (.cast u e false) (.set ⟨[n], [c], [.cast u (.col c0 false) false], .project ⟨[c0], false, []⟩ [(c0, e)] (.singleRow g)⟩)

/-- 意味: 場所 `a` の DECLARE か SET のために読んだ `x` が、変数 `n` に、書かれた式 `e` の値を入れるものであること。 -/
def Gave (Γ : Scope) (a : α) (u : Ty) (e : Expr) (n : String) (x : Reading α) : Prop := Stands Γ a x ∧ ∃ e', Assigns u e e' ∧ Puts n u e' x.stmt

/-- **The written script, by the statements that were read.**

意味: `code` が、構文木のスクリプト `p` を、場所ごとに読んだもの `r` の文と条件で書いたものであること。`Γ` と `Γ'` は、前と後に見える変数。普通に終わらない分岐の中は、読まないので、そこの `code` は、普通に終わらない
ことだけが求められる。RAISE の後ろは、行われないので、何も求めない。RAISE の伝える文言も問わない。 -/
inductive Says (W : World) (role : α → Role) (P : String → Bool) : Scope → Code → Flow α → Flow (Reading α) → Scope → Prop
  | done {Γ} : Says W role P Γ .skip .done .done Γ
  | stmt {Γ Γ' a p x r c q} : role a = .plain → Stands Γ a x → x.stmt = .other c → c.bare = true → (∀ n ∈ c.writes ++ c.dropped, P n = false) → Says W role P Γ q p r Γ' → Says W role P Γ (.seq (.tables [c]) q) (.stmt a p) (.stmt x r) Γ'
  | set {Γ Γ' a p x r n u e q} : role a = .sets → Gave Γ a u e n x → (n, u, .keep) ∈ Γ → P n = true → Says W role P Γ q p r Γ' → Says W role P Γ (.seq (.set n e) q) (.stmt a p) (.stmt x r) Γ'
  | declare {Γ Γ' a p xs r ns u type value q} : role a = .declares ns.length → ns ≠ [] → Each (Gave Γ a u (startValue u value)) ns xs → type.or (value.map (·.type)) = some u → ns.Nodup → (∀ n ∈ ns, n ∉ Γ.map (·.1)) →
      (∀ n ∈ ns, P n = true) → Says W role P ((ns.map fun n => (n, u, .keep)).reverse ++ Γ) q p r Γ' →
      Says W role P Γ (.seq (.declare ns type .keep value) q) (.stmt a p) (xs.foldr .stmt r) Γ'
  | raise {Γ Γ' e a p x r} : Says W role P Γ (.raise e) (.raise a p) (.raise x r) Γ'
  | ifs {Γ Γ' a a1 a2 x x1 x2 y n q py pn p ry rn r} : role a = .plain → Stands Γ a x → Says W role P Γ y py ry Γ → Says W role P Γ n pn rn Γ → Says W role P Γ q p r Γ' →
      Says W role P Γ (.seq (.ifs x.cond y n) q) (.ifs a a1 a2 py pn p) (.ifs x x1 x2 ry rn r) Γ'
  | failsYes {Γ Γ' a a1 a2 x x1 x2 y n q py pn p ry rn r} : role a = .plain → Stands Γ a x → y.Fails W → ry.fails = true → (∀ b ∈ ry.places, b.on = false) → Says W role P Γ n pn rn Γ →
      Says W role P Γ q p r Γ' → Says W role P Γ (.seq (.ifs x.cond y n) q) (.ifs a a1 a2 py pn p) (.ifs x x1 x2 ry rn r) Γ'
  | failsNo {Γ Γ' a a1 a2 x x1 x2 y n q py pn p ry rn r} : role a = .plain → Stands Γ a x → Says W role P Γ y py ry Γ → n.Fails W → rn.fails = true → (∀ b ∈ rn.places, b.on = false) →
      Says W role P Γ q p r Γ' → Says W role P Γ (.seq (.ifs x.cond y n) q) (.ifs a a1 a2 py pn p) (.ifs x x1 x2 ry rn r) Γ'

/-- 意味: `Stands` の検査。`Γ` は、見える変数の名前と型。 -/
def standsB [DecidableEq α] (Γ : List (String × Ty)) (a : α) (x : Reading α) : Bool :=
  decide (x.part = a) && x.on && x.vars.defs.isEmpty && Γ.all fun y => decide (x.vars y.1 = some y.2)

/-- 意味: 読んだ文 `w` が、`Puts` の形なら、変数の名前と、型と、計算する式。 -/
def putsOf : Original → Option (String × Ty × Expr)
  | .set ⟨[n], [c], [v], .project h [(c1, e)] (.singleRow _)⟩ =>
    if h = ⟨[c1], false, []⟩ ∧ c1.type.sql?.isSome = true then
      match v with
      | .col c0 false => if c0 = c1 then some (n, c.type, e) else none
      | .cast t (.col c0 false) false => if c0 = c1 ∧ t = c.type ∧ e.type = c1.type then some (n, c.type, .cast t e false) else none
      | _ => none
    else none
  | _ => none

/-- 意味: 読んだものが、変数に、その型の式の値を入れるものなら、変数の名前と、型と、式。 -/
def gaveB [DecidableEq α] (Γ : List (String × Ty)) (a : α) (x : Reading α) : Option (String × Ty × Expr) :=
  if standsB Γ a x then (putsOf x.stmt).filter fun y => (y.2.1.sql?.any fun s => s.storedAsIs) && decide (y.2.2.coercion y.2.1 = .same) else none

/-- 意味: 分岐の 2 つの部分のうち、扱う形（`y`、`n`）でない方は、必ず失敗し、読まないものであること。両方とも扱う形でなければ、偽。 -/
def armsB (y n : Bool) (ry rn : Flow (Reading α)) : Bool := match y, n with
  | true, true => true
  | true, false => rn.fails && rn.places.all fun b => !b.on
  | false, true => ry.fails && ry.places.all fun b => !b.on
  | false, false => false

/-- A DECLARE of several names is not computed here: there is no test whether two expressions are equal.

意味: `p` と `r` が、`Says` の扱う形なら、後に見える変数の名前と型。計算できる。名前が 2 つ以上の DECLARE は、扱う形であっても「なし」。 -/
def covered [DecidableEq α] (role : α → Role) (P : String → Bool) : List (String × Ty) → Flow α → Flow (Reading α) → Option (List (String × Ty))
  | Γ, .done, .done => some Γ
  | Γ, .stmt a p, .stmt x r => match role a with
    | .plain => match x.stmt with
      | .other c => if standsB Γ a x && c.bare && (c.writes ++ c.dropped).all (!P ·) then covered role P Γ p r else none
      | _ => none
    | .sets => match gaveB Γ a x with
      | some (n, u, _) => if (n, u) ∈ Γ ∧ P n = true then covered role P Γ p r else none
      | none => none
    | .declares 1 => match gaveB Γ a x with
      | some (n, u, _) => if n ∉ Γ.map (·.1) ∧ P n = true then covered role P ((n, u) :: Γ) p r else none
      | none => none
    | _ => none
  | Γ, .raise .., .raise .. => some Γ
  | Γ, .ifs a _ _ py pn p, .ifs x _ _ ry rn r =>
    if role a = .plain ∧ standsB Γ a x = true ∧ armsB (decide (covered role P Γ py ry = some Γ)) (decide (covered role P Γ pn rn = some Γ)) ry rn = true then covered role P Γ p r else none
  | _, _, _ => none

theorem fails_raise (W : World) (e : Option Expr) : (Code.raise e).Fails W := by
  intro n m t h
  obtain ⟨_, hr⟩ := run_step W n
  rw [hr] at h
  cases h

theorem Says.trail {role : α → Role} {Γ Γ' : Scope} {code : Code} {p : Flow α} {r : Flow (Reading α)} (h : Says W role P Γ code p r Γ') : code.trail = code := by
  induction h with
  | done | raise => rfl
  | stmt _ _ _ _ _ _ ih | set _ _ _ _ _ ih | declare _ _ _ _ _ _ _ _ ih | ifs _ _ _ _ _ _ _ ih | failsYes _ _ _ _ _ _ _ _ ih | failsNo _ _ _ _ _ _ _ _ ih => exact congrArg (Code.seq _) ih

/-- 意味: 変数の名前と型から、制限の無い変数の並びにしたもの。 -/
def keeping (Γ : List (String × Ty)) : Scope := Γ.map fun y => (y.1, y.2, .keep)

theorem standsB_ok [DecidableEq α] {Γ : List (String × Ty)} {a : α} {x : Reading α} (h : standsB Γ a x = true) : Stands (keeping Γ) a x := by
  simp only [standsB, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, List.all_eq_true] at h
  refine ⟨h.1.1.1, h.1.1.2, h.1.2, fun y hy => ?_⟩
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
  exact h.2 z hz

theorem putsOf_ok {w : Original} {n : String} {u : Ty} {e : Expr} (h : putsOf w = some (n, u, e)) : Puts n u e w := by
  unfold putsOf at h
  split at h
  · split at h
    · rename_i hc
      obtain ⟨rfl, h1⟩ := hc
      split at h
      · split at h
        · rename_i e0; subst e0; cases h; exact .same rfl h1
        · cases h
      · split at h
        · rename_i e0; obtain ⟨rfl, rfl, e1⟩ := e0; cases h; exact .cast rfl h1 e1
        · cases h
      · cases h
    · cases h
  · cases h

theorem gaveB_ok [DecidableEq α] {Γ : List (String × Ty)} {a : α} {x : Reading α} {n : String} {u : Ty} {e : Expr} (h : gaveB Γ a x = some (n, u, e)) : Gave (keeping Γ) a u e n x := by
  unfold gaveB at h
  split at h
  · rename_i h1
    obtain ⟨h2, h3⟩ := Option.filter_eq_some_iff.1 h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
    exact ⟨standsB_ok h1, e, ⟨h3.1, .inl h3.2, by unfold taken; rw [h3.2]; rfl⟩, putsOf_ok h2⟩
  · cases h

/-- 題名: 計算で確かめた形のスクリプトには、読んだ文と条件で書いた、もとのスクリプトがある

変数:
* `W` — スクリプトの周り
* `role` — 場所の役目
* `P` — 変数のテーブルの名前であること
* `p` — 構文木のスクリプト
* `r` — 場所ごとに読んだもの
* `Γ`、`Γ'` — 前と後に見える変数 -/
theorem covered_said [DecidableEq α] (W : World) {role : α → Role} : ∀ {p : Flow α} {r : Flow (Reading α)} {Γ Γ' : List (String × Ty)}, covered role P Γ p r = some Γ' → ∃ code, Says W role P (keeping Γ) code p r (keeping Γ')
  | .done, .done, _, _, h => by cases h; exact ⟨_, .done⟩
  | .stmt a p, .stmt x r, Γ, _, h => by
    unfold covered at h
    split at h
    · rename_i hr
      split at h
      · rename_i c hc
        split at h
        · rename_i h1
          simp only [Bool.and_eq_true] at h1
          obtain ⟨q, hq⟩ := covered_said W h
          exact ⟨_, .stmt hr (standsB_ok h1.1.1) hc h1.1.2 (fun n hn => by simpa using List.all_eq_true.1 h1.2 n hn) hq⟩
        · cases h
      · cases h
    · rename_i hr
      split at h
      · rename_i n u e hg
        split at h
        · rename_i h1
          obtain ⟨q, hq⟩ := covered_said W h
          exact ⟨_, .set hr (gaveB_ok hg) (List.mem_map.2 ⟨(n, u), h1.1, rfl⟩) h1.2 hq⟩
        · cases h
      · cases h
    · rename_i hr
      split at h
      · rename_i n u e hg
        split at h
        · rename_i h1
          obtain ⟨q, hq⟩ := covered_said W h
          exact ⟨_, .declare (ns := [n]) (xs := [x]) (type := some u) (value := some e) hr (by simp) ⟨gaveB_ok hg, trivial⟩ rfl (by simp) (fun m hm => by
            cases List.mem_singleton.1 hm; simpa [keeping] using h1.1) (fun m hm => by cases List.mem_singleton.1 hm; exact h1.2) hq⟩
        · cases h
      · cases h
    · cases h
  | .raise .., .raise .., _, _, _ => ⟨.raise none, .raise⟩
  | .ifs a _ _ py pn p, .ifs x _ _ ry rn r, Γ, _, h => by
    unfold covered at h
    split at h
    · rename_i h1
      obtain ⟨h1, h2, h5⟩ := h1
      unfold armsB at h5
      have h2 := standsB_ok h2
      obtain ⟨q, hq⟩ := covered_said W h
      split at h5
      · rename_i e1 e2; obtain ⟨y, hy⟩ := covered_said W (of_decide_eq_true e1); obtain ⟨n, hn⟩ := covered_said W (of_decide_eq_true e2); exact ⟨_, .ifs h1 h2 hy hn hq⟩
      · rename_i e1 _; obtain ⟨y, hy⟩ := covered_said W (of_decide_eq_true e1)
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h5
        exact ⟨_, .failsNo h1 h2 hy (fails_raise W none) h5.1 h5.2 hq⟩
      · rename_i _ e2; obtain ⟨n, hn⟩ := covered_said W (of_decide_eq_true e2)
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h5
        exact ⟨_, .failsYes h1 h2 (fails_raise W none) h5.1 h5.2 hn hq⟩
      · cases h5
    · cases h
  | .guarded .., _, _, _, h | .done, .stmt .., _, _, h | .done, .raise .., _, _, h | .done, .ifs .., _, _, h | .done, .guarded .., _, _, h | .stmt .., .done, _, _, h | .stmt .., .raise .., _, _, h | .stmt .., .ifs .., _, _, h
  | .stmt .., .guarded .., _, _, h | .raise .., .done, _, _, h | .raise .., .stmt .., _, _, h | .raise .., .ifs .., _, _, h | .raise .., .guarded .., _, _, h | .ifs .., .done, _, _, h | .ifs .., .stmt .., _, _, h
  | .ifs .., .raise .., _, _, h | .ifs .., .guarded .., _, _, h => by simp [covered] at h

/-- 意味: 読んだ文と条件のどれも、`rd` の名前だけを読み、`wr` の名前だけを書くこと。読まない所には、何も求めない。変数に値を入れる文では、値の問い合わせについて求める。 -/
def _root_.Flowtract.GoogleSql.Tree.Reading.Uses (rd wr : String → Prop) (a : Reading α) : Prop :=
  a.on = true → a.cond.Meets (.within rd) ∧ (∀ c, a.stmt = .other c → c.Meets (.within rd) ∧ ∀ n ∈ c.writes ++ c.dropped, wr n) ∧ ∀ b, a.stmt = .set b → b.scan.Meets (.within rd)

theorem map_stmt {β γ : Type} {h : β → γ} {f : Flow β} {x : γ} {r : Flow γ} (hf : f.map h = .stmt x r) : ∃ a g, f = .stmt a g ∧ h a = x ∧ g.map h = r := by
  cases f <;> cases hf
  exact ⟨_, _, rfl, rfl, rfl⟩

theorem map_ifs {β γ : Type} {h : β → γ} {f : Flow β} {x x1 x2 : γ} {ry rn r : Flow γ} (hf : f.map h = .ifs x x1 x2 ry rn r) :
    ∃ c a b y n g, f = .ifs c a b y n g ∧ h c = x ∧ y.map h = ry ∧ n.map h = rn ∧ g.map h = r := by
  cases f <;> cases hf
  exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl⟩

theorem map_run {β γ : Type} {h : β → γ} : ∀ {xs : List γ} {f : Flow β} {r : Flow γ}, f.map h = xs.foldr .stmt r → ∃ (as : List β) (g : Flow β), f = as.foldr .stmt g ∧ as.map h = xs ∧ g.map h = r
  | [], f, _, hf => ⟨[], f, rfl, rfl, hf⟩
  | _ :: _, _, _, hf => by
    obtain ⟨a, g, rfl, rfl, hg⟩ := map_stmt hf
    obtain ⟨as, g, rfl, rfl, hr⟩ := map_run hg
    exact ⟨a :: as, g, rfl, rfl, hr⟩

theorem stmts_places {β : Type} {r : Flow β} : ∀ {xs : List β}, (xs.foldr Flow.stmt r).places = xs ++ r.places
  | [] => rfl
  | _ :: xs => congrArg (List.cons _) (stmts_places (xs := xs))

theorem unread_places {f : Flow (List Nat × Reading α)} (h : ∀ b ∈ (f.map (·.2)).places, b.on = false) : ∀ a ∈ f.places, ¬ (places α).read a := fun a ha e => by
  have h1 := h a.2 (by rw [places_map]; exact List.mem_map_of_mem ha)
  have e : a.2.on = true := e
  rw [h1] at e; cases e

/-! ## An assignment that was read -/

/-- 題名: 1 行だけの走査で値を計算して変数に入れる文は、その式を計算する

変数:
* `n` — 変数の名前
* `u` — 変数の型
* `e` — 式
* `b` — 読んだ代入 -/
theorem Puts.computes {n : String} {u : Ty} {e : Expr} {b : Assign} (h : Puts n u e (.set b)) (hu : u.sql?.isSome = true) : b.tables = [n] ∧ b.cols.map (·.type) = [u] ∧ Computes b [e] := by
  have one : ∀ {N : Meaning} {T : Tables} {c0 : Col} {e : Expr} {g : Head}, c0.type.sql?.isSome = true →
      (∀ v, Expr.Ev N (.mk T []) .empty .empty e (.ok v) → ∃ r, Scan.Ev N (.mk T []) .empty (.project ⟨[c0], false, []⟩ [(c0, e)] (.singleRow g)) (.ok [r]) ∧ r c0.id = some v) ∧
      ∀ x, Expr.Ev N (.mk T []) .empty .empty e (.error x) → ∃ y, Scan.Ev N (.mk T []) .empty (.project ⟨[c0], false, []⟩ [(c0, e)] (.singleRow g)) (.error y) := fun {N T c0 e g} h0 => by
    obtain ⟨h1, h2⟩ := layered_permits (M := N) (x := .mk T []) (o := .empty) (cs := [(c0, e)]) (g := g) (by simp) (by simpa using h0)
    refine ⟨fun v hv => ?_, fun x hx => h2 x (fun c hc => ?_) (.err List.mem_cons_self hx)⟩
    · obtain ⟨r, h3, h4⟩ := h1 [v] (.cons hv .nil)
      refine ⟨r, h3, ?_⟩
      cases hr : r c0.id with
      | none => simp [Asn.vals, List.mapM_cons, hr] at h4
      | some w => simpa [Asn.vals, List.mapM_cons, hr] using h4
    · cases List.mem_singleton.1 hc; exact ⟨_, hx⟩
  cases h with
  | @same c c0 _ g hc h0 =>
    subst hc
    refine ⟨rfl, rfl, fun N T => ⟨fun vs hv => ?_, fun _ x hx => ?_⟩⟩
    · cases hv with
      | cons hv h3 =>
        cases h3
        obtain ⟨r, h1, h2⟩ := (one h0).1 _ hv
        exact (Assign.query_iff (by simp) rfl (by simpa using hu)).2 ⟨r, h1, .cons (.col h2) .nil⟩
    · cases hx with
      | err hm hx => cases List.mem_singleton.1 hm; obtain ⟨y, hy⟩ := (one (g := g) h0).2 _ hx; exact ⟨y, .err (.input (List.mem_singleton.2 rfl) hy)⟩
  | @cast c c0 e g hc h0 ht =>
    subst hc
    refine ⟨rfl, rfl, fun N T => ⟨fun vs hv => ?_, fun _ x hx => ?_⟩⟩
    · cases hv with
      | cons hv h3 =>
        cases h3
        cases hv with
        | cast hv hc =>
          obtain ⟨r, h1, h2⟩ := (one h0).1 _ hv
          exact (Assign.query_iff (by simp) rfl (by simpa using hu)).2 ⟨r, h1, .cons (.cast (.col h2) (by rw [Expr.type, ← ht]; exact hc)) .nil⟩
    · cases hx with
      | err hm hx =>
        cases List.mem_singleton.1 hm
        cases hx with
        | cast hv hc =>
          obtain ⟨r, h1, h2⟩ := (one (g := g) h0).1 _ hv
          exact ⟨x, .err (.projectErr h1 (.err List.mem_cons_self (.err List.mem_cons_self (.cast (.col h2) (by rw [Expr.type, ← ht]; exact hc)))))⟩
        | castErr hv => obtain ⟨y, hy⟩ := (one (g := g) h0).2 _ hv; exact ⟨y, .err (.input (List.mem_singleton.2 rfl) hy)⟩

theorem Puts.reads {n : String} {u : Ty} {e : Expr} {b : Assign} (h : Puts n u e (.set b)) {rd : String → Prop} (hb : b.scan.Meets (.within rd)) : e.Meets (.within rd) := by
  cases h with
  | same => simp only [Scan.Meets, Computed.Meets] at hb; exact hb.1.1
  | cast => simp only [Scan.Meets, Computed.Meets] at hb; exact ⟨trivial, hb.1.1⟩

theorem Puts.assign {n : String} {u : Ty} {e : Expr} {w : Original} (h : Puts n u e w) : ∃ b, w = .set b := by cases h <;> exact ⟨_, rfl⟩

theorem Assigns.reads {u : Ty} {e e' : Expr} (h : Assigns u e e') {rd : String → Prop} (he : e'.Meets (.within rd)) : e.Meets (.within rd) := by
  rw [h.value] at he
  unfold taken at he
  split at he
  · exact he.2
  · exact he

theorem Assigns.known {u : Ty} {e e' : Expr} (h : Assigns u e e') : u.sql?.isSome = true := by
  have := h.type
  cases hu : u.sql? with
  | none => rw [hu] at this; cases this
  | some => rfl

theorem Assigns.takes {u : Ty} {e e' : Expr} (h : Assigns u e e') (M : Meaning) : Takes M u .keep e e' := by
  obtain ⟨s, hs, ha⟩ := (Option.any_eq_true ..).1 h.type
  exact takes_taken h.coerced (h.value ▸ .keep _) fun _ _ v _ => settled_plain hs ha v

theorem Assigns.steady {u : Ty} {e e' : Expr} (h : Assigns u e e') : Ty.steady u = true := by
  have := h.type
  cases hu : u.sql? with
  | none => rw [hu] at this; cases this
  | some s =>
    rw [hu] at this
    unfold Ty.steady
    split
    · rename_i t
      simp only [Ty.sql?, Option.map_eq_some_iff] at hu
      obtain ⟨s', _, rfl⟩ := hu
      simp [Core.SqlType.storedAsIs] at this
    · rw [hu]; exact this

/-- The statements that were read for the names of one DECLARE. -/
theorem gave_gives {Can : List Nat × Reading α → Nat → Meaning → Prop} (hC : ∀ a k, a.2.on = true → Can a k (W.meaning k k none)) {Γ : Scope} {a0 : α} {u : Ty} {e : Expr} :
    ∀ {ns : List String} {as : List (List Nat × Reading α)}, Each (Gave Γ a0 u e) ns (as.map (·.2)) → (∀ a ∈ as, a.2.Uses rd wr) →
      Each (GivesOne (W.frozen S) Can (places α) { vars := Γ } u .keep e) ns as ∧ (ns ≠ [] → e.Meets (.within rd) ∧ u.sql?.isSome = true ∧ Ty.steady u = true)
  | [], [], _, _ => ⟨trivial, fun h => absurd rfl h⟩
  | n :: ns, a :: as, ⟨⟨h1, e', h2, h4⟩, hs⟩, hu => by
    obtain ⟨b, hb⟩ := h4.assign
    rw [hb] at h4
    obtain ⟨c1, c2, c3⟩ := h4.computes h2.known
    exact ⟨⟨⟨timely_all (W := W.frozen S) (fun j k h => by cases h rfl; exact hC a _ h1.2.1), .flat h1.2.2.2 h1.2.2.1 (fun f d h => by unfold definition at h; split at h <;> cases h),
      b, e', hb, c1, c2, c3, fun _ M _ => h2.takes M⟩, (gave_gives hC hs fun b hb => hu b (List.mem_cons_of_mem _ hb)).1⟩,
      fun _ => ⟨h2.reads (h4.reads ((hu a List.mem_cons_self h1.2.1).2.2 _ hb)), h2.known, h2.steady⟩⟩
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

/-- **For these forms the reading is the written script.**

題名: 書かれた文を 1 つずつ、そのまま読んだスクリプトは、書かれたスクリプトに対応する

変数:
* `W` — スクリプトの周り
* `rd` — 読む名前
* `wr` — 書く名前
* `S` — 前からあるものの内容
* `role` — 場所の役目
* `P` — 変数のテーブルの名前であること
* `Can` — 場所ごとの、選べる意味。どの場所でも、`W` のどの時刻の意味も選べる
* `code` — 書かれたスクリプト
* `p` — 構文木のスクリプト
* `r` — 場所ごとに読んだもの
* `Γ`、`Γ'` — 前と後に見える変数
* `f` — `r` に、場所の印を付けたもの -/
theorem said_matched {role : α → Role} {Can : List Nat × Reading α → Nat → Meaning → Prop} (hC : ∀ a k, a.2.on = true → Can a k (W.meaning k k none)) {code : Code} {p : Flow α} {r : Flow (Reading α)} {Γ Γ' : Scope}
    (h : Says W role P Γ code p r Γ') : ∀ (f : Flow (List Nat × Reading α)), f.map (·.2) = r → (∀ a ∈ r.places, a.Uses rd wr) → Matched W S P rd wr Can (places α) { vars := Γ } code f { vars := Γ' } := by
  have sees : ∀ {Γ : Scope} {a : α} {x : Reading α}, Stands Γ a x → VarTypes.Sees x.vars { vars := Γ } := fun h => .flat h.2.2.2 h.2.2.1 fun f d h => by unfold definition at h; split at h <;> cases h
  have can : ∀ {Γ : Scope} (a : List Nat × Reading α), a.2.on = true → ∀ j k, (({ vars := Γ } : Scene).saved = none → j = k) → Can a j (W.meaning j k ({ vars := Γ } : Scene).zone) :=
    fun a ha j k h => by cases h rfl; exact hC a _ ha
  have test : ∀ {Γ : Scope} {a : List Nat × Reading α}, a.2.on = true → (W.frozen S).Timely { vars := Γ } (Can a) (fun N m => (W.frozen S).Eval N m a.2.cond) := fun ha => timely_all (W := W.frozen S) (can _ ha)
  induction h with
  | done => intro f hf _; cases f <;> cases hf; exact .skip
  | raise => intro f hf _; cases f <;> cases hf; exact .dead (fails_raise W _) rfl nofun
  | stmt _ h1 h5 _ h6 _ ih =>
    intro f hf hu
    obtain ⟨a, g, rfl, rfl, rfl⟩ := map_stmt hf
    have h3 := h1.2.1
    have u := (hu a.2 List.mem_cons_self h3).2.1 _ h5
    refine .seq (f := .stmt a .done) (.tables (as := [a]) (I := fun _ _ _ => True) ?_ ?_ (.inl rfl) ?_ (Covers.refl _) (fun _ _ _ _ => trivial) ?_) (ih _ rfl fun b hb => hu b (List.mem_cons_of_mem _ hb))
    · intro c hc; cases List.mem_singleton.1 hc; exact u
    · intro c hc; cases List.mem_singleton.1 hc; exact u.2
    · exact timely_all (W := W.frozen S) fun j k h b hb => by cases List.mem_singleton.1 hb; exact can _ h3 j k h
    · exact ⟨⟨sees h1, h5, h6⟩, trivial⟩
  | @set Γ _ a0 _ x _ n u e _ _ hg hn hp _ ih =>
    intro f hf hu
    obtain ⟨a, g, rfl, rfl, rfl⟩ := map_stmt hf
    obtain ⟨h1, e', h2, h4⟩ := hg
    obtain ⟨b, hb⟩ := h4.assign
    rw [hb] at h4
    obtain ⟨c1, c2, c3⟩ := h4.computes h2.known
    have m := h2.reads (h4.reads ((hu a.2 List.mem_cons_self h1.2.1).2.2 _ hb))
    exact .seq (f := .stmt a .done) (.set m (timely_all (W := W.frozen S) (can _ h1.2.1)) (sees h1) hb c1 c2 c3 (fun _ M _ => h2.takes M) hn hp h2.known h2.steady) (ih _ rfl fun b hb => hu b (List.mem_cons_of_mem _ hb))
  | @declare Γ _ a0 _ xs _ ns u type value _ _ hne hg hty hd hn hp _ ih =>
    intro f hf hu
    obtain ⟨as, g, rfl, rfl, rfl⟩ := map_run (h := fun x : List Nat × Reading α => x.2) hf
    rw [stmts_places] at hu
    have rest := ih _ rfl fun b hb => hu b (List.mem_append_right _ hb)
    have split : as.foldr Flow.stmt g = (as.foldr Flow.stmt Flow.done).append g := by
      clear hf hg hu
      induction as with
      | nil => rfl
      | cons a as ih => exact congrArg (Flow.stmt a) ih
    rw [split]
    obtain ⟨e1, e2⟩ := gave_gives hC hg fun a ha => hu a.2 (List.mem_append_left _ (List.mem_map_of_mem ha))
    obtain ⟨e2, e3, e4⟩ := e2 hne
    exact .seq (.declare (fun e he => by cases he; exact e2) e1 hty hd hn hp e3 e4) rest
  | ifs _ h1 _ _ _ i1 i2 i3 =>
    intro f hf hu
    obtain ⟨c, a, b, f, g, r, rfl, rfl, rfl, rfl, rfl⟩ := map_ifs hf
    simp only [Flow.places, List.mem_cons, List.mem_append] at hu
    exact .seq (f := .ifs c a b f g .done) (.ifs (hu _ (.inl rfl) h1.2.1).1 (test h1.2.1) (sees h1) (i1 _ rfl fun b hb => hu b (.inr (.inl hb))) (i2 _ rfl fun b hb => hu b (.inr (.inr (.inl hb)))))
      (i3 _ rfl fun b hb => hu b (.inr (.inr (.inr hb))))
  | failsYes _ h1 h5 h6 h7 _ _ i2 i3 =>
    intro f hf hu
    obtain ⟨c, a, b, f, g, r, rfl, rfl, rfl, rfl, rfl⟩ := map_ifs hf
    simp only [Flow.places, List.mem_cons, List.mem_append] at hu
    exact .seq (f := .ifs c a b f g .done) (.ifs (hu _ (.inl rfl) h1.2.1).1 (test h1.2.1) (sees h1) (.dead h5 (by rwa [map_fails] at h6) (unread_places h7)) (i2 _ rfl fun b hb => hu b (.inr (.inr (.inl hb)))))
      (i3 _ rfl fun b hb => hu b (.inr (.inr (.inr hb))))
  | failsNo _ h1 _ h5 h6 h7 _ i1 i3 =>
    intro f hf hu
    obtain ⟨c, a, b, f, g, r, rfl, rfl, rfl, rfl, rfl⟩ := map_ifs hf
    simp only [Flow.places, List.mem_cons, List.mem_append] at hu
    exact .seq (f := .ifs c a b f g .done) (.ifs (hu _ (.inl rfl) h1.2.1).1 (test h1.2.1) (sees h1) (i1 _ rfl fun b hb => hu b (.inr (.inl hb))) (.dead h5 (by rwa [map_fails] at h6) (unread_places h7)))
      (i3 _ rfl fun b hb => hu b (.inr (.inr (.inr hb))))

end Flowtract.GoogleSql.Tree.Reference
