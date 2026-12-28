import Flowtract.GoogleSql.Tree.Script.Called

/-!
# Flowtract.GoogleSql.Tree.Script.Variables — reading a variable, and reading its one-row table

The meaning of a statement that reads variables is given here without any table: a read is a function without arguments, whose one
result is the value the variable has when the statement begins (`Meaning.reading`). The translation cannot use such a function, because
the value is no constant of the query. It holds every variable in a table with one row and writes the statement over these tables: a
read becomes a subquery on the table, or a column of the table joined to the rows on which the expression is computed.

`Scan.Reads` relates a query to one written so. `Scan.Ev.reads` says that every outcome of the query as it was written is an
outcome of the query over the tables. This is the direction on which a proof about the translated statement rests.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err)

/-! ## The meaning of a read -/

/-- 意味: 変数を読むことを表す関数の名前の、始まり。解析器の答えに、この名前の関数は無い。 -/
def variablePrefix : String := "Flowtract:$variable:"

/-- 意味: 関数が、変数を読むことを表すなら、その変数。変数は、値を持つテーブルの名前で指す。 -/
def Fn.variable? (f : Fn) : Option String :=
  if variablePrefix.toList.isPrefixOf f.name.toList then some (String.ofList (f.name.toList.drop variablePrefix.length)) else none

/-- 意味: 文が始まるときに変数が持つ、型と値（変数でない名前では「なし」）と、文が呼ぶ関数の定義。 -/
structure Values where
  value : String → Option (Ty × Value)
  defs : List (String × FunDef) := []

instance : CoeFun Values fun _ => String → Option (Ty × Value) := ⟨Values.value⟩

/-- 意味: テーブルの名前が変数のものなら、その変数の型。それと、文が呼ぶ関数の定義。 -/
structure VarTypes where
  type : String → Option Ty
  defs : List (String × FunDef) := []

instance : CoeFun VarTypes fun _ => String → Option Ty := ⟨VarTypes.type⟩

/-- 意味: 変数の値が、どれも変数の型の値として与えられ、関数の定義が同じであること。 -/
def Typed (τ : VarTypes) (V : Values) : Prop := (∀ n, τ n = (V n).map (·.1)) ∧ V.defs = τ.defs

/-- **One call and the function it calls.** A statement that was read has a definition for each of its calls, under the name of the call; the script as it is written has one for each function, under the
name of the function. Both answer the same call.

意味: 定義の名前 `n` が、呼び出しの名前 `f` そのものか、`f` の呼ぶ関数の名前（`calledOwn`）であること。 -/
def answersTo (n f : String) : Bool := n == f || n == calledOwn f

/-- 意味: 関数の名前が、スクリプトの関数の呼び出しを表すなら、その定義。`ds` の先にあるもの。 -/
def definition (ds : List (String × FunDef)) (f : Fn) : Option FunDef :=
  if f.variable? = none ∧ f.name ∉ lazyNames ∧ calledPrefix.toList.isPrefixOf f.name.toList = true then (ds.find? fun x => answersTo x.1 f.name).map (·.2) else none

/-- **The meaning of the functions where variables have the values `V`.** A read has exactly one outcome, the value. A call of a function of the script has the
outcomes of its body, once the arguments are computed. A part of the body that is computed apart, such as a subquery, can fail without the rest of the call (`inside`): `Fn.inside` has the errors of such a part, and nothing else.

意味: 変数の値が `V` であるときの、関数の意味。変数を読むことの結果は、その変数の値だけで、失敗しない。`V` が定義する関数の結果は、引数の値の上で本体を計算した
結果である。本体の中の、別に計算される部分は、呼び出しを待たずに失敗しうる。ほかの関数の意味は `M` のまま。 -/
def Meaning.reading (M : Meaning) (V : Values) : Meaning :=
  { M with
    scalar := fun f ps t vs res => match f.variable? with
      | some n => (vs = [] ∧ ∃ v, V n = some (t, v) ∧ res = .ok v) ∨ ∃ g is, f = g.inside ∧ ps = (0 :: is).map (fun i : Nat => (i : Int)) ∧
        match definition V.defs g with
          | some d => ∃ e, res = .error e ∧ d.Hidden M is vs e
          | none => M.inside g is ∧ M.scalar f ps t vs res
      | none => match definition V.defs f with
        | some d => d.type = t ∧ d.Ev M vs res
        | none => M.scalar f ps t vs res
    form := fun f ps rs res => f.variable? = none ∧ definition V.defs f = none ∧ M.form f ps rs res
    apart := fun f => f.variable? = none ∧ definition V.defs f = none ∧ M.apart f
    inside := fun f is => match definition V.defs f with
      | some d => d.Hides M is
      | none => M.inside f is }

/-- **The meaning of the functions of a script, whose bodies may call the ones made before them.** The definitions are the newest first.

意味: `M` に、スクリプトの関数の定義 `ds`（新しいものが先）の意味を加えたもの。本体の中の、スクリプトの関数の呼び出しは、それより前に作った定義を呼ぶ。 -/
def Meaning.define (M : Meaning) : List (String × FunDef) → Meaning
  | [] => M
  | d :: ds => (M.define ds).reading ⟨fun _ => none, [d]⟩

theorem definition_variable {ds : List (String × FunDef)} {f : Fn} {n : String} (h : f.variable? = some n) : definition ds f = none := by
  unfold definition; rw [ite_eq_right]; rw [h]; rintro ⟨h, -⟩; cases h

theorem Fn.inside_variable (f : Fn) : ∃ n, f.inside.variable? = some n := by
  have h : variablePrefix.toList.isPrefixOf f.inside.name.toList = true := by
    simp only [Fn.inside, variablePrefix, String.toList_append]
    rfl
  exact ⟨_, by unfold Fn.variable?; rw [ite_eq_left h]⟩

theorem Fn.inside_inj {f g : Fn} (h : f.inside = g.inside) : f = g := by
  cases f; cases g
  simp only [Fn.inside, Fn.mk.injEq] at h ⊢
  refine ⟨?_, h.2⟩
  have h1 := congrArg String.toList h.1
  simp only [String.toList_append, List.append_cancel_left_eq] at h1
  exact String.toList_inj.1 h1

theorem definition_ok {ds : List (String × FunDef)} {f : Fn} {d : FunDef} (h : definition ds f = some d) : f.variable? = none ∧ f.name ∉ lazyNames := by
  unfold definition at h
  split at h
  · rename_i h1; exact ⟨h1.1, h1.2.1⟩
  · cases h

theorem definition_none {ds : List (String × FunDef)} {f : Fn} (h : f.name ∈ lazyNames) : definition ds f = none := by
  cases hd : definition ds f with
  | none => rfl
  | some d => exact absurd h (definition_ok hd).2

/-- 意味: 定数か列。 -/
def Expr.bare : Expr → Bool
  | .lit .. | .col .. => true
  | _ => false

mutual
/-- 意味: 計算しても失敗しない引数。定数、列、変数と、本体が定数か列である関数を、そのような引数で呼んだもの。`ds` は、関数の定義。 -/
def Expr.quiet (ds : List (String × FunDef)) : Expr → Bool
  | .lit .. | .col .. => true
  | .call f _ as => (f.variable?.isSome && as.isEmpty) || ((definition ds f).any (fun d => d.body.bare) && Exprs.quiet ds as)
  | _ => false
def Exprs.quiet (ds : List (String × FunDef)) : List Expr → Bool
  | [] => true
  | a :: as => a.quiet ds && Exprs.quiet ds as
end

/-- 意味: 関数 `d` の引数 `as` を、本体の中に置いた `cs` に代えてよいこと。失敗しうる引数は、本体の、必ず計算される所でちょうど 1 度だけ読む。`ds` は、文が呼ぶ関数の定義。 -/
structure FunDef.Takes (ds : List (String × FunDef)) (d : FunDef) (as cs : List Expr) : Prop where
  type : d.body.type = d.type
  value : partOf d.body = none
  ids : (d.params.map (·.id)).Nodup
  count : as.length = d.params.length
  plain : ∀ a ∈ as, partOf a = none
  fitting : Fitted (d.params.zip cs)
  once : ∀ w ∈ d.params.zip as, w.2.quiet ds = true ∨ d.body.needs w.1 = true

/-! ## The table of a variable -/

/-- 意味: 型が `t` の変数の値を、変数のテーブルに持つときの型。配列は、フィールドが 1 つの STRUCT に入れる。テーブルに書くと、NULL の配列は
空の配列になるが、NULL の STRUCT は NULL のまま残るからである。 -/
def heldIn (t : Ty) : Ty := match t with
  | .array _ => .struct [("value", t)]
  | _ => t

/-- 意味: 型が `t` の変数の値 `v` を、変数のテーブルに持つときの値。 -/
def heldAs (t : Ty) (v : Value) : Value := match t with
  | .array _ => v.map fun d => .struct [some d]
  | _ => v

/-- **What a variable holds after it was given a value.** The documentation says that a table stores a NULL array as an empty one, and not what a variable does; so both are permitted, and
which of the two is settled once, when the value is given.

意味: 型 `t` の変数に値 `v` を入れたとき、変数が持ちうる値 `w`。`v` のままか、`v` が NULL の配列なら、空の配列でもよい。 -/
def Rests (t : Ty) (v w : Value) : Prop := w = v ∨ ((∃ u, t = .array u) ∧ v = none ∧ w = some (.arr []))

/-- 意味: 型が `ts` の変数に、順に値 `vs` を入れたとき、変数が持ちうる値の並び `us`。 -/
def RestAll (ts : List Ty) (vs us : List Value) : Prop := vs.length = us.length ∧ ∀ x ∈ ts.zip (vs.zip us), Rests x.1 x.2.1 x.2.2

theorem restAll_same (ts : List Ty) : ∀ (vs : List Value), RestAll ts vs vs := fun vs => ⟨rfl, fun x hx => by
  have h := (List.of_mem_zip hx).2
  clear hx
  induction vs with
  | nil => simp at h
  | cons v vs ih =>
    rcases List.mem_cons.1 (by simpa using h) with h | h
    · rw [h]; exact .inl rfl
    · exact ih h⟩

theorem restAll_one {t : Ty} {v w : Value} (h : Rests t v w) : RestAll [t] [v] [w] := ⟨rfl, fun x hx => by cases List.mem_singleton.1 hx; exact h⟩

/-- 意味: 変数のテーブルの値を読む式 `e` から、変数の値を取り出す式。 -/
def takenFrom (t : Ty) (e : Expr) : Expr := match t with
  | .array _ => .getField t e 0
  | _ => e

/-- 意味: 変数のテーブルの行。 -/
def heldRow (x : Ty × Value) : Stored := fun i => [heldAs x.1 x.2][i]?

/-- 意味: 変数 `n` のテーブルを読む走査。 -/
def heldScan (c : Col) (n : String) : Scan := .table ⟨[c], false, []⟩ n "" [0]

/-- 意味: 結合した変数の列の番号と、その変数。 -/
abbrev HeldCols := List (ColId × String)

/-- 意味: 列 `c` が、型 `t` の変数のテーブルの列であること。 -/
def Holds (c : Col) (t : Ty) : Prop := c.type = heldIn t ∧ (heldIn t).sql?.isSome = true

/-- 意味: 副問い合わせに渡る列が、どれも元の文にもある列であること。`J` は、外の行が元の文と違うこと。 -/
def Passed (N : HeldCols) (J : Bool) (ps : List (Col × Bool)) : Prop := ∀ c ∈ ps, J = false ∧ (c.2 = false → N.lookup c.1.id = none)

/-- 意味: 走査の行が値を持ちうる列。 -/
def Scan.outIds : Scan → List ColId
  | .singleRow _ => []
  | .withs _ _ q => q.outIds
  | .grouping _ _ _ _ _ _ b | .keyed _ _ b => b.outIds
  | s => s.head.ids

/-- 意味: 書き直した式を計算する場所に、変数 `V` のテーブルが 1 行ずつあり、行 `r` が、結合した変数の列 `N` に変数の値を持つこと。 -/
def Holding (V : Values) (N : HeldCols) (y : Ctx) (r : Asn) : Prop :=
  (∀ n x, V n = some x → ∀ r, y.tables n r ↔ r = .ok [heldRow x]) ∧ ∀ i n x, N.lookup i = some n → V n = some x → r i = some (heldAs x.1 x.2)

/-- 意味: 変数の値がある所ではどこでも、式 `a` に許される結果が `b` にも許され、`a` の中のほかの計算を待たずに失敗しうる式のエラーが、`b` の中のそのような
式にも許されること。 -/
def Into (V : Values) (N : HeldCols) (a b : Expr) : Prop := ∀ (M : Meaning) (y : Ctx) (o r : Asn), Holding V N y r →
  (∀ res, Expr.Ev M y o r a res → Expr.Ev M y o r b res) ∧
    ∀ p e, Apart M a p → Expr.Ev M y o r p (.error e) → ∃ q, Apart M b q ∧ Expr.Ev M y o r q (.error e)

theorem Into.refl {V : Values} {N : HeldCols} {a : Expr} : Into V N a a := fun _ _ _ _ _ => ⟨fun _ h => h, fun _ _ h h1 => ⟨_, h, h1⟩⟩

/-! ## The relation between the two queries -/

mutual

/-- **An expression, and the same written with the tables of the variables.** `N`: the columns of variables joined to the rows.

意味: 元の式と、変数を読む所を、変数のテーブルのサブクエリか、結合した列に置き換えた式。ほかの所は同じである。 -/
inductive Expr.Reads (V : Values) : HeldCols → Bool → Expr → Expr → Prop
  | sub {N J f n t v c} : f.variable? = some n → V n = some (t, v) → Holds c t →
      Expr.Reads V N J (.call f t []) (takenFrom t (.subquery (heldIn t) "SCALAR" [] none (heldScan c n)))
  | ref {N J f n t v} {c : Col} : f.variable? = some n → V n = some (t, v) → Holds c t → N.lookup c.id = some n →
      Expr.Reads V N J (.call f t []) (takenFrom t (.col c false))
  | lit {N J t l e i} : Expr.Reads V N J (.lit t l e i) (.lit t l e i)
  | col {N c} : N.lookup c.id = none → Expr.Reads V N false (.col c false) (.col c false)
  | outer {N c} : Expr.Reads V N false (.col c true) (.col c true)
  | fn {N J f t as cs d n b} : definition V.defs f = some d → d.type = t → Exprs.Reads V N J as cs → d.Takes V.defs as cs →
      Expr.becomes n (.of (d.params.zip cs)) d.body b = true → Expr.Reads V N J (.call f t as) b
  | call {N J f t as bs} : f.variable? = none → definition V.defs f = none → Exprs.Reads V N J as bs → Expr.Reads V N J (.call f t as) (.call f t bs)
  | cast {N J t a b s} : Expr.Reads V N J a b → Expr.Reads V N J (.cast t a s) (.cast t b s)
  | makeStruct {N J t as bs} : Exprs.Reads V N J as bs → Expr.Reads V N J (.makeStruct t as) (.makeStruct t bs)
  | getField {N J t a b i} : Expr.Reads V N J a b → Expr.Reads V N J (.getField t a i) (.getField t b i)
  | withExpr {N J t vs a b c vs' a' b'} : Expr.Reads V N J b c → Into V N c b' → Expr.Reads V N J (.withExpr t vs a b) (.withExpr t vs' a' b')
  | subquery {N J t k ps s s'} : Passed N J ps → Scan.Reads V s s' → Expr.Reads V N J (.subquery t k ps none s) (.subquery t k ps none s')
  | operand {N J t k ps a a' s s'} : Passed N J ps → Expr.Reads V N J a a' → Scan.Reads V s s' →
      Expr.Reads V N J (.subquery t k ps (some a) s) (.subquery t k ps (some a') s')

inductive Exprs.Reads (V : Values) : HeldCols → Bool → List Expr → List Expr → Prop
  | nil {N J} : Exprs.Reads V N J [] []
  | cons {N J a b as bs} : Expr.Reads V N J a b → Exprs.Reads V N J as bs → Exprs.Reads V N J (a :: as) (b :: bs)

/-- Columns that are computed. `own`: an expression that reads no column, computed on a row of its own to which the variables are joined.

意味: 行ごとに計算する列。`own` は、列を読まない式を、変数のテーブルを結合した 1 行の上で計算するサブクエリにしたもの。 -/
inductive Columns.Reads (V : Values) : HeldCols → List (Col × Expr) → List (Col × Expr) → Prop
  | nil {N} : Columns.Reads V N [] []
  | cons {N c a b as bs} : Expr.Reads V N false a b → Columns.Reads V N as bs → Columns.Reads V N ((c, a) :: as) ((c, b) :: bs)
  | own {N c a b as bs t N' j d hd} : Expr.Reads V N' true a b → Tower V N' (.singleRow hd) j → d.type.sql?.isSome = true →
      Columns.Reads V N as bs → Columns.Reads V N ((c, a) :: as) ((c, .subquery t "SCALAR" [] none (.project ⟨[d], false, []⟩ [(d, b)] j)) :: bs)

inductive Agg.Reads (V : Values) : HeldCols → Agg → Agg → Prop
  | mk {N f t as bs d n hv is l} : Exprs.Reads V N false as bs → Agg.Reads V N (.mk f t as d n hv is l) (.mk f t bs d n hv is l)

inductive Aggs.Reads (V : Values) : HeldCols → List (Col × Agg) → List (Col × Agg) → Prop
  | nil {N} : Aggs.Reads V N [] []
  | cons {N c a b as bs} : Agg.Reads V N a b → Aggs.Reads V N as bs → Aggs.Reads V N ((c, a) :: as) ((c, b) :: bs)

inductive Win.Reads (V : Values) : Win → Win → Prop
  | mk {f t as bs d n fr} : Exprs.Reads V [] false as bs → Win.Reads V (.mk f t as d n fr) (.mk f t bs d n fr)

inductive Wins.Reads (V : Values) : List (List (Col × Bool) × List OrderItem × Col × Win) → List (List (Col × Bool) × List OrderItem × Col × Win) → Prop
  | nil : Wins.Reads V [] []
  | cons {p is w b as bs} : Win.Reads V w.2 b → Wins.Reads V as bs → Wins.Reads V ((p, is, w) :: as) ((p, is, w.1, b) :: bs)

inductive Sides.Reads (V : Values) : List (Scan × List Col) → List (Scan × List Col) → Prop
  | nil : Sides.Reads V [] []
  | cons {s s' cs as bs} : Scan.Reads V s s' → Sides.Reads V as bs → Sides.Reads V ((s, cs) :: as) ((s', cs) :: bs)

inductive Entries.Reads (V : Values) : List (String × Scan) → List (String × Scan) → Prop
  | nil : Entries.Reads V [] []
  | cons {n s s' as bs} : Scan.Reads V s s' → Entries.Reads V as bs → Entries.Reads V ((n, s) :: as) ((n, s') :: bs)

inductive TvfArgs.Reads (V : Values) : List TvfArg → List TvfArg → Prop
  | nil : TvfArgs.Reads V [] []
  | scalar {a b as bs} : Expr.Reads V [] false a b → TvfArgs.Reads V as bs → TvfArgs.Reads V (.scalar a :: as) (.scalar b :: bs)
  | relation {s s' cs as bs} : Scan.Reads V s s' → TvfArgs.Reads V as bs → TvfArgs.Reads V (.relation s cs :: as) (.relation s' cs :: bs)
  | model {n i as bs} : TvfArgs.Reads V as bs → TvfArgs.Reads V (.model n i :: as) (.model n i :: bs)

/-- A condition that may be missing. -/
inductive On.Reads (V : Values) : HeldCols → Option Expr → Option Expr → Prop
  | none {N} : On.Reads V N none none
  | some {N a b} : Expr.Reads V N false a b → On.Reads V N (some a) (some b)

/-- The input of an UNNEST, that may be missing. -/
inductive From.Reads (V : Values) : Option Scan → Option Scan → Prop
  | none : From.Reads V none none
  | some {s s'} : Scan.Reads V s s' → From.Reads V (some s) (some s')

/-- **A scan with the values of variables beside its rows**: tables of variables joined to it, or values added by a projection. Every such table has
one row, so the rows stay, each with more columns.

意味: 走査 `b` に、変数のテーブルを 1 つずつ結合したもの、または、変数の値を 1 つずつ射影で足したもの。`N` は、増えた列とその変数。 -/
inductive Tower (V : Values) : HeldCols → Scan → Scan → Prop
  | base {b} : Tower V [] b b
  | join {N b j h n t v u} {c : Col} : Tower V N b j → V n = some (t, v) → Holds c t → h.ordered = false → c.id ∈ h.ids →
      (∀ i ∈ j.outIds, i ∈ h.ids) → Tower V ((c.id, n) :: N) b (.join h "INNER" j (heldScan c n) none u)
  | added {N b j h n t v} {c d : Col} : Tower V N b j → V n = some (t, v) → Holds c t → Holds d t → h.ordered = false → c.id ∈ h.ids →
      (∀ i ∈ j.outIds, i ∈ h.ids) → Tower V ((c.id, n) :: N) b (.project h [(c, .subquery (heldIn t) "SCALAR" [] none (heldScan d n))] j)

/-- **A query, and the same written with the tables of the variables.**

意味: 元の走査と、変数を読む所を変数のテーブルを使って書き直した走査。 -/
inductive Scan.Reads (V : Values) : Scan → Scan → Prop
  | singleRow {h} : Scan.Reads V (.singleRow h) (.singleRow h)
  | table {h n a is} : V n = none → Scan.Reads V (.table h n a is) (.table h n a is)
  | filter {N h i b j p q} : Scan.Reads V i b → Tower V N b j → Expr.Reads V N false p q → (∀ i ∈ h.ids, N.lookup i = none) →
      Scan.Reads V (.filter h i p) (.filter h j q)
  | project {N h cs ds i b j} : Scan.Reads V i b → Tower V N b j → Columns.Reads V N cs ds → (∀ i ∈ h.ids, N.lookup i = none) →
      (∀ c ∈ cs, N.lookup c.1.id = none) → Scan.Reads V (.project h cs i) (.project h ds j)
  | join {N h k l b j r r' on on' u} : Scan.Reads V l b → Tower V N b j → Scan.Reads V r r' → On.Reads V N on on' →
      (∀ i ∈ h.ids, N.lookup i = none) → (∀ i ∈ r'.outIds ++ r.head.ids, N.lookup i = none) → (∀ i ∈ h.ids, i ∈ j.head.ids ↔ i ∈ l.head.ids) →
      Scan.Reads V (.join h k l r on u) (.join h k j r' on' u)
  | aggregate {N h i b j ks ks' as as'} : Scan.Reads V i b → Tower V N b j → Columns.Reads V N ks ks' → Aggs.Reads V N as as' →
      Scan.Reads V (.aggregate h i ks as) (.aggregate h j ks' as')
  | grouping {h i ks as gs cs b i' ks' as' gs' cs' b'} : Scan.Reads V b b' → Scan.Reads V (.grouping h i ks as gs cs b) (.grouping h i' ks' as' gs' cs' b')
  | keyed {h s b s' b'} : Scan.Reads V b b' → Scan.Reads V (.keyed h s b) (.keyed h s' b')
  | analytic {h i i' gs gs'} : Scan.Reads V i i' → Wins.Reads V (gs.flatMap WinGroup.flat) (gs'.flatMap WinGroup.flat) →
      Scan.Reads V (.analytic h i gs) (.analytic h i' gs')
  | setOp {h k is is'} : Sides.Reads V is is' → Scan.Reads V (.setOp h k is) (.setOp h k is')
  | array {h i i' as bs es off on on' out} : From.Reads V i i' → Exprs.Reads V [] false as bs → On.Reads V [] on on' →
      Scan.Reads V (.array h i as es off on out) (.array h i' bs es off on' out)
  | withs {h es es' q q'} : Entries.Reads V es es' → Scan.Reads V q q' → Scan.Reads V (.withs h es q) (.withs h es' q')
  | withRef {h n} : Scan.Reads V (.withRef h n) (.withRef h n)
  | recursive {h b b' st st'} : Sides.Reads V b b' → Sides.Reads V st st' → Scan.Reads V (.recursive h b st) (.recursive h b' st')
  | recursiveRef {h} : Scan.Reads V (.recursiveRef h) (.recursiveRef h)
  | tvf {h n a rs out as bs is sig} : TvfArgs.Reads V as bs → Scan.Reads V (.tvf h n a rs out as is sig) (.tvf h n a rs out bs is sig)
  | orderBy {h i i' is} : Scan.Reads V i i' → Scan.Reads V (.orderBy h i is) (.orderBy h i' is)
  | limit {h i i' c d} : Scan.Reads V i i' → Scan.Reads V (.limit h i c d) (.limit h i' c d)
  | pivot {h i ks as t vs cs i' ks' as' t' vs' l l'} : pivotAggs as t vs cs = some l → pivotAggs as' t' vs' cs = some l' →
      Scan.Reads V (.aggregate h i ks l) (.aggregate h i' ks' l') → Scan.Reads V (.pivot h i ks as t vs cs) (.pivot h i' ks' as' t' vs' cs)
  | unpivot {h i vs c ls as ps n i' ls' ps'} : ls.mapM litOf? = ls'.mapM litOf? → ls.length = ls'.length → Scan.Reads V (passedOn i ps) (passedOn i' ps') →
      Scan.Reads V (.unpivot h i vs c ls as ps n) (.unpivot h i' vs c ls' as ps' n)
  | sample {h i i' m z z' u} : Scan.Reads V i i' → Scan.Reads V (.sample h i m z u) (.sample h i' m z' u)

end

/-! ## Rows with the columns of variables -/

variable {M : Meaning} {V : Values}

/-- 意味: 行 `r` に、変数の列 `N` を足したもの。 -/
def widened (V : Values) (N : HeldCols) (r : Asn) : Asn := fun i => match N.lookup i with
  | some n => (V n).map fun x => heldAs x.1 x.2
  | none => r i

/-- 意味: 書き直した式を計算する行が、元の式を計算する行に、変数の列を足したものであること。`J` のときは、変数の列だけについて述べる。 -/
def RowsAgree (V : Values) (N : HeldCols) (J : Bool) (o r o' r' : Asn) : Prop :=
  (J = false → o' = o ∧ ∀ i, N.lookup i = none → r' i = r i) ∧
    ∀ i n x, N.lookup i = some n → V n = some x → r' i = some (heldAs x.1 x.2)

theorem widened_nil (r : Asn) : widened V [] r = r := rfl

theorem map_widened_nil (l : List Asn) : l.map (widened V []) = l := List.map_id l

theorem RowsAgree.refl (o r : Asn) : RowsAgree V [] false o r o r := ⟨fun _ => ⟨rfl, fun _ _ => rfl⟩, fun _ _ _ h => by cases h⟩

theorem agree_widened (N : HeldCols) (o r : Asn) : RowsAgree V N false o r o (widened V N r) :=
  ⟨fun _ => ⟨rfl, fun i hi => by simp only [widened, hi]⟩, fun i n x hi hx => by simp only [widened, hi, hx, Option.map_some]⟩

theorem agree_alone (N : HeldCols) (o r o' s : Asn) : RowsAgree V N true o r o' (widened V N s) :=
  ⟨nofun, (agree_widened N o' s).2⟩

theorem widened_with {N : HeldCols} (a b : Asn) (hb : ∀ i n, N.lookup i = some n → b i = none) :
    (widened V N a).with b = widened V N (a.with b) := by
  funext i
  simp only [widened, Asn.with]
  split
  · rename_i n hi; simp only [hb i n hi, Option.none_or]
  · rfl

theorem only_widened {N : HeldCols} {is : List ColId} (h : ∀ i ∈ is, N.lookup i = none) (r : Asn) : (widened V N r).only is = r.only is := by
  funext i
  simp only [Asn.only]
  split
  · rename_i hi; simp only [widened, h i hi]
  · rfl

theorem Delivered.congr {h : Head} {l m l' : List Asn} (hd : Delivered h l l') (e : m.map (Asn.only h.ids) = l.map (Asn.only h.ids)) : Delivered h m l' := by
  unfold Delivered at hd ⊢; rwa [e]

theorem Delivered.widened {N : HeldCols} {h : Head} {l l' : List Asn} (hd : Delivered h l l') (hn : ∀ i ∈ h.ids, N.lookup i = none) :
    Delivered h (l.map (widened V N)) l' := by
  have e : (l.map (Tree.widened V N)).map (Asn.only h.ids) = l.map (Asn.only h.ids) := by
    rw [List.map_map]; exact List.map_congr_left fun r _ => only_widened hn r
  unfold Delivered at hd ⊢
  rwa [e]

/-! ### Which columns a row has -/

theorem of_missing {is : List ColId} {vs : List Value} {i : ColId} (h : i ∉ is) : Asn.of is vs i = none := by
  induction is generalizing vs with
  | nil => simp [Asn.of, Asn.empty]
  | cons j is ih =>
    cases vs with
    | nil => simp [Asn.of, Asn.empty]
    | cons v vs =>
      simp only [List.mem_cons, not_or] at h
      simp [Asn.of, h.1, ih h.2]

theorem Delivered.only {h : Head} {l l' : List Asn} (hd : Delivered h l l') {r : Asn} (hr : r ∈ l') {i : ColId} (hi : i ∉ h.ids) : r i = none := by
  have : r ∈ l.map (Asn.only h.ids) := by
    unfold Delivered at hd
    split at hd
    · exact hd ▸ hr
    · exact hd.mem_iff.1 hr
  obtain ⟨r, _, rfl⟩ := List.mem_map.1 this
  simp [Asn.only, hi]

/-- **A row of a scan has values in the columns `outIds` only.**

意味: 走査の行は、`outIds` の列のほかには値を持たない。 -/
theorem Scan.Ev.outIds {x : Ctx} {o s l} (h : Scan.Ev M x o s (.ok l)) : ∀ r ∈ l, ∀ i, i ∉ s.outIds → r i = none := by
  have ofIds {h : Head} {rows : List (List Value)} {l : List Asn} (hp : l.Perm (rows.map (Asn.of h.ids))) : ∀ r ∈ l, ∀ i, i ∉ h.ids → r i = none := by
    intro r hr i hi
    obtain ⟨v, _, rfl⟩ := List.mem_map.1 (hp.mem_iff.1 hr)
    exact of_missing hi
  match h with
  | .singleRow => intro r hr i _; cases List.mem_singleton.1 hr; rfl
  | .table _ _ h3 => exact ofIds h3
  | .filter _ _ h3 | .project _ _ h3 | .join _ _ _ _ h3 | .aggregate _ _ _ _ h3 | .analytic _ _ h3 | .array _ _ h3
  | .orderBy _ _ h3 | .limit _ _ _ h3 | .sample _ _ h3 | .unpivot _ _ _ _ _ h3 => exact fun r hr i hi => h3.only hr hi
  | .unionAll _ h3 | .withRef _ _ _ h3 | .recursive _ _ h3 | .tvf _ _ _ _ h3 => exact ofIds h3
  | .unionDistinct _ _ _ | .setRows _ _ _ => exact ofIds (.refl _)
  | .withs h1 h2 | .grouping h1 h2 | .keyed h1 h2 =>
    intro r hr i hi
    refine Scan.Ev.outIds h1 r ?_ i hi
    split at h2
    · exact h2 ▸ hr
    · exact h2.mem_iff.1 hr
  | .recursiveRef h1 => cases h1 with | table _ _ h3 => exact ofIds h3
  | .pivot _ h1 => cases h1 with | aggregate _ _ _ _ h3 => exact fun r hr i hi => h3.only hr hi

/-! ## The table of a variable is one row -/

/-- Two places where a query is evaluated: the second also has the tables of the variables.

意味: 2 つ目の場所には、1 つ目のテーブルのほかに、変数 `V` のテーブルが 1 行ずつあり、WITH で見えている問い合わせは、書き直したものであること。 -/
inductive Ctx.Keeps (V : Values) : Ctx → Ctx → Prop
  | mk {T T' w w'} (f : String → Ctx) : V Core.workName = none → (∀ n r, V n = none → T n r → T' n r) →
      (∀ n x, V n = some x → ∀ r, T' n r ↔ r = .ok [heldRow x]) →
      (∀ n s o c, w.lookup n = some (s, o, c) → ∃ s', Scan.Reads V s s' ∧ w'.lookup n = some (s', o, f n)) →
      (∀ n s o c, w.lookup n = some (s, o, c) → Ctx.Keeps V c (f n)) → Ctx.Keeps V (.mk T w) (.mk T' w')

variable {x y : Ctx}

theorem Ctx.Keeps.tables (h : Ctx.Keeps V x y) {n : String} {r} (hv : V n = none) (hr : x.tables n r) : y.tables n r := by
  obtain ⟨_, _, h, _, _, _⟩ := h; exact h _ _ hv hr

theorem Ctx.Keeps.held (h : Ctx.Keeps V x y) {n : String} {v} (hv : V n = some v) (r) : y.tables n r ↔ r = .ok [heldRow v] := by
  obtain ⟨_, _, _, h, _, _⟩ := h; exact h _ _ hv r

theorem Ctx.Keeps.holding (h : Ctx.Keeps V x y) {N J o r o' r'} (ha : RowsAgree V N J o r o' r') : Holding V N y r' := ⟨fun _ _ hv => h.held hv, ha.2⟩

theorem Ctx.Keeps.work (h : Ctx.Keeps V x y) {r} (hr : x.tables Core.workName r) : y.tables Core.workName r := by
  have h' := h
  obtain ⟨_, hw, _, _, _, _⟩ := h; exact h'.tables hw hr

theorem Ctx.Keeps.bind (h : Ctx.Keeps V x y) (rows : List (List Value)) : Ctx.Keeps V (x.bind rows) (y.bind rows) := by
  obtain ⟨f, hw, h1, h2, h3, h4⟩ := h
  refine .mk f hw (fun n r hv hr => ?_) (fun n v hv r => ?_) h3 h4
  · by_cases hn : n = Core.workName
    · subst hn; simpa only [ite_true] using hr
    · rw [ite_eq_right hn] at hr ⊢; exact h1 n r hv hr
  · rw [ite_eq_right fun e => by rw [e, hw] at hv; cases hv]; exact h2 n v hv r

theorem Ctx.Keeps.withs (h : Ctx.Keeps V x y) {n : String} {s o c} (hr : x.withs.lookup n = some (s, o, c)) :
    ∃ s' c', Scan.Reads V s s' ∧ y.withs.lookup n = some (s', o, c') ∧ Ctx.Keeps V c c' := by
  obtain ⟨f, _, _, _, h, h'⟩ := h
  obtain ⟨s', h1, h2⟩ := h _ _ _ _ hr
  exact ⟨s', f n, h1, h2, h' _ _ _ _ hr⟩

theorem Ctx.Keeps.add (h : Ctx.Keeps V x y) (n : String) {s s' : Scan} (hs : Scan.Reads V s s') (o : Asn) : Ctx.Keeps V (x.add n s o) (y.add n s' o) := by
  have h' := h
  obtain ⟨f, hw, h1, h2, h3, h4⟩ := h
  rename_i T T' w w'
  refine .mk (fun m => if m = n then .mk T' w' else f m) hw h1 h2 (fun m t p c hc => ?_) fun m t p c hc => ?_ <;>
    simp only [Ctx.withs, List.lookup_cons] at hc ⊢ <;> by_cases hm : m = n
  · subst hm; simp only [BEq.rfl, Option.some.injEq, Prod.mk.injEq] at hc ⊢; obtain ⟨rfl, rfl, rfl⟩ := hc; exact ⟨s', hs, by simp⟩
  · simp only [beq_eq_false_iff_ne.2 hm, hm, ite_false] at hc ⊢; exact h3 _ _ _ _ hc
  · subst hm; simp only [BEq.rfl, Option.some.injEq, Prod.mk.injEq] at hc ⊢; obtain ⟨rfl, rfl, rfl⟩ := hc; simpa using h'
  · simp only [beq_eq_false_iff_ne.2 hm, hm, ite_false] at hc ⊢; exact h4 _ _ _ _ hc

theorem Ctx.Keeps.addAll (o : Asn) : ∀ {es es' : List (String × Scan)} {x y : Ctx}, Entries.Reads V es es' → Ctx.Keeps V x y →
    Ctx.Keeps V (x.addAll o es) (y.addAll o es')
  | _, _, _, _, .nil, h => h
  | _, _, x, y, .cons (n := n) (s := s) (s' := s') (as := as) (bs := bs) hs hr, h =>
    show Ctx.Keeps V ((x.add n s o).addAll o as) ((y.add n s' o).addAll o bs) from Ctx.Keeps.addAll o hr (h.add n hs o)

theorem heldScan_ev (hc : Ctx.Keeps V x y) {c : Col} {n t v o} (hv : V n = some (t, v)) (hh : Holds c t) :
    Scan.Ev M y o (heldScan c n) (.ok [Asn.of [c.id] [heldAs t v]]) := by
  have hs : c.type.sql?.isSome = true := by rw [hh.1]; exact hh.2
  refine .table (rows := [[heldAs t v]]) ((hc.held hv _).2 rfl) ?_ ?_
  · simp [Head.at, hs, heldRow]
  · simp [Head.ids, Head.cols, kept, hs]

theorem heldScan_ids {c : Col} {n t} (hh : Holds c t) : (heldScan c n).head.ids = [c.id] := by
  have hs : c.type.sql?.isSome = true := by rw [hh.1]; exact hh.2
  simp [heldScan, Scan.head, Head.ids, Head.cols, kept, hs]

theorem takenFrom_ev {t v e o r} (h : Expr.Ev M y o r e (.ok (heldAs t v))) : Expr.Ev M y o r (takenFrom t e) (.ok v) := by
  cases t with
  | array => cases v with
    | none => exact .getNull h
    | some d => exact .getField h rfl
  | _ => exact h

theorem Fn.variable_plain {f : Fn} {n : String} (h : f.variable? = some n) : f.name ∉ lazyNames ∧ ¬ isAnd f ∧ ¬ isOr f := by
  have hp : variablePrefix.toList.isPrefixOf f.name.toList = true := by
    unfold Fn.variable? at h; split at h
    · assumption
    · cases h
  refine ⟨fun hm => ?_, fun e => ?_, fun e => ?_⟩
  · have : ∀ s ∈ lazyNames, variablePrefix.toList.isPrefixOf s.toList = false := by decide
    rw [this _ hm] at hp; cases hp
  · rw [isAnd] at e; rw [e] at hp; revert hp; decide
  · rw [isOr] at e; rw [e] at hp; revert hp; decide

/-- 意味: 変数を読むことの結果は、その変数の値だけである。 -/
theorem read_value {f : Fn} {n t o r res} (hf : f.variable? = some n) (h : Expr.Ev (M.reading V) x o r (.call f t []) res) :
    ∃ v, V n = some (t, v) ∧ res = .ok v := by
  obtain ⟨h1, h2, h3⟩ := Fn.variable_plain hf
  cases h with
  | call _ _ hm =>
    simp only [Meaning.reading, hf] at hm
    rcases hm with hm | ⟨_, _, _, h, _⟩
    · exact hm.2
    · cases h
  | callErr _ hs => cases hs with | err hm _ => cases hm
  | callForm _ _ hm => simp only [Meaning.reading, hf] at hm; cases hm.1
  | conn hc _ _ => rcases hc with ⟨hc, _⟩ | ⟨hc, _⟩; exact absurd hc h2; exact absurd hc h3
  | connBad hc _ _ _ => rcases hc with hc | hc; exact absurd hc h2; exact absurd hc h3
  | first hn _ => exact absurd (by rcases hn with e | e <;> rw [e] <;> decide) h1
  | caseNo hn _ => exact absurd (by rw [hn]; decide) h1
  | early _ hm _ _ => cases hm

/-- The rows of a scan with the value of one more variable beside them. -/
theorem beside_only {N : HeldCols} {j : Scan} {h : Head} {n : String} {t : Ty} {v : Value} {c : Col} {o : Asn} {l : List Asn}
    (h2 : Scan.Ev M y o j (.ok (l.map (widened V N)))) (hv : V n = some (t, v)) (hi : c.id ∈ h.ids) (hj : ∀ i ∈ j.outIds, i ∈ h.ids) :
    ((l.map (widened V N)).map (·.with (Asn.of [c.id] [heldAs t v]))).map (Asn.only h.ids) = l.map (widened V ((c.id, n) :: N)) := by
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun r hr => ?_
  funext i
  have h3 := h2.outIds _ (List.mem_map_of_mem hr) i
  simp only [Function.comp, Asn.only, Asn.with, Asn.of, widened, List.lookup_cons, Asn.empty] at h3 ⊢
  by_cases hic : i = c.id
  · subst hic; simp [hi, hv]
  · simp only [hic, ite_false, Option.none_or, beq_eq_false_iff_ne.2 hic]
    split
    · rfl
    · rename_i hni; exact (h3 fun hm => hni (hj i hm)).symm

/-- A tower has the rows of its base, each with the columns of the variables. -/
theorem Tower.ev (hc : Ctx.Keeps V x y) {o : Asn} : ∀ {N b j l}, Tower V N b j → Scan.Ev M y o b (.ok l) → Scan.Ev M y o j (.ok (l.map (widened V N)))
  | _, _, _, l, .base, h => by rw [map_widened_nil]; exact h
  | _, _, _, l, .join (N := N) (j := j) (h := h) (n := n) (t := t) (v := v) (c := c) ht hv hh ho hi hj, h1 => by
    have h2 := Tower.ev hc ht h1
    have pairs : ∀ L : List Asn, Pairs.Ev M y o none (decide ("INNER" = "LEFT" ∨ "INNER" = "FULL")) (nullRow (heldScan c n).head) L
        [Asn.of [c.id] [heldAs t v]] (.ok (L.map (·.with (Asn.of [c.id] [heldAs t v])), L.map fun _ => [true])) := by
      intro L
      induction L with
      | nil => exact .nil
      | cons a L ih => simpa using Pairs.Ev.cons (a := a) .cross ih
    refine .join (by decide) h2 (heldScan_ev hc hv hh) (pairs _) ?_
    simp only [Delivered, ho, Bool.false_eq_true, ite_false, show ¬ ("INNER" = "RIGHT" ∨ "INNER" = "FULL") by decide, List.append_nil, beside_only h2 hv hi hj]
    exact .refl _
  | _, _, _, l, .added (N := N) (j := j) (h := h) (n := n) (t := t) (v := v) (c := c) (d := d) ht hv hh hd ho hi hj, h1 => by
    have h2 := Tower.ev hc ht h1
    have one (r : Asn) : Expr.Ev M y o r (.subquery (heldIn t) "SCALAR" [] none (heldScan d n)) (.ok (heldAs t v)) :=
      .scalarOne (a := .of [_] [_]) (p := .empty) ⟨[], rfl, rfl⟩ (heldScan_ev hc hv hd) (by rw [heldScan_ids hd]; simp [Asn.vals, Asn.of])
    have all : ∀ L : List Asn, Computed.Ev M y o [(c, .subquery (heldIn t) "SCALAR" [] none (heldScan d n))] L
        (.ok (L.map (·.with (Asn.of [c.id] [heldAs t v])))) := by
      intro L
      induction L with
      | nil => exact .nil
      | cons a L ih => exact .cons (.cons (one a) .nil) ih
    refine .project h2 (all _) ?_
    simp only [Delivered, ho, Bool.false_eq_true, ite_false, beside_only h2 hv hi hj]
    exact .refl _

theorem Tower.err {o : Asn} {e} : ∀ {N b j}, Tower V N b j → Scan.Ev M y o b (.error e) → Scan.Ev M y o j (.error e)
  | _, _, _, .base, h => h
  | _, _, _, .join ht _ _ _ _ _, h | _, _, _, .added ht _ _ _ _ _ _, h => .input (by simp [Scan.inputs]) (ht.err h)

/-! ## Facts about the relation -/

theorem Scan.Reads.head {s s' : Scan} (h : Scan.Reads V s s') : s'.head = s.head := by cases h <;> rfl

theorem takenFrom_part {t e} (h : partOf e = none) : partOf (takenFrom t e) = none := by cases t <;> first | exact h | rfl

theorem Expr.Reads.part {N J a b} (h : Expr.Reads V N J a b) : partOf b = partOf a := by
  cases h with
  | sub | ref => exact takenFrom_part rfl
  | fn _ h1 _ h2 h3 =>
    rw [(Expr.becomes_shape h2.fitting h3).2, h2.value]; rfl
  | _ => rfl

theorem takenFrom_type {t e} (h : e.type = heldIn t) : (takenFrom t e).type = t := by cases t <;> first | exact h | rfl

theorem Expr.Reads.type {N J a b} (h : Expr.Reads V N J a b) : b.type = a.type := by
  cases h with
  | sub => exact takenFrom_type rfl
  | ref _ _ hh _ => exact takenFrom_type hh.1
  | fn _ h1 _ h2 h3 =>
    rw [(Expr.becomes_shape h2.fitting h3).1, h2.type, h1]; rfl
  | _ => rfl

theorem Exprs.Reads.length {N J} : ∀ {as bs}, Exprs.Reads V N J as bs → bs.length = as.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp only [List.length_cons, h.length]

theorem Exprs.Reads.mem {N J a} : ∀ {as bs}, Exprs.Reads V N J as bs → a ∈ as → ∃ b ∈ bs, Expr.Reads V N J a b
  | _, _, .cons h1 h2, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨_, List.mem_cons_self, h1⟩
    · obtain ⟨b, hb, h⟩ := h2.mem hm; exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

theorem Exprs.Reads.values {N J} : ∀ {as bs}, Exprs.Reads V N J as bs → Exprs.Reads V N J (valueArgs as) (valueArgs bs)
  | _, _, .nil => .nil
  | _, _, .cons (a := a) h1 h2 => by
    simp only [valueArgs, List.filter_cons, h1.part]
    split
    · exact .cons h1 h2.values
    · exact h2.values

theorem Exprs.Reads.parts {N J} : ∀ {as bs}, Exprs.Reads V N J as bs → bs.filterMap partOf = as.filterMap partOf
  | _, _, .nil => rfl
  | _, _, .cons h1 h2 => by simp only [List.filterMap_cons, h1.part, h2.parts]

theorem Columns.Reads.ids {N} : ∀ {as bs}, Columns.Reads V N as bs → bs.map (·.1.id) = as.map (·.1.id)
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp only [List.map_cons, h.ids]
  | _, _, .own _ _ _ h => by simp only [List.map_cons, h.ids]

theorem Columns.Reads.nil_iff {N as bs} (h : Columns.Reads V N as bs) : bs = [] ↔ as = [] := by cases h <;> simp

theorem Aggs.Reads.ids {N} : ∀ {as bs}, Aggs.Reads V N as bs → bs.map (·.1.id) = as.map (·.1.id)
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp only [List.map_cons, h.ids]

theorem Aggs.Reads.mem {N c a} : ∀ {as bs}, Aggs.Reads V N as bs → (c, a) ∈ as → ∃ b, (c, b) ∈ bs ∧ Agg.Reads V N a b
  | _, _, .cons h1 h2, hm => by
    rcases List.mem_cons.1 hm with e | hm
    · cases e; exact ⟨_, List.mem_cons_self, h1⟩
    · obtain ⟨b, hb, h⟩ := h2.mem hm; exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

theorem Sides.Reads.mem {s cs} : ∀ {as bs}, Sides.Reads V as bs → (s, cs) ∈ as → ∃ s', (s', cs) ∈ bs ∧ Scan.Reads V s s'
  | _, _, .cons h1 h2, hm => by
    rcases List.mem_cons.1 hm with e | hm
    · cases e; exact ⟨_, List.mem_cons_self, h1⟩
    · obtain ⟨b, hb, h⟩ := h2.mem hm; exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

theorem Sides.Reads.length : ∀ {as bs}, Sides.Reads V as bs → bs.length = as.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp only [List.length_cons, h.length]

theorem Sides.Reads.at : ∀ {as bs}, Sides.Reads V as bs → ∀ {j : Nat} {i'}, bs[j]? = some i' → ∃ i, as[j]? = some i ∧ Sides.Reads V [i] [i']
  | _, _, .cons h1 h2, 0, i', h => by simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact ⟨_, rfl, .cons h1 .nil⟩
  | _, _, .cons h1 h2, j + 1, i', h => by simp only [List.getElem?_cons_succ] at h ⊢; exact h2.at h

theorem TvfArgs.Reads.scalar_mem {e} : ∀ {as bs}, TvfArgs.Reads V as bs → .scalar e ∈ as → ∃ e', .scalar e' ∈ bs ∧ Expr.Reads V [] false e e'
  | _, _, .scalar h1 h2, hm => by
    rcases List.mem_cons.1 hm with e | hm
    · cases e; exact ⟨_, List.mem_cons_self, h1⟩
    · obtain ⟨b, hb, h⟩ := h2.scalar_mem hm; exact ⟨b, List.mem_cons_of_mem _ hb, h⟩
  | _, _, .relation _ h2, hm | _, _, .model h2, hm => by
    rcases List.mem_cons.1 hm with e | hm
    · cases e
    · obtain ⟨b, hb, h⟩ := h2.scalar_mem hm; exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

theorem TvfArgs.Reads.relation_mem {s cs} : ∀ {as bs}, TvfArgs.Reads V as bs → .relation s cs ∈ as → ∃ s', .relation s' cs ∈ bs ∧ Scan.Reads V s s'
  | _, _, .relation h1 h2, hm => by
    rcases List.mem_cons.1 hm with e | hm
    · cases e; exact ⟨_, List.mem_cons_self, h1⟩
    · obtain ⟨b, hb, h⟩ := h2.relation_mem hm; exact ⟨b, List.mem_cons_of_mem _ hb, h⟩
  | _, _, .scalar _ h2, hm | _, _, .model h2, hm => by
    rcases List.mem_cons.1 hm with e | hm
    · cases e
    · obtain ⟨b, hb, h⟩ := h2.relation_mem hm; exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

theorem Scan.Reads.input {s s' i : Scan} (h : Scan.Reads V s s') (hi : i ∈ s.inputs) :
    ∃ N b j, Scan.Reads V i b ∧ Tower V N b j ∧ j ∈ s'.inputs := by
  cases h <;> simp only [Scan.inputs, List.mem_cons, List.not_mem_nil, or_false] at hi
  case filter h1 h2 _ _ | project h1 h2 _ _ _ | aggregate h1 h2 _ _ => subst hi; exact ⟨_, _, _, h1, h2, by simp [Scan.inputs]⟩
  case join h1 h2 h3 _ _ _ _ =>
    rcases hi with rfl | rfl
    · exact ⟨_, _, _, h1, h2, by simp [Scan.inputs]⟩
    · exact ⟨_, _, _, h3, .base, by simp [Scan.inputs]⟩
  case array i _ _ _ _ _ _ _ _ h1 _ _ => cases h1 with
    | none => cases hi
    | some h1 => cases List.mem_singleton.1 hi; exact ⟨_, _, _, h1, .base, by simp [Scan.inputs]⟩
  case analytic h1 _ | orderBy h1 | limit h1 => subst hi; exact ⟨_, _, _, h1, .base, by simp [Scan.inputs]⟩

theorem given_at {N J} : ∀ {ps : List Col} {as cs : List Expr}, Exprs.Reads V N J as cs → as.length = ps.length → (ps.map (·.id)).Nodup → ∀ a ∈ as,
    ∃ p c, (p, a) ∈ ps.zip as ∧ given (ps.zip cs) p = some c ∧ Expr.Reads V N J a c
  | _, _, _, .nil, _, _, _, h => by cases h
  | [], _, _, .cons _ _, h, _, _, _ => by simp at h
  | q :: ps, _, _, .cons (a := a) (b := c) h1 h2, hl, hn, b, hb => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨q, c, List.mem_cons_self, by simp [given], h1⟩
    · obtain ⟨p, c', h3, h4, h5⟩ := given_at h2 (by simpa using hl) hn.2 b hb
      have : q ≠ p := fun e => hn.1 (e ▸ List.mem_map_of_mem (List.of_mem_zip h3).1)
      exact ⟨p, c', List.mem_cons_of_mem _ h3, by simpa [given, List.find?_cons, this] using h4, h5⟩

theorem Exprs.Reads.placed {N J as cs} {d : FunDef} (h : Exprs.Reads V N J as cs) (ht : d.Takes V.defs as cs) {a : Expr} (ha : a ∈ as) :
    ∃ p c, (p, a) ∈ d.params.zip as ∧ given (d.params.zip cs) p = some c ∧ Expr.Reads V N J a c := given_at h ht.count ht.ids a ha

theorem lazy_either {f : Fn} (h : isAnd f ∨ isOr f) : f.name ∈ lazyNames := by rcases h with h | h <;> rw [h] <;> decide

theorem lazy_conn {f : Fn} {p q : Prop} (h : (isAnd f ∧ p) ∨ (isOr f ∧ q)) : f.name ∈ lazyNames := lazy_either (h.imp And.left And.left)

theorem lazy_first {f : Fn} (h : f.name = "GoogleSQL:coalesce" ∨ f.name = "GoogleSQL:ifnull") : f.name ∈ lazyNames := by rcases h with h | h <;> rw [h] <;> decide

theorem lazy_one {f : Fn} {n : String} (h : f.name = n) (hn : n ∈ lazyNames := by decide) : f.name ∈ lazyNames := h ▸ hn

mutual
theorem Expr.quiet_apart [hM : M.Whole] {p : Expr} : ∀ {a : Expr}, a.quiet V.defs = true → ¬ Apart (M.reading V) a p
  | .lit .., _, hp | .col .., _, hp => by cases hp
  | .call f t as, h, hp => by
    simp only [Expr.quiet, Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff] at h
    cases hp with
    | extern hf =>
      rcases h with h | h
      · rw [hf.1] at h; cases h.1
      · rw [hf.2.1] at h; cases h.1
    | call hm h1 =>
      rcases h with ⟨_, rfl⟩ | h
      · cases hm
      · exact Exprs.quiet_apart h.2 _ (List.mem_filter.1 hm).1 h1
    | inside hi =>
      rcases h with ⟨h, -⟩ | h
      · obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 h
        have : definition V.defs f = none := by unfold definition; rw [ite_eq_right]; rw [hn]; rintro ⟨h, -⟩; cases h
        simp only [Meaning.reading, this] at hi
        exact hM.inside _ _ hi
      · obtain ⟨d, hd, hb⟩ := (Option.any_eq_true ..).1 h.1
        simp only [Meaning.reading, hd] at hi
        obtain ⟨q, h2, -⟩ := hi
        unfold Expr.bare at hb
        split at hb
        · rename_i hq; rw [hq] at h2; cases h2
        · rename_i hq; rw [hq] at h2; cases h2
        · cases hb
  | .cast .., h, _ | .makeStruct .., h, _ | .getField .., h, _ | .withExpr .., h, _ | .subquery .., h, _ => by simp [Expr.quiet] at h
theorem Exprs.quiet_apart [hM : M.Whole] {p : Expr} : ∀ {as : List Expr}, Exprs.quiet V.defs as = true → ∀ a ∈ as, ¬ Apart (M.reading V) a p
  | [], _, _, hm => by cases hm
  | c :: cs, h, b, hm => by
    simp only [Exprs.quiet, Bool.and_eq_true] at h
    have h1 := Expr.quiet_apart (p := p) (a := c) h.1
    have h2 := Exprs.quiet_apart (p := p) (as := cs) h.2
    rcases List.mem_cons.1 hm with rfl | hm
    · exact h1
    · exact h2 b hm
end

theorem Exprs.Ev.failing {x : Ctx} {o r : Asn} {as res e} (h : Exprs.Ev M x o r as res) (he : res = .error e) : ∃ a ∈ as, Expr.Ev M x o r a (.error e) := by
  cases h with
  | nil | cons => cases he
  | err h1 h2 => cases he; exact ⟨_, h1, h2⟩

mutual
theorem Expr.quiet_ok {x : Ctx} {o r : Asn} {e : Err} : ∀ {a : Expr}, a.quiet V.defs = true → ¬ Expr.Ev (M.reading V) x o r a (.error e)
  | .lit .., _, he | .col .., _, he => by cases he
  | .call f t as, h, he => by
    simp only [Expr.quiet, Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff] at h
    rcases h with ⟨h, rfl⟩ | ⟨h, h2⟩
    · obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 h
      obtain ⟨_, _, h1⟩ := read_value hn he; cases h1
    · obtain ⟨d, hd, hb⟩ := (Option.any_eq_true ..).1 h
      obtain ⟨hv, hz⟩ := definition_ok hd
      cases he with
      | call _ _ hm =>
        simp only [Meaning.reading, hv, hd] at hm
        have hm := hm.2.2
        unfold Expr.bare at hb
        split at hb
        · rename_i hq; rw [hq] at hm; cases hm
        · rename_i hq; rw [hq] at hm; cases hm
        · cases hb
      | callErr _ hs => obtain ⟨b, hm, h3⟩ := hs.failing rfl; exact Exprs.quiet_ok h2 _ (List.mem_filter.1 hm).1 h3
      | callForm _ _ hm => have := hm.2.1; rw [hd] at this; cases this
      | conn hc => exact hz (lazy_conn hc)
      | connBad hc => exact hz (lazy_either hc)
      | first hn => exact hz (lazy_first hn)
      | early hn => exact hz hn
      | _ => exact hz (lazy_one ‹_›)
  | .cast .., h, _ | .makeStruct .., h, _ | .getField .., h, _ | .withExpr .., h, _ | .subquery .., h, _ => by simp [Expr.quiet] at h
theorem Exprs.quiet_ok {x : Ctx} {o r : Asn} {e : Err} : ∀ {as : List Expr}, Exprs.quiet V.defs as = true → ∀ a ∈ as, ¬ Expr.Ev (M.reading V) x o r a (.error e)
  | [], _, _, hm => by cases hm
  | c :: cs, h, b, hm => by
    simp only [Exprs.quiet, Bool.and_eq_true] at h
    have h1 := Expr.quiet_ok (x := x) (o := o) (r := r) (e := e) (a := c) h.1
    have h2 := Exprs.quiet_ok (x := x) (o := o) (r := r) (e := e) (as := cs) h.2
    rcases List.mem_cons.1 hm with rfl | hm
    · exact h1
    · exact h2 b hm
end

/-- 意味: 関数 `f` の中の、位置 `is` の引数を使う部分の失敗 `e` が、引数の値からのものか、引数の 1 つの失敗であって、その値や失敗が、書き直した引数にも許されること。 -/
def InsideFails (M : Meaning) (V : Values) (N : HeldCols) (J : Bool) (y : Ctx) (o' r' : Asn) (f : Fn) (t : Ty) (is : List Nat) (as : List Expr) (e : Err) : Prop :=
  (∃ vs, (∀ cs, Exprs.Reads V N J (is.filterMap ((valueArgs as)[·]?)) cs → Exprs.Ev M y o' r' cs (.ok vs)) ∧
    (M.reading V).scalar f.inside ((0 :: is).map fun i : Nat => (i : Int)) t vs (.error e)) ∨
  ∃ a ∈ is.filterMap ((valueArgs as)[·]?), (∃ x o r, Expr.Ev (M.reading V) x o r a (.error e)) ∧ ∀ c, Expr.Reads V N J a c → Expr.Ev M y o' r' c (.error e)

theorem Exprs.Reads.at {N J} : ∀ {as cs : List Expr}, Exprs.Reads V N J as cs → ∀ i : Nat, (as[i]? = none ∧ cs[i]? = none) ∨ ∃ a c, as[i]? = some a ∧ cs[i]? = some c ∧ Expr.Reads V N J a c
  | _, _, .nil, _ => .inl ⟨rfl, rfl⟩
  | _, _, .cons h _, 0 => .inr ⟨_, _, rfl, rfl, h⟩
  | _, _, .cons _ h, i + 1 => by simpa using h.at i

theorem Exprs.Reads.places {N J} {as cs : List Expr} (h : Exprs.Reads V N J as cs) : ∀ is : List Nat, Exprs.Reads V N J (is.filterMap (as[·]?)) (is.filterMap (cs[·]?))
  | [] => .nil
  | i :: is => by
    rw [List.filterMap_cons, List.filterMap_cons]
    rcases h.at i with ⟨h1, h2⟩ | ⟨a, c, h1, h2, h3⟩
    · simp only [h1, h2]; exact h.places is
    · simp only [h1, h2]; exact .cons h3 (h.places is)

theorem given_of_mem : ∀ {ps : List Col} {cs : List Expr}, (ps.map (·.id)).Nodup → ∀ {i : Nat} {p : Col} {c : Expr}, ps[i]? = some p → cs[i]? = some c → given (ps.zip cs) p = some c := by
  intro ps cs hn i p c hp hc
  have h1 : (p, c) ∈ ps.zip cs := List.mem_of_getElem? (i := i) (List.getElem?_zip_eq_some.2 ⟨hp, hc⟩)
  unfold given
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := fun w : Col × Expr => decide (w.1 = p)).2 ⟨_, h1, by simp⟩)
  rw [hw]
  have h2 := List.find?_some hw
  have h3 := List.mem_of_find?_eq_some hw
  simp only [decide_eq_true_eq] at h2
  exact congrArg some (zip_at hn (c := w.1) (e := w.2) h3 hp hc (by rw [h2])).2

/-- 題名: 関数の本体の中の、別に計算される部分の失敗は、引数を本体の中に置いた式にも許される -/
theorem InsideFails.filled [hM : M.Whole] {N J y o' r' f t is as e cs n b} {d : FunDef} (h : InsideFails M V N J y o' r' f t is as e) (hi : d.Hides M is) (hd : definition V.defs f = some d)
    (hr : Exprs.Reads V N J as cs) (hk : d.Takes V.defs as cs) (hl : Expr.becomes n (.of (d.params.zip cs)) d.body b = true) :
    ∃ q, Apart M b q ∧ Expr.Ev M y o' r' q (.error e) := by
  have hv : valueArgs as = as := List.filter_eq_self.2 fun a ha => by rw [hk.plain a ha]; rfl
  unfold InsideFails at h
  rw [hv] at h
  rcases h with ⟨vs, h1, h2⟩ | ⟨a, h1, ⟨_, _, _, h2⟩, h3⟩
  · obtain ⟨n', hn'⟩ := Fn.inside_variable f
    simp only [Meaning.reading, hn'] at h2
    rcases h2 with ⟨_, _, _, h2⟩ | ⟨g, is', h2, h4, h5⟩
    · cases h2
    · obtain rfl := Fn.inside_inj h2
      rw [hd] at h5
      obtain ⟨e', h6, h7⟩ := h5
      cases h6
      obtain rfl : is = is' := by
        have := List.map_inj_right (f := fun i : Nat => (i : Int)) (fun _ _ => Int.ofNat_inj.1) |>.1 h4
        exact (List.cons.inj this).2
      exact h7.filled (h1 _ (hr.places is)) (by rw [hr.length, hk.count]) hk.ids hk.fitting hl
  · obtain ⟨q, h4, h5⟩ := hi
    obtain ⟨i, h6, h7⟩ := List.mem_filterMap.1 h1
    rcases hr.at i with ⟨h8, _⟩ | ⟨a', c, h8, h9, h10⟩
    · rw [h8] at h7; cases h7
    · rw [h8] at h7; cases h7
      rw [h5, FunDef.places, List.mem_filter, Option.any_eq_true] at h6
      obtain ⟨-, p, h11, h12⟩ := h6
      rcases hk.once (p, a) (List.mem_of_getElem? (i := i) (List.getElem?_zip_eq_some.2 ⟨h11, h8⟩)) with h13 | h13
      · exact (Expr.quiet_ok h13 h2).elim
      · exact Expr.becomes_inside hk.fitting (given_of_mem hk.ids h11 h9) (by simpa using h12) (h3 _ h10) _ _ _ h13 h4 hl

theorem Apart.withTables [hM : M.Whole] {a p : Expr} {N J} (h : Apart (M.reading V) a p) {y : Ctx} {o' r' : Asn} {e : Err} (hy : Holding V N y r')
    (hp : ∀ {q}, Expr.Reads V N J p q → Expr.Ev M y o' r' q (.error e)) (hs : ∀ f t is as, p = insideCall f t is as → InsideFails M V N J y o' r' f t is as e) : ∀ {b}, Expr.Reads V N J a b → ∃ q, Apart M b q ∧ Expr.Ev M y o' r' q (.error e) := by
  induction h with
  | sub => intro b hr; cases hr with
    | subquery h1 h2 => exact ⟨_, .sub, hp (.subquery h1 h2)⟩
    | operand h1 h2 h3 => exact ⟨_, .sub, hp (.operand h1 h2 h3)⟩
  | operand hk _ ih => intro b hr; cases hr with | operand h1 h2 h3 => obtain ⟨q, h4, h5⟩ := ih hp hs h2; exact ⟨q, .operand hk h4, h5⟩
  | extern hf => intro b hr; cases hr with
    | sub h1 | ref h1 => simp only [Meaning.reading, h1] at hf; cases hf.1
    | fn h1 => have := hf.2.1; rw [h1] at this; cases this
    | call h1 h0 h2 => exact ⟨_, .extern hf.2.2, hp (.call h1 h0 h2)⟩
  | call hm _ ih => intro b hr; cases hr with
    | sub | ref => cases hm
    | fn h1 _ h2 h3 hl =>
      obtain ⟨p', c, h4, h5, h6⟩ := h2.placed h3 (List.mem_filter.1 hm).1
      rcases h3.once _ h4 with h7 | h7
      · exact (Expr.quiet_apart h7 ‹_›).elim
      · obtain ⟨q, h8, h9⟩ := ih hp hs h6; exact ⟨q, (Expr.becomes_needs (x := y) (o := o') (r := r') h3.fitting h5 _ _ _ h7 hl).2 _ h8, h9⟩
    | call h1 _ h2 => obtain ⟨c, hc, h3⟩ := h2.values.mem hm; obtain ⟨q, h4, h5⟩ := ih hp hs h3; exact ⟨q, .call hc h4, h5⟩
  | inside hi => intro b hr; cases hr with
    | sub h1 | ref h1 =>
      simp only [Meaning.reading, definition_variable h1] at hi; exact (hM.inside _ _ hi).elim
    | fn h1 _ h2 h3 hl => simp only [Meaning.reading, h1] at hi; exact (hs _ _ _ _ rfl).filled hi h1 h2 h3 hl
    | call _ h0 _ => simp only [Meaning.reading, h0] at hi; exact (hM.inside _ _ hi).elim
  | cast _ ih => intro b hr; cases hr with | cast h => obtain ⟨q, h4, h5⟩ := ih hp hs h; exact ⟨q, .cast h4, h5⟩
  | makeStruct hm _ ih => intro b hr; cases hr with
    | makeStruct h => obtain ⟨c, hc, h3⟩ := h.mem hm; obtain ⟨q, h4, h5⟩ := ih hp hs h3; exact ⟨q, .makeStruct hc h4, h5⟩
  | getField _ ih => intro b hr; cases hr with | getField h => obtain ⟨q, h4, h5⟩ := ih hp hs h; exact ⟨q, .getField h4, h5⟩
  | withExpr _ ih => intro b hr; cases hr with
    | withExpr h hi =>
      obtain ⟨q, h4, h5⟩ := ih hp hs h
      obtain ⟨q', h6, h7⟩ := (hi M y o' r' hy).2 q e h4 h5
      exact ⟨q', .withExpr h6, h7⟩

theorem mapM_same {α β : Type} {f g : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.mapM f = l.mapM g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, List.mapM_cons, h a List.mem_cons_self, mapM_same fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem Params.reads {N J o r o' r' ps p} (h : Params o r ps p) (ha : RowsAgree V N J o r o' r') (hp : Passed N J ps) : Params o' r' ps p := by
  cases ps with
  | nil => simpa [Params] using h
  | cons c cs =>
    obtain ⟨rfl, h2⟩ := ha.1 (hp c List.mem_cons_self).1
    obtain ⟨vs, h3, h4⟩ := h
    refine ⟨vs, ?_, h4⟩
    rw [← h3]
    refine mapM_same fun d hd => ?_
    split
    · rfl
    · rename_i hf; exact h2 _ ((hp d hd).2 (by simpa using hf))

theorem nullRow_at (h : Head) (i : ColId) : nullRow h i = if i ∈ h.ids then some none else none := by
  unfold nullRow
  generalize h.ids = is
  induction is with
  | nil => rfl
  | cons j is ih => simp only [List.map_cons, Asn.of, ih, List.mem_cons]; by_cases h : i = j <;> simp [h]

/-- An expression on a row of its own: the subquery has the outcomes of the expression. -/
theorem own_ev (hc : Ctx.Keeps V x y) {N j hd b t} {d : Col} {o r res} (ht : Tower V N (.singleRow hd) j) (hd' : d.type.sql?.isSome = true)
    (hb : ∀ p, Expr.Ev M y p (widened V N .empty) b res) : Expr.Ev M y o r (.subquery t "SCALAR" [] none (.project ⟨[d], false, []⟩ [(d, b)] j)) res := by
  have h1 (p) : Scan.Ev M y p j (.ok [widened V N .empty]) := ht.ev hc .singleRow
  have hp : Params o r [] .empty := ⟨[], rfl, rfl⟩
  have hi : Head.ids ⟨[d], false, []⟩ = [d.id] := by simp [Head.ids, Head.cols, kept, hd']
  cases res with
  | error e => exact .subErr hp (.projectErr (h1 _) (.err List.mem_cons_self (.err List.mem_cons_self (hb _))))
  | ok v =>
    refine .scalarOne hp (.project (h1 _) (.cons (.cons (hb _) .nil) .nil) (by simp only [Delivered, Bool.false_eq_true, ite_false]; exact .refl _)) ?_
    simp [Scan.head, hi, Asn.vals, Asn.only, Asn.with, Asn.of]

theorem filter_widened {N : HeldCols} (rows : List (Asn × List Value)) (k : List Value) :
    ((rows.map fun r => (widened V N r.1, r.2)).filter fun r => r.2 = k).map (·.1) = ((rows.filter fun r => r.2 = k).map (·.1)).map (widened V N) := by
  rw [List.filter_map, List.map_map, List.map_map]; rfl

/-! ## Every outcome stays an outcome -/

/-- 意味: 結果の行に、変数の列 `N` を足したもの。エラーは変わらない。 -/
def resWidened (V : Values) (N : HeldCols) : Except Err (List Asn) → Except Err (List Asn)
  | .ok l => .ok (l.map (widened V N))
  | .error e => .error e

theorem resWidened_nil (res : Except Err (List Asn)) : resWidened V [] res = res := by
  cases res <;> simp only [resWidened, map_widened_nil]

theorem Tower.res (hc : Ctx.Keeps V x y) {o : Asn} {N b j res} (ht : Tower V N b j) (h : Scan.Ev M y o b res) : Scan.Ev M y o j (resWidened V N res) := by
  cases res with
  | ok l => exact ht.ev hc h
  | error e => exact ht.err h

theorem valueArgs_plain {as : List Expr} (h : ∀ a ∈ as, partOf a = none) : valueArgs as = as :=
  List.filter_eq_self.2 fun a ha => by rw [h a ha]; rfl

theorem Exprs.Reads.plain {N J} : ∀ {as bs}, Exprs.Reads V N J as bs → (∀ a ∈ as, partOf a = none) → ∀ b ∈ bs, partOf b = none
  | _, _, .nil, _, _, h => by cases h
  | _, _, .cons h1 h2, h, b, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · rw [h1.part]; exact h _ List.mem_cons_self
    · exact h2.plain (fun a ha => h a (List.mem_cons_of_mem _ ha)) b hb

theorem Expr.Reads.call_inv {N J f t as b} (h : Expr.Reads V N J (.call f t as) b) (hf : f.variable? = none)
    (hd : definition V.defs f = none) : ∃ bs, b = .call f t bs ∧ Exprs.Reads V N J as bs := by
  cases h with
  | sub h | ref h => rw [hf] at h; cases h
  | fn h => rw [hd] at h; cases h
  | call _ _ h => exact ⟨_, rfl, h⟩

/-- The two ways to read a variable have its value. -/
theorem Expr.Ev.read_or {o r o' r' a b res N J} (h : Expr.Ev (M.reading V) x o r a res) (hc : Ctx.Keeps V x y)
    (hr : Expr.Reads V N J a b) (ha : RowsAgree V N J o r o' r') :
    Expr.Ev M y o' r' b res ∨ ∀ f t as, a = .call f t as → f.variable? = none := by
  cases hr with
  | sub hf hv hh =>
    obtain ⟨v, h1, rfl⟩ := read_value hf h
    rw [hv] at h1; cases h1
    refine .inl (takenFrom_ev (.scalarOne (a := .of [_] [_]) (p := .empty) ⟨[], rfl, rfl⟩ (heldScan_ev hc hv hh) ?_))
    rw [heldScan_ids hh]; simp [Asn.vals, Asn.of]
  | ref hf hv hh hi =>
    obtain ⟨v, h1, rfl⟩ := read_value hf h
    rw [hv] at h1; cases h1
    exact .inl (takenFrom_ev (.col (ha.2 _ _ _ hi hv)))
  | call hf => exact .inr fun _ _ _ e => by cases e; exact hf
  | fn hd => exact .inr fun _ _ _ e => by cases e; exact (definition_ok hd).1
  | _ => exact .inr nofun

section
set_option linter.unusedSectionVars false
variable [hM : M.Whole]

set_option maxHeartbeats 4000000 in
mutual

theorem Expr.Ev.reads {x y : Ctx} {o r o' r' a b res N J} (h : Expr.Ev (M.reading V) x o r a res) (hc : Ctx.Keeps V x y)
    (hr : Expr.Reads V N J a b) (ha : RowsAgree V N J o r o' r') : Expr.Ev M y o' r' b res := by
  rcases h.read_or hc hr ha with hd | hnv
  · exact hd
  match h with
  | .lit hv => cases hr with | lit => exact .lit hv
  | .col hv => cases hr with | col hn => exact .col (by rw [(ha.1 rfl).2 _ hn]; exact hv)
  | .outer hv => cases hr with | outer => exact .outer (by rw [(ha.1 rfl).1]; exact hv)
  | .call hz h1 hm =>
    have hf := hnv _ _ _ rfl
    cases hr with
    | sub h | ref h => rw [hf] at h; cases h
    | fn hd ht hs hk hl =>
      simp only [Meaning.reading, hf, hd] at hm
      have h2 := h1.reads hc hs.values ha
      rw [valueArgs_plain (hs.plain hk.plain)] at h2
      exact hm.2.filled h2 hk.ids hk.fitting hl
    | call _ hd hs => exact .call hz (h1.reads hc hs.values ha) (by simp only [Meaning.reading, hf, hd] at hm; rw [hs.parts]; exact hm)
  | .callErr hz h1 =>
    have hf := hnv _ _ _ rfl
    cases hr with
    | sub h | ref h => rw [hf] at h; cases h
    | fn hd ht hs hk hl => exact h1.readsFilled hc rfl (fun _ h => (List.mem_filter.1 h).1) hs hk ha hl
    | call _ hd hs => exact .callErr hz (h1.reads hc hs.values ha)
  | .callForm hz h1 hm =>
    have hf := hnv _ _ _ rfl
    obtain ⟨bs, rfl, hs⟩ := hr.call_inv hf hm.2.1
    exact .callForm hz (h1.reads hc hs.values ha) (by rw [hs.parts]; exact hm.2.2)
  | .conn hn h1 h2 =>
    have hf := hnv _ _ _ rfl
    obtain ⟨bs, rfl, hs⟩ := hr.call_inv hf (definition_none (lazy_conn hn))
    exact .conn hn (h1.reads hc hs ha) h2
  | .connBad hn h1 h2 h3 =>
    have hf := hnv _ _ _ rfl
    obtain ⟨bs, rfl, hs⟩ := hr.call_inv hf (definition_none (lazy_either hn))
    exact .connBad hn (h1.reads hc hs ha) h2 h3
  | .ifTrue hn h1 h2 =>
    have hf := hnv _ _ _ rfl
    obtain ⟨bs, rfl, hs⟩ := hr.call_inv hf (definition_none (lazy_one hn))
    cases hs with | cons r1 hs => cases hs with | cons r2 hs => cases hs with | cons r3 hs => cases hs with | nil =>
    exact .ifTrue hn (h1.reads hc r1 ha) (h2.reads hc r2 ha)
  | .ifElse hn h1 hv h2 =>
    have hf := hnv _ _ _ rfl
    obtain ⟨bs, rfl, hs⟩ := hr.call_inv hf (definition_none (lazy_one hn))
    cases hs with | cons r1 hs => cases hs with | cons r2 hs => cases hs with | cons r3 hs => cases hs with | nil =>
    exact .ifElse hn (h1.reads hc r1 ha) hv (h2.reads hc r3 ha)
  | .ifErr hn h1 =>
    have hf := hnv _ _ _ rfl
    obtain ⟨bs, rfl, hs⟩ := hr.call_inv hf (definition_none (lazy_one hn))
    cases hs with | cons r1 hs => cases hs with | cons r2 hs => cases hs with | cons r3 hs => cases hs with | nil =>
    exact .ifErr hn (h1.reads hc r1 ha)
  | .ifBad hn h1 hv =>
    have hf := hnv _ _ _ rfl
    obtain ⟨bs, rfl, hs⟩ := hr.call_inv hf (definition_none (lazy_one hn))
    cases hs with | cons r1 hs => cases hs with | cons r2 hs => cases hs with | cons r3 hs => cases hs with | nil =>
    exact .ifBad hn (h1.reads hc r1 ha) hv
  | .first hn h1 =>
    have hf := hnv _ _ _ rfl
    obtain ⟨bs, rfl, hs⟩ := hr.call_inv hf (definition_none (lazy_first hn))
    exact .first hn (h1.reads hc hs ha)
  | .caseNo hn h1 =>
    have hf := hnv _ _ _ rfl
    obtain ⟨bs, rfl, hs⟩ := hr.call_inv hf (definition_none (lazy_one hn))
    exact .caseNo hn (h1.reads hc hs ha)
  | .caseWith hn h1 h2 =>
    have hf := hnv _ _ _ rfl
    obtain ⟨bs, rfl, hs⟩ := hr.call_inv hf (definition_none (lazy_one hn))
    cases hs with | cons r1 hs => exact .caseWith hn (h1.reads hc r1 ha) (h2.reads hc hs ha)
  | .caseErr hn h1 =>
    have hf := hnv _ _ _ rfl
    obtain ⟨bs, rfl, hs⟩ := hr.call_inv hf (definition_none (lazy_one hn))
    cases hs with | cons r1 hs => exact .caseErr hn (h1.reads hc r1 ha)
  | .early hn hm hp h1 =>
    have hf := hnv _ _ _ rfl
    obtain ⟨bs, rfl, hs⟩ := hr.call_inv hf (definition_none hn)
    obtain ⟨c, hc', r1⟩ := hs.values.mem hm
    obtain ⟨q, hq, h2⟩ := hp.withTables (hc.holding ha) (fun r2 => h1.reads hc r2 ha) (fun _ _ _ _ e => h1.readsInside hc rfl e ha) r1
    exact .early hn hc' hq h2
  | .cast h1 hm => cases hr with | cast r1 => exact .cast (h1.reads hc r1 ha) (by rw [r1.type]; exact hm)
  | .castErr h1 => cases hr with | cast r1 => exact .castErr (h1.reads hc r1 ha)
  | .makeStruct h1 => cases hr with | makeStruct hs => exact .makeStruct (h1.reads hc hs ha)
  | .makeErr h1 => cases hr with | makeStruct hs => exact .makeErr (h1.reads hc hs ha)
  | .getField h1 hi => cases hr with | getField r1 => exact .getField (h1.reads hc r1 ha) hi
  | .getNull h1 => cases hr with | getField r1 => exact .getNull (h1.reads hc r1 ha)
  | .getBad h1 hi => cases hr with | getField r1 => exact .getBad (h1.reads hc r1 ha) hi
  | .getErr h1 => cases hr with | getField r1 => exact .getErr (h1.reads hc r1 ha)
  | .withExpr h1 => cases hr with | withExpr r1 hi => exact .withExpr ((hi M y o' r' (hc.holding ha)).1 _ (h1.reads hc r1 ha))
  | .exists hp h1 => cases hr with | subquery hps hs => exact .exists (hp.reads ha hps) (h1.reads hc hs)
  | .scalarNone hp h1 => cases hr with | subquery hps hs => exact .scalarNone (hp.reads ha hps) (h1.reads hc hs)
  | .scalarOne hp h1 hv => cases hr with | subquery hps hs => exact .scalarOne (hp.reads ha hps) (h1.reads hc hs) (by rw [hs.head]; exact hv)
  | .scalarMany hp h1 => cases hr with | subquery hps hs => exact .scalarMany (hp.reads ha hps) (h1.reads hc hs)
  | .array hp h1 hv => cases hr with | subquery hps hs => exact .array (hp.reads ha hps) (h1.reads hc hs) (by rw [hs.head]; exact hv)
  | .arrayMany hp h1 hv => cases hr with | subquery hps hs => exact .arrayMany (hp.reads ha hps) (h1.reads hc hs) hv
  | .in hk h1 hp h2 hv => cases hr with | operand hps r1 hs => exact .in hk (h1.reads hc r1 ha) (hp.reads ha hps) (h2.reads hc hs) (by rw [hs.head]; exact hv)
  | .inNone hk h1 hp h2 => cases hr with | operand hps r1 hs => exact .inNone hk (h1.reads hc r1 ha) (hp.reads ha hps) (h2.reads hc hs)
  | .inErr hk h1 => cases hr with | operand hps r1 hs => exact .inErr hk (h1.reads hc r1 ha)
  | .subErr hp h1 => cases hr with
    | subquery hps hs => exact .subErr (hp.reads ha hps) (h1.reads hc hs)
    | operand hps r1 hs => exact .subErr (hp.reads ha hps) (h1.reads hc hs)

theorem Exprs.Ev.reads {x y : Ctx} {o r o' r' as bs res N J} (h : Exprs.Ev (M.reading V) x o r as res) (hc : Ctx.Keeps V x y)
    (hr : Exprs.Reads V N J as bs) (ha : RowsAgree V N J o r o' r') : Exprs.Ev M y o' r' bs res := by
  match h with
  | .nil => cases hr with | nil => exact .nil
  | .cons h1 h2 => cases hr with | cons r1 r2 => exact .cons (h1.reads hc r1 ha) (h2.reads hc r2 ha)
  | .err hm h1 => obtain ⟨b, hb, r1⟩ := hr.mem hm; exact .err hb (h1.reads hc r1 ha)

theorem Expr.Ev.readsInside {x y : Ctx} {o r o' r' p res e f t is as N J} (h : Expr.Ev (M.reading V) x o r p res) (hc : Ctx.Keeps V x y)
    (he : res = .error e) (hp : p = insideCall f t is as) (ha : RowsAgree V N J o r o' r') : InsideFails M V N J y o' r' f t is as e := by
  have hz : f.inside.name ∉ lazyNames := (Fn.variable_plain (Fn.inside_variable f).choose_spec).1
  match h with
  | .call _ h1 hm =>
    have ih := fun cs (hr : Exprs.Reads V N J _ cs) => h1.reads hc hr ha
    cases he; cases hp
    rw [insideArgs_parts] at hm
    rw [insideArgs_values] at ih
    exact .inl ⟨_, ih, hm⟩
  | .callErr _ h1 =>
    have ih := h1.readsOne hc rfl (fun _ h => h) ha
    cases he; cases hp
    rw [insideArgs_values] at ih
    exact .inr ih
  | .callForm _ _ hm => cases hp; have := hm.1; rw [(Fn.inside_variable f).choose_spec] at this; cases this
  | .conn hn _ _ => cases hp; exact (hz (lazy_conn hn)).elim
  | .connBad hn _ _ _ => cases hp; exact (hz (lazy_either hn)).elim
  | .first hn _ => cases hp; exact (hz (lazy_first hn)).elim
  | .early hn _ _ _ => cases hp; exact (hz hn).elim
  | .ifTrue hn _ _ | .ifElse hn _ _ _ | .ifErr hn _ | .ifBad hn _ _ | .caseNo hn _ | .caseWith hn _ _ | .caseErr hn _ =>
    unfold insideCall at hp; injection hp with hp; subst hp; exact (hz (lazy_one hn)).elim
  | .lit _ | .col _ | .outer _ | .cast _ _ | .castErr _ | .makeStruct _ | .makeErr _ | .getField _ _ | .getNull _ | .getBad _ _ | .getErr _ | .withExpr _ | .exists _ _
  | .scalarNone _ _ | .scalarOne _ _ _ | .scalarMany _ _ | .array _ _ _ | .arrayMany _ _ _ | .in _ _ _ _ _ | .inNone _ _ _ _ | .inErr _ _ | .subErr _ _ => cases hp

theorem Exprs.Ev.readsOne {x y : Ctx} {o r o' r' as bs res e N J} (h : Exprs.Ev (M.reading V) x o r as res) (hc : Ctx.Keeps V x y)
    (he : res = .error e) (hm : ∀ a ∈ as, a ∈ bs) (ha : RowsAgree V N J o r o' r') :
    ∃ a ∈ (bs : List Expr), (∃ x o r, Expr.Ev (M.reading V) x o r a (.error e)) ∧ ∀ c, Expr.Reads V N J a c → Expr.Ev M y o' r' c (.error e) := by
  match h with
  | .nil | .cons _ _ => cases he
  | .err h1 h2 =>
    have ih := fun c (hr : Expr.Reads V N J _ c) => h2.reads hc hr ha
    cases he; exact ⟨_, hm _ h1, ⟨_, _, _, h2⟩, ih⟩

theorem Exprs.Ev.readsFilled {x y : Ctx} {o r o' r' as as' cs res e d N J} (h : Exprs.Ev (M.reading V) x o r as' res) (hc : Ctx.Keeps V x y)
    (he : res = .error e) (hm : ∀ a ∈ as', a ∈ as) (hs : Exprs.Reads V N J as cs) (hk : FunDef.Takes V.defs d as cs) (ha : RowsAgree V N J o r o' r')
    {n b} (hl : Expr.becomes n (.of (d.params.zip cs)) d.body b = true) : Expr.Ev M y o' r' b (.error e) := by
  match h with
  | .nil | .cons _ _ => cases he
  | .err h1 h2 =>
    obtain ⟨p, c, h4, h5, h6⟩ := hs.placed hk (hm _ h1)
    have h8 := h2.reads hc h6 ha
    cases he
    rcases hk.once _ h4 with h7 | h7
    · exact (Expr.quiet_ok h7 h2).elim
    · exact (Expr.becomes_needs hk.fitting h5 _ _ _ h7 hl).1 _ h8

theorem Exprs.Ev.readsColumns {x y : Ctx} {o r o' r' as res N} (h : Exprs.Ev (M.reading V) x o r as res) (hc : Ctx.Keeps V x y)
    {cs ds} (he : as = cs.map (·.2)) (hr : Columns.Reads V N cs ds) (ha : RowsAgree V N false o r o' r') : Exprs.Ev M y o' r' (ds.map (·.2)) res := by
  match h with
  | .nil => cases hr with
    | nil => exact .nil
    | cons | own => cases he
  | .cons h1 h2 => cases hr with
    | nil => cases he
    | cons r1 r2 =>
      obtain ⟨e1, e2⟩ := List.cons.inj he
      exact .cons (h1.reads hc (e1 ▸ r1) ha) (h2.readsColumns hc e2 r2 ha)
    | own r1 ht hd r2 =>
      obtain ⟨e1, e2⟩ := List.cons.inj he
      exact .cons (own_ev hc ht hd fun p => h1.reads hc (e1 ▸ r1) (agree_alone _ _ _ p _)) (h2.readsColumns hc e2 r2 ha)
  | .err (a := a) hm h1 =>
    subst he
    have key : ∀ {cs ds}, Columns.Reads V N cs ds → a ∈ cs.map (·.2) → ∃ b ∈ ds.map (·.2), Expr.Reads V N false a b ∨ ∃ N' j hd t, ∃ d : Col, ∃ c,
        Expr.Reads V N' true a c ∧ Tower V N' (.singleRow hd) j ∧ d.type.sql?.isSome = true ∧ b = .subquery t "SCALAR" [] none (.project ⟨[d], false, []⟩ [(d, c)] j) := by
      intro cs ds hr hm
      induction cs generalizing ds with
      | nil => cases hm
      | cons c cs ih =>
        rw [List.map_cons, List.mem_cons] at hm
        cases hr with
        | cons r1 r2 =>
          rcases hm with rfl | hm
          · exact ⟨_, List.mem_cons_self, .inl r1⟩
          · obtain ⟨b, hb, h⟩ := ih r2 hm; exact ⟨b, List.mem_cons_of_mem _ hb, h⟩
        | own r1 ht hd r2 =>
          rcases hm with rfl | hm
          · exact ⟨_, List.mem_cons_self, .inr ⟨_, _, _, _, _, _, r1, ht, hd, rfl⟩⟩
          · obtain ⟨b, hb, h⟩ := ih r2 hm; exact ⟨b, List.mem_cons_of_mem _ hb, h⟩
    obtain ⟨b, hb, r1 | ⟨N', j, hd, t, d, c, r1, ht, hd', rfl⟩⟩ := key hr hm
    · exact .err hb (h1.reads hc r1 ha)
    · exact .err hb (own_ev hc ht hd' fun p => h1.reads hc r1 (agree_alone _ _ _ p _))

theorem Operands.Ev.reads {x y : Ctx} {o r o' r' as bs res N J} (h : Operands.Ev (M.reading V) x o r as res) (hc : Ctx.Keeps V x y)
    (hr : Exprs.Reads V N J as bs) (ha : RowsAgree V N J o r o' r') : Operands.Ev M y o' r' bs res := by
  match h with
  | .nil => cases hr with | nil => exact .nil
  | .cons h1 h2 => cases hr with | cons r1 r2 => exact .cons (h1.reads hc r1 ha) (h2.reads hc r2 ha)

theorem FirstNonNull.Ev.reads {x y : Ctx} {o r o' r' as bs res N J} (h : FirstNonNull.Ev (M.reading V) x o r as res) (hc : Ctx.Keeps V x y)
    (hr : Exprs.Reads V N J as bs) (ha : RowsAgree V N J o r o' r') : FirstNonNull.Ev M y o' r' bs res := by
  match h with
  | .nil => cases hr with | nil => exact .nil
  | .found h1 => cases hr with | cons r1 r2 => exact .found (h1.reads hc r1 ha)
  | .next h1 h2 => cases hr with | cons r1 r2 => exact .next (h1.reads hc r1 ha) (h2.reads hc r2 ha)
  | .err h1 => cases hr with | cons r1 r2 => exact .err (h1.reads hc r1 ha)

theorem Case.Ev.reads {x y : Ctx} {o r o' r' v as bs res N J} (h : Case.Ev (M.reading V) x o r v as res) (hc : Ctx.Keeps V x y)
    (hr : Exprs.Reads V N J as bs) (ha : RowsAgree V N J o r o' r') : Case.Ev M y o' r' v bs res := by
  match h with
  | .else h1 => cases hr with | cons r1 r2 => cases r2 with | nil => exact .else (h1.reads hc r1 ha)
  | .hit h1 hv h2 => cases hr with | cons r1 r2 => cases r2 with | cons r2 r3 => exact .hit (h1.reads hc r1 ha) hv (h2.reads hc r2 ha)
  | .miss h1 hv h2 => cases hr with | cons r1 r2 => cases r2 with | cons r2 r3 => exact .miss (h1.reads hc r1 ha) hv (h2.reads hc r3 ha)
  | .err h1 => cases hr with | cons r1 r2 => cases r2 with | cons r2 r3 => exact .err (h1.reads hc r1 ha)
  | .bad h1 hv => cases hr with | cons r1 r2 => cases r2 with | cons r2 r3 => exact .bad (h1.reads hc r1 ha) hv

theorem Computed.Ev.reads {x y : Ctx} {o cs ds l res N} (h : Computed.Ev (M.reading V) x o cs l res) (hc : Ctx.Keeps V x y)
    (hr : Columns.Reads V N cs ds) (hn : ∀ c ∈ cs, N.lookup c.1.id = none) :
    Computed.Ev M y o ds (l.map (widened V N)) (resWidened V N res) := by
  match h with
  | .nil => exact .nil
  | .cons (r := r) h1 h2 =>
    have h3 := Computed.Ev.cons (h1.readsColumns hc rfl hr (agree_widened _ _ _)) (h2.reads hc hr hn)
    rw [hr.ids, widened_with _ _ fun i n hi => of_missing fun hm => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hm
      rw [hn c hc] at hi; cases hi] at h3
    exact h3
  | .err hm h1 => exact .err (List.mem_map_of_mem hm) (h1.readsColumns hc rfl hr (agree_widened _ _ _))

theorem Keep.Ev.reads {x y : Ctx} {o q q' l res N} (h : Keep.Ev (M.reading V) x o q l res) (hc : Ctx.Keeps V x y)
    (hr : On.Reads V N q q') : Keep.Ev M y o q' (l.map (widened V N)) (resWidened V N res) := by
  match h with
  | .all => cases hr with | none => exact .all
  | .nil => cases hr with | some r1 => exact .nil
  | .yes h1 h2 => cases hr with | some r1 => exact .yes (h1.reads hc r1 (agree_widened _ _ _)) (h2.reads hc (.some r1))
  | .no h1 hv h2 => cases hr with | some r1 => exact .no (h1.reads hc r1 (agree_widened _ _ _)) hv (h2.reads hc (.some r1))
  | .err hm h1 => cases hr with | some r1 => exact .err (List.mem_map_of_mem hm) (h1.reads hc r1 (agree_widened _ _ _))

theorem ArgRows.Ev.reads {x y : Ctx} {o as bs l res N} (h : ArgRows.Ev (M.reading V) x o as l res) (hc : Ctx.Keeps V x y)
    (hr : Exprs.Reads V N false as bs) : ArgRows.Ev M y o bs (l.map (widened V N)) res := by
  match h with
  | .nil => exact .nil
  | .cons h1 h2 => exact .cons (h1.reads hc hr (agree_widened _ _ _)) (h2.reads hc hr)
  | .err hm h1 => exact .err (List.mem_map_of_mem hm) (h1.reads hc hr (agree_widened _ _ _))

theorem ArgRows.Ev.readsColumns {x y : Ctx} {o as l res N} (h : ArgRows.Ev (M.reading V) x o as l res) (hc : Ctx.Keeps V x y)
    {cs ds} (he : as = cs.map (·.2)) (hr : Columns.Reads V N cs ds) :
    ArgRows.Ev M y o (ds.map (·.2)) (l.map (widened V N)) res := by
  match h with
  | .nil => exact .nil
  | .cons h1 h2 => exact .cons (h1.readsColumns hc he hr (agree_widened _ _ _)) (h2.readsColumns hc he hr)
  | .err hm h1 => exact .err (List.mem_map_of_mem hm) (h1.readsColumns hc he hr (agree_widened _ _ _))

theorem Agg.Ev.reads {x y : Ctx} {o a b l res N} (h : Agg.Ev (M.reading V) x o a l res) (hc : Ctx.Keeps V x y)
    (hr : Agg.Reads V N a b) : Agg.Ev M y o b (l.map (widened V N)) res := by
  match h with
  | .mk h1 h2 => cases hr with | mk r1 => exact .mk (h1.reads hc r1) (by rw [r1.length]; exact h2)
  | .err h1 => cases hr with | mk r1 => exact .err (h1.reads hc r1)

theorem Aggs.Ev.reads {x y : Ctx} {o as bs l res N} (h : Aggs.Ev (M.reading V) x o as l res) (hc : Ctx.Keeps V x y)
    (hr : Aggs.Reads V N as bs) : Aggs.Ev M y o bs (l.map (widened V N)) res := by
  match h with
  | .nil => cases hr with | nil => exact .nil
  | .cons h1 h2 => cases hr with | cons r1 r2 => exact .cons (h1.reads hc r1) (h2.reads hc r2)
  | .err hm h1 => obtain ⟨b, hb, r1⟩ := hr.mem hm; exact .err hb (h1.reads hc r1)

theorem Groups.Ev.reads {x y : Ctx} {o ids as bs l ks res N} (h : Groups.Ev (M.reading V) x o ids as l ks res) (hc : Ctx.Keeps V x y)
    (hr : Aggs.Reads V N as bs) : Groups.Ev M y o ids bs (l.map fun r => (widened V N r.1, r.2)) ks res := by
  match h with
  | .nil => exact .nil
  | .cons h1 h2 => rw [← hr.ids]; exact .cons (by rw [filter_widened]; exact h1.reads hc hr) (h2.reads hc hr)
  | .err hm h1 => exact .err hm (by rw [filter_widened]; exact h1.reads hc hr)

theorem Win.Ev.reads {x y : Ctx} {o is a b l res} (h : Win.Ev (M.reading V) x o is a l res) (hc : Ctx.Keeps V x y)
    (hr : Win.Reads V a b) : Win.Ev M y o is b l res := by
  match h with
  | .whole h1 h2 => cases hr with | mk r1 => exact .whole (by simpa only [map_widened_nil] using h1.reads hc r1) h2
  | .place h1 h2 h3 h4 => cases hr with | mk r1 => exact .place (by simpa only [map_widened_nil] using h1.reads hc r1) h2 h3 h4
  | .placeErr h1 h2 h3 h4 h5 => cases hr with | mk r1 => exact .placeErr (by simpa only [map_widened_nil] using h1.reads hc r1) h2 h3 h4 h5
  | .frame h1 h2 h3 h4 => cases hr with | mk r1 => exact .frame (by simpa only [map_widened_nil] using h1.reads hc r1) h2 h3 h4
  | .frameErr h1 h2 h3 h4 h5 h6 => cases hr with | mk r1 => exact .frameErr (by simpa only [map_widened_nil] using h1.reads hc r1) h2 h3 h4 h5 h6
  | .err h1 => cases hr with | mk r1 => exact .err (by simpa only [map_widened_nil] using h1.reads hc r1)

theorem Parts.Ev.reads {x y : Ctx} {o is w b l res} (h : Parts.Ev (M.reading V) x o is w l res) (hc : Ctx.Keeps V x y)
    (hr : Win.Reads V w.2 b) : Parts.Ev M y o is (w.1, b) l res := by
  match h with
  | .nil => exact .nil
  | .cons h1 h2 => exact .cons (h1.reads hc hr) (h2.reads hc hr)
  | .err hm h1 => exact .err hm (h1.reads hc hr)

theorem Wins.Ev.reads {x y : Ctx} {o as bs l res} (h : Wins.Ev (M.reading V) x o as l res) (hc : Ctx.Keeps V x y)
    (hr : Wins.Reads V as bs) : Wins.Ev M y o bs l res := by
  match h with
  | .nil => cases hr with | nil => exact .nil
  | .cons h1 h2 h3 => cases hr with | cons r1 r2 => exact .cons h1 (h2.reads hc r1) (h3.reads hc r2)
  | .err h1 h2 => cases hr with | cons r1 r2 => exact .err h1 (h2.reads hc r1)

theorem Unnest.Ev.reads {x y : Ctx} {o a b cs on on' out l res} (h : Unnest.Ev (M.reading V) x o a cs on out l res) (hc : Ctx.Keeps V x y)
    (hr : Expr.Reads V [] false a b) (hq : On.Reads V [] on on') : Unnest.Ev M y o b cs on' out l res := by
  match h with
  | .nil => exact .nil
  | .cons h1 h2 h3 =>
    have h4 := h2.reads hc hq
    rw [map_widened_nil, resWidened_nil] at h4
    exact .cons (h1.reads hc hr (.refl _ _)) h4 (h3.reads hc hr hq)
  | .err hm h1 => exact .err hm (h1.reads hc hr (.refl _ _))
  | .onErr hm h1 h2 =>
    have h4 := h2.reads hc hq
    rw [map_widened_nil, resWidened_nil] at h4
    exact .onErr hm (h1.reads hc hr (.refl _ _)) h4

theorem Pairs.Ev.reads {x y : Ctx} {o on on' k n l rs res N} (h : Pairs.Ev (M.reading V) x o on k n l rs res) (hc : Ctx.Keeps V x y)
    (hr : On.Reads V N on on') (hn : ∀ i m, N.lookup i = some m → n i = none) (hb : ∀ b ∈ rs, ∀ i m, N.lookup i = some m → b i = none) :
    Pairs.Ev M y o on' k n (l.map (widened V N)) rs (res.map fun p => (p.1.map (widened V N), p.2)) := by
  match h with
  | .nil => exact .nil
  | .cons (a := a) (bs := bs) h1 h2 =>
    have h3 := Pairs.Ev.cons (h1.reads hc hr hb) (h2.reads hc hr hn hb)
    have e : (((rs.zip bs).filter (·.2)).map fun b => (widened V N a).with b.1) = (((rs.zip bs).filter (·.2)).map fun b => a.with b.1).map (widened V N) := by
      rw [List.map_map]
      exact List.map_congr_left fun b hm => widened_with _ _ (hb _ (List.of_mem_zip (List.mem_filter.1 hm).1).1)
    rw [e, widened_with a n hn] at h3
    simp only [Except.map, List.map_append]
    cases k <;> cases hh : bs.any id <;>
      simpa only [hh, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, Bool.and_true, Bool.and_false, List.map_cons, List.map_nil] using h3
  | .err hm h1 => exact .err (List.mem_map_of_mem hm) (h1.reads hc hr hb)

theorem OnEach.Ev.reads {x y : Ctx} {o on on' a rs res N} (h : OnEach.Ev (M.reading V) x o on a rs res) (hc : Ctx.Keeps V x y)
    (hr : On.Reads V N on on') (hb : ∀ b ∈ rs, ∀ i m, N.lookup i = some m → b i = none) :
    OnEach.Ev M y o on' (widened V N a) rs res := by
  match h with
  | .cross => cases hr with | none => exact .cross
  | .nil => cases hr with | some r1 => exact .nil
  | .cons h1 h2 => cases hr with | some r1 =>
    exact .cons (by rw [widened_with _ _ (hb _ List.mem_cons_self)]; exact h1.reads hc r1 (agree_widened _ _ _))
      (h2.reads hc (.some r1) fun b hm => hb b (List.mem_cons_of_mem _ hm))
  | .err hm h1 => cases hr with | some r1 =>
    exact .err hm (by rw [widened_with _ _ (hb _ hm)]; exact h1.reads hc r1 (agree_widened _ _ _))

theorem Inputs.Ev.reads {x y : Ctx} {o is is' res} (h : Inputs.Ev (M.reading V) x o is res) (hc : Ctx.Keeps V x y)
    (hr : Sides.Reads V is is') : Inputs.Ev M y o is' res := by
  match h with
  | .nil => cases hr with | nil => exact .nil
  | .cons h1 h2 h3 => cases hr with | cons r1 r2 => exact .cons (h1.reads hc r1) h2 (h3.reads hc r2)
  | .err hm h1 => obtain ⟨s', hs, r1⟩ := hr.mem hm; exact .err hs (h1.reads hc r1)

theorem TvfArgs.Ev.reads {x y : Ctx} {o as bs res} (h : TvfArgs.Ev (M.reading V) x o as res) (hc : Ctx.Keeps V x y)
    (hr : TvfArgs.Reads V as bs) : TvfArgs.Ev M y o bs res := by
  match h with
  | .nil => cases hr with | nil => exact .nil
  | .scalar h1 h2 => cases hr with | scalar r1 r2 => exact .scalar (h1.reads hc r1 (.refl _ _)) (h2.reads hc r2)
  | .relation h1 h2 h3 h4 => cases hr with | relation r1 r2 => exact .relation (h1.reads hc r1) h2 h3 (h4.reads hc r2)
  | .model h1 => cases hr with | model r2 => exact .model (h1.reads hc r2)
  | .scalarErr hm h1 => obtain ⟨e', hs, r1⟩ := hr.scalar_mem hm; exact .scalarErr hs (h1.reads hc r1 (.refl _ _))
  | .relationErr hm h1 => obtain ⟨e', hs, r1⟩ := hr.relation_mem hm; exact .relationErr hs (h1.reads hc r1)

/-- 題名: 変数を読む問い合わせに許される結果は、変数のテーブルを使って書き直した問い合わせにも許される

**Every outcome of a query that reads variables is an outcome of the query written with their tables.** The reads on the left have the
values themselves (`Meaning.reading`); no table is involved there. -/
theorem Scan.Ev.reads {x y : Ctx} {o s s' res} (h : Scan.Ev (M.reading V) x o s res) (hc : Ctx.Keeps V x y)
    (hr : Scan.Reads V s s') : Scan.Ev M y o s' res := by
  match h with
  | .singleRow => cases hr with | singleRow => exact .singleRow
  | .table h1 h2 h3 => cases hr with | table hv => exact .table (hc.tables hv h1) h2 h3
  | .tableErr h1 => cases hr with | table hv => exact .tableErr (hc.tables hv h1)
  | .filter h1 h2 h3 => cases hr with | filter r1 ht r2 hn =>
    exact .filter (ht.ev hc (h1.reads hc r1)) (h2.reads hc (.some r2)) (h3.widened hn)
  | .filterErr h1 h2 => cases hr with | filter r1 ht r2 hn => exact .filterErr (ht.ev hc (h1.reads hc r1)) (h2.reads hc (.some r2))
  | .project h1 h2 h3 => cases hr with | project r1 ht r2 hn hm =>
    exact .project (ht.ev hc (h1.reads hc r1)) (h2.reads hc r2 hm) (h3.widened hn)
  | .projectErr h1 h2 => cases hr with | project r1 ht r2 hn hm => exact .projectErr (ht.ev hc (h1.reads hc r1)) (h2.reads hc r2 hm)
  | .join (k := k) (l := l) (r := r) (hits := hits) hk h1 h2 h3 h4 => cases hr with | join r1 ht r2 r3 hn hi hj =>
    have h5 := h2.reads hc r2
    have hb : ∀ b : Asn, b ∈ _ → ∀ i m, List.lookup i _ = some m → b i = none := fun b hb i m hl =>
      h5.outIds b hb i fun hm => by rw [hi i (List.mem_append_left _ hm)] at hl; cases hl
    refine .join hk (ht.ev hc (h1.reads hc r1)) h5 (by
      rw [r2.head]
      exact h3.reads hc r3 (fun i m hl => by
        rw [nullRow_at, ite_eq_right fun hm => by rw [hi i (List.mem_append_right _ hm)] at hl; cases hl]) hb) ?_
    refine h4.congr ?_
    rw [List.map_append, List.map_append, List.map_map]
    refine congr (congrArg _ (List.map_congr_left fun p _ => only_widened hn p)) ?_
    split
    · rw [List.map_map, List.map_map]
      refine List.map_congr_left fun b _ => ?_
      funext i
      simp only [Function.comp, Asn.only, Asn.with, nullRow_at]
      split
      · rename_i hm; simp only [hj i hm]
      · rfl
    · rfl
  | .joinErr h1 h2 h3 => cases hr with | join r1 ht r2 r3 hn hi hj =>
    have h5 := h2.reads hc r2
    exact .joinErr (ht.ev hc (h1.reads hc r1)) h5 (by
      rw [r2.head]
      exact h3.reads hc r3 (fun i m hl => by
        rw [nullRow_at, ite_eq_right fun hm => by rw [hi i (List.mem_append_right _ hm)] at hl; cases hl])
        fun b hb i m hl => h5.outIds b hb i fun hm => by rw [hi i (List.mem_append_left _ hm)] at hl; cases hl)
  | .aggregate h1 h2 h3 h4 h5 => cases hr with | aggregate r1 ht r2 r3 =>
    exact .aggregate (ht.ev hc (h1.reads hc r1)) (h2.readsColumns hc rfl r2) (by simpa only [r2.nil_iff] using h3)
      (by rw [r2.ids, List.zip_map_left]; exact h4.reads hc r3) h5
  | .keyErr h1 h2 => cases hr with | aggregate r1 ht r2 r3 => exact .keyErr (ht.ev hc (h1.reads hc r1)) (h2.readsColumns hc rfl r2)
  | .aggErr h1 h2 h3 h4 => cases hr with | aggregate r1 ht r2 r3 =>
    exact .aggErr (ht.ev hc (h1.reads hc r1)) (h2.readsColumns hc rfl r2) (by simpa only [r2.nil_iff] using h3)
      (by rw [r2.ids, List.zip_map_left]; exact h4.reads hc r3)
  | .analytic h1 h2 h3 => cases hr with | analytic r1 r2 => exact .analytic (h1.reads hc r1) (h2.reads hc r2) h3
  | .analyticErr h1 h2 => cases hr with | analytic r1 r2 => exact .analyticErr (h1.reads hc r1) (h2.reads hc r2)
  | .unionAll h1 h2 => cases hr with | setOp r1 => exact .unionAll (h1.reads hc r1) h2
  | .unionDistinct h1 h2 h3 => cases hr with | setOp r1 => exact .unionDistinct (h1.reads hc r1) h2 h3
  | .setRows h1 h2 h3 => cases hr with | setOp r1 =>
    refine .setRows (by rw [h1, r1.length]) (fun j i vs hi hv => ?_) h3
    obtain ⟨i', hi', r2⟩ := r1.at hi
    exact (h2 j i' vs hi' hv).reads hc r2
  | .unionErr h1 => cases hr with | setOp r1 => exact .unionErr (h1.reads hc r1)
  | .array h1 h2 h3 => cases hr with | array r0 r1 r2 => cases r1 with | cons r1 r3 => cases r3 with | nil =>
    exact .array (h1.reads hc r0) (h2.reads hc r1 r2) h3
  | .arrayErr h1 h2 => cases hr with | array r0 r1 r2 => cases r1 with | cons r1 r3 => cases r3 with | nil =>
    exact .arrayErr (h1.reads hc r0) (h2.reads hc r1 r2)
  | .withs h1 h2 => cases hr with | withs r1 r2 => exact .withs (h1.reads (hc.addAll _ r1) r2) h2
  | .withsErr h1 => cases hr with | withs r1 r2 => exact .withsErr (h1.reads (hc.addAll _ r1) r2)
  | .grouping h1 h2 => cases hr with | grouping r1 => exact .grouping (h1.reads hc r1) h2
  | .groupingErr h1 => cases hr with | grouping r1 => exact .groupingErr (h1.reads hc r1)
  | .keyed h1 h2 => cases hr with | keyed r1 => exact .keyed (h1.reads hc r1) h2
  | .keyedErr h1 => cases hr with | keyed r1 => exact .keyedErr (h1.reads hc r1)
  | .withRef h1 h2 h3 h4 => cases hr with | withRef =>
    obtain ⟨s', c', r1, e, hc'⟩ := hc.withs h1
    exact .withRef e (h2.reads hc' r1) (by rw [r1.head]; exact h3) h4
  | .withErr h1 h2 => cases hr with | withRef => obtain ⟨s', c', r1, e, hc'⟩ := hc.withs h1; exact .withErr e (h2.reads hc' r1)
  | .recursive h1 h2 h3 => cases hr with | recursive r1 r2 => exact .recursive (h1.reads hc r1) (h2.reads hc r2) h3
  | .recursiveBaseErr h1 => cases hr with | recursive r1 r2 => exact .recursiveBaseErr (h1.reads hc r1)
  | .recursiveErr h1 h2 => cases hr with | recursive r1 r2 => exact .recursiveErr (h1.reads hc r1) (h2.reads hc r2)
  | .recursiveRef h1 => cases hr with | recursiveRef => cases h1 with
    | table a b c => exact .recursiveRef (.table (hc.work a) b c)
    | tableErr a => exact .recursiveRef (.tableErr (hc.work a))
    | input hm _ => cases hm
  | .tvf h1 h2 h3 h4 h5 => cases hr with | tvf r1 => exact .tvf (h1.reads hc r1) h2 h3 h4 h5
  | .tvfErr h1 h2 => cases hr with | tvf r1 => exact .tvfErr (h1.reads hc r1) h2
  | .tvfArgErr h1 => cases hr with | tvf r1 => exact .tvfArgErr (h1.reads hc r1)
  | .orderBy h1 h2 h3 => cases hr with | orderBy r1 => exact .orderBy (h1.reads hc r1) h2 h3
  | .limit h1 h2 h3 h4 => cases hr with | limit r1 => exact .limit (h1.reads hc r1) h2 h3 h4
  | .pivot h1 h2 => cases hr with | pivot e1 e2 r1 => rw [e1] at h1; cases h1; exact .pivot e2 (h2.reads hc r1)
  | .unpivot h1 h2 h3 h4 h5 h6 => cases hr with | unpivot e1 e2 r1 => exact .unpivot (e1 ▸ h1) (e2 ▸ h2) h3 (h4.reads hc r1) h5 h6
  | .unpivotErr h4 => cases hr with | unpivot e1 e2 r1 => exact .unpivotErr (h4.reads hc r1)
  | .sample h1 h2 h3 => cases hr with | sample r1 => exact .sample (h1.reads hc r1) h2 h3
  | .sampleErr h1 => cases hr with | sample r1 => exact .sampleErr (h1.reads hc r1)
  | .input hm h1 => obtain ⟨N, b, j, r1, ht, hj⟩ := hr.input hm; exact .input hj (ht.err (h1.reads hc r1))

theorem Rounds.Ev.reads {x y : Ctx} {o st st' f seen new res} (h : Rounds.Ev (M.reading V) x o st f seen new res) (hc : Ctx.Keeps V x y)
    (hr : Sides.Reads V st st') : Rounds.Ev M y o st' f seen new res := by
  match h with
  | .done => exact .done
  | .next h0 h1 h2 => exact .next h0 (h1.reads (hc.bind _) hr) (h2.reads hc hr)
  | .err h0 h1 => exact .err h0 (h1.reads (hc.bind _) hr)
  | .limit h0 h1 => exact .limit h0 h1

theorem InputOf.Ev.reads {x y : Ctx} {o i i' res} (h : InputOf.Ev (M.reading V) x o i res) (hc : Ctx.Keeps V x y)
    (hr : From.Reads V i i') : InputOf.Ev M y o i' res := by
  match h with
  | .none => cases hr with | none => exact .none
  | .some h1 => cases hr with | some r1 => exact .some (h1.reads hc r1)
end

end

end Flowtract.GoogleSql.Tree
