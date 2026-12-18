/-!
# Flowtract.Term — elaborated Lean terms, their complete form and their logical structure

The catalog shows statements and definitions as Lean elaborated them. This module fixes
three things.

* `Tm` — an **elaborated Lean term**, with everything that is needed to give back the
  Lean expression it was read from: bound variables by position (and the name their
  binder carries), the kind of every binder, universe levels, the kind of every literal,
  projections, local definitions, annotations. Nothing of the expression is dropped.
  The only thing added is one fact of typing the expression does not carry: whether the
  domain of a dependent product is a proposition (`Tm.all`, field `prop`).
* `Tm.tokens` — the **complete form**: a sequence of tokens from which the term is
  recovered (`tokens_injective`). This is what a reader can always fall back to. Any
  easier-to-read display (`Node`, folded arguments, operator symbols) is a different
  view of the same term and is never the only one.
* `Node`, `ofTm` — the **logical structure** read off a term: quantification, premises,
  conjunction, disjunction, negation, equivalence, equality, order, conditionals,
  existence. The term is recovered from the structure (`toTm_ofTm`), so the structure
  hides nothing; what is not recognized stays in the tree as it is.

That a `Tm` is the elaborated term of the Lean text it is shown with is established
outside this file: the extractor rebuilds the Lean expression from the `Tm` and compares
it with the original, for every declaration, every time (see `Flowtract.Extract`).
-/

namespace Flowtract.Catalog

/-! ## Terms -/

/-- A universe level. -/
inductive Lvl where
  | zero
  | succ (l : Lvl)
  | max (a b : Lvl)
  | imax (a b : Lvl)
  | param (name : String)
  /-- A level the catalog does not model (does not occur in a checked declaration). -/
  | other (text : String)
  deriving DecidableEq, Repr

/-- How a binder takes its argument. -/
inductive BinderKind where
  | default
  | implicit
  | strictImplicit
  | instImplicit
  deriving DecidableEq, Repr

inductive Lit where
  | nat (n : Nat)
  | str (s : String)
  deriving DecidableEq, Repr

/-- An elaborated Lean term. -/
inductive Tm where
  /-- A bound variable: its position (number of binders between it and its own) and the
  name its binder carries. -/
  | var (idx : Nat) (name : String)
  /-- A reference to a definition, theorem, type or constructor, at universe levels. -/
  | const (name : String) (levels : List Lvl)
  | lit (l : Lit)
  | sort (l : Lvl)
  | app (f a : Tm)
  | lam (x : String) (kind : BinderKind) (ty body : Tm)
  /-- Dependent product. `prop`: the domain is a proposition — a fact of typing, supplied
  with the term. -/
  | all (x : String) (kind : BinderKind) (prop : Bool) (ty body : Tm)
  /-- Local definition. -/
  | bind (x : String) (ty val body : Tm) (nondep : Bool)
  /-- Projection out of a structure, by field position. -/
  | proj (struct : String) (idx : Nat) (e : Tm)
  /-- An annotation without meaning for the kernel; its content as text. -/
  | mdata (text : String) (e : Tm)
  /-- A construct that does not occur in a checked declaration, as text. -/
  | other (text : String)
  deriving DecidableEq, Repr

/-- The term mentions the variable bound `k` binders out. -/
def Tm.uses (k : Nat) : Tm → Bool
  | .var i _ => i == k
  | .const .. | .lit _ | .sort _ | .other _ => false
  | .app f a => f.uses k || a.uses k
  | .lam _ _ ty b => ty.uses k || b.uses (k + 1)
  | .all _ _ _ ty b => ty.uses k || b.uses (k + 1)
  | .bind _ ty v b _ => ty.uses k || v.uses k || b.uses (k + 1)
  | .proj _ _ e => e.uses k
  | .mdata _ e => e.uses k

/-- The names a term refers to. -/
def Tm.refs : Tm → List String
  | .const n _ => [n]
  | .app f a => f.refs ++ a.refs
  | .lam _ _ ty b => ty.refs ++ b.refs
  | .all _ _ _ ty b => ty.refs ++ b.refs
  | .bind _ ty v b _ => ty.refs ++ v.refs ++ b.refs
  | .proj s _ e => s :: e.refs
  | .mdata _ e => e.refs
  | .var .. | .lit _ | .sort _ | .other _ => []

/-- The kinds of the leading binders of a type: how a constant of this type takes its
arguments. -/
def Tm.binderKinds : Tm → List BinderKind
  | .all _ k _ _ b => k :: b.binderKinds
  | _ => []

/-! ## The complete form -/

/-- 意味: 式の完全形を作る語 1 つ。表記そのものの語（記号）、式の中の名前や文字列、数のいずれか。完全形はこの語の並びで、省略も折りたたみもしない。

例: 名前 `totalAmount` への参照は、語「const」と名前 `totalAmount` などの並びになる。 -/
inductive Tok where
  /-- A word of the notation itself. -/
  | sym (s : String)
  /-- A name or a text of the term. -/
  | str (s : String)
  | nat (n : Nat)
  deriving DecidableEq, Repr

def Lvl.tokens : Lvl → List Tok
  | .zero => [.sym "zero"]
  | .succ l => .sym "succ" :: l.tokens
  | .max a b => .sym "max" :: (a.tokens ++ b.tokens)
  | .imax a b => .sym "imax" :: (a.tokens ++ b.tokens)
  | .param n => [.sym "param", .str n]
  | .other t => [.sym "level", .str t]

def lvlsTokens : List Lvl → List Tok
  | [] => [.sym "nil"]
  | l :: r => .sym "cons" :: (l.tokens ++ lvlsTokens r)

def Lit.tokens : Lit → List Tok
  | .nat n => [.sym "nat", .nat n]
  | .str s => [.sym "string", .str s]

def BinderKind.tok : BinderKind → Tok
  | .default => .sym "explicit"
  | .implicit => .sym "implicit"
  | .strictImplicit => .sym "strict-implicit"
  | .instImplicit => .sym "instance"

def boolTok (b : Bool) : Tok := .sym (if b then "yes" else "no")

/-- **The complete form of a term**: prefix notation, every field in order. -/
def Tm.tokens : Tm → List Tok
  | .var i n => [.sym "var", .nat i, .str n]
  | .const n ls => .sym "const" :: .str n :: lvlsTokens ls
  | .lit l => .sym "lit" :: l.tokens
  | .sort l => .sym "sort" :: l.tokens
  | .app f a => .sym "app" :: (f.tokens ++ a.tokens)
  | .lam x k ty b => .sym "fun" :: .str x :: k.tok :: (ty.tokens ++ b.tokens)
  | .all x k p ty b => .sym "forall" :: .str x :: k.tok :: boolTok p :: (ty.tokens ++ b.tokens)
  | .bind x ty v b nd =>
    .sym "let" :: .str x :: boolTok nd :: (ty.tokens ++ (v.tokens ++ b.tokens))
  | .proj s i e => .sym "proj" :: .str s :: .nat i :: e.tokens
  | .mdata t e => .sym "annotation" :: .str t :: e.tokens
  | .other t => [.sym "other", .str t]

theorem BinderKind.tok_inj {a b : BinderKind} (h : a.tok = b.tok) : a = b := by
  cases a <;> cases b <;> simp [BinderKind.tok] at h <;> rfl

theorem boolTok_inj {a b : Bool} (h : boolTok a = boolTok b) : a = b := by
  cases a <;> cases b <;> simp [boolTok] at h <;> rfl

/-- A level is recovered from the beginning of a token sequence, and what follows it
stays. -/
theorem Lvl.tokens_prefix : ∀ (l m : Lvl) (r s : List Tok),
    l.tokens ++ r = m.tokens ++ s → l = m ∧ r = s := by
  intro l
  induction l with
  | zero => intro m r s h; cases m <;> simp_all [Lvl.tokens]
  | succ l ih =>
    intro m r s h
    cases m <;> simp [Lvl.tokens] at h
    rename_i m
    exact ⟨congrArg _ (ih m r s h).1, (ih m r s h).2⟩
  | max a b iha ihb =>
    intro m r s h
    cases m <;> simp [Lvl.tokens, List.append_assoc] at h
    rename_i a' b'
    obtain ⟨rfl, h'⟩ := iha a' _ _ h
    obtain ⟨rfl, h''⟩ := ihb b' _ _ h'
    exact ⟨rfl, h''⟩
  | imax a b iha ihb =>
    intro m r s h
    cases m <;> simp [Lvl.tokens, List.append_assoc] at h
    rename_i a' b'
    obtain ⟨rfl, h'⟩ := iha a' _ _ h
    obtain ⟨rfl, h''⟩ := ihb b' _ _ h'
    exact ⟨rfl, h''⟩
  | param n => intro m r s h; cases m <;> simp_all [Lvl.tokens]
  | other t => intro m r s h; cases m <;> simp_all [Lvl.tokens]

theorem lvlsTokens_prefix : ∀ (ls ms : List Lvl) (r s : List Tok),
    lvlsTokens ls ++ r = lvlsTokens ms ++ s → ls = ms ∧ r = s := by
  intro ls
  induction ls with
  | nil => intro ms r s h; cases ms <;> simp_all [lvlsTokens]
  | cons l ls ih =>
    intro ms r s h
    cases ms with
    | nil => simp [lvlsTokens] at h
    | cons m ms =>
      simp only [lvlsTokens, List.cons_append, List.append_assoc, List.cons.injEq,
        true_and] at h
      obtain ⟨rfl, h'⟩ := Lvl.tokens_prefix l m _ _ h
      obtain ⟨rfl, h''⟩ := ih ms _ _ h'
      exact ⟨rfl, h''⟩

/-- 題名: 語の並びの先頭からは式が一意に読み戻せ、続く部分もそのまま残る

**A term is recovered from the beginning of a token sequence**, and what follows it
stays: the complete form can be read back without ambiguity. -/
theorem Tm.tokens_prefix : ∀ (t u : Tm) (r s : List Tok),
    t.tokens ++ r = u.tokens ++ s → t = u ∧ r = s := by
  intro t
  induction t with
  | var i n => intro u r s h; cases u <;> simp_all [Tm.tokens]
  | const n ls =>
    intro u r s h
    cases u <;> simp [Tm.tokens] at h
    obtain ⟨rfl, h'⟩ := h
    obtain ⟨rfl, h''⟩ := lvlsTokens_prefix _ _ _ _ h'
    exact ⟨rfl, h''⟩
  | lit l =>
    intro u r s h
    cases u <;> simp [Tm.tokens] at h
    rename_i l'
    cases l <;> cases l' <;> simp_all [Lit.tokens]
  | sort l =>
    intro u r s h
    cases u <;> simp [Tm.tokens] at h
    obtain ⟨rfl, h'⟩ := Lvl.tokens_prefix _ _ _ _ h
    exact ⟨rfl, h'⟩
  | app f a ihf iha =>
    intro u r s h
    cases u <;> simp [Tm.tokens, List.append_assoc] at h
    obtain ⟨rfl, h'⟩ := ihf _ _ _ h
    obtain ⟨rfl, h''⟩ := iha _ _ _ h'
    exact ⟨rfl, h''⟩
  | lam x k ty b ihty ihb =>
    intro u r s h
    cases u <;> simp [Tm.tokens, List.append_assoc] at h
    obtain ⟨rfl, hk, h'⟩ := h
    obtain rfl := BinderKind.tok_inj hk
    obtain ⟨rfl, h''⟩ := ihty _ _ _ h'
    obtain ⟨rfl, h'''⟩ := ihb _ _ _ h''
    exact ⟨rfl, h'''⟩
  | all x k p ty b ihty ihb =>
    intro u r s h
    cases u <;> simp [Tm.tokens, List.append_assoc] at h
    obtain ⟨rfl, hk, hp, h'⟩ := h
    obtain rfl := BinderKind.tok_inj hk
    obtain rfl := boolTok_inj hp
    obtain ⟨rfl, h''⟩ := ihty _ _ _ h'
    obtain ⟨rfl, h'''⟩ := ihb _ _ _ h''
    exact ⟨rfl, h'''⟩
  | bind x ty v b nd ihty ihv ihb =>
    intro u r s h
    cases u <;> simp [Tm.tokens, List.append_assoc] at h
    obtain ⟨rfl, hn, h'⟩ := h
    obtain rfl := boolTok_inj hn
    obtain ⟨rfl, h''⟩ := ihty _ _ _ h'
    obtain ⟨rfl, h'''⟩ := ihv _ _ _ h''
    obtain ⟨rfl, h''''⟩ := ihb _ _ _ h'''
    exact ⟨rfl, h''''⟩
  | proj st i e ih =>
    intro u r s h
    cases u <;> simp [Tm.tokens] at h
    obtain ⟨rfl, rfl, h'⟩ := h
    obtain ⟨rfl, h''⟩ := ih _ _ _ h'
    exact ⟨rfl, h''⟩
  | mdata t e ih =>
    intro u r s h
    cases u <;> simp [Tm.tokens] at h
    obtain ⟨rfl, h'⟩ := h
    obtain ⟨rfl, h''⟩ := ih _ _ _ h'
    exact ⟨rfl, h''⟩
  | other t => intro u r s h; cases u <;> simp_all [Tm.tokens]

/-- 題名: 完全形の語の並びが同じ二つの式は同じである

**The complete form determines the term**: two different terms never have the same
complete form. -/
theorem Tm.tokens_injective {t u : Tm} (h : t.tokens = u.tokens) : t = u :=
  (Tm.tokens_prefix t u [] [] (by simpa using h)).1

/-! ## Logical structure -/

inductive RelOp where
  | lt | le | gt | ge
  deriving DecidableEq, Repr

def RelOp.const : RelOp → String
  | .lt => "LT.lt"
  | .le => "LE.le"
  | .gt => "GT.gt"
  | .ge => "GE.ge"

/-- The logical structure of a term.

意味: Lean の式の論理構造を表す木。「すべての」「ある」「ならば」「かつ」「または」「でない」「同値」「等しい」、大小関係、条件式、関数の適用、変数、定義への参照などを区別する。認識できない部分はそのまま残す。

例: 「すべての日 d について、合計 d は 0 以上」は、「すべての」の下に大小関係がある木になる。 -/
inductive Node where
  | var (idx : Nat) (name : String)
  | ref (name : String) (levels : List Lvl)
  | lit (l : Lit)
  | sort (l : Lvl)
  | app (f a : Node)
  | lam (x : String) (kind : BinderKind) (ty body : Node)
  /-- "For all `x : ty`": the body mentions the variable. -/
  | all (x : String) (kind : BinderKind) (prop : Bool) (ty body : Node)
  /-- A premise: a proposition the body does not mention. -/
  | imp (x : String) (kind : BinderKind) (a b : Node)
  /-- A function type: an argument type the result type does not mention. -/
  | fn (x : String) (kind : BinderKind) (a b : Node)
  | bind (x : String) (ty val body : Node) (nondep : Bool)
  | proj (struct : String) (idx : Nat) (e : Node)
  | mdata (text : String) (e : Node)
  /-- "There is `x : ty` such that". -/
  | ex (levels : List Lvl) (x : String) (kind : BinderKind) (ty body : Node)
  | and (a b : Node)
  | or (a b : Node)
  | not (a : Node)
  | iff (a b : Node)
  | eq (levels : List Lvl) (ty a b : Node)
  | ne (levels : List Lvl) (ty a b : Node)
  /-- Order relation, with the type and the order instance it is taken in. -/
  | rel (op : RelOp) (levels : List Lvl) (ty inst a b : Node)
  /-- Conditional expression: result type, condition, its decision procedure, and the two
  branches. -/
  | ite (levels : List Lvl) (ty c inst t e : Node)
  | verbatim (text : String)
  deriving DecidableEq, Repr

/-- The term a structure stands for.

意味: 論理構造の木が表している元の式を復元する。構造から式が戻せるので、表示のために構造を読み取っても情報は失われない。

例: 「A かつ B」の木は、連言を A と B に適用した式に戻る。 -/
def Node.toTm : Node → Tm
  | .var i n => .var i n
  | .ref n ls => .const n ls
  | .lit l => .lit l
  | .sort l => .sort l
  | .app f a => .app f.toTm a.toTm
  | .lam x k ty b => .lam x k ty.toTm b.toTm
  | .all x k p ty b => .all x k p ty.toTm b.toTm
  | .imp x k a b => .all x k true a.toTm b.toTm
  | .fn x k a b => .all x k false a.toTm b.toTm
  | .bind x ty v b nd => .bind x ty.toTm v.toTm b.toTm nd
  | .proj s i e => .proj s i e.toTm
  | .mdata t e => .mdata t e.toTm
  | .ex ls x k ty b => .app (.app (.const "Exists" ls) ty.toTm) (.lam x k ty.toTm b.toTm)
  | .and a b => .app (.app (.const "And" []) a.toTm) b.toTm
  | .or a b => .app (.app (.const "Or" []) a.toTm) b.toTm
  | .not a => .app (.const "Not" []) a.toTm
  | .iff a b => .app (.app (.const "Iff" []) a.toTm) b.toTm
  | .eq ls ty a b => .app (.app (.app (.const "Eq" ls) ty.toTm) a.toTm) b.toTm
  | .ne ls ty a b => .app (.app (.app (.const "Ne" ls) ty.toTm) a.toTm) b.toTm
  | .rel op ls ty i a b =>
    .app (.app (.app (.app (.const op.const ls) ty.toTm) i.toTm) a.toTm) b.toTm
  | .ite ls ty c i t e =>
    .app (.app (.app (.app (.app (.const "ite" ls) ty.toTm) c.toTm) i.toTm) t.toTm) e.toTm
  | .verbatim t => .other t

/-- The structure of an application whose parts are already structured: a fully applied
logical constant becomes its own node, everything else stays an application. -/
def mkApp : Node → Node → Node
  | .ref "Not" [], a => .not a
  | .app (.ref "And" []) a, b => .and a b
  | .app (.ref "Or" []) a, b => .or a b
  | .app (.ref "Iff" []) a, b => .iff a b
  | .app (.ref "Exists" ls) ty, .lam x k ty' b =>
    if ty = ty' then .ex ls x k ty b else .app (.app (.ref "Exists" ls) ty) (.lam x k ty' b)
  | .app (.app (.ref "Eq" ls) ty) a, b => .eq ls ty a b
  | .app (.app (.ref "Ne" ls) ty) a, b => .ne ls ty a b
  | .app (.app (.app (.ref "LT.lt" ls) ty) i) a, b => .rel .lt ls ty i a b
  | .app (.app (.app (.ref "LE.le" ls) ty) i) a, b => .rel .le ls ty i a b
  | .app (.app (.app (.ref "GT.gt" ls) ty) i) a, b => .rel .gt ls ty i a b
  | .app (.app (.app (.ref "GE.ge" ls) ty) i) a, b => .rel .ge ls ty i a b
  | .app (.app (.app (.app (.ref "ite" ls) ty) c) i) t, e => .ite ls ty c i t e
  | f, a => .app f a

/-- 題名: 適用の論理構造から戻した式は、関数と引数から戻した式の適用である -/
theorem toTm_mkApp (f a : Node) : (mkApp f a).toTm = .app f.toTm a.toTm := by
  unfold mkApp
  split <;> (try split) <;> simp_all [Node.toTm, RelOp.const]

/-- The structure of a dependent product: a quantification if the body mentions the
variable, otherwise a premise (domain a proposition) or a function type. -/
def mkAll (x : String) (k : BinderKind) (p : Bool) (uses : Bool) (ty b : Node) : Node :=
  if uses then .all x k p ty b else if p then .imp x k ty b else .fn x k ty b

theorem toTm_mkAll (x : String) (k : BinderKind) (p uses : Bool) (ty b : Node) :
    (mkAll x k p uses ty b).toTm = .all x k p ty.toTm b.toTm := by
  cases uses <;> cases p <;> simp [mkAll, Node.toTm]

/-- **The logical structure of a term.** -/
def ofTm : Tm → Node
  | .var i n => .var i n
  | .const n ls => .ref n ls
  | .lit l => .lit l
  | .sort l => .sort l
  | .app f a => mkApp (ofTm f) (ofTm a)
  | .lam x k ty b => .lam x k (ofTm ty) (ofTm b)
  | .all x k p ty b => mkAll x k p (b.uses 0) (ofTm ty) (ofTm b)
  | .bind x ty v b nd => .bind x (ofTm ty) (ofTm v) (ofTm b) nd
  | .proj s i e => .proj s i (ofTm e)
  | .mdata t e => .mdata t (ofTm e)
  | .other t => .verbatim t

/-- 題名: 式から読み取った論理構造を戻すと、元の式になる

**The structure loses nothing**: the term is recovered from it. -/
theorem toTm_ofTm (t : Tm) : (ofTm t).toTm = t := by
  induction t <;> simp [ofTm, Node.toTm, toTm_mkApp, toTm_mkAll, *]

/-- 題名: 論理構造が同じ二つの式は同じである

Different statements are never shown with the same structure. -/
theorem ofTm_injective {t u : Tm} (h : ofTm t = ofTm u) : t = u := by
  rw [← toTm_ofTm t, ← toTm_ofTm u, h]

/-! ### Quantified variables, premises, conclusion -/

inductive Binder where
  /-- A universally quantified variable with its type. -/
  | var (x : String) (kind : BinderKind) (prop : Bool) (ty : Node)
  /-- A premise. -/
  | hyp (x : String) (kind : BinderKind) (a : Node)
  deriving DecidableEq, Repr

/-- The leading quantified variables and premises of a statement, in order, and what
remains: the conclusion. -/
def telescope : Node → List Binder × Node
  | .all x k p ty b => (.var x k p ty :: (telescope b).1, (telescope b).2)
  | .imp x k a b => (.hyp x k a :: (telescope b).1, (telescope b).2)
  | n => ([], n)

def close (bs : List Binder) (n : Node) : Node :=
  bs.foldr (fun b acc => match b with
    | .var x k p ty => .all x k p ty acc
    | .hyp x k a => .imp x k a acc) n

/-- 題名: 先頭の変数と前提を結論に付け直すと、元の論理構造に戻る

Variables, premises and conclusion together are the statement. -/
theorem close_telescope (n : Node) : close (telescope n).1 (telescope n).2 = n := by
  induction n <;> simp_all [telescope, close]

end Flowtract.Catalog
