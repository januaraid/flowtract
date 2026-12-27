import Flowtract.GoogleSql.Tree.Script.VariablesCheck
import Flowtract.GoogleSql.Tree.Script.VariablesScript

/-!
# Flowtract.GoogleSql.Tree.Script.VariablesCommand — the check for the statements of a script

`Original.readsB` compares a statement that reads or sets variables with the statement over the tables of the variables;
`Script.readsB` compares two scripts. A yes gives the hypotheses of `Original.Ev.reads` (`Script.readsB_sound`), except that the
functions have the properties `Helpers`.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each)

variable {τ : VarTypes} {V : Values}

/-- 意味: UPDATE の新しい値の、変数の検査。 -/
def Sets.readsB (τ : VarTypes) (n : Nat) : List (Option Expr) → List (Option Expr) → Bool
  | [], [] => true
  | none :: as, none :: bs => Sets.readsB τ n as bs
  | some a :: as, some b :: bs => Expr.readsB τ n [] false a b && Sets.readsB τ n as bs
  | _, _ => false

theorem Sets.readsB_sound (hV : Typed τ V) {n : Nat} : ∀ {as bs}, Sets.readsB τ n as bs = true → Sets.Reads V as bs
  | [], [], _ => .nil
  | none :: _, none :: _, h => .keep (Sets.readsB_sound hV h)
  | some _ :: _, some _ :: _, h => by
    simp only [Sets.readsB, Bool.and_eq_true] at h
    exact .set (Expr.readsB_sound hV _ h.1) (Sets.readsB_sound hV h.2)
  | [], _ :: _, h | _ :: _, [], h | none :: _, some _ :: _, h | some _ :: _, none :: _, h => by simp [Sets.readsB] at h

/-- 意味: INSERT が加える行の、変数の検査。 -/
def Sources.readsB (τ : VarTypes) (n : Nat) : List (Scan × List Expr) → List (Scan × List Expr) → Bool
  | [], [] => true
  | (s, es) :: as, (j, fs) :: bs => Scan.readsB τ n s (j.peeled τ).2 && Exprs.readsB τ n (j.peeled τ).1 false es fs && Sources.readsB τ n as bs
  | _, _ => false

theorem Sources.readsB_sound (hV : Typed τ V) {n : Nat} : ∀ {as bs}, Sources.readsB τ n as bs = true → Sources.Reads V as bs
  | [], [], _ => .nil
  | (_, _) :: _, (j, _) :: _, h => by
    simp only [Sources.readsB, Bool.and_eq_true] at h
    exact .cons (Scan.readsB_sound hV _ h.1.1) (Scan.peeled_ok hV j) (Exprs.readsB_sound hV _ h.1.2) (Sources.readsB_sound hV h.2)
  | [], _ :: _, h | _ :: _, [], h => by simp [Sources.readsB] at h

/-- 意味: MERGE の句の、変数の検査。 -/
def Clause.readsB (τ : VarTypes) (n : Nat) (N : HeldCols) (a b : Clause) : Bool :=
  decide (a.side = b.side) && Expr.readsB τ n (N.at a.side) false a.cond b.cond && match a.act, b.act with
    | none, none => true
    | some as, some bs => Exprs.readsB τ n (N.at a.side) false as bs
    | _, _ => false

theorem Clause.readsB_sound (hV : Typed τ V) {n : Nat} {N : HeldCols} {a b : Clause} (h : Clause.readsB τ n N a b = true) : Clause.Reads V N a b := by
  obtain ⟨s, c, x⟩ := a
  obtain ⟨s', c', y⟩ := b
  simp only [Clause.readsB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨rfl, h1⟩, h2⟩ := h
  cases x <;> cases y <;> simp only [Bool.false_eq_true] at h2
  · exact .delete (Expr.readsB_sound hV _ h1)
  · exact .write (Expr.readsB_sound hV _ h1) (Exprs.readsB_sound hV _ h2)

/-- 意味: MERGE の句の並びの検査。 -/
def Clauses.readsB (τ : VarTypes) (n : Nat) (N : HeldCols) : List Clause → List Clause → Bool
  | [], [] => true
  | a :: as, b :: bs => Clause.readsB τ n N a b && Clauses.readsB τ n N as bs
  | _, _ => false

theorem Clauses.readsB_sound (hV : Typed τ V) {n : Nat} {N : HeldCols} : ∀ {as bs}, Clauses.readsB τ n N as bs = true → Each (Clause.Reads V N) as bs
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => by
    simp only [Clauses.readsB, Bool.and_eq_true] at h
    exact ⟨Clause.readsB_sound hV h.1, Clauses.readsB_sound hV h.2⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [Clauses.readsB] at h

/-- 意味: `Widens` の検査。 -/
def widensB (N : HeldCols) (s j : Head) : Bool :=
  (N.all fun c => j.ids.contains c.1) && (j.ids.all fun i => (N.lookup i).isSome || s.ids.contains i) && s.ids.all fun i => (N.lookup i).isSome || j.ids.contains i

theorem lookup_key {β : Type} : ∀ {l : List (ColId × β)} {i : ColId} {b : β}, l.lookup i = some b → ∃ c ∈ l, c.1 = i
  | (k, v) :: l, i, b, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i hk; exact ⟨_, List.mem_cons_self, (beq_iff_eq.1 hk).symm⟩
    · obtain ⟨c, h1, h2⟩ := lookup_key h; exact ⟨c, List.mem_cons_of_mem _ h1, h2⟩

theorem widensB_ok {N : HeldCols} {s j : Head} (h : widensB N s j = true) : Widens N s j := by
  simp only [widensB, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, Bool.or_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun i n hn => ?_, fun i hn => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · obtain ⟨c, hc, rfl⟩ := lookup_key hn; exact h1 c hc
  · exact (h2 i hi).resolve_left (by simp [hn])
  · exact (h3 i hi).resolve_left (by simp [hn])

/-- 意味: UPDATE の新しい値と、MERGE の句が書く行の、変数の検査。 -/
def Row.readsB (τ : VarTypes) (n : Nat) (N : HeldCols) : List (Col × Option Expr) → List Expr → Bool
  | [], [] => true
  | (c, none) :: as, .col d false :: bs => decide (c = d) && (N.lookup c.id).isNone && Row.readsB τ n N as bs
  | (_, some a) :: as, b :: bs => Expr.readsB τ n N false a b && Row.readsB τ n N as bs
  | _, _ => false

theorem Row.readsB_sound (hV : Typed τ V) {n : Nat} {N : HeldCols} : ∀ {as bs}, Row.readsB τ n N as bs = true → Row.Reads V N as bs
  | [], [], _ => .nil
  | [], _ :: _, h | _ :: _, [], h => by simp [Row.readsB] at h
  | (_, some _) :: _, _ :: _, h => by
    simp only [Row.readsB, Bool.and_eq_true] at h
    exact .set (Expr.readsB_sound hV _ h.1) (Row.readsB_sound hV h.2)
  | (c, none) :: as, b :: bs, h => by
    unfold Row.readsB at h
    split at h <;> rename_i h1 h2
    · cases h1
    · cases h1
      cases h2
      simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
      obtain ⟨⟨rfl, h2⟩, h3⟩ := h
      exact .keep h2 (Row.readsB_sound hV h3)
    · cases h1
    · cases h

/-- 意味: 結合した変数の列が、文のテーブルの列と重ならないこと。 -/
def Target.clear (t : Target) (N : HeldCols) : Bool := t.cols.all fun c => (N.lookup c.id).isNone

theorem Target.clear_ok {t : Target} {N : HeldCols} (h : t.clear N = true) : ∀ c ∈ t.cols, N.lookup c.id = none := by
  simpa [Target.clear] using h

/-- 意味: 変数の行だけを持つソースの、見出しと検査。 -/
def aloneB (τ : VarTypes) (t : Target) (j : Scan) : Bool :=
  (match (j.peeled τ).2 with | .singleRow _ => true | _ => false) && widensB (j.peeled τ).1 ⟨[], false, []⟩ j.head && t.clear (j.peeled τ).1

theorem aloneB_ok (hV : Typed τ V) {t : Target} {j : Scan} (h : aloneB τ t j = true) :
    ∃ g, Tower V (j.peeled τ).1 (.singleRow g) j ∧ Widens (j.peeled τ).1 ⟨[], false, []⟩ j.head ∧ ∀ c ∈ t.cols, (j.peeled τ).1.lookup c.id = none := by
  simp only [aloneB, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h4 := Scan.peeled_ok hV j
  split at h1
  · rename_i g hg; rw [hg] at h4; exact ⟨g, h4, widensB_ok h2, Target.clear_ok h3⟩
  · cases h1

/-- 意味: いつも TRUE の条件であること。 -/
def isAlways (e : Expr) : Bool := Expr.sameLit 1 always e

/-- **The check of a statement that changes rows.**

意味: 行を変える文 `b` が、元の文 `a` の変数を読む所だけを書き直したものであることの検査。`n` は深さの上限。 -/
def Dml.readsB (τ : VarTypes) (n : Nat) (t : Target) : Dml → Dml → Bool
  | .insert as, .insert bs => Sources.readsB τ n as bs
  | .update c ss, .update d ts => Expr.readsB τ n [] false c d && Sets.readsB τ n ss ts
  | .delete c, .delete d => Expr.readsB τ n [] false c d
  | .truncate, .truncate => true
  | .merge s on cs, .merge j on' ds =>
    let N := (j.peeled τ).1
    Scan.readsB τ n s (j.peeled τ).2 && widensB N s.head j.head && t.clear N && Expr.readsB τ n N false on on' && Clauses.readsB τ n N cs ds
  | .update c ss, .merge j d [⟨.both, e, some es⟩] =>
    let N := (j.peeled τ).1
    aloneB τ t j && isAlways e && Expr.readsB τ n N false c d && Row.readsB τ n N (t.cols.zip ss) es && decide (ss.length = t.cols.length)
  | .delete c, .merge j d [⟨.both, e, none⟩] => aloneB τ t j && isAlways e && Expr.readsB τ n (j.peeled τ).1 false c d
  | _, _ => false

theorem Dml.readsB_sound (hV : Typed τ V) {n : Nat} {t : Target} {a b : Dml} (h : Dml.readsB τ n t a b = true) : Dml.Reads V t a b := by
  unfold Dml.readsB at h
  split at h
  · exact .insert (Sources.readsB_sound hV h)
  · simp only [Bool.and_eq_true] at h; exact .update (Expr.readsB_sound hV _ h.1) (Sets.readsB_sound hV h.2)
  · exact .delete (Expr.readsB_sound hV _ h)
  · exact .truncate
  · rename_i j _ _
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    exact .merge (Scan.readsB_sound hV _ h1) (Scan.peeled_ok hV j) (widensB_ok h2) (Target.clear_ok h3) (Expr.readsB_sound hV _ h4) (Clauses.readsB_sound hV h5)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    obtain ⟨g, h6, h7, h8⟩ := aloneB_ok hV h1
    cases Expr.sameLit_eq h2
    exact .updateJoined h6 h7 h8 (Expr.readsB_sound hV _ h3) (Row.readsB_sound hV h4) h5
  · simp only [Bool.and_eq_true] at h
    obtain ⟨g, h6, h7, h8⟩ := aloneB_ok hV h.1.1
    cases Expr.sameLit_eq h.1.2
    exact .deleteJoined h6 h7 h8 (Expr.readsB_sound hV _ h.2)
  · cases h

/-- 意味: `Assign.Fine` の検査。 -/
def Assign.fineB (a : Assign) : Bool :=
  decide (a.cols.map (·.id)).Nodup && decide (a.values.length = a.cols.length) && (a.cols.all fun c => c.type.sql?.isSome) && a.values.all fun e => (partOf e).isNone

theorem Assign.fineB_ok {a : Assign} (h : a.fineB = true) : a.Fine := by
  simp only [Assign.fineB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Option.isNone_iff_eq_none] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- 意味: 書き直した後の文。変数に値を入れる文は、変数のテーブルでの形にする前の `Assign` で持つ。 -/
def Original.command : Original → Command
  | .set a => .set a.tables a.held
  | .setIf f a => .gated f (.set a.tables a.held)
  | .other c => c

/-- 意味: 条件の付かない文 `b` が、元の文 `a` の変数を読む所だけを書き直したものであることの検査。 -/
def Original.plainB (τ : VarTypes) (n : Nat) : Original → Original → Bool
  | .set a, .set b => decide (b.tables = a.tables) && decide (b.cols = a.cols) && b.fineB && decide (b.tables.length = b.cols.length) &&
      Scan.readsB τ n a.query.scan b.query.scan
  | .other (.dml t d), .other (.dml t' d') => decide (t.name = t'.name) && decide (t.cols = t'.cols) && decide (t.limits = t'.limits) && (τ t.name).isNone && Dml.readsB τ n t d d'
  | .other (.create m p q ⟨o, s, false⟩), .other (.create m' p' q' ⟨o', s', false⟩) =>
    decide (m = m') && decide (p = p') && decide (q = q') && decide (o = o') && Scan.readsB τ n s s'
  | .other (.empty m p q cs), .other (.empty m' p' q' cs') => decide (m = m') && decide (p = p') && decide (q = q') && decide (cs = cs')
  | .other (.drop m q), .other (.drop m' q') => decide (m = m') && decide (q = q')
  | .other (.assert ⟨o, s, false⟩), .other (.assert ⟨o', s', false⟩) => decide (o = o') && Scan.readsB τ n s s'
  | .other (.query false ⟨o, s, false⟩), .other (.query false ⟨o', s', false⟩) => decide (o = o') && Scan.readsB τ n s s'
  | _, _ => false

theorem Original.plainB_sound {n : Nat} {a b : Original} (h : Original.plainB τ n a b = true) : Original.Reads τ a b.command := by
  unfold Original.plainB at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    exact .set h1 h2 (Assign.fineB_ok h3) h4 fun V hV => Scan.readsB_sound hV _ h5
  · rename_i t d t' d'
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have e : t = t' := by cases t; cases t'; simp_all
    subst e
    exact .dml h4 fun V hV => Dml.readsB_sound hV h5
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, h5⟩ := h
    exact .create fun V hV => Scan.readsB_sound hV _ h5
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
    exact .empty
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .drop
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h5⟩ := h
    exact .assert fun V hV => Scan.readsB_sound hV _ h5
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h5⟩ := h
    exact .query fun V hV => Scan.readsB_sound hV _ h5
  · cases h

/-- **The check of one statement.** `b` is what the statement became, with an assignment still as an assignment.

意味: 文 `b` が、元の文 `a` の変数を読む所だけを書き直したものであることの検査。条件の付いた文では、条件の変数が同じで、条件を除いた文もそうである。 -/
def Original.readsB (τ : VarTypes) (n : Nat) : Original → Original → Bool
  | .setIf f a, .setIf g b => decide (f = g) && Original.plainB τ n (.set a) (.set b)
  | .other (.gated f c), .other (.gated g d) => decide (f = g) && c.kept.isSome && Original.plainB τ n (.other c) (.other d)
  | a, b => Original.plainB τ n a b

theorem Original.readsB_sound {n : Nat} {a b : Original} (h : Original.readsB τ n a b = true) : Original.Reads τ a b.command := by
  unfold Original.readsB at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h; exact .setIf (Original.plainB_sound h)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, h1⟩, h⟩ := h; exact .gated (Original.plainB_sound h) h1
  · exact Original.plainB_sound h

/-- 意味: `Command.Made` の検査。 -/
def Original.made : Original → Bool
  | .other (.query ..) | .other (.gated _ (.query ..)) => true
  | _ => false

theorem Original.made_ok {w : Original} (h : w.made = true) : w.command.Made := by
  unfold Original.made at h
  split at h
  · exact .query
  · exact .gated
  · cases h

/-- 意味: 文の並び `bs` が、元の文の並び `as` を書き直したものであることの検査。`bs` には、結果を誰も読まない問い合わせが加わっていてよい。それに条件が付いていてもよい。 -/
def Originals.readsB (τ : VarTypes) (n : Nat) : List Original → List Original → Bool
  | [], [] => true
  | a :: as, b :: bs => (Original.readsB τ n a b && Originals.readsB τ n as bs) || (b.made && Originals.readsB τ n (a :: as) bs)
  | [], b :: bs => b.made && Originals.readsB τ n [] bs
  | _ :: _, [] => false

/-- 意味: 名前と型で書いた変数の並び `vs` の、名前ごとの型。 -/
def typesOf (vs : List (String × Ty)) (ds : List (String × FunDef) := []) : VarTypes := ⟨fun n => vs.lookup n, ds⟩

/-- 意味: 文の後も、変数 `n` が型 `t` の値を持つことの検査。 -/
def Original.keeps (τ : VarTypes) (w : Original) (n : String) (t : Ty) : Bool := match w with
  | .set a | .setIf _ a => decide ((a.tables.zip (a.cols.map (·.type))).lookup n = some t) || (!a.tables.contains n && decide (τ n = some t))
  | .other c => !c.writes.contains n && !c.dropped.contains n && decide (τ n = some t)

/-- 意味: `Original.Known` の検査。 -/
def Original.knownB (τ : VarTypes) : Original → Bool
  | .setIf _ a => (a.tables.zip (a.cols.map (·.type))).all fun p => decide (τ p.1 = some p.2)
  | _ => true

theorem Original.knownB_ok {τ : VarTypes} {w : Original} (h : w.knownB τ = true) : w.Known τ := by
  cases w with
  | setIf => exact fun p hp => of_decide_eq_true (List.all_eq_true.1 h p hp)
  | _ => trivial

/-- 意味: 文 `w` が必ず値を入れる変数の、テーブルの名前と型。条件の付いた代入は、値を入れるとは限らないので、含まない。 -/
def Original.gives : Original → List (String × Ty)
  | .set a => a.tables.zip (a.cols.map (·.type))
  | _ => []

/-- 意味: 文の並び `ws` の後も、変数 `vs'` がどれも値を持つことの検査。並びの前では、変数 `vs` が値を持ち、並びの途中では、前の文が値を入れた変数（`Original.gives`）も値を持つ。
条件の付いた代入の変数は、その文の前から値を持つ。 -/
def Originals.keeps (vs vs' : List (String × Ty)) : List Original → Bool
  | [] => vs'.all fun v => decide ((typesOf vs) v.1 = some v.2)
  | [w] => w.knownB (typesOf vs) && vs'.all fun v => w.keeps (typesOf vs) v.1 v.2
  | w :: ws => w.knownB (typesOf vs) && ((w.gives ++ vs).all fun v => w.keeps (typesOf vs) v.1 v.2) &&
      ((vs.all fun v => decide ((typesOf (w.gives ++ vs)) v.1 = (typesOf vs) v.1)) && ((typesOf (w.gives ++ vs)) Core.workName).isNone) && Originals.keeps (w.gives ++ vs) vs' ws

theorem typesOf_mem : ∀ {vs : List (String × Ty)} {n : String} {t : Ty}, (typesOf vs) n = some t → (n, t) ∈ vs
  | [], _, _, h => by cases h
  | (k, v) :: l, n, t, h => by
    simp only [typesOf, List.lookup_cons] at h
    split at h
    · rename_i hk; cases h; rw [beq_iff_eq.1 hk]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (typesOf_mem h)

theorem Original.keeps_ok {τ : VarTypes} {w : Original} {vs : List (String × Ty)} (h : (vs.all fun v => w.keeps τ v.1 v.2) = true) : w.Leaves τ (typesOf vs) := by
  intro n t hn
  have h := List.all_eq_true.1 h _ (typesOf_mem hn)
  cases w <;> simpa [Original.keeps, and_assoc] using h

/-- Behind the last statement there are only queries. -/
theorem Originals.queries {τ : VarTypes} {n : Nat} {σ : VarTypes} {ws : List (Meaning × VarTypes × Original)} {cs : List (Meaning × Command)} (hr : Script.Reads σ ws cs) :
    ∀ {bs : List Original} {ms : List Meaning}, Originals.readsB τ n [] bs = true → ms.length = bs.length →
      Script.Reads σ ws (ms.zip (bs.map Original.command) ++ cs)
  | [], ms, _, hm => by rw [List.length_eq_zero_iff.1 hm]; exact hr
  | _ :: _, [], _, hm => by cases hm
  | b :: bs, m :: ms, hb, hm => by
    simp only [Originals.readsB, Bool.and_eq_true] at hb
    exact .beside (Original.made_ok hb.1) (Originals.queries hr hb.2 (by simpa using hm))

/-- **A checked statement in front of a checked script.** `cs`: the commands of the statement, `ms`: their meanings, `us`: the variables the statement sees.

意味: 検査した文の並びを、検査したスクリプトの前に置けば、`Script.Reads` の 2 つのスクリプトになる。`vs` は、値を持つ変数、`us` は、そのうち文に見えるもの。 -/
theorem Originals.readsB_sound {n : Nat} {us vs' : List (String × Ty)} {ds : List (String × FunDef)} :
    ∀ {vs : List (String × Ty)} (_ : (typesOf vs) Core.workName = none) (_ : (typesOf us).Within (typesOf vs)) {os bs : List Original} {ms : List Meaning} {ws : List (Meaning × VarTypes × Original)} {cs : List (Meaning × Command)},
      Originals.readsB (typesOf us ds) n os bs = true → Originals.keeps vs vs' os = true → ms.length = bs.length → (∀ M ∈ ms, Helpers M) →
      Script.Reads (typesOf vs') ws cs →
      ∃ xs : List (Meaning × VarTypes × Original), xs.map (·.2) = os.map (fun o => (typesOf us ds, o)) ∧ (∀ x ∈ xs, x.1 ∈ ms) ∧
        Script.Reads (typesOf vs) (xs ++ ws) (ms.zip (bs.map Original.command) ++ cs)
  | vs, _, _, [], bs, ms, ws, cs, h, hk, hl, _, hr => by
    refine ⟨[], rfl, nofun, Originals.queries (hr.within fun m t ht => ?_) h hl⟩
    simpa using List.all_eq_true.1 hk _ (typesOf_mem ht)
  | vs, hw, hu, a :: as, b :: bs, M :: ms, ws, cs, h, hk, hl, hP, hr => by
    simp only [Originals.readsB, Bool.or_eq_true, Bool.and_eq_true] at h
    have hl' : ms.length = bs.length := by simpa using hl
    have hP' : ∀ M ∈ ms, Helpers M := fun M h => hP M (List.mem_cons_of_mem _ h)
    have hw' : (typesOf us ds) Core.workName = none := by
      cases e : (typesOf us) Core.workName with
      | none => exact e
      | some t => rw [hu _ _ e] at hw; cases hw
    rcases h with ⟨h, h'⟩ | h
    · cases as with
      | nil =>
        simp only [Originals.keeps, Bool.and_eq_true] at hk
        exact ⟨[(M, typesOf us ds, a)], rfl, by simp, .cons (hP M List.mem_cons_self) hw' hu (Original.readsB_sound h) (Original.knownB_ok hk.1) (Original.keeps_ok hk.2) (Originals.queries hr h' hl')⟩
      | cons c as =>
        simp only [Originals.keeps, Bool.and_eq_true] at hk
        have hin : (typesOf vs).Within (typesOf (a.gives ++ vs)) := fun m t ht =>
          (of_decide_eq_true (List.all_eq_true.1 hk.1.2.1 _ (typesOf_mem ht))).trans ht
        obtain ⟨xs, h1, h2, h3⟩ := Originals.readsB_sound (Option.isNone_iff_eq_none.1 hk.1.2.2) (fun m t ht => hin m t (hu m t ht)) h' hk.2 hl' hP' hr
        refine ⟨(M, typesOf us ds, a) :: xs, by simp [h1], ?_, .cons (hP M List.mem_cons_self) hw' hu (Original.readsB_sound h) (Original.knownB_ok hk.1.1.1) (Original.keeps_ok hk.1.1.2) h3⟩
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (h2 x hx)
    · obtain ⟨xs, h1, h2, h3⟩ := Originals.readsB_sound hw hu h.2 hk hl' hP' hr
      exact ⟨xs, h1, fun x h => List.mem_cons_of_mem _ (h2 x h), .beside (Original.made_ok h.1) h3⟩
  | _, _, _, _ :: _, [], _, _, _, h, _, _, _, _ => by simp [Originals.readsB] at h
  | _, _, _, _ :: _, _ :: _, [], _, _, _, _, hl, _, _ => by cases hl

end Flowtract.GoogleSql.Tree
