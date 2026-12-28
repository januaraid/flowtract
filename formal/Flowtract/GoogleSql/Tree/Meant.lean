import Flowtract.GoogleSql.Tree.KeyedPivot
import Flowtract.GoogleSql.Tree.KeyedSet
import Flowtract.GoogleSql.Tree.KeyedWindows
import Flowtract.GoogleSql.Tree.GroupingMean
import Flowtract.GoogleSql.Tree.WithRead
import Flowtract.GoogleSql.Tree.ArrayOnMean
import Lean.Elab.Command
import Lean.Meta.Constructions

/-!
# The meaning of a query without the scans the reader wrote

`Scan.Ev` evaluates a scan the reader rewrote by the body the reader wrote for it (`Scan.keyed`, `Scan.grouping`, the body of a WITH expression). The files `KeyedMean`, `KeyedSet`, `KeyedPivot`, `KeyedWindows`, `GroupingMean`,
`ArrayOnMean`, `WithRead` say of one such scan, over the same input, what it means without that body. `Meant.Scan.Ev` is the meaning of a whole query in which every one of them has this meaning, at every depth: in the input of another one,
in a subquery, in a query of WITH.

**One source for the other rules.** All rules but those of the rewritten forms are the rules of `Expr.Ev` and `Scan.Ev`. They are not written a second time: `meant_block` copies the constructors of the relations in `Sem.lean`, leaves out the
ones that evaluate a written body (`Scan.Ev.keyed`, `keyedErr`, `grouping`, `groupingErr`) and two that this file states otherwise (`Expr.Ev.withExpr`, `early`), and adds the rules of this file, with every relation replaced by the one of the new block. The kernel checks the block like any other inductive
definition. A rule that is added to `Sem.lean` is in both.

The rules of this file:

* `ScanRule`, `ExprRule`: what a rewritten scan and a WITH expression mean, from the scan as it was written; the body `b` occurs in one rule only, the one of a past version of a table (`keyedVersion`).
* `KeyRule`, `SetRule`, `SetsRule`: `KeyGroups.Ev`, `SetGroups.Ev` and `GroupingSets.Ev` with "for every place in the list" written out, because a rule may not speak of the relation that is being defined through a function on lists. They are the same relations
  (`keyRule_iff`, `setRule_iff`, `setsRule_iff`).

What the rules do ask beside the meaning: that the columns a WITH expression, a rewritten partition or the condition of an UNNEST reads have a value (`ReadsValued`, `PartsValued`, `Params`). A column without a value is one the scan below did not deliver.

`Expr.Ev.early` lets a part of a conditional form fail that the form does not need. Here (`earlyOwn`) such a part is one of `OwnPart`: not one inside a WITH expression that stands in an argument.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Err Value Each)

theorem each_places {α β : Type} {P : α → β → Prop} : ∀ {l : List α} {m : List β}, Each P l m ↔ m.length = l.length ∧ ∀ (j : Nat) a b, l[j]? = some a → m[j]? = some b → P a b
  | [], [] => by simp [Each]
  | [], _ :: _ => by simp [Each]
  | _ :: _, [] => by simp [Each]
  | a :: l, b :: m => by
    simp only [Each, each_places (l := l) (m := m), List.length_cons, Nat.add_right_cancel_iff]
    constructor
    · rintro ⟨h, hn, h'⟩
      refine ⟨hn, fun j => ?_⟩
      cases j with
      | zero => intro a' b' e e'; cases e; cases e'; exact h
      | succ j => exact h' j
    · rintro ⟨hn, h⟩
      exact ⟨h 0 a b rfl rfl, hn, fun j => h (j + 1)⟩

section
variable (M : Meaning) (x : Ctx) (o : Asn)

/-- 意味: `KeyGroups.Ev` と同じこと。`vss` は、組ごとの集約の値。 -/
inductive KeyRule (keys : List (Col × Expr)) (aggs : List (Col × Agg)) (l : List Asn) : Except Err (List Asn) → Prop
  | rows {kv ks vss : List (List Value)} {g : List Asn} : ArgRows.Ev M x o (keys.map (·.2)) l (.ok kv) → (∀ k ∈ ks, k ∈ kv) → ks.Pairwise (fun a b => sameKey keys a b = false) →
      (∀ k ∈ kv, ∃ k' ∈ ks, sameKey keys k k' = true) → vss.length = ks.length →
      (∀ (j : Nat) k vs, ks[j]? = some k → vss[j]? = some vs → Aggs.Ev M x o aggs ((groupOf keys (l.zip kv) k).map (·.1)) (.ok vs)) →
      Each (fun (k : List Value × List Value) r => ∃ shown : List Value, shown.length = keys.length ∧ ShownOf shown (groupOf keys (l.zip kv) k.1) ∧ r = (Asn.of (keys.map (·.1.id)) shown).with (.of (aggs.map (·.1.id)) k.2)) (ks.zip vss) g →
      KeyRule keys aggs l (.ok g)
  | keyErr {e} : ArgRows.Ev M x o (keys.map (·.2)) l (.error e) → KeyRule keys aggs l (.error e)
  | aggErr {kv k e} : ArgRows.Ev M x o (keys.map (·.2)) l (.ok kv) → k ∈ kv → Aggs.Ev M x o aggs ((groupOf keys (l.zip kv) k).map (·.1)) (.error e) → KeyRule keys aggs l (.error e)

/-- 意味: `SetGroups.Ev` と同じこと。 -/
inductive SetRule (h : Head) (kind : String) (is : List (Scan × List Col)) : Except Err (List Asn) → Prop
  | rows {vss : List (List (List Value))} {ds : List (List Value)} : vss.length = is.length → (∀ (j : Nat) i vs, is[j]? = some i → vss[j]? = some vs → Inputs.Ev M x o [i] (.ok vs)) → SetGroups kind h.all vss ds →
      SetRule h kind is (.ok (ds.map (Asn.of h.ids)))
  | err {e} : Inputs.Ev M x o is (.error e) → SetRule h kind is (.error e)

/-- 意味: `GroupingSets.Ev` と同じこと。 -/
inductive SetsRule (h : Head) (i : Scan) (keys : List (Col × Expr)) (aggs : List (Col × Agg)) (sets : List GroupingSet) (calls : List (Col × Col)) : Except Err (List Asn) → Prop
  | rows {l vs res} {outs : List (List Asn)} : Scan.Ev M x o i (.ok l) → outs.length = (GroupingSet.expandAll sets).length →
      (∀ (j : Nat) s out, (GroupingSet.expandAll sets)[j]? = some s → outs[j]? = some out → OneSet.Ev M x o h keys aggs calls s l (.ok out)) →
      outs.flatten.mapM (Asn.vals · h.ids) = some vs → res.Perm (vs.map (Asn.of h.ids)) → SetsRule h i keys aggs sets calls (.ok res)
  | inputErr {e} : Scan.Ev M x o i (.error e) → SetsRule h i keys aggs sets calls (.error e)
  | setErr {l s e} : Scan.Ev M x o i (.ok l) → s ∈ GroupingSet.expandAll sets → OneSet.Ev M x o h keys aggs calls s l (.error e) → SetsRule h i keys aggs sets calls (.error e)

variable {M x o}

theorem keyRule_iff {keys : List (Col × Expr)} {aggs : List (Col × Agg)} {l : List Asn} {res : Except Err (List Asn)} : KeyRule M x o keys aggs l res ↔ KeyGroups.Ev M x o keys aggs l res := by
  constructor
  · intro h
    cases h with
    | rows h1 h2 h3 h4 hn h5 h6 =>
      refine .rows h1 h2 h3 h4 ?_
      clear h2 h3 h4
      rename_i kv ks vss g
      induction ks generalizing vss g with
      | nil => cases vss with
        | nil => cases g with
          | nil => trivial
          | cons => exact h6.elim
        | cons => cases hn
      | cons k ks ih => cases vss with
        | nil => cases hn
        | cons vs vss => cases g with
          | nil => exact h6.elim
          | cons r g =>
            obtain ⟨⟨shown, a, b, c⟩, h6⟩ := h6
            exact ⟨⟨shown, vs, a, b, h5 0 k vs rfl rfl, c⟩, ih (Nat.succ.inj hn) (fun j => h5 (j + 1)) h6⟩
    | keyErr h => exact .keyErr h
    | aggErr h1 h2 h3 => exact .aggErr h1 h2 h3
  · intro h
    cases h with
    | rows h1 h2 h3 h4 h5 =>
      rename_i kv ks g
      have : ∃ vss : List (List Value), vss.length = ks.length ∧ (∀ (j : Nat) k vs, ks[j]? = some k → vss[j]? = some vs → Aggs.Ev M x o aggs ((groupOf keys (l.zip kv) k).map (·.1)) (.ok vs)) ∧
          Each (fun (k : List Value × List Value) r => ∃ shown : List Value, shown.length = keys.length ∧ ShownOf shown (groupOf keys (l.zip kv) k.1) ∧ r = (Asn.of (keys.map (·.1.id)) shown).with (.of (aggs.map (·.1.id)) k.2)) (ks.zip vss) g := by
        clear h2 h3 h4
        induction ks generalizing g with
        | nil => cases g with
          | nil => exact ⟨[], rfl, by simp, trivial⟩
          | cons => exact h5.elim
        | cons k ks ih => cases g with
          | nil => exact h5.elim
          | cons r g =>
            obtain ⟨⟨shown, vs, a, b, c, d⟩, h5⟩ := h5
            obtain ⟨vss, e1, e2, e3⟩ := ih h5
            refine ⟨vs :: vss, by simp [e1], fun j => ?_, ⟨shown, a, b, d⟩, e3⟩
            cases j with
            | zero => intro k' vs' e e'; cases e; cases e'; exact c
            | succ j => exact e2 j
      obtain ⟨vss, e1, e2, e3⟩ := this
      exact .rows h1 h2 h3 h4 e1 e2 e3
    | keyErr h => exact .keyErr h
    | aggErr h1 h2 h3 => exact .aggErr h1 h2 h3

theorem setRule_iff {h : Head} {kind : String} {is : List (Scan × List Col)} {res : Except Err (List Asn)} : SetRule M x o h kind is res ↔ SetGroups.Ev M x o h kind is res := by
  constructor <;> intro h
  · cases h with
    | rows h1 h2 h3 => exact .rows (each_places.2 ⟨h1, h2⟩) h3
    | err h => exact .err h
  · cases h with
    | rows h1 h3 => exact .rows (each_places.1 h1).1 (each_places.1 h1).2 h3
    | err h => exact .err h

theorem setsRule_iff {h : Head} {i : Scan} {keys : List (Col × Expr)} {aggs : List (Col × Agg)} {sets : List GroupingSet} {calls : List (Col × Col)} {res : Except Err (List Asn)} :
    SetsRule M x o h i keys aggs sets calls res ↔ GroupingSets.Ev M x o h i keys aggs sets calls res := by
  constructor <;> intro h
  · cases h with
    | rows h1 h2 h3 h4 h5 => exact .rows h1 (each_places.2 ⟨h2, h3⟩) h4 h5
    | inputErr h => exact .inputErr h
    | setErr h1 h2 h3 => exact .setErr h1 h2 h3
  · cases h with
    | rows h1 h2 h4 h5 => exact .rows h1 (each_places.1 h2).1 (each_places.1 h2).2 h4 h5
    | inputErr h => exact .inputErr h
    | setErr h1 h2 h3 => exact .setErr h1 h2 h3

end

/-! ## The rules for the rewritten forms -/

/-- 意味: WITH 式の変数の式と本体が、まわりの行から読む列のどれにも値があり、番号の同じ列の値が同じであること。値の無い列は、下の走査が渡していない列である。 -/
def ReadsValued (o r : Asn) (vs : List (Col × Expr)) (e : Expr) : Prop :=
  ∀ c ∈ Expr.freeAll (vs.map (·.1.id)) (vs.map (·.2)) ++ e.free (vs.map (·.1.id)), (readFrom o r c).isSome ∧
    ∀ d ∈ Expr.freeAll (vs.map (·.1.id)) (vs.map (·.2)) ++ e.free (vs.map (·.1.id)), c.1.id = d.1.id → readFrom o r c = readFrom o r d

section
variable (M : Meaning)

/-- 意味: `Apart` と同じく、式 `a` の中の、式とは別に計算される部分 `s`。ただし、`a` の中の WITH 式の中には入らない。WITH 式の中のそのような部分は、変数の値のある行の上で計算されるので、`a` の行での結果を持たない。 -/
inductive OwnPart : Expr → Expr → Prop
  | sub {t k ps i s} : OwnPart (.subquery t k ps i s) (.subquery t k ps i s)
  | operand {t k ps a s p} : Compares k → OwnPart a p → OwnPart (.subquery t k ps (some a) s) p
  | extern {f t as} : M.apart f → OwnPart (.call f t as) (.call f t as)
  | call {f t as a p} : a ∈ valueArgs as → OwnPart a p → OwnPart (.call f t as) p
  | inside {f t as is} : M.inside f is → OwnPart (.call f t as) (insideCall f t is as)
  | cast {t a s p} : OwnPart a p → OwnPart (.cast t a s) p
  | makeStruct {t as a p} : a ∈ as → OwnPart a p → OwnPart (.makeStruct t as) p
  | getField {t a i p} : OwnPart a p → OwnPart (.getField t a i) p

variable {M} in
theorem OwnPart.apart {a p : Expr} (h : OwnPart M a p) : Apart M a p := by
  induction h with
  | sub => exact .sub
  | operand h _ ih => exact .operand h ih
  | extern h => exact .extern h
  | call h _ ih => exact .call h ih
  | inside h => exact .inside h
  | cast _ ih => exact .cast ih
  | makeStruct h _ ih => exact .makeStruct h ih
  | getField _ ih => exact .getField ih

/-- 意味: 読み取りが本体 `b` を添えた式に、その本体を使わずに許す結果。

* `withVars` — `WITH(a AS x, …, e)` は、変数の値を、書かれた順に 1 度ずつ計算し、その値のもとで `e` を計算する（`With.Ev`）。変換の検査 `withCheck`（型に値があり、変数の番号がほかの列と重ならないこと）を通る式についてだけ述べる。通らない式の
  ある文は、変換が断る
* `earlyOwn` — `IF`・`CASE`・`AND` などの引数の中の、副問い合わせと外部の処理の呼び出しは、式がそれを必要としない行でも計算され、失敗しうる（`Expr.Ev.early`）。引数の中の WITH 式の、さらに中にあるものについては、何も述べない -/
inductive ExprRule : Ctx → Asn → Asn → Expr → Except Err Value → Prop
  | withVars {x o r t vs e b res} : withCheck t vs e = .ok () → ReadsValued o r vs e → With.Ev M x o r vs e res → ExprRule x o r (.withExpr t vs e b) res
  | earlyOwn {x o r f t as a p e} : f.name ∈ lazyNames → a ∈ valueArgs as → OwnPart M a p → Expr.Ev M x o r p (.error e) → ExprRule x o r (.call f t as) (.error e)

/-- 意味: 読み取りが本体 `b` を添えた走査に、書かれたとおりの走査から許す結果。

* `keyedAggregate` — GROUP BY。入力の行を、キーの値の等しさでまとめる（`KeyGroups.Ev`）
* `keyedSet` — 重複する行を 1 つにする集合演算（`SetGroups.Ev`）
* `keyedPivot`・`keyedWindows` — PIVOT と窓関数（`PivotGroups.Ev`・`Windows.Ev`）
* `keyedArray` — 条件の付いた UNNEST。まわりの行から読む列に値がある行について述べる
* `keyedVersion` — テーブルの過去の版。この規則だけが、本体 `b` の結果である。過去の版の意味は、別に述べていない
* `groupingSets` — GROUPING SETS、ROLLUP、CUBE と、GROUPING（`GroupingSets.Ev`） -/
inductive ScanRule : Ctx → Asn → Scan → Except Err (List Asn) → Prop
  | keyedAggregate {x o h i ks as b l g l'} : Scan.Ev M x o i (.ok l) → KeyGroups.Ev M x o ks as l (.ok g) → Delivered h g l' → ScanRule x o (.keyed h (.aggregate h i ks as) b) (.ok l')
  | keyedAggregateErr {x o h i ks as b l e} : Scan.Ev M x o i (.ok l) → KeyGroups.Ev M x o ks as l (.error e) → ScanRule x o (.keyed h (.aggregate h i ks as) b) (.error e)
  | keyedInputErr {x o h i ks as b e} : Scan.Ev M x o i (.error e) → ScanRule x o (.keyed h (.aggregate h i ks as) b) (.error e)
  | keyedSet {x o h k is b res} : SetGroups.Ev M x o h k is res → ScanRule x o (.keyed h (.setOp h k is) b) res
  | keyedPivot {x o h i ks calls t vs cs b res} : PivotGroups.Ev M x o h i ks calls t vs cs res → ScanRule x o (.keyed h (.pivot h i ks calls t vs cs) b) res
  | keyedWindows {x o h i gs b res} : Windows.Ev M x o h i gs res → ScanRule x o (.keyed h (.analytic h i gs) b) res
  | keyedArray {x o h i a c off p out b l k l'} : InputOf.Ev M x o i (.ok l) → (∀ r ∈ l, ∃ q, Params o r (arrayReads (UnnestOn.newIds c off) a p) q) →
      Unnest.Ev M x o a (c.id :: (off.map (·.id)).toList) (some p) out l (.ok k) → Delivered h k l' → ScanRule x o (.keyed h (.array h i [a] [c] off (some p) out) b) (.ok l')
  | keyedArrayErr {x o h i a c off p out b l e} : InputOf.Ev M x o i (.ok l) → (∀ r ∈ l, ∃ q, Params o r (arrayReads (UnnestOn.newIds c off) a p) q) →
      Unnest.Ev M x o a (c.id :: (off.map (·.id)).toList) (some p) out l (.error e) → ScanRule x o (.keyed h (.array h i [a] [c] off (some p) out) b) (.error e)
  | keyedArrayInputErr {x o h i as cs off on out b e} : Scan.Ev M x o i (.error e) → ScanRule x o (.keyed h (.array h (some i) as cs off on out) b) (.error e)
  | keyedVersion {x o h h' h2 n a is b' b l l'} : Scan.Ev M x o b (.ok l) → (if h.ordered then l' = l else l'.Perm l) → ScanRule x o (.keyed h (.keyed h' (.table h2 n a is) b') b) (.ok l')
  | keyedVersionErr {x o h h' h2 n a is b' b e} : Scan.Ev M x o b (.error e) → ScanRule x o (.keyed h (.keyed h' (.table h2 n a is) b') b) (.error e)
  | groupingSets {x o h i ks as gs cs b res} : GroupingSets.Ev M x o h i ks as gs cs res → ScanRule x o (.grouping h i ks as gs cs b) res

end

/-! ## The block -/

open Lean Meta Elab Command in
/-- `meant_block` declares the relations `Meant.….Ev`: for every relation of `Sem.lean`, and for those the rules above speak of, one whose constructors are the ones of the sources in the table, less those that evaluate a written body. In the
types of the constructors every relation of the first column is replaced by the new one; nothing else is changed. -/
elab "meant_block" : command => liftTermElabM do
  let own := `Flowtract.GoogleSql.Tree
  let same := #[`Exprs, `Operands, `FirstNonNull, `Case, `Computed, `Keep, `ArgRows, `Agg, `Aggs, `Groups, `Win, `Parts, `Wins, `Unnest, `Pairs, `OnEach, `Inputs, `Rounds, `TvfArgs, `InputOf, `OneSet, `PivotGroups, `WindowsOf, `Windows, `With]
  -- the relation, the inductive types its rules come from, the rules that are left out
  let table : Array (Name × Array Name × Array Name) :=
    #[(`Expr.Ev, #[`Expr.Ev, `ExprRule], #[`withExpr, `early]), (`Scan.Ev, #[`Scan.Ev, `ScanRule], #[`keyed, `keyedErr, `grouping, `groupingErr]),
      (`KeyGroups.Ev, #[`KeyRule], #[]), (`SetGroups.Ev, #[`SetRule], #[]), (`GroupingSets.Ev, #[`SetsRule], #[])] ++ same.map fun n => (n ++ `Ev, #[n ++ `Ev], #[])
  let new (n : Name) := own ++ `Meant ++ n
  let replaced (e : Lean.Expr) : Lean.Expr := e.replace fun
    | .const c ls => (table.find? fun t => own ++ t.1 == c || t.2.1.any (own ++ · == c)).map fun t => .const (new t.1) ls
    | _ => none
  let mut types : List InductiveType := []
  for (n, sources, less) in table do
    let some (.inductInfo i) := (← getEnv).find? (own ++ n) | throwError "no relation {n}"
    let mut ctors : List Constructor := []
    for source in sources do
      let some (.inductInfo j) := (← getEnv).find? (own ++ source) | throwError "no relation {source}"
      for c in j.ctors do
        let last := c.componentsRev.head!
        unless less.contains last do
          ctors := ctors ++ [⟨new n ++ last, replaced (← getConstInfoCtor c).type⟩]
    -- every name that is left out has to be there
    let had ← sources.toList.flatMapM fun source => return (← getConstInfoInduct (own ++ source)).ctors.map (·.componentsRev.head!)
    if let some l := less.find? (!had.contains ·) then throwError "no rule {l} of {n}"
    types := types ++ [⟨new n, i.type, ctors⟩]
  addDecl (.inductDecl [] 1 types false)
  for (n, _, _) in table do
    mkCasesOn (new n)
    mkRecOn (new n)

meant_block

end Flowtract.GoogleSql.Tree
