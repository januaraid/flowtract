import Flowtract.GoogleSql.Tree.Script.Replace
import Flowtract.GoogleSql.Tree.Script.Alter
import Flowtract.GoogleSql.Tree.Script.Variables
import Flowtract.GoogleSql.Tree.Mean

/-!
# Flowtract.GoogleSql.Tree.Script.Inside — the limits inside a column reach every value that is written

A length, a precision or NOT NULL can be written for a field or an element inside a column (`Limit.inside`). The model puts it into the
expression of the value that is written (`Limit.rounded`), so a statement that forgets it writes a value BigQuery would refuse or round. Two steps:

* what `Conv.run` lets through has every limit of the `Conv` (`Conv.run_holds`), and so has the value of an expression it was applied to (`applied_held`);
* every expression that INSERT, UPDATE or MERGE, as read by `RawStmt.commands`, writes to a column with such a limit is NULL or has it applied
  (`commands_applied`), and a CREATE TABLE that is one command, without the rows written by a second one, makes a table without any limit (`createOf_unlimited`);
* a default value is computed where it is declared, with the limits of its column (`checks_held`).

**What these theorems do not say.** That the limits a table of the scope carries are ones that were read for its columns (`Limit.Fits`, a hypothesis of
`applied_held`) is not proved of a whole script. `commands_applied` asks nothing of a `create` command: the rows that ALTER TABLE, COPY and CLONE write are outside it.
They come from a table that has the same limits; nothing is checked on them again. Nothing is proved of the rounding mode: that a value
is rounded by the mode that is written is the definition of `Limit.rounded` and `insideLimit`.
-/

namespace Flowtract.GoogleSql.Core.Conv

/-- 意味: 整数 `x`（小数点以下 `units` 桁まで持つ数）が、小数点以下 `scale` 桁、全体で `precision` 桁に収まること。 -/
def InDigits (units precision scale : Nat) (x : Int) : Prop :=
  ((10 ^ (units - scale) : Nat) : Int) ∣ x ∧ x.natAbs < 10 ^ (precision - scale + units)

/-- 意味: NULL でない値が、長さか桁数の制限 1 つに合うこと。 -/
def Within : TypeLimit → Nat → Nat → Datum → Prop
  | .chars, n, _, .str s => s.toList.length ≤ n
  | .octets, n, _, .bytes bs => bs.length ≤ n
  | .digits false, n, scale, .numeric x => InDigits 9 n scale x
  | .digits true, n, scale, .bignumeric x => InDigits 38 n scale x
  | _, _, _, _ => False

mutual
/-- **A value has every limit written inside its column.** Said without `run`, so that `run_holds` says something.

意味: 列の値が、列の中に書かれた制限 `c` のすべてに合うこと。NULL の値は、どの制限にも合う。要素か欄が NULL でないことは、それを持つ配列か STRUCT の側で求める。 -/
def Holds : Conv → Value → Prop
  | .limited l _ n scale, v => ∀ d, v = some d → Within l n scale d
  | .elems c, v => ∀ d, v = some d → ∃ xs, d = .arr xs ∧ ∀ x ∈ xs, c.Holds x
  | .full c, v => ∀ d, v = some d → ∃ xs, d = .arr xs ∧ ∀ x ∈ xs, x.isSome = true ∧ c.Holds x
  | .struct c, v => ∀ d, v = some d → ∃ xs, d = .struct xs ∧ c.HoldsFields xs
  | .keep, _ | .toFloat, _ | .by _, _ | .empty, _ | .field .., _ | .needed .., _ => True
/-- 意味: STRUCT の欄の値の並びが、欄ごとの制限に合うこと。 -/
def HoldsFields : Conv → List Value → Prop
  | .empty, xs => xs = []
  | .field _ c rest, xs => ∃ x ys, xs = x :: ys ∧ c.Holds x ∧ rest.HoldsFields ys
  | .needed _ c rest, xs => ∃ x ys, xs = x :: ys ∧ x.isSome = true ∧ c.Holds x ∧ rest.HoldsFields ys
  | _, _ => False
end

theorem holds_none : ∀ c : Conv, c.Holds none
  | .limited .. | .elems _ | .full _ | .struct _ => by unfold Holds; exact nofun
  | .keep | .toFloat | .by _ | .empty | .field .. | .needed .. => by unfold Holds; trivial

theorem fit_digits {units n s : Nat} {x y : Int} (h : TypeLimit.fit units n s x = some y) : InDigits units n s y := by
  unfold TypeLimit.fit at h
  dsimp only at h
  split at h
  · cases h; exact ⟨⟨_, Int.mul_comm ..⟩, ‹_›⟩
  · cases h

theorem fitEven_digits {units n s : Nat} {x y : Int} (h : TypeLimit.fitEven units n s x = some y) : InDigits units n s y := by
  unfold TypeLimit.fitEven at h
  dsimp only at h
  split at h
  · cases h
    refine ⟨?_, ‹_›⟩
    unfold NumberFact.halfEven
    split <;> exact ⟨_, Int.mul_comm ..⟩
  · cases h

theorem numeric_ok {o : Option Int} {v : Value} (h : CastFn.orErr .overflow (o.bind numericDatum?) = .ok v) : ∃ y, o = some y ∧ v = some (.numeric y) := by
  cases o with
  | none => cases h
  | some y =>
    simp only [Option.bind_some, numericDatum?] at h
    split at h <;> cases h
    exact ⟨y, rfl, rfl⟩

theorem bignumeric_ok {o : Option Int} {v : Value} (h : CastFn.orErr .overflow (o.bind bignumericDatum?) = .ok v) : ∃ y, o = some y ∧ v = some (.bignumeric y) := by
  cases o with
  | none => cases h
  | some y =>
    simp only [Option.bind_some, bignumericDatum?] at h
    split at h <;> cases h
    exact ⟨y, rfl, rfl⟩

theorem store_within {l : TypeLimit} {even : Bool} {n s : Nat} {d : Datum} {v : Value} (h : l.store even n s d = .ok v) : ∃ d', v = some d' ∧ Within l n s d' := by
  unfold TypeLimit.store at h
  split at h
  · obtain ⟨y, h1, rfl⟩ := numeric_ok h
    exact ⟨_, rfl, fitEven_digits h1⟩
  · obtain ⟨y, h1, rfl⟩ := bignumeric_ok h
    exact ⟨_, rfl, fitEven_digits h1⟩
  · unfold TypeLimit.run at h
    split at h
    · split at h <;> cases h
      exact ⟨_, rfl, ‹_›⟩
    · split at h <;> cases h
      exact ⟨_, rfl, ‹_›⟩
    · obtain ⟨y, h1, rfl⟩ := numeric_ok h
      exact ⟨_, rfl, fit_digits h1⟩
    · obtain ⟨y, h1, rfl⟩ := bignumeric_ok h
      exact ⟨_, rfl, fit_digits h1⟩
    · cases h

theorem map_eq_ok {α β : Type} {f : α → β} {r : Except Err α} {b : β} (h : r.map f = .ok b) : ∃ a, r = .ok a ∧ b = f a := by
  cases r <;> cases h
  exact ⟨_, rfl, rfl⟩

theorem bind_eq_ok {α β : Type} {f : α → Except Err β} {r : Except Err α} {b : β} (h : r.bind f = .ok b) : ∃ a, r = .ok a ∧ f a = .ok b := by
  cases r
  · cases h
  · exact ⟨_, rfl, h⟩

/-- Each element that is not NULL stays one that is not NULL, if `f` gives no NULL. -/
theorem cells_holds {f : Datum → Except Err Value} {P : Value → Prop} (h0 : P none) (hf : ∀ d v, f d = .ok v → P v) :
    ∀ {xs ys : List Value}, cells f xs = .ok ys → ∀ y ∈ ys, P y
  | [], ys, h => by cases h; exact nofun
  | none :: xs, ys, h => by
    obtain ⟨zs, h1, rfl⟩ := map_eq_ok h
    exact List.forall_mem_cons.2 ⟨h0, cells_holds h0 hf h1⟩
  | some d :: xs, ys, h => by
    obtain ⟨v, h1, h⟩ := bind_eq_ok h
    obtain ⟨zs, h2, rfl⟩ := map_eq_ok h
    exact List.forall_mem_cons.2 ⟨hf d v h1, cells_holds h0 hf h2⟩

/-- 意味: 変換が、NULL でない値から NULL を作らないこと。列の中の制限は、どれもそうである（`by` だけが、作りうる）。 -/
def limitsOnly : Conv → Bool
  | .by _ => false
  | .elems c | .struct c | .full c => c.limitsOnly
  | .field _ c rest | .needed _ c rest => c.limitsOnly && rest.limitsOnly
  | .keep | .toFloat | .empty | .limited .. => true

theorem cells_some {f : Datum → Except Err Value} (hf : ∀ d v, f d = .ok v → v.isSome = true) :
    ∀ {xs ys : List Value}, xs.any (·.isNone) = false → cells f xs = .ok ys → ∀ y ∈ ys, y.isSome = true
  | [], ys, _, h => by cases h; exact nofun
  | none :: _, _, hx, _ => by simp at hx
  | some d :: xs, ys, hx, h => by
    obtain ⟨v, h1, h⟩ := bind_eq_ok h
    obtain ⟨zs, h2, rfl⟩ := map_eq_ok h
    exact List.forall_mem_cons.2 ⟨hf d v h1, cells_some hf (by simpa using hx) h2⟩

theorem run_some : ∀ {c : Conv} {d : Datum} {v : Value}, c.limitsOnly = true → c.run d = .ok v → v.isSome = true
  | .keep, d, v, _, h => by simp only [run] at h; cases h; rfl
  | .toFloat, d, v, _, h => by cases d <;> simp only [run] at h <;> cases h; rfl
  | .by _, _, _, hc, _ => by simp [limitsOnly] at hc
  | .elems c, d, v, _, h => by
    cases d <;> simp only [run] at h <;> try cases h
    obtain ⟨_, -, rfl⟩ := map_eq_ok h; rfl
  | .full c, d, v, _, h => by
    cases d <;> simp only [run] at h <;> try cases h
    split at h
    · cases h
    · obtain ⟨_, -, rfl⟩ := map_eq_ok h; rfl
  | .struct c, d, v, _, h => by
    cases d <;> simp only [run] at h <;> try cases h
    obtain ⟨_, -, rfl⟩ := map_eq_ok h; rfl
  | .limited l even n s, d, v, _, h => by
    simp only [run] at h
    obtain ⟨_, rfl, -⟩ := store_within h; rfl
  | .empty, d, v, _, h | .field .., d, v, _, h | .needed .., d, v, _, h => by simp only [run] at h; cases h

mutual
/-- 題名: 列の中の制限を当てはめて通った値は、列の中に書かれた長さ、桁数、NOT NULL のすべてに合う

変数:
* `c` — 列の中の制限。例: 欄 `a` が `NUMERIC(5, 2)` の STRUCT の制限
* `d` — 書く値
* `v` — 書かれる値 -/
theorem run_holds : ∀ {c : Conv} {d : Datum} {v : Value}, c.limitsOnly = true → c.run d = .ok v → c.Holds v
  | .keep, _, _, _, _ | .toFloat, _, _, _, _ | .by _, _, _, _, _ | .empty, _, _, _, _ | .field .., _, _, _, _ | .needed .., _, _, _, _ => by unfold Holds; trivial
  | .limited l even n s, d, v, _, h => by
    simp only [run] at h
    obtain ⟨d', rfl, hw⟩ := store_within h
    unfold Holds
    rintro _ ⟨⟩
    exact hw
  | .elems c, d, v, hc, h => by
    cases d <;> simp only [run] at h <;> try cases h
    obtain ⟨ys, h1, rfl⟩ := map_eq_ok h
    unfold Holds
    rintro _ ⟨⟩
    exact ⟨ys, rfl, cells_holds (holds_none c) (fun d v h => run_holds hc h) h1⟩
  | .full c, d, v, hc, h => by
    cases d <;> simp only [run] at h <;> try cases h
    split at h
    · cases h
    · rename_i hx
      obtain ⟨ys, h1, rfl⟩ := map_eq_ok h
      unfold Holds
      rintro _ ⟨⟩
      exact ⟨ys, rfl, fun x hm => ⟨cells_some (f := c.run) (fun d v h => run_some (show c.limitsOnly = true from hc) h) (Bool.not_eq_true _ ▸ hx) h1 x hm, cells_holds (holds_none c) (fun d v h => run_holds hc h) h1 x hm⟩⟩
  | .struct c, d, v, hc, h => by
    cases d <;> simp only [run] at h <;> try cases h
    obtain ⟨ys, h1, rfl⟩ := map_eq_ok h
    unfold Holds
    rintro _ ⟨⟩
    exact ⟨ys, rfl, runFields_holds hc h1⟩
theorem runFields_holds : ∀ {c : Conv} {xs ys : List Value}, c.limitsOnly = true → c.runFields xs = .ok ys → c.HoldsFields ys
  | .empty, xs, ys, _, h => by
    cases xs <;> simp only [runFields] at h <;> cases h
    unfold HoldsFields; rfl
  | .field n c rest, xs, ys, hc, h => by
    simp only [limitsOnly, Bool.and_eq_true] at hc
    unfold HoldsFields
    match xs, h with
    | [], h => simp only [runFields] at h; cases h
    | none :: xs, h =>
      simp only [runFields] at h
      obtain ⟨zs, h1, rfl⟩ := map_eq_ok h
      exact ⟨_, _, rfl, holds_none c, runFields_holds hc.2 h1⟩
    | some d :: xs, h =>
      simp only [runFields] at h
      obtain ⟨v, h1, h⟩ := bind_eq_ok h
      obtain ⟨zs, h2, rfl⟩ := map_eq_ok h
      exact ⟨_, _, rfl, run_holds hc.1 h1, runFields_holds hc.2 h2⟩
  | .needed n c rest, xs, ys, hc, h => by
    simp only [limitsOnly, Bool.and_eq_true] at hc
    unfold HoldsFields
    match xs, h with
    | [], h => simp only [runFields] at h; cases h
    | none :: xs, h => simp only [runFields] at h; cases h
    | some d :: xs, h =>
      simp only [runFields] at h
      obtain ⟨v, h1, h⟩ := bind_eq_ok h
      obtain ⟨zs, h2, rfl⟩ := map_eq_ok h
      exact ⟨_, _, rfl, run_some hc.1 h1, run_holds hc.1 h1, runFields_holds hc.2 h2⟩
  | .keep, xs, _, _, h | .toFloat, xs, _, _, h | .by _, xs, _, _, h | .elems _, xs, _, _, h | .struct _, xs, _, _, h | .limited .., xs, _, _, h | .full _, xs, _, _, h => by
    cases xs <;> simp only [runFields] at h <;> cases h
end

end Flowtract.GoogleSql.Core.Conv

namespace Flowtract.GoogleSql.Tree

open Core (World Value Err)

/-! ## The value of an expression the limits were applied to -/

/-- 意味: 型 `t` で制限が `l` の列に書く式 `e` が、NULL か、列の中の制限を当てはめたものであること。列の中に制限が無ければ、何も求めない。 -/
def Limit.Applied (l : Limit) (t : Ty) (e : Expr) : Prop :=
  ∀ c, l.inside = some c → e = nullOf t ∨ ∃ a, e = .call (limitsFn t c) t [a]

theorem rounded_applied (l : Limit) (t : Ty) (e : Expr) : l.Applied t (l.rounded t e) := fun c hc => by
  refine .inr ⟨e, ?_⟩
  unfold Limit.rounded
  simp only [hc]

/-- 意味: 読み取った制限 `l` が、型 `t` の列のものとして正しく読めていること。列の中に制限があれば、当てはめる呼び出しの意味が、ちょうどその制限である。 -/
def Limit.Fits (l : Limit) (t : Ty) : Prop :=
  ∀ c, l.inside = some c → c.limitsOnly = true ∧ typedOf (limitsFn t c) = some (.lib (.nested (.convert c)))

/-- 題名: 列に書く式の値は、どの行の上で計算しても、列の中に書かれた長さ、桁数、NOT NULL のすべてに合う

変数:
* `D`、`w`、`node` — 宣言した契約、世界、ノード
* `x`、`o`、`r` — 式を計算する所の、外側の問い合わせと行
* `l`、`t` — 列の制限と型。例: `STRUCT<a NUMERIC(5, 2)>`
* `c` — 列の中の制限
* `e` — 列に書く式
* `v` — その値 -/
theorem applied_held {D : Decls} {w : World} {node : String} {x : Ctx} {o r : Asn} {l : Limit} {t : Ty} {c : Core.Conv} {e : Expr} {v : Value}
    (hl : l.Fits t) (hc : l.inside = some c) (hx : scalarCallee D (limitsFn t c) = none) (he : l.Applied t e)
    (h : Expr.Ev (meaning D w node) x o r e (.ok v)) : c.Holds v := by
  obtain ⟨ho, ht⟩ := hl c hc
  have hz : (limitsFn t c).name ∉ lazyNames := by change columnLimitsName ∉ lazyNames; decide
  rcases he c hc with rfl | ⟨a, rfl⟩
  · unfold nullOf at h
    cases h with
    | lit h => cases h; exact Core.Conv.holds_none c
  · cases h with
    | call _ h1 h2 =>
      simp only [meaning, hx, show freshOf (limitsFn t c).name = none from (by change freshOf columnLimitsName = none; decide)] at h2
      obtain ⟨op, h2, h3⟩ := h2
      unfold calledFor at h2
      rw [ht] at h2
      cases h2
      change _ = Core.strict1 c.run _ at h3
      unfold Core.strict1 at h3
      split at h3
      · cases h3; exact Core.Conv.holds_none c
      · exact Core.Conv.run_holds ho h3.symm
      · cases h3
    | callForm _ _ h2 => simp only [meaning, ht] at h2; exact absurd h2.2.2.1 nofun
    | conn h _ _ => exact absurd h (by simp [isAnd, isOr, limitsFn, columnLimitsName])
    | first h _ => exact absurd h (by simp [limitsFn, columnLimitsName])
    | caseNo h _ | caseWith h _ _ => exact absurd h (by simp [limitsFn, columnLimitsName])

/-! ## The limits as they are read -/

theorem fieldsOf_only : ∀ xs : List (String × Bool × Core.Conv × List String), (∀ x ∈ xs, x.2.2.1.limitsOnly = true) →
    (xs.foldr (fun (x : String × Bool × Core.Conv × List String) (rest : Core.Conv) => if x.2.1 then Core.Conv.needed x.1 x.2.2.1 rest else .field x.1 x.2.2.1 rest) .empty).limitsOnly = true
  | [], _ => rfl
  | x :: xs, h => by
    have h1 := h x (List.mem_cons_self ..)
    have h2 := fieldsOf_only xs fun x hm => h x (List.mem_cons_of_mem _ hm)
    rw [List.foldr_cons]
    split
    all_goals
      change (x.2.2.1.limitsOnly && _) = true
      rw [h1, h2]
      rfl

theorem insideLimit_only {table : Option Bool} : ∀ {k : Nat} {elem : Bool} {path : String} {t : Core.SqlType} {n : RawNote},
    Yields (fun x => x.1.limitsOnly = true) (insideLimit table k elem path t n)
  | 0, _, _, _, _ => nofun
  | k + 1, elem, path, t, (_, os, ks, p) => by
    unfold insideLimit
    refine yields_bind fun _ _ => ?_
    dsimp only
    split
    · exact yields_ok rfl
    · exact yields_ite (fun _ => yields_ok rfl) fun _ => nofun
    · exact yields_ite (fun _ => yields_ok rfl) fun _ => nofun
    · exact yields_ite (fun _ => nofun) fun _ => yields_ok rfl
    · exact yields_ite (fun _ => nofun) fun _ => yields_ok rfl
    · refine yields_bind fun note _ => yields_bind fun x hx => yields_ok ?_
      have h := insideLimit_only x hx
      dsimp only
      split
      · exact h
      · split
        · rfl
        · exact h
    · refine yields_ite (fun _ => nofun) fun _ => yields_bind fun xs hx => yields_ok ?_
      dsimp only
      split
      · rfl
      · have hs : ∀ x ∈ xs, x.2.2.1.limitsOnly = true := fun x hm => by
          obtain ⟨f, -, h⟩ := mapV_back hx x hm
          split at h
          all_goals
            obtain ⟨note, -, h⟩ := bind_ok.1 h
            obtain ⟨y, h1, h⟩ := bind_ok.1 h
            cases h
            exact insideLimit_only y h1
        change Core.Conv.limitsOnly (xs.foldr _ _) = true
        exact fieldsOf_only xs hs
    · nofun

/-- 題名: 列の定義から読んだ、列の中の制限は、書く値に当てはめる呼び出しの意味と、ちょうど同じである

変数:
* `table` — テーブルに書かれた既定の丸め方
* `c` — 列の定義
* `l` — 読んだ制限 -/
theorem columnLimit_fits {table : Option Bool} {c : RawColumn} {l : Limit} (h : columnLimit table c = .ok l) : l.Fits c.2.1 := by
  intro z hz
  unfold columnLimit at h
  split at h
  · cases h; cases hz
  · split at h
    · split at h
      · cases h
      · obtain ⟨x, h1, h⟩ := bind_ok.1 h
        split at h
        · cases h; cases hz
        · split at h
          · cases h; cases hz
            rename_i hc
            exact ⟨insideLimit_only _ h1, hc.2⟩
          · cases h
    · repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h; cases hz; done)

/-! ## Every statement -/

/-- 意味: テーブルの列の順に並んだ、書く値の式 `row` のどれもが、NULL か、列の中の制限を当てはめたものであること。`keeps` なら、書き換える行の同じ列を、そのまま残してもよい。 -/
def Target.Applied (t : Target) (keeps : Bool) (row : List Expr) : Prop :=
  ∀ p ∈ (t.cols.zip t.limits).zip row, (keeps = true ∧ p.2 = .col p.1.1 false) ∨ p.1.2.Applied p.1.1.type p.2

/-- **No case for the rest**, so that a new statement that writes rows has to say here what it writes.

意味: 行を変える文が、列の中に制限のある列に書く式が、NULL か、その制限を当てはめたものであること。UPDATE が書かない列と、MERGE が書き換える行で値を与えない列は、前の値のままでよい。 -/
def Dml.Applied (t : Target) : Dml → Prop
  | .insert src => ∀ s ∈ src, t.Applied false s.2
  | .update _ sets => ∀ p ∈ (t.cols.zip t.limits).zip sets, ∀ e, p.2 = some e → p.1.2.Applied p.1.1.type e
  | .merge _ _ cs => ∀ c ∈ cs, ∀ row, c.act = some row → t.Applied (c.side != .source) row
  | .delete _ | .truncate => True

/-- 意味: 文が行を変える文なら、`Dml.Applied` であること。テーブルの列は、どれも違うとする（違わなければ、文は断られる：`Target.sound`）。 -/
def Command.Applied : Command → Prop
  | .dml t d => t.cols.Nodup → d.Applied t
  | .gated _ c => c.Applied
  | .create .. | .empty .. | .drop .. | .set .. | .assert _ | .query .. => True

theorem lookup_zip : ∀ {cs : List Col} {ls : List Limit} {p : Col × Limit}, cs.Nodup → p ∈ cs.zip ls → (cs.zip ls).lookup p.1 = some p.2
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | c :: cs, l :: ls, p, hn, h => by
    rw [List.zip_cons_cons] at h ⊢
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have : p.1 ≠ c := fun e => (List.nodup_cons.1 hn).1 (e ▸ (List.of_mem_zip h).1)
      rw [List.lookup_cons, show (p.1 == c) = false by simpa using this]
      exact lookup_zip (List.nodup_cons.1 hn).2 h

theorem limitOf_zip {t : Target} (hn : t.cols.Nodup) {p : Col × Limit} (h : p ∈ t.cols.zip t.limits) : t.limitOf p.1 = p.2 := by
  unfold Target.limitOf; rw [lookup_zip hn h]; rfl

theorem defaultValue_applied {t : Target} {ds : List Default} {c : Col} {v : Expr} (h : defaultValue t ds c = .ok v) : (t.limitOf c).Applied c.type v := by
  rcases defaultValue_ok.1 h with ⟨-, rfl⟩ | ⟨_, w, -, -, rfl⟩
  · exact fun _ _ => .inl rfl
  · exact rounded_applied _ _ _

theorem givenValue_applied {t : Target} {ds : List Default} {c : Col} {x : RawValue} {v : Expr} (h : givenValue t ds c x = .ok v) : (t.limitOf c).Applied c.type v := by
  cases x with
  | inl _ => exact defaultValue_applied h
  | inr e => cases h; exact rounded_applied _ _ _

theorem zip_map_right {β : Type} (f : Col → β) : ∀ {cs : List Col} {ls : List Limit} {p : (Col × Limit) × β}, p ∈ (cs.zip ls).zip (cs.map f) → p.2 = f p.1.1
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | c :: cs, l :: ls, p, h => by
    rw [List.zip_cons_cons, List.map_cons, List.zip_cons_cons] at h
    rcases List.mem_cons.1 h with rfl | h
    · rfl
    · exact zip_map_right f h

/-- The new row of the values `vs`, where the other columns get `other`. -/
theorem newRow_applied {t : Target} {keeps : Bool} {vs : List (Col × Expr)} {other : Col → Expr} (hn : t.cols.Nodup) (hv : ∀ x ∈ vs, (t.limitOf x.1).Applied x.1.type x.2)
    (ho : ∀ c, (keeps = true ∧ other c = .col c false) ∨ other c = nullOf c.type) : t.Applied keeps (newRow t vs other) := by
  intro p hp
  obtain ⟨⟨c, l⟩, e⟩ := p
  have hl := limitOf_zip hn (List.of_mem_zip hp).1
  have he := zip_map_right _ hp
  dsimp only at he hl ⊢
  subst he
  cases hf : vs.find? (·.1 == c) with
  | none =>
    rw [Option.map_none, Option.getD_none]
    exact (ho _).imp id fun h _ _ => .inl h
  | some x =>
    have e : x.1 = c := by simpa using List.find?_some hf
    have := hv x (List.mem_of_find?_eq_some hf)
    rw [e, hl] at this
    exact .inr this

theorem rowOf_applied {t : Target} {ds : List Default} {cols : List Col} {values : List RawValue} {row : List Expr} (hn : t.cols.Nodup)
    (h : Scope.rowOf t ds cols values = .ok row) : t.Applied false row := by
  unfold Scope.rowOf at h
  split at h
  · cases h
  · obtain ⟨given, h1, h⟩ := bind_ok.1 h
    obtain ⟨rest, h2, h⟩ := bind_ok.1 h
    cases h
    refine newRow_applied hn (fun x hx => ?_) fun _ => .inr rfl
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨p, -, h3⟩ := mapV_back h1 x hx
      obtain ⟨v, h4, rfl⟩ := map_ok.1 h3
      exact givenValue_applied h4
    · obtain ⟨p, -, h3⟩ := mapV_back h2 x hx
      obtain ⟨v, h4, rfl⟩ := map_ok.1 h3
      exact defaultValue_applied h4

theorem setsOf_applied {t : Target} {ds : List Default} {items : List (Expr × RawValue)} {sets : List (Col × Expr)} (h : setsOf t ds items = .ok sets) :
    ∀ x ∈ sets, (t.limitOf x.1).Applied x.1.type x.2 := by
  unfold setsOf at h
  obtain ⟨ss, h1, h⟩ := bind_ok.1 h
  split at h
  · cases h
    intro x hx
    obtain ⟨p, -, h3⟩ := mapV_back h1 x hx
    split at h3
    · split at h3
      · obtain ⟨v, h4, rfl⟩ := map_ok.1 h3
        exact givenValue_applied h4
      · cases h3
    · cases h3
  · cases h

theorem clauseOf_applied {t : Target} {ds : List Default} {c : RawClause} {d : Clause} (hn : t.cols.Nodup) (h : Scope.clauseOf t ds c = .ok d) :
    ∀ row, d.act = some row → t.Applied (d.side != .source) row := by
  unfold Scope.clauseOf at h
  dsimp only at h
  split at h
  all_goals
    obtain ⟨side, -, h⟩ := bind_ok.1 h
    split at h
    · cases h; exact nofun
    · cases h; exact nofun
    · obtain ⟨sets, h1, h⟩ := bind_ok.1 h
      cases h; rintro _ ⟨⟩
      exact newRow_applied hn (setsOf_applied h1) fun _ => .inl ⟨rfl, rfl⟩
    · obtain ⟨sets, h1, h⟩ := bind_ok.1 h
      cases h; rintro _ ⟨⟩
      exact newRow_applied hn (setsOf_applied h1) fun _ => .inl ⟨rfl, rfl⟩
    · obtain ⟨row, h1, h⟩ := bind_ok.1 h
      cases h; rintro _ ⟨⟩
      exact rowOf_applied hn h1
    · cases h

theorem changed_applied {t : Target} {d : Dml} (h : t.cols.Nodup → d.Applied t) : ∀ x ∈ t.changed d, x.Applied := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · have dropped : ∀ b i es, x ∈ onDropped b i es → x.Applied := fun b i es h => by
      unfold onDropped at h
      dsimp only at h
      split at h
      · cases h
      · cases List.mem_singleton.1 h; trivial
    unfold Target.beside at hx
    dsimp only at hx
    split at hx
    · exact dropped _ _ _ hx
    · simp only [List.mem_append] at hx
      rcases hx with ((hx | hx) | hx) | hx
      · exact dropped _ _ _ hx
      · exact dropped _ _ _ hx
      · exact dropped _ _ _ hx
      · split at hx
        · cases List.mem_singleton.1 hx; trivial
        · cases hx
    · cases hx
  · cases List.mem_singleton.1 hx; exact h

/-- The rows of CREATE TABLE AS. The types of the columns are those of the query. -/
theorem created_applied {name : String} {cols : List Col} {limits : List Limit} {out : List (String × Col)} (h : out.map (·.2.type) = cols.map (·.type)) :
    (⟨name, cols, limits⟩ : Target).Applied false ((out.zip limits).map fun (o, l) => l.rounded o.2.type (.col o.2 false)) := by
  intro p hp
  refine .inr ?_
  dsimp only at hp
  induction cols generalizing limits out with
  | nil => simp at hp
  | cons c cs ih =>
    cases limits with
    | nil => simp at hp
    | cons l ls =>
      cases out with
      | nil => simp at hp
      | cons o os =>
        simp only [List.map_cons, List.cons.injEq] at h
        simp only [List.zip_cons_cons, List.map_cons, List.mem_cons] at hp
        rcases hp with rfl | hp
        · dsimp only; rw [h.1]; exact rounded_applied _ _ _
        · exact ih h.2 hp

theorem createOf_applied {s : Scope} {c : RawTable} : Yields (fun r => ∀ x ∈ r.1, x.Applied) (s.createOf c) := by
  obtain ⟨⟨⟨x0, path, scope, mode⟩, options, written, x3, x1, like, x2⟩, ⟨clone, copy⟩, part, clus, query⟩ := c
  unfold Scope.createOf
  dsimp only
  have before : ∀ (b : Prop) [Decidable b] (n : String), ∀ x ∈ (if b then [Command.drop n true] else []), x.Applied := by
    intro b _ n x hx
    split at hx
    · cases List.mem_singleton.1 hx; trivial
    · cases hx
  have one : ∀ (l : List Command) (y : Command), (∀ x ∈ l, x.Applied) → y.Applied → ∀ x ∈ l ++ [y], x.Applied := fun l y h1 h2 x hx =>
    (List.mem_append.1 hx).elim (h1 x) fun h => List.mem_singleton.1 h ▸ h2
  refine yields_bind fun src hsrc => yields_bind fun temp ht => yields_bind fun mode' hmode => ?_
  refine yields_ite (fun _ => yields_bind nofun) fun _ => ?_
  refine yields_ite (fun _ => yields_bind nofun) fun _ => ?_
  refine yields_bind fun _ _ => yields_bind fun written1 _ => ?_
  refine yields_ite (fun _ => yields_bind nofun) fun _ => ?_
  split
  · exact yields_bind nofun
  split
  · refine yields_ite (fun _ => nofun) fun _ => yields_ite (fun _ => nofun) fun _ => ?_
    split
    · exact yields_ite (fun _ => nofun) fun _ => yields_bind fun y _ => yields_bind fun u _ => yields_ok (one _ _ (before _ _) trivial)
    · nofun
  · refine yields_bind fun y _ => yields_bind fun u _ => ?_
    split
    · exact yields_ok (one _ _ (before _ _) trivial)
    · refine yields_ite (fun _ => nofun) fun ho => ?_
      refine yields_ite (fun _ => yields_ok (one _ _ (before _ _) trivial)) fun _ => ?_
      refine yields_ite (fun _ => nofun) fun _ => yields_ite (fun _ => nofun) fun _ => yields_ok fun x hx => ?_
      rcases List.mem_append.1 hx with hx | hx
      · exact before _ _ x hx
      · rcases List.mem_cons.1 hx with rfl | hx
        · trivial
        · cases List.mem_singleton.1 hx
          intro _ z hz
          cases List.mem_singleton.1 hz
          exact created_applied (Classical.not_not.1 ho)

theorem functionOf_nil {s : Scope} {f : RawFunction} : Yields (fun r => r.1 = []) (s.functionOf f) := by
  have hr : ∀ {α : Type} {r : ReadRefusal} {k : α → V (List Command × Scope)}, Yields (fun r => r.1 = []) ((refuse r : V α) >>= k) := fun _ h => by cases h
  unfold Scope.functionOf notCovered
  dsimp only
  repeat' first
    | with_reducible refine yields_ite (fun _ => ?_) fun _ => ?_
    | with_reducible exact hr
    | with_reducible refine yields_bind fun _ _ => ?_
    | split
  all_goals
    intro y hy
    cases hy
  all_goals rfl

theorem setOptions_nil {s : Scope} {place : Option String} {view : Bool} {name : String} {actions : List RawAction} {quiet : Bool} {r : List Command × Scope}
    (h : s.setOptions place view name actions quiet = .ok r) : r.1 = [] := by
  unfold Scope.setOptions at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨_, -, h⟩ := bind_ok.1 (withReasons_ok.1 h).2
    exact (passOver_noted (s' := r.2) (cs := r.1) h).1

/-- **Every statement applies the limits inside a column to what it writes there.**

題名: スクリプトの文が行に書く値の式は、列の中に書かれた長さ、桁数、NOT NULL のある列では、NULL か、その制限を当てはめたものである（UPDATE と MERGE が値を変えない列では、前の値のままでもよい）

変数:
* `s` — 文の前に見えるもの
* `place` — 文の場所
* `joined` — ソースの行に値を足す変数のテーブル
* `st` — 読んだ文。例: INSERT、UPDATE、MERGE、CREATE TABLE AS
* `r` — 実行する文の並びと、文の後に見えるもの
* `x` — 実行する文の 1 つ -/
theorem commands_applied {s : Scope} {place : Option String} {joined : List (Col × String)} {st : RawStmt} {r : List Command × Scope}
    (h : st.commands s place joined = .ok r) : ∀ x ∈ r.1, x.Applied := by
  have single : ∀ {y : Command}, y.Applied → ∀ x ∈ [y], x.Applied := fun h x hx => List.mem_singleton.1 hx ▸ h
  have silent : r.1 = [] → ∀ x ∈ r.1, x.Applied := fun h x hx => by rw [h] at hx; cases hx
  unfold RawStmt.commands at h
  split at h
  · cases h; exact single trivial
  · obtain ⟨⟨t, y⟩, -, h⟩ := bind_ok.1 h
    dsimp only at h
    split at h
    · obtain ⟨_, h, -⟩ := bind_ok.1 h; cases h
    split at h
    · obtain ⟨row, h1, h⟩ := bind_ok.1 h
      cases h
      exact single fun hn z hz => by cases List.mem_singleton.1 hz; exact rowOf_applied hn h1
    · obtain ⟨new, h1, h⟩ := bind_ok.1 h
      cases h
      refine single fun hn z hz => ?_
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hz
      obtain ⟨_, -, h2⟩ := mapV_back h1 v hv
      exact rowOf_applied hn h2
    · cases h
  · obtain ⟨⟨t, y⟩, -, h⟩ := bind_ok.1 h
    obtain ⟨sets, h1, h⟩ := bind_ok.1 h
    dsimp only at h
    split at h
    · cases h
      refine changed_applied fun hn p hp e he => ?_
      have h2 := zip_map_right _ hp
      rw [h2] at he
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 he
      have h3 := setsOf_applied h1 z (List.mem_of_find?_eq_some hz)
      have h4 : z.1 = p.1.1 := by simpa using List.find?_some hz
      rw [h4, limitOf_zip hn (List.of_mem_zip hp).1] at h3
      exact h3
    · cases h
      split <;> refine changed_applied fun hn c hc row hr => ?_ <;> cases List.mem_singleton.1 hc <;> cases hr <;> exact newRow_applied hn (setsOf_applied h1) fun _ => .inl ⟨rfl, rfl⟩
  · obtain ⟨⟨t, y⟩, -, h⟩ := bind_ok.1 h
    dsimp only at h
    split at h
    · cases h; exact single fun _ => trivial
    · cases h
      refine single fun _ c hc row hr => ?_
      cases List.mem_singleton.1 hc
      cases hr
  · obtain ⟨⟨t, y⟩, -, h⟩ := bind_ok.1 h
    obtain ⟨cs, h1, h⟩ := bind_ok.1 h
    cases h
    refine changed_applied fun hn c hc => ?_
    obtain ⟨_, -, h2⟩ := mapV_back h1 c hc
    exact clauseOf_applied hn h2
  · obtain ⟨⟨t, y⟩, -, h⟩ := bind_ok.1 h
    cases h; exact single fun _ => trivial
  · split at h
    · exact silent ((passOver_noted (s' := r.2) (cs := r.1) h).1)
    split at h
    · exact silent (Scope.beginOf_ok h).1
    obtain ⟨y, h1, rfl⟩ := map_ok.1 h
    exact createOf_applied y h1
  · exact silent (functionOf_nil r h)
  · dsimp only at h
    split at h
    · obtain ⟨rfl, _⟩ := dropObject_ok h; exact nofun
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    · cases h
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · split at hx
        · cases List.mem_singleton.1 hx; trivial
        · cases hx
      · cases List.mem_singleton.1 hx; trivial
  · cases h; exact single trivial
  · cases h
  · dsimp only at h
    split at h
    · cases h
    split at h
    · cases h
    · exact silent ((passOver_noted (s' := r.2) (cs := r.1) h).1)
  · split at h
    · exact silent (setOptions_nil h)
    split at h
    · cases h
    · split at h
      · cases h
      obtain ⟨y, h1, rfl⟩ := map_ok.1 h
      unfold Scope.alterOf at h1
      split at h1
      · split at h1
        · cases h1; exact nofun
        · cases h1
      · obtain ⟨_, -, h1⟩ := bind_ok.1 h1
        dsimp only at h1
        split at h1
        · obtain ⟨_, h1, -⟩ := bind_ok.1 h1; cases h1
        obtain ⟨x, -, h1⟩ := bind_ok.1 h1
        split at h1
        · obtain ⟨_, h1, -⟩ := bind_ok.1 h1; cases h1
        cases h1
        intro y hy
        dsimp only at hy
        split at hy
        · cases hy
        · cases List.mem_singleton.1 hy; trivial
  · exact silent (setOptions_nil h)
  · split at h
    · cases h
    · exact silent ((passOver_noted (s' := r.2) (cs := r.1) h).1)
  · cases filesOf_ok h; exact nofun
  · cases modelOf_ok h
    intro x hx
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
    trivial
  · rename_i x
    cases asideOf_ok h
    intro y hy
    cases x with
    | data c => cases List.mem_singleton.1 hy; trivial
    | _ => cases hy

/-- **A table with a limit is never filled by CREATE TABLE AS itself**, which would write the values as the query gives them. It is made empty, and an INSERT, of which
`commands_applied` speaks, adds the rows.

題名: 問い合わせの結果からそのまま作るテーブルには、NOT NULL、長さ、桁数の指定が、列にも、列の中の欄と要素にも無い（LIKE で引き継いだものも含む）

変数:
* `s` — 文の前に見えるもの
* `c` — CREATE TABLE の文。COPY と CLONE は含まない
* `r` — 実行する文の並びと、文の後に見えるもの
* `n`、`m`、`temp`、`q` — 問い合わせの結果からテーブルを作る文の、名前、作り方、一時テーブルかどうか、問い合わせ
* `t` — 文の後のそのテーブル。IF NOT EXISTS で前から在るなら、文は何も書かない -/
theorem createOf_unlimited {s : Scope} {c : RawTable} {r : List Command × Scope} (h : s.createOf c = .ok r) (hc : c.2.1.1.or c.2.1.2 = none)
    {n : String} {m : CreateMode} {temp : Bool} {q : Stmt} (hx : .create n m temp q ∈ r.1) {t : ScopeTable} (ht : r.2.table? n = some t) :
    (m = .keep ∧ (s.table? n).isSome = true) ∨ ∀ l ∈ t.limits, l = {} := by
  revert n m temp q t
  revert r
  change Yields (fun r => ∀ {n : String} {m : CreateMode} {temp : Bool} {q : Stmt}, .create n m temp q ∈ r.1 → ∀ {t : ScopeTable}, r.2.table? n = some t →
    (m = .keep ∧ (s.table? n).isSome = true) ∨ ∀ l ∈ t.limits, l = {}) (s.createOf c)
  obtain ⟨⟨⟨x0, path, scope, mode⟩, options, written, x3, x1, like, x2⟩, ⟨clone, copy⟩, part, clus, query⟩ := c
  dsimp only at hc
  unfold Scope.createOf
  dsimp only
  have before : ∀ (b : Prop) [Decidable b] (k : String) {n m temp q}, Command.create n m temp q ∉ (if b then [Command.drop k true] else []) := by
    intro b _ k n m temp q hx
    split at hx
    · cases List.mem_singleton.1 hx
    · cases hx
  generalize RawTable.laidAfter _ = laid
  generalize RawTable.splitAfter _ = split
  refine yields_bind fun src hsrc => ?_
  have h1 := Scope.began_scope s (pathName path) options
  generalize s.began (pathName path) options = s1 at *
  refine yields_bind fun temp ht => yields_bind fun mode' hmode => ?_
  refine yields_ite (fun _ => yields_bind nofun) fun _ => ?_
  refine yields_ite (fun _ => yields_bind nofun) fun _ => ?_
  refine yields_bind fun _ _ => yields_bind fun written1 _ => ?_
  refine yields_ite (fun _ => yields_bind nofun) fun _ => ?_
  split
  · exact yields_bind nofun
  rw [hc]
  dsimp only
  refine yields_bind fun y hy => yields_bind fun u _ => ?_
  have hn : y.1.name = pathName path ∧ y.2.tables = s1.tables := by
    split at hy
    · exact ⟨Scope.inherited_named (refused_else (refused_else hy)), (Scope.inherited_scope (refused_else (refused_else hy))).1⟩
    · cases hy; exact ⟨rfl, rfl⟩
  split
  · refine yields_ok fun hx => ?_
    rcases List.mem_append.1 hx with hx | hx
    · exact absurd hx (before _ _)
    · cases List.mem_singleton.1 hx
  · refine yields_ite (fun _ => nofun) fun ho => ?_
    refine yields_ite (fun hl => yields_ok fun hx => ?_) fun _ => ?_
    · rcases List.mem_append.1 hx with hx | hx
      · exact absurd hx (before _ _)
      cases List.mem_singleton.1 hx
      intro t ht
      dsimp only at ht
      split at ht
      · rename_i hk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
        exact .inl ⟨hk.1, by rw [← hk.2]; exact congrArg _ (congrArg (List.find? _) (hn.2.trans h1.1).symm)⟩
      · refine .inr ?_
        have e : pathName path = (y.1.optioned options (laid y.1)).name := hn.1.symm
        rw [e, Scope.withTable_table?] at ht
        cases ht
        intro l hm
        simpa using (by simpa using hl : ∀ l ∈ y.1.limits, l = {}) l hm
    · refine yields_ite (fun _ => nofun) fun _ => yields_ite (fun _ => nofun) fun _ => yields_ok fun hx => ?_
      rcases List.mem_append.1 hx with hx | hx
      · exact absurd hx (before _ _)
      · simp at hx

/-! ## Default values where they are declared -/

theorem ofDefault_only {l : Limit} {t : Ty} (h : l.Fits t) : (l.ofDefault t).c.limitsOnly = true := by
  unfold Limit.ofDefault
  dsimp only
  split
  · rename_i hc; exact (h _ hc).1
  all_goals rfl

theorem conv_only {r : DefaultRule} (h : r.c.limitsOnly = true) : r.conv.limitsOnly = true := by
  unfold DefaultRule.conv
  split <;> simp only [Core.Conv.limitsOnly, h, Bool.and_self]

theorem Lit.value_none {l : Lit} (h : l ≠ .null) : l.value? ≠ some none := by
  cases l with
  | null => exact absurd rfl h
  | range a b => simp [Lit.value?, Option.bind_eq_some_iff]
  | _ => simp [Lit.value?]

theorem Encoded.datum_writes {e : Encoded} {d : Core.Datum} (h : e.datum? = some d) (s : Core.SqlType) : (d.write s).isSome = true := by
  have key : (∀ xs, d ≠ .arr xs) ∧ ∀ xs, d ≠ .struct xs := by
    unfold Encoded.datum? at h
    constructor
    all_goals
      rintro xs rfl
      split at h
      all_goals simp [Option.bind_eq_some_iff] at h
  cases d with
  | arr xs => exact absurd rfl (key.1 xs)
  | struct xs => exact absurd rfl (key.2 xs)
  | _ => cases s <;> rfl

mutual
/-- What a constant without a NULL array and without a NULL element gives can be stored, whatever the type of the column. -/
theorem Lit.whole_writes : ∀ {l : Lit} {t : Ty} {d : Core.Datum}, l.whole t = true → l.value? = some (some d) → ∀ s, (d.write s).isSome = true
  | .null, _, _, _, h, _ => by simp [Lit.value?] at h
  | .bool _, _, _, _, h, s | .int _, _, _, _, h, s | .double _, _, _, _, h, s | .string _, _, _, _, h, s | .date _, _, _, _, h, s | .json _, _, _, _, h, s => by
    simp only [Lit.value?, Option.some.injEq] at h; subst h; cases s <;> rfl
  | .enum _, _, _, _, h, _ => by simp [Lit.value?] at h
  | .encoded e, _, _, _, h, s => by
    simp only [Lit.value?, Option.map_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, h, rfl⟩ := h
    exact Encoded.datum_writes h s
  | .range _ _, _, _, _, h, s => by
    simp only [Lit.value?, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, _, _, _, rfl⟩ := h
    cases s <;> rfl
  | .array ls, .array t, _, hw, h, s => by
    simp only [Lit.value?, Option.map_eq_some_iff, Option.some.injEq] at h
    obtain ⟨vs, h, rfl⟩ := h
    simp only [Lit.whole] at hw
    cases s with
    | array u => simpa [Core.Datum.write] using Lit.whole_elems hw h u
    | _ => rfl
  | .struct ls, .struct fs, _, hw, h, s => by
    simp only [Lit.value?, Option.map_eq_some_iff, Option.some.injEq] at h
    obtain ⟨vs, h, rfl⟩ := h
    simp only [Lit.whole] at hw
    cases s with
    | struct us => simpa [Core.Datum.write] using Lit.whole_fields hw h (us.map (·.2))
    | _ => rfl
  | .array _, .simple _, _, hw, _, _ | .array _, .range _, _, hw, _, _ | .array _, .struct _, _, hw, _, _ | .array _, .enum _ _, _, hw, _, _
  | .struct _, .simple _, _, hw, _, _ | .struct _, .range _, _, hw, _, _ | .struct _, .array _, _, hw, _, _ | .struct _, .enum _ _, _, hw, _, _ => by simp [Lit.whole] at hw
theorem Lit.whole_elems : ∀ {ls : List Lit} {t : Ty} {vs : List Value}, Lit.wholeElems t ls = true → Lit.value?.all ls = some vs → ∀ s, (Core.Datum.writeElems vs s).isSome = true
  | [], _, _, _, h, _ => by simp only [Lit.value?.all, Option.some.injEq] at h; subst h; rfl
  | l :: ls, t, _, hw, h, s => by
    simp only [Lit.value?.all, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨v, h1, vs, h2, rfl⟩ := h
    have hw : l ≠ .null ∧ l.whole t = true ∧ Lit.wholeElems t ls = true := by
      cases l <;> simp_all [Lit.wholeElems]
    cases v with
    | none => exact absurd h1 (Lit.value_none hw.1)
    | some d =>
      obtain ⟨d', e1⟩ := Option.isSome_iff_exists.1 (Lit.whole_writes hw.2.1 h1 s)
      obtain ⟨vs', e2⟩ := Option.isSome_iff_exists.1 (Lit.whole_elems hw.2.2 h2 s)
      simp [Core.Datum.writeElems, e1, e2]
theorem Lit.whole_fields : ∀ {ls : List Lit} {fs : List (String × Ty)} {vs : List Value}, Lit.wholeFields fs ls = true → Lit.value?.all ls = some vs →
    ∀ ss, (Core.Datum.writeFields vs ss).isSome = true
  | [], _, _, _, h, _ => by simp only [Lit.value?.all, Option.some.injEq] at h; subst h; rfl
  | _ :: _, [], _, hw, _, _ => by simp [Lit.wholeFields] at hw
  | l :: ls, f :: fs, _, hw, h, ss => by
    simp only [Lit.value?.all, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨v, h1, vs, h2, rfl⟩ := h
    simp only [Lit.wholeFields, Bool.and_eq_true] at hw
    cases ss with
    | nil => cases v <;> rfl
    | cons s ss =>
      obtain ⟨vs', e2⟩ := Option.isSome_iff_exists.1 (Lit.whole_fields hw.2 h2 ss)
      cases v with
      | none => simp [Core.Datum.writeFields, e2]
      | some d =>
        obtain ⟨d', e1⟩ := Option.isSome_iff_exists.1 (Lit.whole_writes hw.1 h1 s)
        simp [Core.Datum.writeFields, e1, e2]
end

theorem fresh_writes {g : Core.FreshFn} {v : Value} (h : g.Allows v = true) : ∃ d, v = some d ∧ ∀ s, (d.write s).isSome = true := by
  cases v with
  | none => cases g <;> cases h
  | some d =>
    refine ⟨d, rfl, fun s => ?_⟩
    cases d with
    | arr xs => cases g <;> first | cases h | exact absurd (of_decide_eq_true h) id
    | struct xs => cases g <;> first | cases h | exact absurd (of_decide_eq_true h) id
    | _ => cases s <;> rfl

/-- A settled default value does not fail, is not NULL where NULL is not allowed, and can be stored. -/
theorem settled_value {D : Decls} {w : World} {node : String} {x : Ctx} {o r : Asn} {needed : Bool} {e : Expr} {res : Except Err Value}
    (he : e.settled needed = true) (hf : ∀ f t, e = .call f t [] → scalarCallee D f = none) (h : Expr.Ev (meaning D w node) x o r e res) :
    ∃ v, res = .ok v ∧ (needed = true → v ≠ none) ∧ ∀ d, v = some d → ∀ s, (d.write s).isSome = true := by
  cases e with
  | lit t l a b =>
    cases h with
    | lit h =>
      refine ⟨_, rfl, ?_, ?_⟩
      · rintro rfl rfl
        by_cases hn : l = .null
        · subst hn; simp [Expr.settled] at he
        · exact Lit.value_none hn h
      · rintro d rfl
        refine Lit.whole_writes (t := t) ?_ h
        cases l <;> first | exact (Bool.and_eq_true_iff.1 he).1 | simp [Lit.value?] at h
  | call f t as =>
    cases as with
    | cons a as => simp [Expr.settled] at he
    | nil =>
      simp only [Expr.settled, Bool.and_eq_true, Bool.not_eq_true'] at he
      have hx := hf f t rfl
      obtain ⟨g, hg⟩ : ∃ g, freshOf f.name = some g := by
        have := he.2
        simp only [freshDefaults, writtenNames, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false,
          decide_eq_true_eq] at this
        rcases this with e | e | e | e | e | e <;> rw [e] <;> exact ⟨_, rfl⟩
      have hz : f.name ∉ lazyNames ∧ ¬ isAnd f ∧ ¬ isOr f := by
        have := he.2
        simp only [freshDefaults, writtenNames, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false,
          decide_eq_true_eq] at this
        unfold isAnd isOr
        rcases this with e | e | e | e | e | e <;> rw [e] <;> decide
      cases h with
      | call _ h1 h2 =>
        simp only [meaning, hx, hg] at h2
        obtain ⟨v, h2, rfl⟩ := h2
        obtain ⟨d, rfl, h3⟩ := fresh_writes h2
        exact ⟨_, rfl, fun _ => nofun, fun d' e => by cases e; exact h3⟩
      | callErr _ h1 => cases h1 with
        | err hm _ => simp [valueArgs] at hm
      | callForm _ _ h2 => simp only [meaning, hg] at h2; exact absurd h2.2.1 nofun
      | conn h _ _ => exact absurd h (by simp [hz.2.1, hz.2.2])
      | connBad h _ _ _ => exact absurd h (by simp [hz.2.1, hz.2.2])
      | first h _ => exact absurd (by rcases h with h | h <;> rw [h] <;> decide) hz.1
      | caseNo h _ => exact absurd (by rw [h]; decide) hz.1
      | early h _ _ _ => exact absurd h hz.1
  | _ => simp [Expr.settled] at he

theorem settled_ends {D : Decls} {w : World} {node : String} {x : Ctx} {o r : Asn} {t : Ty} {d : DefaultRule} {e : Expr} {res : Except Err Value}
    (hc : d.c = .keep) (he : e.settled d.needed = true) (hf : ∀ f u, e = .call f u [] → scalarCallee D f = none)
    (hx : scalarCallee D (limitsFn (heldType t) d.conv) = none) (ht : typedOf (limitsFn (heldType t) d.conv) = some (.lib (.nested (.convert d.conv))))
    (h : Expr.Ev (meaning D w node) x o r (d.checked t e) res) : ∃ v, res = .ok v ∧ ∀ ts, (Core.Row.write [v] ts).isSome = true := by
  have inner : ∀ {res}, Expr.Ev (meaning D w node) x o r (.makeStruct (heldType t) [e]) res →
      ∃ v, res = .ok (some (.struct [v])) ∧ (d.needed = true → v ≠ none) ∧ ∀ d', v = some d' → ∀ s, (d'.write s).isSome = true := by
    intro res h
    cases h with
    | makeStruct h => cases h with
      | cons h1 h2 =>
        obtain ⟨v, e1, h3⟩ := settled_value he hf h1
        cases h2; cases e1; exact ⟨_, rfl, h3⟩
    | makeErr h => cases h with
      | err hm h1 =>
        cases List.mem_singleton.1 hm
        obtain ⟨_, e1, _⟩ := settled_value he hf h1
        cases e1
  have hz : (limitsFn (heldType t) d.conv).name ∉ lazyNames := by change columnLimitsName ∉ lazyNames; decide
  have ha : valueArgs [Expr.makeStruct (heldType t) [e]] = [Expr.makeStruct (heldType t) [e]] := rfl
  change Expr.Ev _ x o r (.call (limitsFn (heldType t) d.conv) (heldType t) [.makeStruct (heldType t) [e]]) res at h
  cases h with
  | call _ h1 h2 =>
    rw [ha] at h1
    cases h1 with
    | cons h1 h3 =>
      cases h3
      obtain ⟨v, e1, hn, hw⟩ := inner h1
      injection e1 with e1
      subst e1
      simp only [meaning, hx, show freshOf (limitsFn (heldType t) d.conv).name = none from (by change freshOf columnLimitsName = none; decide)] at h2
      obtain ⟨op, h2, h3⟩ := h2
      unfold calledFor at h2
      rw [ht] at h2
      cases h2
      change _ = Core.strict1 d.conv.run [some (.struct [v])] at h3
      have key : d.conv.run (.struct [v]) = .ok (some (.struct [v])) := by
        unfold DefaultRule.conv
        rw [hc]
        cases v with
        | none =>
          split
          · rename_i hd; exact absurd rfl (hn hd)
          · rfl
        | some a => split <;> rfl
      refine ⟨some (.struct [v]), h3.trans key, fun ts => ?_⟩
      have fields : ∀ ss, (Core.Datum.writeFields [v] ss).isSome = true := by
        intro ss
        cases ss with
        | nil => cases v <;> rfl
        | cons s ss => cases v with
          | none => simp [Core.Datum.writeFields]
          | some a =>
            obtain ⟨a', e1⟩ := Option.isSome_iff_exists.1 (hw a rfl s)
            simp [Core.Datum.writeFields, e1]
      cases ts with
      | nil => rfl
      | cons s ts =>
        have : (Core.Datum.write (.struct [v]) s).isSome = true := by
          cases s with
          | struct us => simpa [Core.Datum.write] using fields (us.map (·.2))
          | _ => rfl
        obtain ⟨a', e1⟩ := Option.isSome_iff_exists.1 this
        simp [Core.Row.write, Core.Datum.writeFields, e1]
  | callErr _ h1 =>
    rw [ha] at h1
    cases h1 with
    | err hm h1 =>
      cases List.mem_singleton.1 hm
      obtain ⟨_, e1, _⟩ := inner h1
      cases e1
  | callForm _ _ h2 => simp only [meaning, ht] at h2; exact absurd h2.2.2.1 nofun
  | conn h _ _ => exact absurd h (by simp [isAnd, isOr, limitsFn, columnLimitsName])
  | connBad h _ _ _ => exact absurd h (by simp [isAnd, isOr, limitsFn, columnLimitsName])
  | first h _ => exact absurd h (by simp [limitsFn, columnLimitsName])
  | caseNo h _ | caseWith h _ _ | caseErr h _ => exact absurd h (by simp [limitsFn, columnLimitsName])
  | early h _ _ _ => exact absurd h hz

/-- A settled default value can be computed. -/
theorem settled_runs {D : Decls} {w : World} {node : String} {x : Ctx} {o r : Asn} {needed : Bool} {e : Expr} (he : e.settled needed = true)
    (hf : ∀ f t, e = .call f t [] → scalarCallee D f = none) : ∃ v, Expr.Ev (meaning D w node) x o r e (.ok v) := by
  cases e with
  | lit t l a b =>
    have : l = .null ∨ l.value?.isSome = true := by
      by_cases h : l = .null
      · exact .inl h
      · right; cases l <;> simp_all [Expr.settled]
    obtain ⟨v, hv⟩ : ∃ v, l.value? = some v := by
      rcases this with rfl | h
      · exact ⟨none, rfl⟩
      · exact Option.isSome_iff_exists.1 h
    exact ⟨v, .lit hv⟩
  | call f t as =>
    cases as with
    | cons a as => simp [Expr.settled] at he
    | nil =>
      simp only [Expr.settled, Bool.and_eq_true] at he
      have hm := he.2
      simp only [freshDefaults, writtenNames, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false,
        decide_eq_true_eq] at hm
      obtain ⟨g, hg⟩ : ∃ g, freshOf f.name = some g := by
        rcases hm with e | e | e | e | e | e <;> rw [e] <;> exact ⟨_, rfl⟩
      refine ⟨g.value none, .call (vs := []) ?_ .nil ?_⟩
      · rcases hm with e | e | e | e | e | e <;> rw [e] <;> decide
      · simp only [meaning, hf f t rfl, hg]
        exact ⟨_, Core.FreshFn.value_allowed g none, rfl⟩
  | _ => simp [Expr.settled] at he

/-- **What is not computed cannot fail**: where `checkDefault` leaves the computation out, it would have succeeded, and the row would have been stored.

題名: 計算を省く既定の値は、計算でき、どう計算しても失敗せず、テーブルに書ける値になる

変数:
* `D`、`w`、`node` — 宣言した契約、世界、ノード
* `x`、`o`、`r` — 式を計算する所の、外側の問い合わせと行
* `t`、`d` — 列の型と、既定の値が守らなければならないこと
* `e` — 既定の値の式。例: `DEFAULT 'a'`
* `f`、`u` — 式が引数の無い関数の呼び出しなら、その関数と型。契約で答える関数ではないとする
* `v`、`res` — 確かめる計算の値と、どれか 1 つの計算の結果
* `ts` — 書き込む列の型の並び -/
theorem settled_fine {D : Decls} {w : World} {node : String} {x : Ctx} {o r : Asn} {t : Ty} {d : DefaultRule} {e : Expr}
    (hc : d.c = .keep) (he : e.settled d.needed = true) (hf : ∀ f u, e = .call f u [] → scalarCallee D f = none)
    (hx : scalarCallee D (limitsFn (heldType t) d.conv) = none) (ht : typedOf (limitsFn (heldType t) d.conv) = some (.lib (.nested (.convert d.conv)))) :
    (∃ v, Expr.Ev (meaning D w node) x o r (d.checked t e) (.ok v)) ∧
      ∀ res, Expr.Ev (meaning D w node) x o r (d.checked t e) res → ∃ v, res = .ok v ∧ ∀ ts, (Core.Row.write [v] ts).isSome = true := by
  refine ⟨?_, fun _ h => settled_ends hc he hf hx ht h⟩
  obtain ⟨v, hv⟩ := settled_runs (w := w) (node := node) (x := x) (o := o) (r := r) he hf
  have hs : ∃ res, Expr.Ev (meaning D w node) x o r (d.checked t e) res := by
    refine ⟨Core.strict1 d.conv.run [some (.struct [v])], .call (vs := [some (.struct [v])]) (by change columnLimitsName ∉ lazyNames; decide) (.cons (.makeStruct (.cons hv .nil)) .nil) ?_⟩
    simp only [meaning, hx, show freshOf (limitsFn (heldType t) d.conv).name = none from (by change freshOf columnLimitsName = none; decide)]
    exact ⟨_, by unfold calledFor; rw [ht], rfl⟩
  obtain ⟨res, h⟩ := hs
  obtain ⟨v, rfl, -⟩ := settled_ends hc he hf hx ht h
  exact ⟨v, h⟩

/-- **A default value that does not fit its column fails where it is declared**, whether or not a row is written with it.

題名: 既定の値を決める文は、書ける形の式だけを受け入れ、失敗しないと分かる値のほかは、その値を計算し、成功するのは、NOT NULL、長さ、桁数のすべてに合うときだけである

変数:
* `D`、`w`、`node` — 宣言した契約、世界、ノード
* `x`、`o`、`r` — 式を計算する所の、外側の問い合わせと行
* `name`、`t`、`l` — 列の名前、型、制限。例: `STRING(2) NOT NULL`
* `k`、`e` — 既定の値の、書かれた式の写しと、読んだ式
* `cs` — 文がその場で計算するもの
* `v` — 計算した値を、欄 1 つの STRUCT に入れたもの -/
theorem checks_held {D : Decls} {w : World} {node : String} {x : Ctx} {o r : Asn} {name : String} {t : Ty} {l : Limit} {k : Kept} {e : Expr} {cs : List Command}
    (hl : l.Fits t) (hx : scalarCallee D (limitsFn (heldType t) (l.ofDefault t).conv) = none) (h : checkDefault name t l (.expr k e) = .ok cs) :
    e.declarable shapeDepth = true ∧
    (
    ((l.ofDefault t).c = .keep ∧ e.settled (l.ofDefault t).needed = true ∧ cs = []) ∨
      (cs = [tried name ((l.ofDefault t).checked t e)] ∧
        ∀ v, Expr.Ev (meaning D w node) x o r ((l.ofDefault t).checked t e) (.ok v) → (l.ofDefault t).conv.Holds v)) := by
  unfold checkDefault at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i hd
  refine ⟨by simpa using hd, ?_⟩
  split at h
  · rename_i hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    cases h
    exact .inl ⟨hs.1, hs.2, rfl⟩
  split at h
  · rename_i ht
    cases h
    refine .inr ⟨rfl, fun v hv => ?_⟩
    exact applied_held (l := { inside := some (l.ofDefault t).conv }) (fun c hc => by cases hc; exact ⟨conv_only (ofDefault_only hl), ht⟩) rfl hx (rounded_applied _ _ _) hv
  · cases h

end Flowtract.GoogleSql.Tree
