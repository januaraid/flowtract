import Flowtract.GoogleSql.Tree.Pipeline

/-!
# Flowtract.GoogleSql.Tree.Extend — a conversion does not change when more is declared

A statement that converts with the declarations `D` converts to the same plan with every `D'` that says the same
of what `D` declares. So a statement can be converted once and the result used in every pipeline that contains it.
-/

namespace Flowtract.GoogleSql

/-- 意味: `b` は、`a` が成功するとき、同じ値で成功する。 -/
def Keeps {ε α : Type} (a b : Except ε α) : Prop := ∀ x, a = .ok x → b = .ok x

theorem Keeps.refl {ε α : Type} (a : Except ε α) : Keeps a a := fun _ h => h

theorem Keeps.error {ε α : Type} (e : ε) (b : Except ε α) : Keeps (.error e) b := fun _ h => by cases h

theorem Keeps.bind {ε α β : Type} {a b : Except ε α} {f g : α → Except ε β} (h : Keeps a b) (hf : ∀ x, Keeps (f x) (g x)) :
    Keeps (a >>= f) (b >>= g) := by
  intro y hy
  cases a with
  | error e => cases hy
  | ok x => rw [h x rfl]; exact hf x y hy

theorem Keeps.ite {ε α : Type} {p : Prop} [Decidable p] {a b c d : Except ε α} (h : Keeps a b) (h' : Keeps c d) :
    Keeps (if p then a else c) (if p then b else d) := by split <;> assumption

namespace Core

/-- 意味: `D'` は、`D` が述べるテーブルの列と契約を、同じ内容で述べている。ほかのものを述べていてもよい。 -/
structure Decls.Within (D D' : Decls) : Prop where
  tables : ∀ n ts, D.tables n = some ts → D'.tables n = some ts
  contracts : ∀ f c, D.contract? f = some c → D'.contract? f = some c

variable {D D' : Decls}

theorem AggFn.type_within (h : D.Within D') {ts : List SqlType} {t : SqlType} : ∀ {f : AggFn}, f.type? D ts = some t → f.type? D' ts = some t
  | .ext f consts, ht => by
    simp only [AggFn.type?] at ht ⊢
    split at ht
    · rename_i c hc; rw [h.contracts f c hc]; exact ht
    · cases ht
  | .of m a, ht => by
    simp only [AggFn.type?] at ht ⊢
    split at ht
    · rename_i hm; rw [ite_eq_left hm]; exact AggFn.type_within h ht
    · cases ht
  | .countStar, ht | .count, ht | .countDistinct, ht | .sum, ht | .min, ht | .max, ht | .anyValue, ht | .arrayAgg, ht
  | .arrayAggBy .., ht | .stringAgg .., ht | .lib _, ht => ht

theorem WinFn.type_within (h : D.Within D') {ts : List SqlType} {t : SqlType} : ∀ {f : WinFn}, f.type? D ts = some t → f.type? D' ts = some t
  | .ext f consts, ht => by
    simp only [WinFn.type?] at ht ⊢
    split at ht
    · rename_i c hc; rw [h.contracts f c hc]; exact ht
    · cases ht
  | .whole a, ht => AggFn.type_within h (f := a) ht
  | .frame a .., ht => by
    simp only [WinFn.type?] at ht ⊢
    split at ht
    · rename_i hc; rw [ite_eq_left hc]; exact AggFn.type_within h (f := a) ht
    · cases ht
  | .rowNumber, ht | .lag, ht | .lead, ht | .sumRows, ht | .pos .., ht => ht

theorem aggTypes_within (h : D.Within D') {os ts : List SqlType} : ∀ {as : List AggCall} {us : List SqlType},
    aggTypes? D os ts as = some us → aggTypes? D' os ts as = some us
  | [], _, ht => ht
  | a :: as, us, ht => by
    simp only [aggTypes?] at ht ⊢
    split at ht
    · rename_i t us' h1 h2
      obtain ⟨x, hx, h1⟩ := Option.bind_eq_some_iff.1 h1
      rw [hx, Option.bind_some, AggFn.type_within h h1, aggTypes_within h h2]
      exact ht
    · cases ht

/-- 題名: 計画に付いた型は、宣言を増やしても変わらない -/
theorem Rel.type_within (h : D.Within D') : ∀ {q : Rel} {os ts : List SqlType}, q.type? D os = some ts → q.type? D' os = some ts
  | .scan n, _, _, ht => h.tables n _ ht
  | .values .., _, _, ht => ht
  | .filter p q, os, ts, ht | .project p q, os, ts, ht | .unnest p _ q, os, ts, ht | .distinct q, os, ts, ht | .limit p _ q, os, ts, ht => by
    simp only [Rel.type?] at ht ⊢
    split at ht
    · rename_i us hq; rw [Rel.type_within h hq]; exact ht
    · cases ht
  | .join k wl wr on l r, os, ts, ht => by
    simp only [Rel.type?] at ht ⊢
    split at ht
    · rename_i a b h1 h2; rw [Rel.type_within h h1, Rel.type_within h h2]; exact ht
    · cases ht
  | .union l r, os, ts, ht => by
    simp only [Rel.type?] at ht ⊢
    split at ht
    · rename_i a b h1 h2; rw [Rel.type_within h h1, Rel.type_within h h2]; exact ht
    · cases ht
  | .agg keys aggs q, os, ts, ht => by
    simp only [Rel.type?] at ht ⊢
    split at ht
    · rename_i us hq
      rw [Rel.type_within h hq]
      dsimp only
      split at ht
      · rename_i a b h1 h2; rw [h1, aggTypes_within h h2]; exact ht
      · cases ht
    · cases ht
  | .window part order f args q, os, ts, ht => by
    simp only [Rel.type?] at ht ⊢
    split at ht
    · rename_i us hq
      rw [Rel.type_within h hq]
      dsimp only
      split at ht
      · rename_i a b t h1 h2 h3
        obtain ⟨x, hx, h3⟩ := Option.bind_eq_some_iff.1 h3
        rw [h1, h2, hx, Option.bind_some, WinFn.type_within h h3]; exact ht
      · cases ht
    · cases ht
  | .apply k n sub q, os, ts, ht => by
    simp only [Rel.type?] at ht ⊢
    split at ht
    · rename_i us hq
      rw [Rel.type_within h hq]
      dsimp only
      split at ht
      · rename_i hn
        rw [ite_eq_left hn]
        cases hs : sub.type? D us with
        | none => rw [hs] at ht; cases k <;> cases ht
        | some x => rw [hs] at ht; rw [Rel.type_within h hs]; exact ht
      · cases ht
    · cases ht
  | .call f _ _ q, os, ts, ht | .rowwise f _ _ _ q, os, ts, ht | .table f _ q, os, ts, ht => by
    simp only [Rel.type?] at ht ⊢
    split at ht
    · rename_i us c hq hc; rw [Rel.type_within h hq, h.contracts f c hc]; exact ht
    · cases ht

end Core

namespace Tree

/-- 意味: `D'` は、`D` が述べるテーブルと契約を、同じ内容で述べている。関数の登録とモデルの名前は同じである。 -/
structure Decls.Within (D D' : Decls) : Prop where
  tables : ∀ n l, D.tables n = some l → D'.tables n = some l
  contracts : ∀ f c, D.core.contract? f = some c → D'.core.contract? f = some c
  externs : D'.externs = D.externs
  models : D'.models = D.models

theorem Decls.Within.core {D D' : Decls} (h : D.Within D') : D.core.Within D'.core where
  tables n ts ht := by
    simp only [Decls.core, Option.map_eq_some_iff] at ht ⊢
    obtain ⟨l, hl, rfl⟩ := ht
    exact ⟨l, h.tables n l hl, rfl⟩
  contracts := h.contracts

section
variable {T T' : String → Option Layout} {E : List Extern} {C C' : List Core.Contract} {M : List (String × Int × String)}

local notation "D₁" => (Decls.mk T E C M)
local notation "D₂" => (Decls.mk T' E C' M)

theorem checked_within (h : Decls.Within D₁ D₂) (o : Outer) (p : Plan) : Keeps (checked D₁ o p) (checked D₂ o p) := by
  unfold checked
  refine .bind (.refl _) fun ts x hx => ?_
  split at hx
  · rename_i ht; rw [ite_eq_left (Core.Rel.type_within h.core ht)]; exact hx
  · cases hx

theorem winsConv_within (o : Outer) : ∀ (ws : List (List (Col × Bool) × List OrderItem × Col × Win)) (ass : List (List Core.Expr)) (cur : Slots) (q : Core.Rel),
    winsConv D₁ o ws ass cur q = winsConv D₂ o ws ass cur q
  | (p, is, c, .mk f _ _ d nulls fr) :: ws, as :: ass, cur, q => by
    simp only [winsConv, fun a b c => winsConv_within o ws a b c]; rfl
  | [], [], _, _ | [], _ :: _, _, _ | _ :: _, [], _, _ => by simp only [winsConv]

theorem both_within {α β : Type} {a a' : V α} {b b' : V β} (ha : Keeps a a') (hb : Keeps b b') : Keeps (both a b) (both a' b') := by
  intro x hx
  unfold both at hx ⊢
  split at hx
  · rename_i u v; rw [ha _ rfl, hb _ rfl]; exact hx
  all_goals cases hx

theorem orRefuse_within {β : Type} {r r' : ReadRefusal} {x y : Option β} (h : ∀ b, x = some b → y = some b) :
    Keeps (orRefuse r x) (orRefuse r' y) := by
  intro b hb
  cases x with
  | none => cases hb
  | some a => rw [h a rfl]; exact hb

set_option hygiene false in
/-- One case: the same steps on both sides, the parts by the statements for them. -/
local macro "steps" : tactic => `(tactic| repeat' first
  | with_reducible exact .refl _
  | exact checked_within h _ _
  | with_reducible apply Expr.conv_within h | with_reducible apply Exprs.conv_within h | with_reducible apply Computed.conv_within h | with_reducible apply Aggs.conv_within h | with_reducible apply Wins.conv_within h
  | with_reducible apply Groups.conv_within h | with_reducible apply Scan.conv_within h | with_reducible apply On.conv_within h | with_reducible apply Input.conv_within h | with_reducible apply Cond.conv_within h
  | with_reducible apply Entries.conv_within h | with_reducible apply Inputs.conv_within h | with_reducible apply TvfArgs.conv_within h
  | with_reducible apply both_within
  | with_reducible apply Keeps.ite
  | with_reducible refine .bind ?_ fun _ => ?_
  | exact .refl _
  | split)

mutual
theorem Expr.conv_within (h : Decls.Within D₁ D₂) (W : Withs) (o : Outer) (cur : Slots) : ∀ e : Expr, Keeps (e.conv D₁ W o cur) (e.conv D₂ W o cur)
  | .lit .. | .col .. => by simp only [Expr.conv]; exact .refl _
  | .call f t as => by simp only [Expr.conv]; steps
  | .cast t a safe => by simp only [Expr.conv]; steps
  | .makeStruct .. => by simp only [Expr.conv]; exact .refl _
  | .getField _ a i => by simp only [Expr.conv]; steps
  | .subquery _ kind ps (some a) s => by simp only [Expr.conv]; steps
  | .subquery t kind ps none s => by
    by_cases hk : kind = "ARRAY"
    · subst hk; simp only [Expr.conv]; steps
    · rw [Expr.conv.eq_9 _ _ _ _ _ _ _ _ hk, Expr.conv.eq_9 _ _ _ _ _ _ _ _ hk]; steps
theorem Exprs.conv_within (h : Decls.Within D₁ D₂) (W : Withs) (o : Outer) (cur : Slots) : ∀ es : List Expr, Keeps (Exprs.conv D₁ W o cur es) (Exprs.conv D₂ W o cur es)
  | [] => by simp only [Exprs.conv]; exact .refl _
  | a :: as => by simp only [Exprs.conv]; steps
theorem Computed.conv_within (h : Decls.Within D₁ D₂) (W : Withs) (o : Outer) (cur : Slots) : ∀ es : List (Col × Expr), Keeps (Computed.conv D₁ W o cur es) (Computed.conv D₂ W o cur es)
  | [] => by simp only [Computed.conv]; exact .refl _
  | (_, a) :: as => by simp only [Computed.conv]; steps
theorem Aggs.conv_within (h : Decls.Within D₁ D₂) (W : Withs) (o : Outer) (cur : Slots) : ∀ es : List (Col × Agg), Keeps (Aggs.conv D₁ W o cur es) (Aggs.conv D₂ W o cur es)
  | [] => by simp only [Aggs.conv]; exact .refl _
  | (_, .mk f _ as d nulls having order limit) :: rest => by simp only [Aggs.conv]; steps
theorem Wins.conv_within (h : Decls.Within D₁ D₂) (W : Withs) (o : Outer) (cur : Slots) : ∀ es : List (Col × Win), Keeps (Wins.conv D₁ W o cur es) (Wins.conv D₂ W o cur es)
  | [] => by simp only [Wins.conv]; exact .refl _
  | (_, .mk f _ as _ _ _) :: rest => by simp only [Wins.conv]; steps
theorem Groups.conv_within (h : Decls.Within D₁ D₂) (W : Withs) (o : Outer) (cur : Slots) : ∀ es : List WinGroup, Keeps (Groups.conv D₁ W o cur es) (Groups.conv D₂ W o cur es)
  | [] => by simp only [Groups.conv]; exact .refl _
  | .mk _ _ fs :: rest => by simp only [Groups.conv]; steps
theorem Scan.conv_within (h : Decls.Within D₁ D₂) (W : Withs) (o : Outer) : ∀ s : Scan, Keeps (s.conv D₁ W o) (s.conv D₂ W o)
  | .singleRow .. => by simp only [Scan.conv]; exact .refl _
  | .table hd n _ is => by
    simp only [Scan.conv]
    refine .bind (orRefuse_within (h.tables n)) fun _ => ?_
    steps
  | .filter .. => by simp only [Scan.conv]; steps
  | .project _ [] _ => by simp only [Scan.conv]; steps
  | .project _ (_ :: _) _ => by simp only [Scan.conv]; steps
  | .join .. => by simp only [Scan.conv]; steps
  | .aggregate .. => by simp only [Scan.conv]; steps
  | .analytic hd i gs => by
    simp only [Scan.conv]
    refine .bind (Scan.conv_within h W o i) fun q => .bind (Groups.conv_within h W o _ gs) fun g => ?_
    rw [winsConv_within (T := T) (T' := T') (C := C) (C' := C')]
    exact .bind (.refl _) fun x => .bind (.refl _) fun p => checked_within h _ _
  | .setOp .. => by simp only [Scan.conv]; steps
  | .array _ _ [_] [_] _ _ _ => by simp only [Scan.conv]; steps
  | .array _ _ [] _ _ _ _ | .array _ _ (_ :: _ :: _) _ _ _ _ | .array _ _ [_] [] _ _ _ | .array _ _ [_] (_ :: _ :: _) _ _ _ => by
    simp only [Scan.conv]; exact .bind (Input.conv_within h _ _ _) fun _ => .refl _
  | .withs .. => by simp only [Scan.conv]; steps
  | .withRef .. => by simp only [Scan.conv]; steps
  | .tvf .. => by
    simp only [Scan.conv, show Decls.callFits D₂ = Decls.callFits D₁ from rfl, show Decls.difference D₂ = Decls.difference D₁ from rfl]
    steps
  | .orderBy .. => by simp only [Scan.conv]; steps
  | .limit _ (.orderBy ..) _ _ => by simp only [Scan.conv]; steps
  | .limit _ (.singleRow ..) _ _ | .limit _ (.table ..) _ _ | .limit _ (.filter ..) _ _ | .limit _ (.project ..) _ _ | .limit _ (.join ..) _ _
  | .limit _ (.aggregate ..) _ _ | .limit _ (.analytic ..) _ _ | .limit _ (.setOp ..) _ _ | .limit _ (.array ..) _ _ | .limit _ (.withs ..) _ _
  | .limit _ (.withRef ..) _ _ | .limit _ (.tvf ..) _ _ | .limit _ (.limit ..) _ _ => by rw [Scan.conv, Scan.conv] <;> first | steps | (intros; contradiction)
theorem On.conv_within (h : Decls.Within D₁ D₂) (W : Withs) (o : Outer) (cur : Slots) : ∀ e : Option Expr, Keeps (On.conv D₁ W o cur e) (On.conv D₂ W o cur e)
  | none => by simp only [On.conv]; exact .refl _
  | some e => by simp only [On.conv]; steps
theorem Input.conv_within (h : Decls.Within D₁ D₂) (W : Withs) (o : Outer) : ∀ e : Option Scan, Keeps (Input.conv D₁ W o e) (Input.conv D₂ W o e)
  | none => by simp only [Input.conv]; exact .refl _
  | some e => by simp only [Input.conv]; steps
theorem Cond.conv_within (h : Decls.Within D₁ D₂) (W : Withs) (o : Outer) (cur : Slots) (outer : Bool) : ∀ e : Option Expr, Keeps (Cond.conv D₁ W o cur outer e) (Cond.conv D₂ W o cur outer e)
  | none => by simp only [Cond.conv]; exact .refl _
  | some e => by simp only [Cond.conv]; steps
theorem Entries.conv_within (h : Decls.Within D₁ D₂) (W : Withs) : ∀ e : List (String × Scan), Keeps (Entries.conv D₁ W e) (Entries.conv D₂ W e)
  | [] => by simp only [Entries.conv]; exact .refl _
  | (n, s) :: es => by simp only [Entries.conv]; steps
theorem Inputs.conv_within (h : Decls.Within D₁ D₂) (W : Withs) (o : Outer) : ∀ e : List (Scan × List Col), Keeps (Inputs.conv D₁ W o e) (Inputs.conv D₂ W o e)
  | [] => by simp only [Inputs.conv]; exact .refl _
  | (s, cs) :: is => by
    simp only [Inputs.conv]
    refine .bind (both_within ?_ ?_) fun _ => ?_ <;> steps
theorem TvfArgs.conv_within (h : Decls.Within D₁ D₂) (W : Withs) (o : Outer) : ∀ e : List TvfArg, Keeps (TvfArgs.conv D₁ W o e) (TvfArgs.conv D₂ W o e)
  | [] => by simp only [TvfArgs.conv]; exact .refl _
  | .scalar e :: as => by simp only [TvfArgs.conv]; steps
  | .model n i :: as => by simp only [TvfArgs.conv]; steps
  | .relation s cs :: as => by simp only [TvfArgs.conv]; steps
end

end

/-- 題名: 文の変換の結果は、宣言を増やしても変わらない

**A statement converts to the same plan wherever it stands.** `Stmt.conv` is the conversion the product runs. -/
theorem Stmt.conv_within {D D' : Decls} (h : D.Within D') (s : Stmt) : Keeps (s.conv D) (s.conv D') := by
  obtain ⟨T, E, C, M⟩ := D
  obtain ⟨T', E', C', M'⟩ := D'
  obtain rfl : E' = E := h.externs
  obtain rfl : M' = M := h.models
  unfold Stmt.conv
  refine .bind (Scan.conv_within h _ _ _) fun q => .bind (.refl _) fun ts => .bind (.refl _) fun ps x hx => ?_
  dsimp only at hx ⊢
  generalize (if ps = List.range q.cols.length then q.rel else Core.Rel.project (ps.map .col) q.rel) = r at hx ⊢
  split at hx
  · rename_i ht
    rw [ite_eq_left (Core.Rel.type_within h.core ht)]; exact hx
  · cases hx

end Tree

end Flowtract.GoogleSql
