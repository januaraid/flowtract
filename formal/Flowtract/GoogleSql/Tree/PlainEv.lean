import Flowtract.GoogleSql.Tree.PlainOn
import Flowtract.GoogleSql.Tree.PlainPivot
import Flowtract.GoogleSql.Tree.PlainSample
import Flowtract.GoogleSql.Tree.PlainSet
import Flowtract.GoogleSql.Tree.PlainTvf
import Flowtract.GoogleSql.Tree.PlainUnpivot
import Flowtract.GoogleSql.Tree.Same

/-!
# Flowtract.GoogleSql.Tree.PlainEv — writing a statement anew changes no outcome

`Stmt.plain_ev`: a statement and the statement `Tree.Plain` writes for it permit exactly the same outcomes, failures included.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each World)

variable {D : Decls} {w : World} {node : String}

mutual
theorem Expr.plain_same : ∀ (a : Expr) {x x' : Ctx}, Ctx.Same (meaning D w node) x x' → Expr.Same (meaning D w node) x x' a (a.plain D.externs)
  | .lit t l e i, _, _, _ => lit_same t l e i
  | .col c b, _, _, _ => col_same c b
  | .call f t as, _, _, h => call_same f t (Exprs.plain_same as h)
  | .cast t a s, _, _, h => cast_same t s (Expr.plain_same a h)
  | .makeStruct t as, _, _, h => makeStruct_same t (Exprs.plain_same as h)
  | .getField t a i, _, _, h => getField_same t i (Expr.plain_same a h)
  | .withExpr t vs a b, _, _, h => withExpr_same t vs a (Expr.plain_same b h)
  | .subquery t k ps none s, _, _, h => subquery_same t k ps (i := none) (i' := none) trivial (Scan.plain_same s h)
  | .subquery t k ps (some a) s, _, _, h => subquery_same t k ps (i := some a) (i' := some (a.plain D.externs)) (Expr.plain_same a h) (Scan.plain_same s h)
theorem Exprs.plain_same : ∀ (as : List Expr) {x x' : Ctx}, Ctx.Same (meaning D w node) x x' →
    Each (Expr.Same (meaning D w node) x x') as (Exprs.plain D.externs as)
  | [], _, _, _ => trivial
  | a :: as, _, _, h => ⟨Expr.plain_same a h, Exprs.plain_same as h⟩
theorem Expr.plain?_same : ∀ (a : Option Expr) {x x' : Ctx}, Ctx.Same (meaning D w node) x x' →
    OptSame (Expr.Same (meaning D w node) x x') a (Expr.plain? D.externs a)
  | none, _, _, _ => trivial
  | some a, _, _, h => Expr.plain_same a h
theorem Computed.plain_same : ∀ (cs : List (Col × Expr)) {x x' : Ctx}, Ctx.Same (meaning D w node) x x' →
    ComputedSame (meaning D w node) x x' cs (Computed.plain D.externs cs)
  | [], _, _, _ => trivial
  | (_, a) :: as, _, _, h => ⟨⟨rfl, Expr.plain_same a h⟩, Computed.plain_same as h⟩
theorem Aggs.plain_same : ∀ (as : List (Col × Agg)) {x x' : Ctx}, Ctx.Same (meaning D w node) x x' →
    AggsSame (meaning D w node) x x' as (Aggs.plain D.externs as)
  | [], _, _, _ => trivial
  | (_, .mk f t as d n hv is l) :: rest, _, _, h => ⟨⟨rfl, agg_same f t d n hv is l (Exprs.plain_same as h)⟩, Aggs.plain_same rest h⟩
theorem Calls.plain_same : ∀ (as : List Agg) {x x' : Ctx}, Ctx.Same (meaning D w node) x x' →
    Each (Agg.Alike (meaning D w node) x x') as (Calls.plain D.externs as)
  | [], _, _, _ => trivial
  | .mk _ _ as _ _ _ _ _ :: rest, _, _, h => ⟨⟨_, rfl, Exprs.plain_same as h⟩, Calls.plain_same rest h⟩
theorem Wins.plain_same : ∀ (as : List (Col × Win)) {x x' : Ctx}, Ctx.Same (meaning D w node) x x' →
    WinsSame (meaning D w node) x x' as (Wins.plain D.externs as)
  | [], _, _, _ => trivial
  | (_, .mk _ _ as _ _ _) :: rest, _, _, h => ⟨⟨rfl, _, rfl, Exprs.plain_same as h⟩, Wins.plain_same rest h⟩
theorem Groups.plain_same : ∀ (gs : List WinGroup) {x x' : Ctx}, Ctx.Same (meaning D w node) x x' →
    Each (WinGroup.Same (meaning D w node) x x') gs (Groups.plain D.externs gs)
  | [], _, _, _ => trivial
  | .mk _ _ fs :: rest, _, _, h => ⟨⟨rfl, rfl, Wins.plain_same fs h⟩, Groups.plain_same rest h⟩
theorem TvfArgs.plain_same : ∀ (as : List TvfArg) {x x' : Ctx}, Ctx.Same (meaning D w node) x x' →
    Each (TvfArg.Same (meaning D w node) x x') as (TvfArgs.plain D.externs as)
  | [], _, _, _ => trivial
  | .scalar a :: as, _, _, h => ⟨Expr.plain_same a h, TvfArgs.plain_same as h⟩
  | .relation s _ :: as, _, _, h => ⟨⟨Scan.plain_same s h, rfl⟩, TvfArgs.plain_same as h⟩
  | .model _ _ :: as, _, _, h => ⟨⟨rfl, rfl⟩, TvfArgs.plain_same as h⟩
theorem Entries.plain_same : ∀ (es : List (String × Scan)) {x x' : Ctx}, Ctx.Same (meaning D w node) x x' → ∀ o,
    Ctx.Same (meaning D w node) (x.addAll o es) (x'.addAll o (Entries.plain D.externs es))
  | [], _, _, h, _ => h
  | (n, s) :: es, _, _, h, o => Entries.plain_same es (h.add n (Scan.plain_same s h) o) o
theorem Inputs.plain_same : ∀ (is : List (Scan × List Col)) {x x' : Ctx}, Ctx.Same (meaning D w node) x x' →
    InputsSame (meaning D w node) x x' is (Inputs.plain D.externs is)
  | [], _, _, _ => trivial
  | (s, _) :: is, _, _, h => ⟨⟨Scan.plain_same s h, rfl⟩, Inputs.plain_same is h⟩
theorem Scan.plain?_same : ∀ (s : Option Scan) {x x' : Ctx}, Ctx.Same (meaning D w node) x x' →
    OptSame (Scan.Same (meaning D w node) x x') s (Scan.plain? D.externs s)
  | none, _, _, _ => trivial
  | some s, _, _, h => Scan.plain_same s h
theorem Scan.plain_same : ∀ (s : Scan) {x x' : Ctx}, Ctx.Same (meaning D w node) x x' → Scan.Same (meaning D w node) x x' s (s.plain D.externs)
  | .singleRow hd, _, _, h => singleRow_same hd h.1
  | .table hd n a is, _, _, h => table_same hd n a is h.1
  | .filter hd i p, _, _, h => filter_same hd (Scan.plain_same i h) (Expr.plain_same p h)
  | .project hd cs i, _, _, h => project_same hd (Scan.plain_same i h) (Computed.plain_same cs h)
  | .join hd k l r on u, _, _, h => joined_same hd k u (Scan.plain_same l h) (Scan.plain_same r h) (Expr.plain?_same on h)
  | .aggregate hd i ks as, _, _, h => aggregate_same hd (Scan.plain_same i h) (Computed.plain_same ks h) (Aggs.plain_same as h)
  | .grouping hd i ks as gs cs b, _, _, h => grouping_same hd i ks as gs cs (Scan.plain_same b h)
  | .keyed hd s b, _, _, h => keyed_same hd s (Scan.plain_same b h)
  | .analytic hd i gs, _, _, h => analytic_same hd (Scan.plain_same i h) (Groups.plain_same gs h)
  | .setOp hd k is, _, _, h =>
    have h1 := setOp_same hd k (Inputs.plain_same is h)
    ⟨h1.head.trans (plainSet_head _ hd k _).symm, fun o res => (h1.ev o res).trans (plainSet_ev hd k _ res)⟩
  | .array hd i as es off on out, _, _, h =>
    have h1 := array_same hd es off out (Scan.plain?_same i h) (Exprs.plain_same as h) (Expr.plain?_same on h)
    ⟨h1.head, fun o res => (h1.ev o res).trans (plainOn_ev hd _ _ es off _ out res)⟩
  | .withs hd es q, _, _, h => withs_same hd fun o => Scan.plain_same q (Entries.plain_same es h o)
  | .withRef hd n, _, _, h => withRef_same hd n h
  | .recursive hd b st, _, _, h => recursive_same hd (Inputs.plain_same b h) fun rows => Inputs.plain_same st (h.bind rows)
  | .recursiveRef hd, _, _, h => recursiveRef_same hd h.1
  | .tvf hd n a rs out as is sig, _, _, h =>
    have h1 := tvf_same hd n a rs out is sig (TvfArgs.plain_same as h)
    ⟨h1.head.trans (plainTvf_head _ hd n a rs out _ is sig).symm, fun o res => (h1.ev o res).trans (plainTvf_ev hd n a rs out _ is sig res)⟩
  | .pivot hd i ks calls t vs cs, _, _, h =>
    have h1 := pivot_same hd cs (Scan.plain_same i h) (Computed.plain_same ks h) (Calls.plain_same calls h) (Expr.plain_same t h) (Exprs.plain_same vs h)
    ⟨h1.head.trans (plainPivot_head _ hd _ _ _ _ _ cs).symm, fun o res => (h1.ev o res).trans (plainPivot_ev hd _ _ _ _ _ cs res)⟩
  | .unpivot hd i vs c ls as ps n, _, _, h =>
    have h1 := unpivot_same hd vs c ls as n (Scan.plain_same i h) (Computed.plain_same ps h)
    ⟨h1.head.trans (plainUnpivot_head _ hd _ vs c ls as _ n).symm, fun o res => (h1.ev o res).trans (plainUnpivot_ev hd _ vs c ls as _ n res)⟩
  | .sample hd i m z u, _, _, h =>
    have h1 := sample_same hd m z u (Scan.plain_same i h)
    ⟨h1.head.trans (plainSample_head _ hd _ m z u).symm, fun o res => (h1.ev o res).trans (plainSample_ev hd _ m z u res)⟩
  | .orderBy hd i is, _, _, h => orderBy_same hd is (Scan.plain_same i h)
  | .limit hd i c d, _, _, h => limit_same hd c d (Scan.plain_same i h)
end

/-- **Writing a statement anew changes no outcome.** -/
theorem Stmt.plain_ev {tables : Tables} {s : Stmt} {res : Except Err (List (List Value))} :
    Stmt.Ev (meaning D w node) tables s res ↔ Stmt.Ev (meaning D w node) tables (s.plain D.externs) res := by
  have h := (Scan.plain_same (D := D) (w := w) (node := node) s.scan (x := .mk tables []) (x' := .mk tables []) ⟨rfl, fun n => trivial⟩).ev .empty
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1⟩)
    · exact .rows ((h _).1 h1) h2 h3
    · exact .err ((h _).1 h1)
  · rintro (⟨h1, h2, h3⟩ | ⟨h1⟩)
    · exact .rows ((h _).2 h1) h2 h3
    · exact .err ((h _).2 h1)

end Flowtract.GoogleSql.Tree
