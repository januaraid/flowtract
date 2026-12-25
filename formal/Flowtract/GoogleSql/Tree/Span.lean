import Flowtract.GoogleSql.Tree.Grouping
import Flowtract.GoogleSql.Tree.Rule

/-!
# Flowtract.GoogleSql.Tree.Span — how large a statement is with its common table expressions in place

A common table expression that is read in several places is evaluated once for each of them (BigQuery, "WITH clause"), and
the conversion puts its query in every such place. With queries that read earlier ones twice, over many steps, the plan
doubles with every step, and nobody can wait for its conversion or prove anything about it. Grouping sets grow in the same
way: every set reads the input once.

`Stmt.span` is the size the statement would have, found by adding, without building it. A statement above `spanLimit` is
refused with this reason; so one such statement ends neither a run nor the diagnosis of other tables.
-/

namespace Flowtract.GoogleSql.Tree

mutual
/-- 意味: 式の大きさ。演算、定数、列の参照を 1 つずつ数え、式の中の問い合わせの大きさを加える。`W` は、`WITH` の問い合わせの名前と大きさ。 -/
def Expr.span (W : List (String × Nat)) : Expr → Nat
  | .lit .. | .col .. => 1
  | .call _ _ as | .makeStruct _ as => 1 + Exprs.span W as
  | .cast _ a _ | .getField _ a _ => 1 + a.span W
  | .withExpr _ _ _ b => b.span W
  | .subquery _ _ _ none s => 1 + s.span W
  | .subquery _ _ _ (some a) s => 1 + a.span W + s.span W
def Exprs.span (W : List (String × Nat)) : List Expr → Nat
  | [] => 0
  | a :: as => a.span W + Exprs.span W as
def Expr.span? (W : List (String × Nat)) : Option Expr → Nat
  | none => 0
  | some a => a.span W
def Computed.span (W : List (String × Nat)) : List (Col × Expr) → Nat
  | [] => 0
  | (_, a) :: as => a.span W + Computed.span W as
def Aggs.span (W : List (String × Nat)) : List (Col × Agg) → Nat
  | [] => 0
  | (_, .mk _ _ as _ _ _ _ _) :: rest => 1 + Exprs.span W as + Aggs.span W rest
def Calls.span (W : List (String × Nat)) : List Agg → Nat
  | [] => 0
  | .mk _ _ as _ _ _ _ _ :: rest => 1 + Exprs.span W as + Calls.span W rest
def Wins.span (W : List (String × Nat)) : List (Col × Win) → Nat
  | [] => 0
  | (_, .mk _ _ as _ _ _) :: rest => 1 + Exprs.span W as + Wins.span W rest
def Groups.span (W : List (String × Nat)) : List WinGroup → Nat
  | [] => 0
  | .mk _ _ fs :: rest => 1 + Wins.span W fs + Groups.span W rest
def TvfArgs.span (W : List (String × Nat)) : List TvfArg → Nat
  | [] => 0
  | .scalar e :: as => e.span W + TvfArgs.span W as
  | .relation s _ :: as => s.span W + TvfArgs.span W as
  | .model .. :: as => 1 + TvfArgs.span W as
def Inputs.span (W : List (String × Nat)) : List (Scan × List Col) → Nat
  | [] => 0
  | (s, _) :: is => s.span W + Inputs.span W is
def Scan.span? (W : List (String × Nat)) : Option Scan → Nat
  | none => 0
  | some s => s.span W
/-- 意味: `WITH` の問い合わせの大きさのうち最も大きいものと、その名前と大きさを `W` に加えたもの。後の問い合わせは、前のものを読める。 -/
def Entries.span (W : List (String × Nat)) : List (String × Scan) → Nat × List (String × Nat)
  | [] => (0, W)
  | (n, s) :: es => let k := s.span W; let r := Entries.span ((n, k) :: W) es; (max k r.1, r.2)
/-- 意味: 走査の大きさ。`WITH` の問い合わせを読むところでは、その大きさ。`WITH` の付いた走査では、`WITH` の問い合わせと全体のうち、最も大きいもの。集合を並べた `GROUP BY` では、入力と集計を、集合の数だけ数える。 -/
def Scan.span (W : List (String × Nat)) : Scan → Nat
  | .singleRow _ | .table .. => 1
  | .filter _ i p => 1 + i.span W + p.span W
  | .project _ cs i => 1 + Computed.span W cs + i.span W
  | .join _ _ l r on _ => 1 + l.span W + r.span W + Expr.span? W on
  | .aggregate _ i ks as => 1 + i.span W + Computed.span W ks + Aggs.span W as
  | .grouping _ i ks as gs _ _ => 1 + GroupingSet.countAll gs * (i.span W + Computed.span W ks + Aggs.span W as)
  | .keyed _ _ b => b.span W
  | .analytic _ i gs => 1 + i.span W + Groups.span W gs
  | .setOp _ _ is => 1 + Inputs.span W is
  | .array _ i as _ _ on _ => 1 + Scan.span? W i + Exprs.span W as + Expr.span? W on
  | .withs _ es q => let r := Entries.span W es; max r.1 (q.span r.2)
  | .withRef _ n => 1 + (W.lookup n).getD 0
  | .recursive _ b st => 1 + Inputs.span W b + Inputs.span W st
  | .recursiveRef _ => 1
  | .tvf _ _ _ _ _ as _ _ => 1 + TvfArgs.span W as
  | .pivot _ i ks calls t vs _ => 1 + i.span W + Computed.span W ks + (vs.length + 1) * (Calls.span W calls + t.span W) + Exprs.span W vs
  | .unpivot _ i _ _ ls _ ps _ => 1 + i.span W + Exprs.span W ls + Computed.span W ps
  | .sample _ i _ z _ => 1 + i.span W + z.span W
  | .orderBy _ i is => 1 + i.span W + is.length
  | .limit _ i _ _ => 1 + i.span W
end

/-- 意味: 文の大きさ。`WITH` の問い合わせを、読むところに置いて数える。

例: 前の問い合わせを 2 回ずつ読む `WITH` の問い合わせを 20 個並べると、100 万を超える。 -/
def Stmt.span (s : Stmt) : Nat := s.output.length + s.scan.span []

/-- 意味: 変換する文の大きさの上限。これより大きい文は、理由を述べて断る。変換に 1 文で数秒かかる大きさに置く。 -/
def spanLimit : Nat := 5000000

end Flowtract.GoogleSql.Tree
