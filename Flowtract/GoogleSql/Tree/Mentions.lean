import Flowtract.GoogleSql.Tree.Stages

/-!
# Flowtract.GoogleSql.Tree.Mentions — the tables a statement names

A plan has no table of a WITH query nobody refers to; the statement names it all the same, BigQuery refuses the statement without it, and the
conversion looks up its columns.
-/

namespace Flowtract.GoogleSql.Tree

mutual
/-- 意味: 式の中の副問い合わせが名前で挙げるテーブル。 -/
def Expr.mentions : Expr → List String
  | .lit .. | .col .. => []
  | .call _ _ as => Expr.allMentions as
  | .cast _ a _ => a.mentions
  | .makeStruct _ as => Expr.allMentions as
  | .getField _ a _ => a.mentions
  | .withExpr _ vs a b => Expr.columnMentions vs ++ a.mentions ++ b.mentions
  | .subquery _ _ _ none s => s.mentions
  | .subquery _ _ _ (some a) s => a.mentions ++ s.mentions
def Expr.allMentions : List Expr → List String
  | [] => []
  | a :: as => a.mentions ++ Expr.allMentions as
def Agg.mentions : Agg → List String
  | .mk _ _ as _ _ _ _ _ => Expr.allMentions as
def Win.mentions : Win → List String
  | .mk _ _ as _ _ _ => Expr.allMentions as
def WinGroup.mentions : WinGroup → List String
  | .mk _ _ fs => WinGroup.winMentions fs
def WinGroup.winMentions : List (Col × Win) → List String
  | [] => []
  | (_, w) :: ws => w.mentions ++ WinGroup.winMentions ws
def WinGroup.allMentions : List WinGroup → List String
  | [] => []
  | g :: gs => g.mentions ++ WinGroup.allMentions gs
def Agg.allMentions : List Agg → List String
  | [] => []
  | a :: as => a.mentions ++ Agg.allMentions as
def TvfArg.allMentions : List TvfArg → List String
  | [] => []
  | .scalar e :: as => e.mentions ++ TvfArg.allMentions as
  | .relation s _ :: as => s.mentions ++ TvfArg.allMentions as
  | .model _ _ :: as => TvfArg.allMentions as
/-- 意味: 走査が名前で挙げるテーブル。どこからも参照されない WITH の中のものも含む。WITH の名前と、再帰の途中の行は含めない。 -/
def Scan.mentions : Scan → List String
  | .singleRow _ | .withRef .. | .recursiveRef _ => []
  | .recursive _ b st => Scan.sideMentions b ++ Scan.sideMentions st
  | .table _ n _ _ => [n]
  | .filter _ i p => i.mentions ++ p.mentions
  | .project _ cs i => Expr.columnMentions cs ++ i.mentions
  | .join _ _ l r none _ => l.mentions ++ r.mentions
  | .join _ _ l r (some p) _ => l.mentions ++ r.mentions ++ p.mentions
  | .aggregate _ i ks as => i.mentions ++ Expr.columnMentions ks ++ Agg.columnMentions as
  | .grouping _ i ks as _ _ b => i.mentions ++ Expr.columnMentions ks ++ Agg.columnMentions as ++ b.mentions
  | .keyed _ s b => s.mentions ++ b.mentions
  | .analytic _ i gs => i.mentions ++ WinGroup.allMentions gs
  | .setOp _ _ is => Scan.sideMentions is
  | .array _ none as _ _ none _ => Expr.allMentions as
  | .array _ none as _ _ (some p) _ => Expr.allMentions as ++ p.mentions
  | .array _ (some i) as _ _ none _ => i.mentions ++ Expr.allMentions as
  | .array _ (some i) as _ _ (some p) _ => i.mentions ++ Expr.allMentions as ++ p.mentions
  | .withs _ es q => Scan.entryMentions es ++ q.mentions
  | .tvf _ _ _ _ _ as _ _ => TvfArg.allMentions as
  | .orderBy _ i _ => i.mentions
  | .limit _ i _ _ => i.mentions
  | .pivot _ i ks as t vs _ => i.mentions ++ Expr.columnMentions ks ++ Agg.allMentions as ++ t.mentions ++ Expr.allMentions vs
  | .unpivot _ i _ _ ls _ ps _ => i.mentions ++ Expr.allMentions ls ++ Expr.columnMentions ps
  | .sample _ i _ z _ => i.mentions ++ z.mentions
def Expr.columnMentions : List (Col × Expr) → List String
  | [] => []
  | (_, e) :: cs => e.mentions ++ Expr.columnMentions cs
def Agg.columnMentions : List (Col × Agg) → List String
  | [] => []
  | (_, a) :: cs => a.mentions ++ Agg.columnMentions cs
def Scan.sideMentions : List (Scan × List Col) → List String
  | [] => []
  | (s, _) :: is => s.mentions ++ Scan.sideMentions is
def Scan.entryMentions : List (String × Scan) → List String
  | [] => []
  | (_, s) :: es => s.mentions ++ Scan.entryMentions es
end

end Flowtract.GoogleSql.Tree
