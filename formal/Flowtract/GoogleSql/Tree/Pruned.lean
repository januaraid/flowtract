import Flowtract.GoogleSql.Tree.Stages

/-!
# Flowtract.GoogleSql.Tree.Pruned — does every read of a table filter on its partitioning column

A table can demand a partition filter (`require_partition_filter`). BigQuery then refuses a query that reads it, unless its WHERE has a predicate that
references the partitioning column only (docs: querying-partitioned-tables, "Require a partition filter in queries"; joined by AND, not by OR). Whether a
statement has one is written in the statement, so it is decided here and is no premise.

`Scan.pruned` says yes only for the forms the page names as examples of partition elimination: the column alone, or inside a truncation or a
conversion to DATE, compared with a constant expression. A truncation counts for DATE_TRUNC of a DATE and TIMESTAMP_TRUNC of a TIMESTAMP only:
DATETIME_TRUNC is not among the functions the page names, BigQuery was seen to refuse a filter that consists of it, and the other two do the same
when they are given a DATETIME. For another form it says no, which means that it is not known.
-/

namespace Flowtract.GoogleSql.Tree

/-- 意味: 列と副問い合わせを含まない式で、定数と、現在の時刻と、日付と時刻の計算だけからなるもの。 -/
def Expr.constant : Expr → Bool
  | .lit .. => true
  | .cast _ a _ => a.constant
  | .call f _ as => ["current_date", "current_datetime", "current_timestamp", "date", "datetime", "timestamp", "date_add", "date_sub", "date_trunc",
      "datetime_add", "datetime_sub", "datetime_trunc", "timestamp_add", "timestamp_sub", "timestamp_trunc"].any (fun n => f.name == "GoogleSQL:" ++ n) &&
      constants as
  | _ => false
where
  constants : List Expr → Bool
    | [] => true
    | a :: as => a.constant && constants as

/-- 意味: 列だけの式か、DATE か TIMESTAMP の列をその型の関数で切り捨てるか、列を DATE に変えるだけの式なら、その列の識別番号。 -/
def Expr.onlyColumn? : Expr → Option ColId
  | .col c false => some c.id
  | .cast (.simple "DATE") (.col c false) _ => some c.id
  | .call f _ (.col c false :: as) =>
    if (f.name == "GoogleSQL:date" || f.name == "GoogleSQL:date_trunc" && c.type == .simple "DATE" ||
        f.name == "GoogleSQL:timestamp_trunc" && c.type == .simple "TIMESTAMP") && as.all (·.constant) then some c.id else none
  | _ => none

/-- 意味: 条件が絞る列の識別番号。`AND` でつないだ条件のうち、1 つの列だけを定数と比べるものの、その列。 -/
def Expr.prunes : Expr → List ColId
  | .call f _ as =>
    if f.name = "GoogleSQL:$and" then every as
    else if ["$equal", "$less", "$less_or_equal", "$greater", "$greater_or_equal", "$between", "$in"].any (fun n => f.name == "GoogleSQL:" ++ n) then
      match as with
      | [a, b] => if b.constant then a.onlyColumn?.toList else if a.constant then b.onlyColumn?.toList else []
      | a :: bs => if bs.all (·.constant) then a.onlyColumn?.toList else []
      | [] => []
    else []
  | _ => []
where
  every : List Expr → List ColId
    | [] => []
    | a :: as => a.prunes ++ every as

section

variable (t : String) (key : Option String)

mutual
/-- 意味: 式の中の副問い合わせが読む走査のうち、テーブル `t` のものが、どれも `Scan.pruned` であること。 -/
def Expr.pruned : Expr → Bool
  | .lit .. | .col .. => true
  | .call _ _ as | .makeStruct _ as => Expr.allPruned as
  | .cast _ a _ | .getField _ a _ => a.pruned
  | .withExpr _ vs a b => Expr.columnsPruned vs && a.pruned && b.pruned
  | .subquery _ _ _ none s => s.pruned []
  | .subquery _ _ _ (some a) s => a.pruned && s.pruned []
def Expr.allPruned : List Expr → Bool
  | [] => true
  | a :: as => a.pruned && Expr.allPruned as
def Agg.pruned : Agg → Bool
  | .mk _ _ as _ _ _ _ _ => Expr.allPruned as
def Agg.allPruned : List Agg → Bool
  | [] => true
  | a :: as => a.pruned && Agg.allPruned as
def Win.pruned : Win → Bool
  | .mk _ _ as _ _ _ => Expr.allPruned as
def WinGroup.pruned : WinGroup → Bool
  | .mk _ _ fs => WinGroup.winsPruned fs
def WinGroup.winsPruned : List (Col × Win) → Bool
  | [] => true
  | (_, w) :: ws => w.pruned && WinGroup.winsPruned ws
def WinGroup.allPruned : List WinGroup → Bool
  | [] => true
  | g :: gs => g.pruned && WinGroup.allPruned gs
def TvfArg.allPruned : List TvfArg → Bool
  | [] => true
  | .scalar e :: as => e.pruned && TvfArg.allPruned as
  | .relation s _ :: as => s.pruned [] && TvfArg.allPruned as
  | .model .. :: as => TvfArg.allPruned as
/-- 意味: 走査の中で、テーブル `t` を読むところが、どれも、`t` の列 `key` を絞る条件の下にあること。`cs` は、外側の `WHERE` の条件が絞っている列の
識別番号。条件は、内部結合と、外部結合の行を残すほうの側と、`UNNEST` との結合を通り抜けるが、副問い合わせ、集約などは通り抜けない。 -/
def Scan.pruned : List ColId → Scan → Bool
  | _, .singleRow _ | _, .withRef .. | _, .recursiveRef _ => true
  | _, .recursive _ b st => Scan.sidesPruned b && Scan.sidesPruned st
  | cs, .table h n _ _ => n != t || h.all.any fun c => c.id ∈ cs && some c.name.toLower == key.map (·.toLower)
  | cs, .filter _ i a => i.pruned (a.prunes ++ cs) && a.pruned
  | _, .project _ cs i => Expr.columnsPruned cs && i.pruned []
  | cs, .join _ k l r none _ => l.pruned (if k = "INNER" ∨ k = "LEFT" then cs else []) && r.pruned (if k = "INNER" ∨ k = "RIGHT" then cs else [])
  | cs, .join _ k l r (some a) _ => l.pruned (if k = "INNER" ∨ k = "LEFT" then cs else []) && r.pruned (if k = "INNER" ∨ k = "RIGHT" then cs else []) && a.pruned
  | _, .aggregate _ i ks as => i.pruned [] && Expr.columnsPruned ks && Agg.columnsPruned as
  | _, .grouping _ i ks as _ _ b => i.pruned [] && Expr.columnsPruned ks && Agg.columnsPruned as && b.pruned []
  | _, .keyed _ s b => s.pruned [] && b.pruned []
  | _, .analytic _ i gs => i.pruned [] && WinGroup.allPruned gs
  | _, .setOp _ _ is => Scan.sidesPruned is
  | _, .array _ none as _ _ none _ => Expr.allPruned as
  | _, .array _ none as _ _ (some a) _ => Expr.allPruned as && a.pruned
  | cs, .array _ (some i) as _ _ none _ => i.pruned cs && Expr.allPruned as
  | cs, .array _ (some i) as _ _ (some a) _ => i.pruned cs && Expr.allPruned as && a.pruned
  | _, .withs _ es q => Scan.entriesPruned es && q.pruned []
  | _, .tvf _ _ _ _ _ as _ _ => TvfArg.allPruned as
  | _, .orderBy _ i _ | _, .limit _ i _ _ => i.pruned []
  | _, .pivot _ i ks as t vs _ => i.pruned [] && Expr.columnsPruned ks && Agg.allPruned as && t.pruned && Expr.allPruned vs
  | _, .unpivot _ i _ _ ls _ ps _ => i.pruned [] && Expr.allPruned ls && Expr.columnsPruned ps
  | _, .sample _ i _ z _ => i.pruned [] && z.pruned
def Expr.columnsPruned : List (Col × Expr) → Bool
  | [] => true
  | (_, e) :: cs => e.pruned && Expr.columnsPruned cs
def Agg.columnsPruned : List (Col × Agg) → Bool
  | [] => true
  | (_, a) :: cs => a.pruned && Agg.columnsPruned cs
def Scan.sidesPruned : List (Scan × List Col) → Bool
  | [] => true
  | (s, _) :: is => s.pruned [] && Scan.sidesPruned is
def Scan.entriesPruned : List (String × Scan) → Bool
  | [] => true
  | (_, s) :: es => s.pruned [] && Scan.entriesPruned es
end

/-- 意味: ノードの処理の、どの文でも、テーブル `t` を読むところが、列 `key` を絞っていること。 -/
def Stage.pruned : Stage → Bool
  | .single _ s | .cached s => s.scan.pruned t key []
  | .script s _ => s.all (·.stmt.scan.pruned t key [])
  | .update c u r => (c ++ u ++ r.getD []).all (·.stmt.scan.pruned t key [])

end

/-- **A read of the table that counts as filtered has the condition above it.**

意味: `WHERE` の直下でテーブル `t` を読む走査が、絞っているとされるなら、その条件が、分割の列を絞っている。 -/
theorem Scan.pruned_filter {t p : String} {h g : Head} {a : String} {is : List Nat} {e : Expr}
    (x : (Scan.filter h (.table g t a is) e).pruned t (some p) [] = true) : ∃ c ∈ g.all, c.id ∈ e.prunes ∧ c.name.toLower = p.toLower := by
  simp only [Scan.pruned, Bool.and_eq_true] at x
  simpa using x.1

/-- 意味: `WHERE` の無い走査がテーブル `t` を読むなら、絞っているとはされない。 -/
theorem Scan.pruned_table (t a : String) (key : Option String) (h : Head) (is : List Nat) : (Scan.table h t a is).pruned t key [] = false := by
  simp [Scan.pruned]

/-- 意味: `OR` でつないだ条件は、どの列も絞らない。 -/
theorem Expr.prunes_or (f : Fn) (ty : Ty) (as : List Expr) (h : f.name = "GoogleSQL:$or") : (Expr.call f ty as).prunes = [] := by
  simp [Expr.prunes, h]

end Flowtract.GoogleSql.Tree
