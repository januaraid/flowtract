import Flowtract.GoogleSql.Tree.ArrayOn
import Flowtract.GoogleSql.Tree.Build

/-!
# Flowtract.GoogleSql.Tree.Again — a join with an item that may be computed again

"A non-correlated, volatile subquery may be re-evaluated once per row, depending on your query plan" (page "Subqueries", "Evaluation rules for subqueries"). The
rows are those of the item it is joined with. So where an item of FROM may give another result at every evaluation, one row of it may have other values
beside every partner, and may be there for one partner and not for another. Within one row of the join every reading comes from one evaluation.

`Tree.Sem` evaluates each item of a join once. For `a JOIN b ON p` and `a LEFT JOIN b ON p` with such an item `b` the pass below adds the table of the same join written so that
`b` is computed for each row of `a`:

  `a' LEFT JOIN UNNEST(ARRAY(SELECT AS STRUCT * FROM b WHERE IF(there, p, FALSE))) AS row`   and behind it   `WHERE there`

`a'` is `a` with a column `there` that is TRUE, or one row of NULLs if `a` has no row: the engine can compute `b` also then, and `b` can fail. Each item is written once, so a chain of
such joins grows by the same amount with every join. `b` is named with WITH, because every reference to such a name is an evaluation of its own. `Tree.AgainMean` shows that nothing
the page permits is lost.

Not written so is a join that keeps the rows of `b` without a partner (`b LEFT JOIN a`, FULL): which rows have none depends on every evaluation at once.
-/

namespace Flowtract.GoogleSql.Tree

/-! ## What a tree uses -/

/-- 意味: 木が使うもの。関数、`WITH` の名前、`TABLESAMPLE`。 -/
inductive Dep where
  | fn (f : Fn)
  | name (n : String)
  | sample

/-- 意味: `Tree.AgainPass` が書いた走査の印。`.keyed` の先頭に付く。 -/
def Head.marked (h : Head) : Head := { h with notes := "$again" :: h.notes }

/-- 意味: `Tree.AgainPass` が書いた走査か。 -/
def Head.isMarked (h : Head) : Bool := h.notes.head? = some "$again"

mutual
/-- 意味: 式の値に関わる、式の中の関数と `WITH` の名前の一覧。 -/
def Expr.deps : Expr → List Dep
  | .lit .. | .col .. => []
  | .call f _ as => .fn f :: Exprs.deps as
  | .cast _ a _ => a.deps
  | .makeStruct _ as => Exprs.deps as
  | .getField _ a _ => a.deps
  | .withExpr _ _ _ b => b.deps
  | .subquery _ _ _ none s => s.deps
  | .subquery _ _ _ (some a) s => a.deps ++ s.deps
def Exprs.deps : List Expr → List Dep
  | [] => []
  | a :: as => a.deps ++ Exprs.deps as
def Expr.deps? : Option Expr → List Dep
  | none => []
  | some a => a.deps
def Computed.deps : List (Col × Expr) → List Dep
  | [] => []
  | (_, a) :: as => a.deps ++ Computed.deps as
def Aggs.deps : List (Col × Agg) → List Dep
  | [] => []
  | (_, .mk f _ as _ _ _ _ _) :: rest => .fn f :: (Exprs.deps as ++ Aggs.deps rest)
def Calls.deps : List Agg → List Dep
  | [] => []
  | .mk f _ as _ _ _ _ _ :: rest => .fn f :: (Exprs.deps as ++ Calls.deps rest)
def Wins.deps : List (Col × Win) → List Dep
  | [] => []
  | (_, .mk f _ as _ _ _) :: rest => .fn f :: (Exprs.deps as ++ Wins.deps rest)
def Groups.deps : List WinGroup → List Dep
  | [] => []
  | .mk _ _ fs :: rest => Wins.deps fs ++ Groups.deps rest
def TvfArgs.deps : List TvfArg → List Dep
  | [] => []
  | .scalar e :: as => e.deps ++ TvfArgs.deps as
  | .relation s _ :: as => s.deps ++ TvfArgs.deps as
  | .model .. :: as => TvfArgs.deps as
def Entries.deps : List (String × Scan) → List Dep
  | [] => []
  | (_, s) :: es => s.deps ++ Entries.deps es
def Inputs.deps : List (Scan × List Col) → List Dep
  | [] => []
  | (s, _) :: is => s.deps ++ Inputs.deps is
def Scan.deps? : Option Scan → List Dep
  | none => []
  | some s => s.deps
/-- 意味: 走査の結果に関わる、走査の中の関数、`WITH` の名前、`TABLESAMPLE` の一覧。 -/
def Scan.deps : Scan → List Dep
  | .singleRow _ | .table .. | .recursiveRef _ => []
  | .filter _ i p => i.deps ++ p.deps
  | .project _ cs i => i.deps ++ Computed.deps cs
  | .join _ _ l r on _ => l.deps ++ (r.deps ++ Expr.deps? on)
  | .aggregate _ i ks as => i.deps ++ (Computed.deps ks ++ Aggs.deps as)
  | .grouping _ _ _ _ _ _ b => b.deps
  | .keyed _ _ b => b.deps
  | .analytic _ i gs => i.deps ++ Groups.deps gs
  | .setOp _ _ is => Inputs.deps is
  | .array _ i as _ _ on _ => Scan.deps? i ++ (Exprs.deps as ++ Expr.deps? on)
  | .withs _ es q => Entries.deps es ++ q.deps
  | .withRef _ n => [.name n]
  | .recursive _ b st => Inputs.deps b ++ Inputs.deps st
  | .tvf _ n _ _ _ as _ sig => .fn ⟨n, sig, false⟩ :: TvfArgs.deps as
  | .pivot _ i ks calls t vs _ => i.deps ++ (Computed.deps ks ++ (Calls.deps calls ++ (t.deps ++ Exprs.deps vs)))
  | .unpivot _ i _ _ _ _ ps _ => i.deps ++ Computed.deps ps
  | .sample _ i _ _ _ => .sample :: i.deps
  | .orderBy _ i _ | .limit _ i _ _ => i.deps
end

/-- 意味: 走査が、計算のたびに違う結果になりうること。`vol` は、同じ引数に違う値を返しうる関数。`V` は、そのような問い合わせに付いた `WITH` の名前。 -/
def Scan.varies (vol : Fn → Bool) (V : List String) (s : Scan) : Bool := s.deps.any fun
  | .fn f => vol f
  | .name n => V.contains n
  | .sample => true

/-! ## The table of the join -/

open Build

/-- 意味: `WITH` の名前 `n` を付けた項目 `s` を読む走査。 -/
def Scan.named (s : Scan) (n : String) : Scan := .withRef ⟨s.head.cols, false, []⟩ n

/-- 意味: 条件 `on` が、項目の列 `here` のほかに読む列。 -/
def condReads (here : List ColId) (on : Expr) : List (Col × Bool) := (on.around.filter (outside here)).eraseDups

/-- 意味: いまの行と条件 `on` に合う、項目 `b` の行の配列。項目は、評価のたびに計算する。 -/
def partnersOf (b : Scan) (n : String) (on : Expr) (v : Col) : Expr :=
  .subquery (.array v.type) "ARRAY" (condReads b.head.ids on) none
    (.project ⟨[v], false, []⟩ [(v, .makeStruct v.type (b.head.cols.map (.col · false)))]
      (.filter ⟨b.head.cols, false, []⟩ (b.named n) (on.inside b.head.ids)))

/-- 意味: 項目 `a` の行に、値が TRUE の列 `f` を足したもの。`a` に行が無ければ、NULL だけの 1 行。 -/
def drivers (a : Scan) (f : Col) : Scan :=
  .join ⟨a.head.cols ++ [f], false, []⟩ "LEFT" (.singleRow ⟨[], false, []⟩) (.project ⟨a.head.cols ++ [f], false, []⟩ [(f, yes)] a) none false

/-- 意味: `drivers` の、`a` の行である行についての条件 `on`。NULL だけの行では FALSE。 -/
def onThere (f : Col) (on : Expr) : Expr := ifE boolT (at_ f) on no

/-- 意味: 項目 `a` の行ごとに、項目 `b` を計算し直した結合。`keep` なら、相手の無い `a` の行も残す。 -/
def drivenScan (a b : Scan) (nb : String) (on : Expr) (keep : Bool) (f v : Col) : Scan :=
  .project ⟨a.head.cols ++ b.head.cols, false, []⟩ (b.head.cols.zipIdx.map fun k => (k.1, .getField k.1.type (.col v false) k.2))
    (.filter ⟨a.head.cols ++ [f] ++ [v], false, []⟩
      (.array ⟨a.head.cols ++ [f] ++ [v], false, []⟩ (some (drivers a f)) [partnersOf b nb (onThere f on) v] [v] none none keep) (at_ f))

/-- 意味: 使われている `WITH` の名前の、いちばん長いものの長さ。 -/
def longest : List Dep → Nat
  | [] => 0
  | .name n :: us => max n.length (longest us)
  | _ :: us => longest us

/-- 意味: 使われているどの名前よりも長い、`WITH` の名前。 -/
def longerName (us : List Dep) : String := String.ofList (List.replicate (longest us + 1) '#')

/-- 意味: 項目 `a` の行ごとに項目 `b` を計算し直す結合。`keep` なら、相手の無い `a` の行も残す。 -/
def againScan (h : Head) (a b : Scan) (on : Expr) (keep : Bool) : Scan :=
  let nb := longerName (a.deps ++ (b.deps ++ on.deps))
  let f : Col := ⟨freshId (a.head.cols ++ b.head.cols), "$again", "there", boolT⟩
  let v : Col := ⟨f.id + 1, "$again", "row", elementRow b.head.cols⟩
  .withs ⟨h.all, false, []⟩ [(nb, b)] (.project ⟨h.all, false, []⟩ [] (drivenScan a b nb on keep f v))

/-! ## What a query reads of the query around it -/

/-- 意味: 式が、外側の問い合わせの列を読むか。 -/
def Expr.looksOut (e : Expr) : Bool := e.around.any (·.2)

def Agg.looksOut : Agg → Bool
  | .mk _ _ as _ _ _ os n => as.any (·.looksOut) || os.any (·.correlated) || n.any (·.looksOut)

def Win.looksOut : Win → Bool
  | .mk _ _ as _ _ fr => as.any (·.looksOut) || fr.any fun | (_, .mk _ m, .mk _ n) => m.any (·.looksOut) || n.any (·.looksOut)

def WinGroup.looksOut : WinGroup → Bool
  | .mk ps os fs => ps.any (·.any (·.2)) || os.any (·.any (·.correlated)) || fs.any (·.2.looksOut)

def looksOutAll (cs : List (Col × Expr)) : Bool := cs.any (·.2.looksOut)

mutual
/-- 意味: 走査が、外側の問い合わせの列を読むか。 -/
def Scan.looksOut : Scan → Bool
  | .singleRow _ | .table .. | .withRef .. | .recursiveRef _ => false
  | .filter _ i p => i.looksOut || p.looksOut
  | .project _ cs i => i.looksOut || looksOutAll cs
  | .join _ _ l r on _ => l.looksOut || r.looksOut || on.any (·.looksOut)
  | .aggregate _ i ks as => i.looksOut || looksOutAll ks || as.any (·.2.looksOut)
  | .grouping _ _ _ _ _ _ b => b.looksOut
  | .keyed _ _ b => b.looksOut
  | .analytic _ i gs => i.looksOut || gs.any (·.looksOut)
  | .setOp _ _ is => Inputs.looksOut is
  | .array _ none as _ _ on _ => as.any (·.looksOut) || on.any (·.looksOut)
  | .array _ (some i) as _ _ on _ => i.looksOut || as.any (·.looksOut) || on.any (·.looksOut)
  | .withs _ es q => Entries.looksOut es || q.looksOut
  | .recursive _ b st => Inputs.looksOut b || Inputs.looksOut st
  | .tvf _ _ _ _ _ as _ _ => TvfArgs.looksOut as
  | .pivot _ i ks calls t vs _ => i.looksOut || looksOutAll ks || calls.any (·.looksOut) || t.looksOut || vs.any (·.looksOut)
  | .unpivot _ i _ _ _ _ ps _ => i.looksOut || looksOutAll ps
  | .sample _ i _ z _ => i.looksOut || z.looksOut
  | .orderBy _ i is => i.looksOut || is.any (·.correlated)
  | .limit _ i c d => i.looksOut || c.any (·.looksOut) || d.any (·.looksOut)
def Entries.looksOut : List (String × Scan) → Bool
  | [] => false
  | (_, s) :: es => s.looksOut || Entries.looksOut es
def Inputs.looksOut : List (Scan × List Col) → Bool
  | [] => false
  | (s, _) :: is => s.looksOut || Inputs.looksOut is
def TvfArgs.looksOut : List TvfArg → Bool
  | [] => false
  | .scalar e :: as => e.looksOut || TvfArgs.looksOut as
  | .relation s _ :: as => s.looksOut || TvfArgs.looksOut as
  | .model .. :: as => TvfArgs.looksOut as
end

/-- The query of a name of WITH reads nothing of a query around it (`Tree.Convert`); so an item `b` that does is not written so.

意味: `b` を `a` の行ごとに計算し直す形に書き直してよい結合。列を番号で見分けられ、条件と結果の列が 2 つの項目の列であり、`b` が外側の問い合わせの列を読まない。 -/
def againFits (h : Head) (a b : Scan) (on : Expr) : Bool :=
  !h.ordered && distinctIds (a.head.cols ++ b.head.cols) && distinctIds ((condReads b.head.ids on).map (·.1)) &&
    on.around.all (fun c => !c.2 && (a.head.ids ++ b.head.ids).contains c.1.id) && !b.looksOut && h.ids.all (a.head.ids ++ b.head.ids).contains

end Flowtract.GoogleSql.Tree
