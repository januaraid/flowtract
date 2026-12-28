import Flowtract.GoogleSql.Tree.ArrayOn
import Flowtract.GoogleSql.Tree.Build

/-!
# Flowtract.GoogleSql.Tree.Again — a join with an item that may be computed again

"A non-correlated, volatile subquery may be re-evaluated once per row, depending on your query plan" (page "Subqueries", "Evaluation rules for subqueries"). The
rows are those of the item it is joined with. So where an item of FROM may give another result at every evaluation, one row of it may have other values
beside every partner, and may be there for one partner and not for another. Within one row of the join every reading comes from one evaluation.

`Tree.Sem` evaluates each item of a join once. For a join with such an item the pass below adds the table of the same join written so that the item is computed
for each row of the other one:

  `a LEFT JOIN b ON p`  as  `a LEFT JOIN UNNEST(ARRAY(SELECT AS STRUCT * FROM b WHERE p)) AS row`

and, where the rows of `b` without a partner are kept, the rows of a further evaluation of `b` for which `a` has no row. Both items are named with WITH, because every
reference to such a name is an evaluation of its own. `Tree.AgainMean` shows that nothing the page permits is lost.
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

/-- 意味: 項目 `a` の行ごとに、項目 `b` を計算し直した結合。`keep` なら、相手の無い `a` の行も残す。 -/
def drivenScan (a : Scan) (na : String) (b : Scan) (nb : String) (on : Expr) (keep : Bool) (v : Col) : Scan :=
  .project ⟨a.head.cols ++ b.head.cols, false, []⟩ (b.head.cols.zipIdx.map fun k => (k.1, .getField k.1.type (.col v false) k.2))
    (.array ⟨a.head.cols ++ [v], false, []⟩ (some (a.named na)) [partnersOf b nb on v] [v] none none keep)

/-- 意味: 項目 `b` の行のうち、項目 `a` に相手の無いもの。`a` の列は NULL。`a` は、行ごとに計算する。 -/
def lonelyScan (a : Scan) (na : String) (b : Scan) (nb : String) (on : Expr) (f : Col) : Scan :=
  .project ⟨a.head.cols ++ b.head.cols, false, []⟩ (a.head.cols.map fun k => (k, nullOf k))
    (.filter ⟨b.head.cols ++ [f], false, []⟩
      (.project ⟨b.head.cols ++ [f], false, []⟩ [(f, .subquery boolT "EXISTS" (condReads a.head.ids on) none
        (.filter ⟨a.head.cols, false, []⟩ (a.named na) (on.inside a.head.ids)))] (b.named nb))
      (ifE boolT (at_ f) no yes))

/-- 意味: 項目 `b` を計算し、行は渡さない走査。相手の行が 1 つも無くても項目は計算されうるので、そのエラーを残すためにある。 -/
def idleScan (a : Scan) (b : Scan) (nb : String) : Scan :=
  .project ⟨a.head.cols ++ b.head.cols, false, []⟩ (a.head.cols.map fun k => (k, nullOf k)) (.filter ⟨b.head.cols, false, []⟩ (b.named nb) no)

/-- 意味: 使われている `WITH` の名前の、いちばん長いものの長さ。 -/
def longest : List Dep → Nat
  | [] => 0
  | .name n :: us => max n.length (longest us)
  | _ :: us => longest us

/-- 意味: 使われているどの名前よりも長い、`WITH` の名前。 -/
def longerName (us : List Dep) : String := String.ofList (List.replicate (longest us + 1) '#')

/-- 意味: 項目 `a` の行ごとに項目 `b` を計算し直す結合。`keepA` と `keepB` は、相手の無い行を残すかどうか。 -/
def againScan (h : Head) (a b : Scan) (on : Expr) (keepA keepB : Bool) : Scan :=
  let na := longerName (a.deps ++ (b.deps ++ on.deps))
  let nb := na ++ "#"
  let v : Col := ⟨freshId (a.head.cols ++ b.head.cols ++ h.all ++ on.around.map (·.1)), "$again", "row", elementRow b.head.cols⟩
  let f : Col := ⟨v.id, "$again", "partner", boolT⟩
  let all : List Col := a.head.cols ++ b.head.cols
  .withs ⟨h.all, false, []⟩ [(na, a), (nb, b)] (.project ⟨h.all, false, []⟩ []
    (.setOp ⟨all, false, []⟩ "UNION_ALL" [(drivenScan a na b nb on keepA v, all), (if keepB then lonelyScan a na b nb on f else idleScan a b nb, all)]))

/-- 意味: 書き直してよい結合。列を番号で見分けられ、条件と結果の列が、2 つの項目の列である。 -/
def againFits (h : Head) (a b : Scan) (on : Expr) : Bool :=
  !h.ordered && distinctIds (a.head.cols ++ b.head.cols) &&
    distinctIds ((condReads b.head.ids on).map (·.1)) && distinctIds ((condReads a.head.ids on).map (·.1)) &&
    on.around.all (fun c => c.2 || (a.head.ids ++ b.head.ids).contains c.1.id) &&
    h.ids.all (a.head.ids ++ b.head.ids).contains

end Flowtract.GoogleSql.Tree
