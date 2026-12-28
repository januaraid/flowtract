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

/-- 意味: 木が使うもの。関数、`WITH` の名前、`TABLESAMPLE`、書き直せなかった結合。 -/
inductive Dep where
  | fn (f : Fn)
  | name (n : String)
  | sample
  | fixed

/-- 意味: `Tree.AgainPass` が書いた走査の印。`.keyed` の先頭に付く。`fixed` は、書き直せなかった結合。 -/
def Head.marked (h : Head) (fixed : Bool) : Head := { h with notes := (if fixed then "$fixed" else "$again") :: h.notes }

/-- 意味: `Tree.AgainPass` が書いた走査か。 -/
def Head.isMarked (h : Head) : Bool := h.notes.head? = some "$again" || h.notes.head? = some "$fixed"

/-- 意味: 書き直せなかった結合か。 -/
def Head.isFixed (h : Head) : Bool := h.notes.head? = some "$fixed"

mutual
/-- 意味: 式の値に関わる、式の中の関数と `WITH` の名前の一覧。 -/
def Expr.uses : Expr → List Dep
  | .lit .. | .col .. => []
  | .call f _ as => .fn f :: Exprs.uses as
  | .cast _ a _ => a.uses
  | .makeStruct _ as => Exprs.uses as
  | .getField _ a _ => a.uses
  | .withExpr _ _ _ b => b.uses
  | .subquery _ _ _ none s => s.uses
  | .subquery _ _ _ (some a) s => a.uses ++ s.uses
def Exprs.uses : List Expr → List Dep
  | [] => []
  | a :: as => a.uses ++ Exprs.uses as
def Expr.uses? : Option Expr → List Dep
  | none => []
  | some a => a.uses
def Computed.uses : List (Col × Expr) → List Dep
  | [] => []
  | (_, a) :: as => a.uses ++ Computed.uses as
def Aggs.uses : List (Col × Agg) → List Dep
  | [] => []
  | (_, .mk f _ as _ _ _ _ _) :: rest => .fn f :: (Exprs.uses as ++ Aggs.uses rest)
def Calls.uses : List Agg → List Dep
  | [] => []
  | .mk f _ as _ _ _ _ _ :: rest => .fn f :: (Exprs.uses as ++ Calls.uses rest)
def Wins.uses : List (Col × Win) → List Dep
  | [] => []
  | (_, .mk f _ as _ _ _) :: rest => .fn f :: (Exprs.uses as ++ Wins.uses rest)
def Groups.uses : List WinGroup → List Dep
  | [] => []
  | .mk _ _ fs :: rest => Wins.uses fs ++ Groups.uses rest
def TvfArgs.uses : List TvfArg → List Dep
  | [] => []
  | .scalar e :: as => e.uses ++ TvfArgs.uses as
  | .relation s _ :: as => s.uses ++ TvfArgs.uses as
  | .model .. :: as => TvfArgs.uses as
def Entries.uses : List (String × Scan) → List Dep
  | [] => []
  | (_, s) :: es => s.uses ++ Entries.uses es
def Inputs.uses : List (Scan × List Col) → List Dep
  | [] => []
  | (s, _) :: is => s.uses ++ Inputs.uses is
def Scan.uses? : Option Scan → List Dep
  | none => []
  | some s => s.uses
/-- 意味: 走査の結果に関わる、走査の中の関数、`WITH` の名前、`TABLESAMPLE` の一覧。 -/
def Scan.uses : Scan → List Dep
  | .singleRow _ | .table .. | .recursiveRef _ => []
  | .filter _ i p => i.uses ++ p.uses
  | .project _ cs i => i.uses ++ Computed.uses cs
  | .join _ _ l r on _ => l.uses ++ (r.uses ++ Expr.uses? on)
  | .aggregate _ i ks as => i.uses ++ (Computed.uses ks ++ Aggs.uses as)
  | .grouping _ _ _ _ _ _ b => b.uses
  | .keyed h _ b => (if h.isFixed then [.fixed] else []) ++ b.uses
  | .analytic _ i gs => i.uses ++ Groups.uses gs
  | .setOp _ _ is => Inputs.uses is
  | .array _ i as _ _ on _ => Scan.uses? i ++ (Exprs.uses as ++ Expr.uses? on)
  | .withs _ es q => Entries.uses es ++ q.uses
  | .withRef _ n => [.name n]
  | .recursive _ b st => Inputs.uses b ++ Inputs.uses st
  | .tvf _ n _ _ _ as _ sig => .fn ⟨n, sig, false⟩ :: TvfArgs.uses as
  | .pivot _ i ks calls t vs _ => i.uses ++ (Computed.uses ks ++ (Calls.uses calls ++ (t.uses ++ Exprs.uses vs)))
  | .unpivot _ i _ _ _ _ ps _ => i.uses ++ Computed.uses ps
  | .sample _ i _ _ _ => .sample :: i.uses
  | .orderBy _ i _ | .limit _ i _ _ => i.uses
end

/-- 意味: 走査が、計算のたびに違う結果になりうること。`vol` は、同じ引数に違う値を返しうる関数。`V` は、そのような問い合わせに付いた `WITH` の名前。 -/
def Scan.varies (vol : Fn → Bool) (V : List String) (s : Scan) : Bool := s.uses.any fun
  | .fn f => vol f
  | .name n => V.contains n
  | .sample => true
  | .fixed => false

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
  let na := longerName (a.uses ++ (b.uses ++ on.uses))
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
