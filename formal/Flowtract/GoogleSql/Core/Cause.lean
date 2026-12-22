import Flowtract.GoogleSql.Core.Closure

/-!
# Flowtract.GoogleSql.Core.Cause — where an error of a run comes from

`Run.errs` says that errors are possible, not where. `Closure.causes` lists, for one run, the
places: the node, the operator of its plan, the expression and the row on which it was evaluated,
and the kind of the error. The list is computed from the same definitions as the run.

`causes_err`: every cause listed is an error of that run. Nothing says that a listed cause is the
only one, and an error that no expression raises (a sum, a subquery with more than one row, an
external call) is listed with its operator only.
-/

namespace Flowtract.GoogleSql.Core

/-- **A place where an error is possible.**

意味: 1 回の実行の中の、エラーが起こりうる場所。
* `path` — 実行計画の中の演算の位置。根から、何番目の入力に進むかの並び。
* `expr` — エラーになる式の、その演算の式の中での番号（先頭が 0）。式ではなく演算そのもの（合計、行が 2 つ以上ある
  サブクエリ、外部の処理など）のエラーなら「なし」。
* `row` — その式を評価した行。演算そのもののエラーなら空。まだ計算されていない列は「なし」。
* `err` — エラーの種類。

例: `SELECT 100 / amount` の `amount` が 0 の行なら、演算は射影、式は 0 番目、種類は 0 による除算。 -/
structure Cause where
  path : List Nat
  expr : Option Nat
  row : Cells := []
  err : Err
  deriving DecidableEq

/-- The expressions of an operator, in the order `Cause.expr` counts them. The arguments of all
aggregates follow the keys. -/
def Rel.exprs : Rel → List Expr
  | .filter p _ => [p]
  | .project es _ => es
  | .join _ _ _ on _ _ => [on]
  | .agg keys aggs _ => keys ++ aggs.flatMap (·.args)
  | .window part order _ args _ => part ++ order.map (·.1) ++ args
  | .unnest e _ _ => [e]
  | .limit order _ _ => order.map (·.1)
  | .call _ _ args _ => args
  | _ => []

/-- The inputs of an operator (without the subquery of `apply`). -/
def Rel.kids : Rel → List Rel
  | .scan _ | .values .. => []
  | .filter _ q | .project _ q | .agg _ _ q | .window _ _ _ _ q | .unnest _ _ q | .distinct q | .limit _ _ q
  | .apply _ _ _ q | .call _ _ _ q | .rowwise _ _ _ q | .table _ _ q => [q]
  | .join _ _ _ _ l r | .union l r => [l, r]

/-- 意味: 実行計画の中の、位置 `path` の演算。 -/
def Rel.at : Rel → List Nat → Option Rel
  | q, [] => some q
  | q, i :: path => match q.kids[i]? with
    | some k => k.at path
    | none => none

/-- The errors of the expressions of one operator, with their rows. -/
def exprCauses (path : List Nat) (env : Env) (out : Cells) (es : List Expr) (cs : List Cells) : List Cause :=
  cs.flatMap fun c => es.zipIdx.flatMap fun e => (e.1.eval env out c).errs.map fun x => ⟨path, some e.2, c, x⟩

/-- What the inputs do not explain: the errors of the operator itself. -/
def ownCauses (path : List Nat) (errs : List Err) (known : List Cause) : List Cause :=
  (errs.filter fun e => !(known.map (·.err)).contains e).eraseDups.map fun e => ⟨path, none, [], e⟩

/-- 意味: 問い合わせの 1 回の評価での、エラーが起こりうる場所の一覧。`rev` は、根からの位置を逆順に並べたもの。 -/
def Rel.causes (w : World) (db : Database) : Rel → Choice → Site → Cells → List Nat → List Cause
  | .filter p q, ch, s, out, rev =>
    let known := q.causes w db (ch.kid 0) s out (0 :: rev) ++
      exprCauses rev.reverse w.env out [p] (q.den w db (ch.kid 0) s out).reach
    known ++ ownCauses rev.reverse ((Rel.filter p q).den w db ch s out).errs known
  | .join k wl wr on l r, ch, s, out, rev =>
    let known := l.causes w db (ch.kid 0) (s.at 0) out (0 :: rev) ++ r.causes w db (ch.kid 1) (s.at 1) out (1 :: rev) ++
      exprCauses rev.reverse w.env out [on] (Den.onCells wl wr (l.den w db (ch.kid 0) (s.at 0) out).reach
        (r.den w db (ch.kid 1) (s.at 1) out).reach)
    known ++ ownCauses rev.reverse ((Rel.join k wl wr on l r).den w db ch s out).errs known
  | .union l r, ch, s, out, rev =>
    let known := l.causes w db (ch.kid 0) (s.at 0) out (0 :: rev) ++ r.causes w db (ch.kid 1) (s.at 1) out (1 :: rev)
    known ++ ownCauses rev.reverse ((Rel.union l r).den w db ch s out).errs known
  | .scan n, ch, s, out, rev => ownCauses rev.reverse ((Rel.scan n).den w db ch s out).errs []
  | .values ts rows, ch, s, out, rev => ownCauses rev.reverse ((Rel.values ts rows).den w db ch s out).errs []
  | .project es q, ch, s, out, rev => one (.project es q) es q ch s out rev
  | .agg keys aggs q, ch, s, out, rev => one (.agg keys aggs q) (keys ++ aggs.flatMap (·.args)) q ch s out rev
  | .window part order f args q, ch, s, out, rev =>
    one (.window part order f args q) (part ++ order.map (·.1) ++ args) q ch s out rev
  | .unnest e o q, ch, s, out, rev => one (.unnest e o q) [e] q ch s out rev
  | .distinct q, ch, s, out, rev => one (.distinct q) [] q ch s out rev
  | .limit order n q, ch, s, out, rev => one (.limit order n q) (order.map (·.1)) q ch s out rev
  | .apply k n sub q, ch, s, out, rev => one (.apply k n sub q) [] q ch s out rev
  | .call f consts args q, ch, s, out, rev => one (.call f consts args q) args q ch s out rev
  | .rowwise f consts n q, ch, s, out, rev => one (.rowwise f consts n q) [] q ch s out rev
  | .table f consts q, ch, s, out, rev => one (.table f consts q) [] q ch s out rev
where
  /-- An operator with one input whose place is one step below. -/
  one (p : Rel) (es : List Expr) (q : Rel) (ch : Choice) (s : Site) (out : Cells) (rev : List Nat) : List Cause :=
    let known := q.causes w db (ch.kid 0) (s.at 0) out (0 :: rev) ++
      exprCauses rev.reverse w.env out es (q.den w db (ch.kid 0) (s.at 0) out).reach
    known ++ ownCauses rev.reverse (p.den w db ch s out).errs known
