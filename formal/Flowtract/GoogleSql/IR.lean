import Flowtract.Core.Outcome
import Flowtract.GoogleSql.Registry

/-!
# Flowtract.GoogleSql.IR — IR and its own semantics

The IR is defined *independently* of the source AST: its own data types, its own type
checker and its own semantics, given as **inference rules** (the source semantics is a
recursive denotation). Nothing in this file refers to the source side; the connection is
the lowering theorem in `Flowtract.GoogleSql.Lowering`.

Shared with the source side, by design, is only the registry: the meaning of an entry is
defined once and used by both. What is defined twice and proved to agree is everything
around the calls: column access, how the results of the arguments reach the entry,
filtering, projection, failure of rows and its error kind, and typing.

Every IR node keeps its type information: a constant has its type, an application its
resolved signature. The IR cannot represent a call without a usable registry entry:
lowering rejects it (fail closed).
-/

namespace Flowtract.GoogleSql.IR

open Flowtract Flowtract.GoogleSql

/-- 意味: 中間表現（SQL を変換した後の検証用の表現）の式。列の参照、型つきの定数、関数の適用のいずれか。SQL の式とは別に定義されている。

例: SQL の式 `amount + 1` を変換して得られる、列の参照と定数 `1` への `+` の適用。 -/
inductive IExpr where
  | ref (i : Nat)
  | const (t : SqlType) (v : Value)
  | app (f : FnId) (safe : Bool) (sig : Signature) (args : List IExpr)

/-- Normalized single-block plan: scan, filter, project.

意味: 中間表現のクエリ（実行計画）。テーブルを読み、条件で絞り込み、式で列を計算する、という1段の形に正規化したもの。

例: `orders` を読み、`amount > 0` で絞り込み、`amount + 1` を出力する計画。 -/
structure Plan where
  table : String
  pred : IExpr
  proj : List IExpr

abbrev Database := String → Option Table

mutual
/-- 意味: 中間表現の式に対する型検査。スキーマと関数レジストリのもとで式の型を計算し、型が合わない場合や使用可能な関数の定義が無い場合は「型なし」とする。

例: 1列目が INT64 のスキーマで、1列目に `1` を足す式の型は INT64。 -/
def IExpr.typeOf (g : Registry) (s : Schema) : IExpr → Option SqlType
  | .ref i => s[i]?
  | .const t v => if Value.HasType v t then some t else none
  | .app f safe sig args =>
    match g.entry ⟨f, safe⟩ sig, IExpr.typesOf g s args with
    | some _, some ts => if ts = sig.params then some sig.ret else none
    | _, _ => none
def IExpr.typesOf (g : Registry) (s : Schema) : List IExpr → Option (List SqlType)
  | [] => some []
  | a :: as =>
    match a.typeOf g s, IExpr.typesOf g s as with
    | some t, some ts => some (t :: ts)
    | _, _ => none
end

mutual
/-- `IEval env r e res`: evaluating `e` on row `r` may give `res`. -/
inductive IEval (env : Env) (r : Row) : IExpr → Res → Prop where
  | ref {i : Nat} {v : Value} : r[i]? = some v → IEval env r (.ref i) (.ok v)
  | refMissing {i : Nat} : r[i]? = none → IEval env r (.ref i) (.error .unknownColumn)
  | const {t : SqlType} {v : Value} : IEval env r (.const t v) (.ok v)
  /-- Every argument has a result; the entry decides the result of the application. -/
  | app {f : FnId} {safe : Bool} {sig : Signature} {args : List IExpr} {rs : List Res}
      {res : Res} :
      IEvalAll env r args rs → env.reg.Apply env.ctx ⟨f, safe⟩ sig rs res →
      IEval env r (.app f safe sig args) res
/-- The expressions evaluate to the results, position by position. -/
inductive IEvalAll (env : Env) (r : Row) : List IExpr → List Res → Prop where
  | nil : IEvalAll env r [] []
  | cons {a : IExpr} {as : List IExpr} {x : Res} {xs : List Res} :
      IEval env r a x → IEvalAll env r as xs → IEvalAll env r (a :: as) (x :: xs)
end

/-- Result of one row: kept and projected, or dropped (predicate FALSE or NULL). -/
inductive RowOut (env : Env) (p : Plan) (r : Row) : Option Row → Prop where
  | keep {out : Row} : IEval env r p.pred (.ok (some (.bool true))) →
      IEvalAll env r p.proj (okAll out) → RowOut env p r (some out)
  | dropFalse : IEval env r p.pred (.ok (some (.bool false))) → RowOut env p r none
  | dropNull : IEval env r p.pred (.ok none) → RowOut env p r none

/-- The row may make the plan fail with error `e`. -/
inductive RowFail (env : Env) (p : Plan) (r : Row) (e : SqlError) : Prop where
  | pred : IEval env r p.pred (.error e) → RowFail env p r e
  | predNotBool {v : Value} : IEval env r p.pred (.ok v) → v.asBool = .error e → RowFail env p r e
  | proj {rs : List Res} : IEvalAll env r p.proj rs → .error e ∈ rs → RowFail env p r e

/-- The plan may fail with error kind `e`. -/
inductive Plan.Fails (env : Env) (p : Plan) (db : Database) : SqlError → Prop where
  | noTable : db p.table = none → Plan.Fails env p db .unknownTable
  | row {rows : Table} {r : Row} {e : SqlError} :
      db p.table = some rows → r ∈ rows → RowFail env p r e → Plan.Fails env p db e

/-- IR semantics as a relation of permitted outcomes.

意味: 中間表現のクエリの意味（変換後の側）。入力データベースごとに、許される実行結果（成功して得られるテーブル、または失敗）を定める。SQL の側の意味とは独立に定義されている。

例: 上の計画は、`orders` の行のうち条件が TRUE のものを計算し、任意の並び順で返して成功する。 -/
def irSem (env : Env) (p : Plan) : Semantics Database Table := fun db o =>
  (∃ rows xs t, db p.table = some rows ∧ Pointwise (RowOut env p) rows xs ∧ o = .success t ∧
      List.Perm (xs.filterMap id) t) ∨
  (o = .failure ∧ ∃ e, p.Fails env db e)

end Flowtract.GoogleSql.IR
