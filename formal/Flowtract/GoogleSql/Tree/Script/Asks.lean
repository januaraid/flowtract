import Flowtract.GoogleSql.Tree.Script.Variables

/-!
# Flowtract.GoogleSql.Tree.Script.Asks — a question about what a tree calls and reads

`Expr.Meets ask` and `Scan.Meets ask` say that everything a tree calls and reads, at any depth, satisfies `ask`. What follows from that is in `Script.ReferenceParts`.
-/

namespace Flowtract.GoogleSql.Tree

/-- **A question about the parts of a tree.**

意味: 式や文が使うもの 1 つ 1 つに求めること。

* `call` — 行ごとの関数の呼び出し。結果の型と引数の式とともに
* `cast` — 型変換。元の型、先の型、SAFE_CAST かどうか
* `agg` — 集約関数
* `win` — 窓関数。NULL の扱いの指定と、枠が書かれているか
* `tvf` — テーブル関数の呼び出し
* `table` — 読むテーブルの名前。再帰する問い合わせが読む自分自身は `Core.workName` -/
structure Asks where
  call : Fn → Ty → List Expr → Prop
  cast : Ty → Ty → Bool → Prop
  agg : Fn → Ty → Prop
  win : Fn → Ty → String → Bool → Prop
  tvf : String → Sig → List Kept → List TvfArg → Prop
  table : String → Prop

/-- The function PIVOT compares with (`Agg.whereSame`). -/
def sameFn : Fn := ⟨"GoogleSQL:$is_not_distinct_from", ⟨[], ⟨"", none, 0, none⟩, 0, none⟩, false⟩

mutual
/-- 意味: 式の中のどこで使っているものが、`ask` の求めることを満たすこと。 -/
def Expr.Meets (ask : Asks) : Expr → Prop
  | .lit .. | .col .. => True
  | .call f t as => ask.call f t as ∧ Exprs.Meets ask as
  | .makeStruct _ as => Exprs.Meets ask as
  | .cast t a s => ask.cast a.type t s ∧ a.Meets ask
  | .getField _ a _ => a.Meets ask
  | .withExpr _ _ _ b => b.Meets ask
  | .subquery _ _ _ i s => Expr.Meets? ask i ∧ s.Meets ask
def Exprs.Meets (ask : Asks) : List Expr → Prop
  | [] => True
  | a :: as => a.Meets ask ∧ Exprs.Meets ask as
def Expr.Meets? (ask : Asks) : Option Expr → Prop
  | none => True
  | some a => a.Meets ask
def Computed.Meets (ask : Asks) : List (Col × Expr) → Prop
  | [] => True
  | (_, a) :: as => a.Meets ask ∧ Computed.Meets ask as
def Agg.Meets (ask : Asks) : Agg → Prop
  | .mk f t as _ _ _ _ _ => ask.agg f t ∧ Exprs.Meets ask as
def Aggs.Meets (ask : Asks) : List (Col × Agg) → Prop
  | [] => True
  | (_, a) :: rest => a.Meets ask ∧ Aggs.Meets ask rest
def Calls.Meets (ask : Asks) : List Agg → Prop
  | [] => True
  | a :: rest => a.Meets ask ∧ Calls.Meets ask rest
def Win.Meets (ask : Asks) : Win → Prop
  | .mk f t as _ n fr => ask.win f t n fr.isSome ∧ Exprs.Meets ask as
def Wins.Meets (ask : Asks) : List (Col × Win) → Prop
  | [] => True
  | (_, w) :: rest => w.Meets ask ∧ Wins.Meets ask rest
def Groups.Meets (ask : Asks) : List WinGroup → Prop
  | [] => True
  | .mk _ _ fs :: rest => Wins.Meets ask fs ∧ Groups.Meets ask rest
def Args.Meets (ask : Asks) : List TvfArg → Prop
  | [] => True
  | .scalar a :: rest => a.Meets ask ∧ Args.Meets ask rest
  | .relation s _ :: rest => s.Meets ask ∧ Args.Meets ask rest
  | .model .. :: rest => Args.Meets ask rest
def Entries.Meets (ask : Asks) : List (String × Scan) → Prop
  | [] => True
  | (_, s) :: rest => s.Meets ask ∧ Entries.Meets ask rest
def Inputs.Meets (ask : Asks) : List (Scan × List Col) → Prop
  | [] => True
  | (s, _) :: rest => s.Meets ask ∧ Inputs.Meets ask rest
def Scan.Meets? (ask : Asks) : Option Scan → Prop
  | none => True
  | some s => s.Meets ask
/-- 意味: 走査の中のどこで使っているものが、`ask` の求めることを満たすこと。 -/
def Scan.Meets (ask : Asks) : Scan → Prop
  | .singleRow _ | .withRef .. => True
  | .table _ n _ _ => ask.table n
  | .recursiveRef _ => ask.table Core.workName
  | .filter _ i c => i.Meets ask ∧ c.Meets ask
  | .project _ cs i => Computed.Meets ask cs ∧ i.Meets ask
  | .join _ _ l r on _ => l.Meets ask ∧ r.Meets ask ∧ Expr.Meets? ask on
  | .aggregate _ i ks as => i.Meets ask ∧ Computed.Meets ask ks ∧ Aggs.Meets ask as
  | .analytic _ i gs => i.Meets ask ∧ Groups.Meets ask gs
  | .setOp _ _ is => Inputs.Meets ask is
  | .recursive _ b st => Inputs.Meets ask b ∧ Inputs.Meets ask st
  | .array _ i as _ _ on _ => Scan.Meets? ask i ∧ Exprs.Meets ask as ∧ Expr.Meets? ask on
  | .grouping _ _ _ _ _ _ b | .keyed _ _ b => b.Meets ask
  | .pivot _ i ks calls t vs _ => (∀ v ∈ vs, ask.call sameFn (.simple "BOOL") [t, v]) ∧ i.Meets ask ∧ Computed.Meets ask ks ∧ Calls.Meets ask calls ∧ t.Meets ask ∧ Exprs.Meets ask vs
  | .unpivot _ i _ _ _ _ ps _ => i.Meets ask ∧ Computed.Meets ask ps
  | .sample _ i .. => i.Meets ask
  | .withs _ es q => Entries.Meets ask es ∧ q.Meets ask
  | .tvf _ n _ rs _ as _ sig => ask.tvf n sig rs as ∧ Args.Meets ask as
  | .orderBy _ i _ => i.Meets ask
  | .limit _ i _ _ => i.Meets ask
end

/-- **The functions BigQuery finds without looking outside the script.** They are recognised by the name the analyzer gives a built-in function, by their meaning here, and by the definitions made so far.

意味: 呼ぶ関数が、どれも、組み込みのものか、`F` にあるスクリプトの関数で、テーブル関数を呼ばず、テーブルを読まないこと。 -/
def Asks.known (F : List (String × FunDef)) : Asks where
  call f _ _ := Known f
  cast _ _ _ := True
  agg f _ := Known f
  win f _ _ _ := Known f
  tvf _ _ _ _ := False
  table _ := True
where
  Known (f : Fn) : Prop := "GoogleSQL:".toList.isPrefixOf f.name.toList = true ∨ hasMeaning f.name = true ∨ (definition F f).isSome = true

end Flowtract.GoogleSql.Tree
