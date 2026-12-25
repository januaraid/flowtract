import Flowtract.Translate

/-!
# Flowtract.Assess.Rests — what the result about a target that converts rests on

"Within the range" says that a table converts. What can then be proved for it can still rest on
something outside: on external contracts, on the premises Flowtract generates about the capacity of the
execution environment, on failures that the model permits although the SQL seems to avoid them, on the columns of a table that is
there before the run, on the default time zone, and on facts about single statements. All of these are taken
from the conversion of this very target (`Translate.Delivered`), so that they are what `translate` and `verify` state.
-/

namespace Flowtract.GoogleSql.Tree

/-! ## Where a condition does not protect

`IF`, `CASE`, `COALESCE`, `IFNULL`, `AND` and `OR` do not protect a subquery or an external call inside: the
conversion computes it below, before the expression (`Hoist`). -/

/-- 意味: 式の前に計算しておくものが、失敗しうるか。行ごとに新しい値を返す関数（RAND、GENERATE_UUID）は失敗しない。 -/
def Hoist.canFail : Hoist → Bool
  | .fresh _ => false
  | _ => true

mutual
/-- 意味: 式の変換が、式の前に計算しておくもののうち、失敗しうるもの（副問い合わせと、契約のある関数の呼び出し）を持つか。 -/
def Expr.hoists (D : Decls) : Expr → Bool
  | .lit .. | .col .. => false
  | .makeStruct _ as => Exprs.hoists D as
  | .call f _ as => Exprs.hoists D as || f.name ∉ lazyNames && (scalarCallee D f).isSome
  | .cast _ a _ | .getField _ a _ => a.hoists D
  | .subquery .. => true
  | .withExpr _ _ _ b => b.hoists D
def Exprs.hoists (D : Decls) : List Expr → Bool
  | [] => false
  | a :: as => (partOf a).isNone && a.hoists D || Exprs.hoists D as
end

mutual
/-- 題名: 式の前に計算しておく、失敗しうるものがあるかどうかは、変換の結果と一致する

**`Expr.hoists` is what the conversion does.**

変数:
* `D`、`W`、`o`、`cur` — 変換の文脈（宣言、WITH の名前、外側の行、いまの行の列）
* `a` — 式
* `x` — 変換の結果。式と、その前に計算しておくもの -/
theorem Expr.hoists_conv (D : Decls) (W : Withs) (o : Outer) (cur : Slots) : ∀ (a : Expr) {x : Core.Expr × List Hoist},
    a.conv D W o cur = .ok x → a.hoists D = x.2.any (·.canFail)
  | .lit .., _, h => by
    simp only [Expr.conv, bind, Except.bind] at h
    repeat' split at h
    all_goals first | (cases h; done) | (cases h; rfl)
  | .col .., _, h => by
    simp only [Expr.conv, bind, Except.bind] at h
    split at h <;> cases h
    rfl
  | .makeStruct _ as, _, h => by
    simp only [Expr.conv, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i hy
      have := Exprs.hoists_conv D W o cur as hy
      repeat' split at h
      all_goals first | (cases h; done) | (cases h; exact this)
  | .cast _ a _, _, h => by
    simp only [Expr.conv, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i hy
      have := Expr.hoists_conv D W o cur a hy
      repeat' split at h
      all_goals first | (cases h; done) | (cases h; exact this)
  | .getField _ a _, _, h => by
    simp only [Expr.conv, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i hy
      have := Expr.hoists_conv D W o cur a hy
      cases h
      exact this
  | .withExpr _ _ _ b, _, h => by simp only [Expr.conv] at h; exact Expr.hoists_conv D W o cur b h
  | .subquery _ kind _ i s, _, h => by
    show true = _
    unfold Expr.conv at h
    simp only [bind, Except.bind] at h
    repeat' split at h
    all_goals first | (cases h; done) | contradiction | (cases h; simp [Hoist.canFail])
  | .call f t as, _, h => by
    simp only [Expr.conv, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i y hy
      have := Exprs.hoists_conv D W o cur as hy
      obtain ⟨es, hs⟩ := y
      split at h
      · cases h
      · by_cases hl : f.name ∈ lazyNames
        · simp only [hl, ite_true] at h
          repeat' split at h
          all_goals first | (cases h; done) | (cases h; simp [Expr.hoists, hl, this])
        · simp only [hl, ite_false] at h
          split at h
          · rename_i c hc
            repeat' split at h
            all_goals first | (cases h; done) | (cases h; simp [Expr.hoists, hl, hc, Hoist.canFail])
          · rename_i hc
            repeat' split at h
            all_goals first | (cases h; done) | (cases h; simp [Expr.hoists, hl, hc, this, Hoist.canFail])
theorem Exprs.hoists_conv (D : Decls) (W : Withs) (o : Outer) (cur : Slots) : ∀ (as : List Expr) {x : List Core.Expr × List Hoist},
    Exprs.conv D W o cur as = .ok x → Exprs.hoists D as = x.2.any (·.canFail)
  | [], _, h => by cases h; rfl
  | a :: as, _, h => by
    unfold Exprs.conv at h
    split at h
    · rename_i hp
      have := Exprs.hoists_conv D W o cur as h
      simp [Exprs.hoists, Option.isNone_eq_false_iff.2 hp, this]
    · rename_i hp
      simp only [bind, Except.bind] at h
      split at h
      · cases h
      · rename_i hy
        have h1 := Expr.hoists_conv D W o cur a hy
        split at h
        · cases h
        · rename_i hz
          have h2 := Exprs.hoists_conv D W o _ as hz
          cases h
          have hp : (partOf a).isNone = true := by simpa using hp
          simp only [Exprs.hoists, hp, h1, h2, Bool.true_and]
          exact List.any_append.symm
end

mutual
/-- 意味: 式の中に、`IF`・`CASE`・`COALESCE`・`IFNULL`・`AND`・`OR` の 2 番目以降の部分で、その条件に守られずに計算されるものがあるか。1 番目の
部分は、どのみち計算されるので、数えない。 -/
def Expr.unprotected (D : Decls) : Expr → Bool
  | .lit .. | .col .. => false
  | .call f _ as => f.name ∈ lazyNames && Exprs.hoists D (as.drop 1) || Exprs.unprotected D as
  | .makeStruct _ as => Exprs.unprotected D as
  | .cast _ a _ | .getField _ a _ => a.unprotected D
  | .withExpr _ _ _ b => b.unprotected D
  | .subquery _ _ _ none s => s.unprotected D
  | .subquery _ _ _ (some a) s => a.unprotected D || s.unprotected D
def Exprs.unprotected (D : Decls) : List Expr → Bool
  | [] => false
  | a :: as => a.unprotected D || Exprs.unprotected D as
def Expr.unprotected? (D : Decls) : Option Expr → Bool
  | none => false
  | some a => a.unprotected D
def Computed.unprotected (D : Decls) : List (Col × Expr) → Bool
  | [] => false
  | (_, a) :: as => a.unprotected D || Computed.unprotected D as
def Aggs.unprotected (D : Decls) : List (Col × Agg) → Bool
  | [] => false
  | (_, .mk _ _ as _ _ _ _ _) :: rest => Exprs.unprotected D as || Aggs.unprotected D rest
def Wins.unprotected (D : Decls) : List (Col × Win) → Bool
  | [] => false
  | (_, .mk _ _ as _ _ _) :: rest => Exprs.unprotected D as || Wins.unprotected D rest
def Groups.unprotected (D : Decls) : List WinGroup → Bool
  | [] => false
  | .mk _ _ fs :: rest => Wins.unprotected D fs || Groups.unprotected D rest
def Args.unprotected (D : Decls) : List TvfArg → Bool
  | [] => false
  | .scalar a :: rest => a.unprotected D || Args.unprotected D rest
  | .relation s _ :: rest => s.unprotected D || Args.unprotected D rest
  | .model .. :: rest => Args.unprotected D rest
def Entries.unprotected (D : Decls) : List (String × Scan) → Bool
  | [] => false
  | (_, s) :: rest => s.unprotected D || Entries.unprotected D rest
def Inputs.unprotected (D : Decls) : List (Scan × List Col) → Bool
  | [] => false
  | (s, _) :: rest => s.unprotected D || Inputs.unprotected D rest
def Scan.unprotected? (D : Decls) : Option Scan → Bool
  | none => false
  | some s => s.unprotected D
/-- 意味: 走査の中に、そのような式があるか。 -/
def Scan.unprotected (D : Decls) : Scan → Bool
  | .singleRow _ | .table .. | .withRef .. | .recursiveRef _ => false
  | .filter _ i p => i.unprotected D || p.unprotected D
  | .project _ cs i => Computed.unprotected D cs || i.unprotected D
  | .join _ _ l r on _ => l.unprotected D || r.unprotected D || Expr.unprotected? D on
  | .aggregate _ i ks as => i.unprotected D || Computed.unprotected D ks || Aggs.unprotected D as
  | .analytic _ i gs => i.unprotected D || Groups.unprotected D gs
  | .setOp _ _ is => Inputs.unprotected D is
  | .recursive _ b st => Inputs.unprotected D b || Inputs.unprotected D st
  | .array _ i as _ _ on _ => Scan.unprotected? D i || Exprs.unprotected D as || Expr.unprotected? D on
  | .grouping _ _ _ _ _ _ b | .keyed _ _ b => b.unprotected D
  | .pivot _ i .. | .unpivot _ i .. | .sample _ i .. => i.unprotected D
  | .withs _ es q => Entries.unprotected D es || q.unprotected D
  | .tvf _ _ _ _ _ as _ _ => Args.unprotected D as
  | .orderBy _ i _ => i.unprotected D
  | .limit _ i c off => i.unprotected D || Expr.unprotected? D c || Expr.unprotected? D off
end

/-- 意味: ノードの、どれかの場合の、どれかの文についての同じ判定。 -/
def Stage.unprotected (D : Decls) : Stage → Bool
  | .single _ s | .cached s => of s
  | .script s _ => s.any (of ·.stmt)
  | .update c u r => (c ++ u ++ r.getD []).any (of ·.stmt)
where
  /-- As the conversion reads it: with the clauses that `Tree.Plain` writes anew. -/
  of (s : Stmt) : Bool := (s.plain D.externs).scan.unprotected D

end Flowtract.GoogleSql.Tree

namespace Flowtract.GoogleSql.Core

/-- 意味: 関数の結果が、引数のほかに `r` に依りうること（`BuiltinFn.varies`）。 -/
def Fn.variesBy (r : Rest) : Fn → Bool
  | .builtin f => f.varies.contains r
  | _ => false

/-- 意味: ノードの、どの場合の文も含めた、問い合わせの一覧。 -/
def Stage.queries : Stage → List Rel
  | .table q _ | .view q _ | .cached q _ => [q]
  | .script s _ => s.map (·.2.rel)
  | .update u => (u.create ++ u.update ++ u.refresh.getD []).map (·.2.rel)

/-- 意味: 結果が `r` に依りうる関数を呼ぶノード。 -/
def Stages.varying (es : Stages) (r : Rest) : List String := (es.filter fun x => x.2.queries.any (·.uses (Fn.variesBy r))).map (·.1)

end Flowtract.GoogleSql.Core

namespace Flowtract.Assess

open Flowtract.GoogleSql.Core (Callee SizeKind)

/-- What can be proved for a target that converts rests on this.

意味: 変換された対象について、証明が何に頼ることになるか。
* `contracts` — 閉包のどこかのノードが呼ぶ、契約のある相手。上流だけが呼ぶものも入る。
* `premises` — Flowtract が生成する、実行環境の容量についての前提の種類と、もとになったノード。
* `clock` — 現在の日付や時刻を使うノード。1 つでもあれば、実行の時点についての前提を Flowtract が生成する。
* `moment`、`session` — 値を定めきっていない関数の結果が、実行の時点（書式を指定した CAST が補う年と月）、実行する人（SESSION_USER）に依りうるノード。
* `unprotected` — `IF` などの条件が、副問い合わせか外部の呼び出しを守らない式を持つノード。モデルは、その失敗を許す。
* `laterRead` — 対象が、パイプラインのテーブルを読む論理ビューかマテリアライズドビューで、テーブルができた後に読むことを前提とするか（`Translate.readingTexts`）。
* `states` — 実行の前の内容を持ち越すテーブル。在るなら期待する列を持つことが、目標の前提になる（`Translate.Delivered.states`）。
* `statements` — 文について外で確かめることのあるノード（`Translate.Delivered.statementPremises`）。
* `zone` — 既定のタイムゾーンが UTC であることを前提とするか（`Tree.zonePremise`）。 -/
structure Rests where
  contracts : List Callee
  premises : List (SizeKind × List String)
  clock : List String
  moment : List String
  session : List String
  unprotected : List String
  laterRead : Bool
  states : List String
  statements : List String
  zone : Bool

/-- 意味: 変換の結果から取り出す。`cs` はプロジェクトの契約。 -/
def Rests.of (cs : List Translate.ContractDecl) (T : Translate.Delivered) : Rests :=
  { contracts := (T.nodes.flatMap (·.calls)).eraseDups
    premises := T.premises
    clock := T.clockNodes
    moment := T.stages.varying .moment
    session := T.stages.varying .session
    unprotected := (T.nodes.filter fun n => n.source.unprotected (Translate.treeDecls [] cs)).map (·.name)
    laterRead := Translate.readingTexts.any T.readingPremises.contains
    states := T.states.map (·.table)
    statements := (T.statementPremises.map (·.1)).eraseDups
    zone := T.readingPremises.contains GoogleSql.Tree.zonePremise }

theorem Rests.mem_contracts {cs : List Translate.ContractDecl} {T : Translate.Delivered} {f : Callee} :
    f ∈ (Rests.of cs T).contracts ↔ ∃ n ∈ T.nodes, f ∈ n.calls := by
  simp [Rests.of, List.mem_eraseDups, List.mem_flatMap]

/-- One thing the result about a target rests on. Closed: no constructor carries a text.

意味: 「範囲内」の対象に付ける印。外部契約に頼ること、Flowtract が生成する前提の種類、条件に守られない式があること、テーブルを読む論理ビューか
マテリアライズドビューであること、実行の前からあるテーブルの列、既定のタイムゾーン、文について外で確かめること。 -/
inductive Mark where
  | contract
  | size (k : SizeKind)
  | clock
  | moment
  | session
  | unprotected
  | laterRead
  | state
  | zone
  | statements
  deriving DecidableEq

namespace Mark

def all : List Mark := [.contract, .size .count, .size .rowNumber, .size .length, .clock, .moment, .session, .unprotected, .laterRead, .state, .zone, .statements]

theorem mem_all (m : Mark) : m ∈ all := by
  cases m with
  | size k => cases k <;> decide
  | _ => decide

/-- 意味: 印の名前。 -/
def name : Mark → String
  | .contract => "rests on an external contract"
  | .size .count => "premise added by Flowtract: COUNT within INT64"
  | .size .rowNumber => "premise added by Flowtract: ROW_NUMBER within INT64"
  | .size .length => "premise added by Flowtract: length of a string or an array within INT64"
  | .clock => "premise added by Flowtract: the current time is from 2000-01-01 on and before 2100-01-01 (UTC)"
  | .moment => "a cast with FORMAT may take the year or the month from the moment of the run"
  | .session => "a result depends on who runs the statement (SESSION_USER)"
  | .unprotected => "a condition that does not protect a subquery or an external call"
  | .laterRead => "a logical or materialized view that is read after its tables were built"
  | .state => "a table that is there before the run has the columns its SQL makes"
  | .zone => "the default time zone is UTC"
  | .statements => "something to confirm outside about single statements"

/-- 意味: 印の説明。どの診断にも同じ文を使う。 -/
def text : Mark → String
  | .contract =>
    "What is proved for the table holds only as far as the external processing it calls, itself or in a table upstream, behaves as the contract in the Lean project says. That it does is confirmed outside Flowtract."
  | .size k => Translate.sizeStatement k ++ " Flowtract adds this premise about the capacity of the execution environment by itself, and shows it in the goals and the report."
  | .clock => Translate.clockStatement ++ " Flowtract adds this premise about the moment of the run by itself, and shows it in the goals and the report. It says nothing about dates and times in the input data."
  | .moment =>
    "A cast of a text with FORMAT fills in the year, its upper digits or the month from the moment of the run where the text lacks them (CAST('03' AS DATE FORMAT 'DD')). The model permits a different value in every node and at a later reading, so nothing that needs the same value there can be proved. A format with a year of four digits and a month, for a text that begins with four digits, does not depend on the moment."
  | .session =>
    "SESSION_USER is the one who runs the statement. The model permits a different user in every node and at a later reading of a view, so nothing that needs the same user there can be proved."
  | .unprotected =>
    "A subquery or an external call inside IF, CASE, COALESCE, IFNULL, AND or OR is computed in the model whatever the condition says. Where it can fail, a proof of normal execution has to exclude that failure too, although the condition seems to avoid it."
  | .laterRead =>
    "The table is a logical view over tables of the project, or a materialized view. What is proved for it holds of a reading after one run built these tables, with the external input tables it reads itself unchanged since that run. Who reads it, when, and what an external function then answers may differ from the run. What it shows at other times is not part of the model. Of a materialized view that may answer with older rows it holds of the contents one answer rests on, which can be of different moments; that the rows are the latest is not verified."
  | .state =>
    "A table of the closure keeps its content between the runs (an incremental table, or an operation that makes its table with CREATE TABLE IF NOT EXISTS and writes it). If it is there before the run, the goals take as a premise that it has exactly the columns and types its own SQL makes. That the real table has them is confirmed outside Flowtract."
  | .zone =>
    "A statement of the closure uses, or may use, a TIMESTAMP or the current date or time without naming a time zone. The model computes in UTC there. That neither the project nor the organization sets another default time zone is confirmed outside Flowtract."
  | .statements =>
    "The conversion states something about single statements that is confirmed outside Flowtract, for example that a GRANT it passes over succeeds, or that a table that is there before the run has no stricter limits than the statements creating it write. flowtract translate lists the sentences (outsidePremises, kind statementSuccess)."

end Mark

/-- 意味: 頼るものから、印を決める。 -/
def Rests.marks (r : Rests) : List Mark :=
  Mark.all.filter fun
    | .contract => !r.contracts.isEmpty
    | .size k => r.premises.any (·.1 == k)
    | .clock => !r.clock.isEmpty
    | .moment => !r.moment.isEmpty
    | .session => !r.session.isEmpty
    | .unprotected => !r.unprotected.isEmpty
    | .laterRead => r.laterRead
    | .state => !r.states.isEmpty
    | .zone => r.zone
    | .statements => !r.statements.isEmpty

theorem Rests.contract_marked {r : Rests} {f : Callee} (h : f ∈ r.contracts) : .contract ∈ r.marks :=
  List.mem_filter.2 ⟨Mark.mem_all _, by cases hc : r.contracts with
    | nil => rw [hc] at h; cases h
    | cons => rfl⟩

theorem Rests.size_marked {r : Rests} {p : SizeKind × List String} (h : p ∈ r.premises) : .size p.1 ∈ r.marks :=
  List.mem_filter.2 ⟨Mark.mem_all _, List.any_eq_true.2 ⟨p, h, by simp⟩⟩

theorem Rests.clock_marked {cs : List Translate.ContractDecl} {T : Translate.Delivered} (h : T.clockNodes ≠ []) :
    .clock ∈ (Rests.of cs T).marks :=
  List.mem_filter.2 ⟨Mark.mem_all _, by simpa [Rests.of] using h⟩

/-- 題名: 実行の時点か実行する人に結果が依りうる関数を呼ぶノードがあれば、診断はその印を付ける

変数:
* `cs`、`T` — プロジェクトの契約と、変換の結果
* `x`、`q` — ノードと、その問い合わせの 1 つ -/
theorem Rests.varying_marked {cs : List Translate.ContractDecl} {T : Translate.Delivered} {x : String × GoogleSql.Core.Stage} {q : GoogleSql.Core.Rel}
    (hx : x ∈ T.stages) (hq : q ∈ x.2.queries) :
    (q.uses (GoogleSql.Core.Fn.variesBy .moment) = true → .moment ∈ (Rests.of cs T).marks) ∧
      (q.uses (GoogleSql.Core.Fn.variesBy .session) = true → .session ∈ (Rests.of cs T).marks) := by
  have key : ∀ r, q.uses (GoogleSql.Core.Fn.variesBy r) = true → (!(T.stages.varying r).isEmpty) = true := fun r h => by
    have hm : x.1 ∈ T.stages.varying r := List.mem_map_of_mem (List.mem_filter.2 ⟨hx, List.any_eq_true.2 ⟨q, hq, h⟩⟩)
    cases hc : T.stages.varying r with
    | nil => rw [hc] at hm; cases hm
    | cons => rfl
  exact ⟨fun h => List.mem_filter.2 ⟨Mark.mem_all _, key _ h⟩, fun h => List.mem_filter.2 ⟨Mark.mem_all _, key _ h⟩⟩

theorem Rests.unprotected_marked {cs : List Translate.ContractDecl} {T : Translate.Delivered} {n} (hn : n ∈ T.nodes)
    (h : n.source.unprotected (Translate.treeDecls [] cs) = true) : .unprotected ∈ (Rests.of cs T).marks := by
  have hm : n.name ∈ (Rests.of cs T).unprotected := List.mem_map_of_mem (List.mem_filter.2 ⟨hn, h⟩)
  refine List.mem_filter.2 ⟨Mark.mem_all _, ?_⟩
  cases hc : (Rests.of cs T).unprotected with
  | nil => rw [hc] at hm; cases hm
  | cons => simp

theorem Rests.laterRead_marked {cs : List Translate.ContractDecl} {T : Translate.Delivered} {p : String}
    (hp : p ∈ Translate.readingTexts) (h : p ∈ T.readingPremises) : .laterRead ∈ (Rests.of cs T).marks := by
  refine List.mem_filter.2 ⟨Mark.mem_all _, ?_⟩
  show Translate.readingTexts.any T.readingPremises.contains = true
  exact List.any_eq_true.2 ⟨p, hp, List.contains_iff_mem.2 h⟩

theorem Rests.zone_marked {cs : List Translate.ContractDecl} {T : Translate.Delivered}
    (h : GoogleSql.Tree.zonePremise ∈ T.readingPremises) : .zone ∈ (Rests.of cs T).marks := by
  refine List.mem_filter.2 ⟨Mark.mem_all _, ?_⟩
  show T.readingPremises.contains GoogleSql.Tree.zonePremise = true
  exact List.contains_iff_mem.2 h

theorem Rests.state_marked {cs : List Translate.ContractDecl} {T : Translate.Delivered} {x : Schema.Table}
    (h : x ∈ T.states) : .state ∈ (Rests.of cs T).marks := by
  refine List.mem_filter.2 ⟨Mark.mem_all _, ?_⟩
  show (!(T.states.map (·.table)).isEmpty) = true
  have hm : x.table ∈ T.states.map (·.table) := List.mem_map.2 ⟨x, h, rfl⟩
  cases hc : T.states.map (·.table) with
  | nil => rw [hc] at hm; cases hm
  | cons => rfl

theorem Rests.statements_marked {cs : List Translate.ContractDecl} {T : Translate.Delivered} {x : String × String}
    (h : x ∈ T.statementPremises) : .statements ∈ (Rests.of cs T).marks := by
  refine List.mem_filter.2 ⟨Mark.mem_all _, ?_⟩
  show (!((T.statementPremises.map (·.1)).eraseDups).isEmpty) = true
  have hm : x.1 ∈ (T.statementPremises.map (·.1)).eraseDups := List.mem_eraseDups.2 (List.mem_map.2 ⟨x, h, rfl⟩)
  cases hc : (T.statementPremises.map (·.1)).eraseDups with
  | nil => rw [hc] at hm; cases hm
  | cons => rfl

end Flowtract.Assess
