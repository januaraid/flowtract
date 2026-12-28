import Flowtract.GoogleSql.Tree.Script.Syntax
import Flowtract.GoogleSql.Tree.Script.Translate

/-!
# Flowtract.GoogleSql.Tree.Script.CopyForm — the statements written in place of copy jobs, as they are read

For `copy_partitions` Flowtract writes one job of SQL where dbt sends a copy job per partition (`Adapter.DbtUpdate.jobs`): the list of the partitions of the
intermediate table, a check that none of its rows is without a partition, and a MERGE that replaces the partitions of the list. The text is Flowtract's own, and so
is the reading of the answer. `copyForm?` looks at what was read: it gives the partitions only for statements of exactly this form, and `Translate.Script.copiesAlike`
refuses everything else. What the form means is proved in `Flowtract.Translate.CopyRows`.
-/

namespace Flowtract.GoogleSql.Tree

/-- **What the statements say of the partitions.**

意味: 分割を置き換える文の並びから読んだ、分割の一覧の作り方。

* `source` — 中間テーブルの名前。例: `p.d.t__dbt_tmp`
* `at` — 中間テーブルから読む列の、テーブルの中での位置
* `place` — 分割の列の、読む列の中での位置（先頭が 0）。対象のテーブルでも同じ位置である
* `cut` — 列の値を分割の値にする関数。例: `TIMESTAMP_TRUNC(…, DAY)` -/
structure CopyKey where
  source : String
  «at» : List Nat
  place : Nat
  cut : Core.TimeFn
  deriving DecidableEq

section
variable (env : Env)

/-- What a call of a built-in function that needs all its arguments means, by the function table; none for the functions with an evaluation of their own and for one
that a declared contract answers. -/
def plainOp? (f : Fn) (parts : List Int) (t : Ty) (n : Nat) : Option Op :=
  if f.name ∈ lazyNames ∨ (freshOf f.name).isSome ∨ env.outside f.name f.sig then none else calledFor f parts t.sql? n

/-- 意味: 式 `e` が、列 1 つの値を、分割の値にする式（日付への切り捨てか `DATE`）なら、その関数と列。 -/
def cutOf? : Expr → Option (Core.TimeFn × Col)
  | .call f t (.col c false :: us) =>
    if us.all fun u => (partOf u).isSome then
      match plainOp? env f (us.filterMap partOf) t 1 with
      | some (.fn (.lib (.time (.trunc p)))) => some (.trunc p, c)
      | some (.fn (.lib (.time .dateOf))) => some (.dateOf, c)
      | _ => none
    else none
  | _ => none

/-- 意味: 走査の列の並び `h`（テーブルの位置 `is` の列）の中での、列 `c` の位置。列の番号に重なりがあれば「なし」。 -/
def keyPlace (h : Head) (is : List Nat) (c : Col) : Option Nat :=
  if h.ids.Nodup ∧ h.ids.length = (h.at is).length then h.ids.findIdx? (· = c.id) else none

/-- 意味: 式 `f(e)` の `f` が、関数の表の `op` であること。 -/
def isOp (f : Fn) (t : Ty) (n : Nat) (op : Op) : Bool := decide (plainOp? env f [] t n = some op)

/-- 意味: 型が STRUCT であること。 -/
def isStruct (t : Ty) : Bool := match t.sql? with
  | some (.struct _) => true
  | _ => false

/-- 意味: `SET` の値の問い合わせ `q` が、中間テーブルの行の分割を、NULL を除いて 1 つずつ集めた ARRAY を、1 つの項目の STRUCT に入れたものなら、その集め方。 -/
def copyList? (q : Stmt) : Option CopyKey := match q with
  | ⟨[(_, c8)], .project _ [(d8, .call ifF _ [.call nullF nullT [.col a false], .lit _ .null _ _, .makeStruct _ [.col b false]])]
      (.project _ [(d7, .getField _ (.col e false) i)]
        (.project _ [(d6, .subquery _ kind [] none
          (.project h5 [(d5, .makeStruct _ [.col g false])]
            (.project _ [] (.aggregate _ (.table ht src _ is) [] [(d4, .mk af at' [p] true nulls none [] none)]))))]
          (.singleRow _))), _⟩ =>
    if ifF.name = "GoogleSQL:if" ∧ isOp env nullF nullT 1 (.fn .isNull) = true ∧ kind = "SCALAR" ∧ nulls = "IGNORE_NULLS" ∧ env.outside af.name af.sig = false ∧ i = 0 ∧
        at'.sql?.bind (aggOf af.name) = some .arrayAgg ∧ isStruct c8.type = true ∧ h5.ids = [d5.id] ∧ c8.id = d8.id ∧ a.id = d7.id ∧ b.id = d7.id ∧ e.id = d6.id ∧ g.id = d4.id then
      match cutOf? env p with
      | some (cut, c) => (keyPlace ht is c).map fun k => ⟨src, ht.at is, k, cut⟩
      | none => none
    else none
  | _ => none

/-- 意味: `ASSERT` の問い合わせ `q` が、中間テーブルに、分割の列が NULL の行が無いこと（ほかの条件が加わってもよい）なら、読むテーブルと、読む列の位置と、その列の位置。 -/
def copyChecked? (q : Stmt) : Option (String × List Nat × Nat) := match q with
  | ⟨[(_, c0)], .project _ [(d0, .call notF notT [.subquery _ kind [] none (.project _ _ (.filter _ (.table ht src _ is)
      (.call orF _ [.call nullF nullT [.col c false], _])))])] (.singleRow _), _⟩ =>
    if isOp env notF notT 1 (.fn .not) = true ∧ kind = "EXISTS" ∧ orF.name = "GoogleSQL:$or" ∧ isOp env nullF nullT 1 (.fn .isNull) = true ∧ c0.id = d0.id then
      (keyPlace ht is c).map fun k => (src, ht.at is, k)
    else none
  | _ => none

/-- 意味: 式が、いまの行の列をそのまま読むだけなら、その列の番号。 -/
def colOf? : Expr → Option ColId
  | .col c false => some c.id
  | _ => none

/-- 意味: テーブル `t` を変える文が、次の形の MERGE なら、その分割の一覧の変数のテーブルと、分割の置き換え方。

`ON FALSE`。ソースは、中間テーブルの列を、テーブルの列の順に並べたもの。句は 2 つだけで、対応するソースの行が無いテーブルの行のうち、分割が変数の一覧にあるものを消す句と、ソースの行をすべて、そのまま加える句。 -/
def copyMerge? (t : Target) (d : Dml) : Option (String × CopyKey) := match d with
  | .merge (.project hs [] (.table hb src _ is)) (.lit _ (.bool false) _ _)
      [⟨.target, .call inF inT [p, .getField _ (.subquery _ kind [] none (.table hv v _ [z])) i], none⟩, ⟨.source, .lit bt (.bool true) false w, some es⟩] =>
    if isOp env inF inT 2 (.fn (.lib (.arr .inArray))) = true ∧ kind = "SCALAR" ∧ hv.at [z] = [0] ∧ i = 0 ∧ bt = .simple "BOOL" ∧ w = 0 ∧ hv.ids.length = 1 ∧
        hs.ids = hb.ids ∧ hb.ids.Nodup ∧ es.map colOf? = hb.ids.map some ∧
        hb.ids.length = (hb.at is).length ∧ t.sound = true ∧ (∀ i ∈ t.ids, i ∉ hs.ids) ∧ hb.at is = List.range t.cols.length then
      match cutOf? env p with
      | some (cut, c) => (t.ids.findIdx? (· = c.id)).map fun k => (v, ⟨src, hb.at is, k, cut⟩)
      | none => none
    else none
  | _ => none

/-- **The one form that is accepted.**

意味: テーブル `target` の分割を複製のジョブで置き換えることの代わりに書いた、1 つのジョブの文の並び `cs` が、書いたとおりの形なら、その分割の置き換え方。

変数の宣言、中間テーブル `source` に分割の無い行が無いことの確認、中間テーブルの分割の一覧を変数に入れる文、その一覧の分割を置き換える MERGE（`copyMerge?`）と、中間テーブルを消す文が、この順に並ぶ。
確認と一覧と MERGE は、同じテーブルの同じ列を、同じ分割にする。 -/
def copyForm? (target source : String) (cs : List Command) : Option CopyKey := match cs with
  | [.set [v0] _, .assert a, .set [v] q, .query _ _, .dml t d, .drop n _] =>
    match copyList? env q, copyChecked? env a, copyMerge? env t d with
    | some k, some f, some (u, k') =>
      if k = k' ∧ f = (k.source, k.at, k.place) ∧ u = v ∧ v0 = v ∧ t.name = target ∧ k.source = source ∧ n = source ∧ v ≠ source ∧ v ≠ target ∧ source ≠ target then some k else none
    | _, _, _ => none
  | _ => none

end

end Flowtract.GoogleSql.Tree
