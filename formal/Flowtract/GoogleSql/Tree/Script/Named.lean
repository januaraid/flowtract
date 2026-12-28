import Flowtract.GoogleSql.Tree.Script.CopyForm
import Flowtract.GoogleSql.Tree.Script.Swapped

/-!
# The form of a MERGE that replaces the partitions a list names

dbt's `insert_overwrite` with `partitions` sends one MERGE: it deletes the rows whose partition is in the list the user wrote, and inserts every
row of the query. The form is all that is asked of what Flowtract wrote; the list is the user's text, so its form is free. What such a
statement does is `script_relisted` in `Translate/NamedRun.lean`.
-/

namespace Flowtract.GoogleSql.Tree

/-- 意味: 名前が `IN` で、NULL に変える指定の無い関数であること。 -/
def Fn.isIn (f : Fn) : Bool := decide (f.name = "GoogleSQL:$in" ∧ f.safe = false ∧ typedOf f = none)

/-- 意味: 式の、いちばん外の型の変換を外したもの。変換でなければ、そのもの。 -/
def Expr.uncast : Expr → Expr
  | .cast _ a _ => a
  | a => a

/-- 意味: 式が、型の変換であること。 -/
def Expr.isCast : Expr → Bool
  | .cast .. => true
  | _ => false

theorem Expr.uncast_self {e : Expr} (h : e.isCast = false) : e.uncast = e := by
  cases e <;> first | rfl | cases h

/-- 意味: 分割の一覧を条件に持つ MERGE が消す行を選ぶ条件 `c` から読んだ、一覧の式の並び。一覧が問い合わせであるか、一覧の式が行の列を読むか、分割の値が型を変えてから比べられるか、ほかの形の条件なら「なし」。 -/
def Expr.inList? : Expr → Option (List Expr)
  | .call f _ (p :: vs) => if f.isIn = true ∧ p.isCast = false ∧ (p :: vs).all (fun a => (partOf a).isNone) = true ∧ vs.isEmpty = false ∧ (Expr.readsAll vs).isEmpty = true then some vs else none
  | _ => none

/-- 意味: 式 `p` が、テーブル `t` の位置 `k` の列の値から、仕方 `g` で分割を作るものであること。 -/
def Target.slices (t : Target) (k : Nat) (g : Slicing) (p : Expr) : Bool := (t.ids[k]?).any fun c => g.reads c p

/-- 意味: 文が、テーブル `t` の行のうち条件の成り立つものだけを消し、ソースのどの行も、その列の値を並べて加えるだけの MERGE であること。条件が `IN` なら、その左の式は、位置 `k` の列から仕方 `g` で作る分割か、その型だけを変えたものである。 -/
def Dml.names (t : Target) (k : Nat) (g : Slicing) : Dml → Bool
  | .merge s (.lit _ l _ _) [⟨.target, c, none⟩, ⟨.source, .lit bt (.bool true) false z, some es⟩] =>
    decide (l.value? = some (some (.bool false)) ∧ bt = .simple "BOOL" ∧ z = 0 ∧ es.length = t.cols.length) && t.sound && (t.ids.all fun i => !s.head.ids.contains i) &&
      (es.all fun e => (colOf? e).any fun c => !t.scan.head.ids.contains c) &&
      (match c with
        | .call f _ (p :: _) => !f.isIn || t.slices k g p.uncast
        | .subquery _ "IN" _ (some p) _ => t.slices k g p.uncast
        | _ => true)
  | _ => false

/-- 意味: 文の並びに、対象 `target` の、一覧にある分割を消してソースの行を加える MERGE（`Dml.names`）があること。 -/
def namesAmong (target : String) (k : Nat) (g : Slicing) (cs : List Command) : Bool :=
  cs.any fun | .dml t d => t.name == target && d.names t k g | _ => false

end Flowtract.GoogleSql.Tree
