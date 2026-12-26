import Flowtract.GoogleSql.Core.Check
import Flowtract.GoogleSql.PlainWords

/-!
# Flowtract.GoogleSql.Tree.Fault — the words for a plan whose types have no meaning

`Rel.type?` says that a plan has no type, not where. `Rel.fault` names the innermost operation that has none,
with the types it is applied to. The text is shown in a refusal; nothing is decided with it.
-/

namespace Flowtract.GoogleSql.Tree

open Core (SqlType Rel)

def typeList (ts : List SqlType) : String := if ts = [] then "no value" else ", ".intercalate (ts.map (·.text))

/-- 意味: 中核の関数の、SQL での書き方。 -/
def fnText : Core.Fn → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "DIV" | .mod => "MOD" | .fdiv => "/" | .neg => "- (sign)" | .abs => "ABS"
  | .eq => "= (a comparison for equality)" | .lt => "< or >" | .le => "<= or >="
  | .not => "NOT" | .isNull => "IS NULL" | .is true => "IS TRUE" | .is false => "IS FALSE"
  | .concat => "CONCAT" | .length => "LENGTH" | .dateAdd => "DATE_ADD or DATE_SUB" | .dateDiff => "DATE_DIFF"
  | .dateTruncMonth => "DATE_TRUNC" | .extract _ => "EXTRACT" | .currentDate => "CURRENT_DATE"
  | .toFloat => "a cast to FLOAT64" | .field _ => "a field of a STRUCT" | .struct _ => "STRUCT(…)" | .arrayLength => "ARRAY_LENGTH" | .offset => "an element of an array"
  | .now => "CURRENT_TIMESTAMP" | .lib f => Core.Family.text f | .builtin f => f.entry.text

def aggText : Core.AggFn → String
  | .countStar | .count => "COUNT" | .countDistinct => "COUNT(DISTINCT …)" | .sum => "SUM" | .min => "MIN or LOGICAL_AND"
  | .max => "MAX or LOGICAL_OR" | .anyValue => "ANY_VALUE" | .arrayAgg | .arrayAggBy _ _ => "ARRAY_AGG" | .stringAgg _ _ _ => "STRING_AGG"
  | .ext f _ => f.fn
  | .of m a => aggText a ++ (if m.distinct then " with DISTINCT" else "") ++ (if m.having.isSome then " with HAVING MAX or HAVING MIN" else "") ++
      (if m.order.isEmpty then "" else " with ORDER BY")
  | .lib f => f.entry.text

def posText : Core.PosFn → String
  | .rowNumber => "ROW_NUMBER" | .rank => "RANK" | .denseRank => "DENSE_RANK" | .percentRank => "PERCENT_RANK" | .cumeDist => "CUME_DIST" | .ntile => "NTILE"
  | .shift true => "LAG" | .shift false => "LEAD" | .first _ => "FIRST_VALUE" | .last _ => "LAST_VALUE" | .nth _ => "NTH_VALUE"
  | .percentileCont _ _ => "PERCENTILE_CONT" | .percentileDisc _ => "PERCENTILE_DISC"
  | .fresh .rand => "RAND" | .fresh .uuid => "GENERATE_UUID"
  | .fresh .writtenTimestamp => "CURRENT_TIMESTAMP in a default value" | .fresh .writtenDate => "CURRENT_DATE in a default value"
  | .fresh .writtenDatetime => "CURRENT_DATETIME in a default value" | .fresh .writtenTime => "CURRENT_TIME in a default value"
  | .fresh .zero => "the sign of a zero in TO_JSON_STRING"

def winText : Core.WinFn → String
  | .rowNumber => "ROW_NUMBER" | .lag => "LAG" | .lead => "LEAD" | .sumRows => "SUM over ROWS" | .whole a => aggText a ++ " over a partition"
  | .ext f _ => f.fn
  | .frame a _ _ _ => aggText a ++ " over a window frame" | .pos f _ _ _ => posText f

mutual
/-- The innermost operation of an expression without a type. -/
def exprFault (os ts : List SqlType) : Core.Expr → Option String
  | .col _ | .outer _ | .lit _ _ => none
  | .call f as | .safe f as => (exprsFault os ts as).or <| match Core.Expr.types? os ts as with
    | some us => if (f.sig us).isNone then some (fnText f ++ " on " ++ typeList us) else none
    | none => none
  | .conn a es => (exprsFault os ts es).or <| match Core.Expr.types? os ts es with
    | some us => if us.all (· = .bool) then none else some ((if a then "OR on " else "AND on ") ++ typeList us)
    | none => none
  | .ite c a b => (exprFault os ts c).or <| (exprFault os ts a).or <| (exprFault os ts b).or <|
    match c.type? os ts, a.type? os ts, b.type? os ts with
    | some c, some t, some u => if c = .bool ∧ t = u then none else some ("a choice (IF, CASE, NULLIF) between " ++ typeList [t, u] ++ " by " ++ c.text)
    | _, _, _ => none
  | .ifNull a b => (exprFault os ts a).or <| (exprFault os ts b).or <| match a.type? os ts, b.type? os ts with
    | some t, some u => if t = u then none else some ("COALESCE or IFNULL of " ++ typeList [t, u])
    | _, _ => none
def exprsFault (os ts : List SqlType) : List Core.Expr → Option String
  | [] => none
  | e :: es => (exprFault os ts e).or (exprsFault os ts es)
end

/-- Values that cannot be used where values are grouped or ordered. -/
def keyFault (what : String) (ok : SqlType → Bool) : Option (List SqlType) → Option String
  | some ts => (ts.find? (!ok ·)).map fun t => what ++ " a value of type " ++ t.text
  | none => none

def _root_.Flowtract.GoogleSql.Core.AggFn.callee? : Core.AggFn → Option Core.Callee
  | .ext f _ => some f | _ => none

def _root_.Flowtract.GoogleSql.Core.WinFn.callee? : Core.WinFn → Option Core.Callee
  | .ext f _ | .whole (.ext f _) | .frame (.ext f _) _ _ _ => some f | _ => none

/-- 意味: 使う契約の中に、呼び出し先 `f` の契約が無いことを述べる言葉。使う契約は、結果に届く呼び出しのものなので、届かない所の呼び出しで起きる。 -/
def uncalled (f : Core.Callee) : String :=
  "the call of the external function " ++ f.fn ++ " in a part of the SQL that does not reach the result, such as a WITH query that nothing refers to: only the contracts of calls that reach the result are used; remove that part"

/-- 意味: 型の付かない実行計画の、いちばん内側の、意味の定まっていない演算。型の並びと合わせて述べる。 -/
def relFault (D : Core.Decls) (os : List SqlType) : Rel → Option String
  | .scan _ | .values _ _ => none
  | .filter p q => (relFault D os q).or <| (q.type? D os).bind fun ts => exprFault os ts p
  | .project es q => (relFault D os q).or <| (q.type? D os).bind fun ts => exprsFault os ts es
  | .join _ _ _ on l r => (relFault D os l).or <| (relFault D os r).or <| match l.type? D os, r.type? D os with
    | some ts, some us => exprFault os (ts ++ us) on
    | _, _ => none
  | .agg keys aggs q => (relFault D os q).or <| (q.type? D os).bind fun ts => (exprsFault os ts keys).or <|
    (keyFault "GROUP BY" SqlType.keyed (Core.Expr.types? os ts keys)).or <| aggs.findSome? fun a => (exprsFault os ts a.args).or <|
      match Core.Expr.types? os ts a.args with
      | some us => if (a.fn.type? D us).isNone then some ((extFault a.fn.callee?).getD (aggText a.fn ++ " on " ++ typeList us)) else none
      | none => none
  | .window part order f args q => (relFault D os q).or <| (q.type? D os).bind fun ts =>
    (exprsFault os ts (part ++ order.map (·.1) ++ args)).or <| (keyFault "PARTITION BY" SqlType.groupable (Core.Expr.types? os ts part)).or <|
      (keyFault "ORDER BY" SqlType.comparable (Core.Expr.types? os ts (order.map (·.1)))).or <| match Core.Expr.types? os ts args with
      | some us => if (f.type? D us).isNone then some ((extFault f.callee?).getD (winText f ++ " on " ++ typeList us)) else none
      | none => none
  | .unnest e _ q => (relFault D os q).or <| (q.type? D os).bind fun ts => exprFault os ts e
  | .union l r => (relFault D os l).or <| (relFault D os r).or <| match l.type? D os, r.type? D os with
    | some ts, some us => if ts = us then none else some ("a union of the columns " ++ typeList ts ++ " and " ++ typeList us)
    | _, _ => none
  | .distinct q => (relFault D os q).or (keyFault "DISTINCT over" SqlType.keyed (q.type? D os))
  | .limit order _ q => (relFault D os q).or <| (q.type? D os).bind fun ts => (exprsFault os ts (order.map (·.1))).or
    (keyFault "ORDER BY" SqlType.comparable (Core.Expr.types? os ts (order.map (·.1))))
  | .apply _ _ s q => (relFault D os q).or <| (q.type? D os).bind fun ts => relFault D ts s
  | .call f _ as q => (relFault D os q).or <| (q.type? D os).bind fun ts => (exprsFault os ts as).or <| (Core.Expr.types? os ts as).bind (callFault f)
  | .rowwise f _ is _ q => (relFault D os q).or <| (q.type? D os).bind fun ts => callFault f (is.filterMap (ts[·]?))
  | .table f _ q => (relFault D os q).or <| (q.type? D os).bind (callFault f)
  | .recur d b s => (relFault D os b).or <| (b.type? D os).bind fun ts => (relFault (D.set Core.workName ts) os s).or <|
    (s.type? (D.set Core.workName ts) os).bind fun us =>
      if ts ≠ us then some ("a recursion from the columns " ++ typeList ts ++ " to the columns " ++ typeList us)
      else if d then keyFault "UNION DISTINCT of a recursion over" SqlType.keyed (some ts) else none
where
  /-- The types a table function is given, where they are not those of its contract. -/
  callFault (f : Core.Callee) (ts : List SqlType) : Option String := match D.contract? f with
    | some c => if ts = c.form.input then none
      else some ("the call of " ++ f.fn ++ " with input columns of the types " ++ typeList ts ++ "; its contract states " ++ typeList c.form.input)
    | none => some (uncalled f)
  /-- An external function without a contract in `D`, called for groups or for windows. -/
  extFault (f : Option Core.Callee) : Option String := (f.filter fun f => (D.contract? f).isNone).map uncalled

end Flowtract.GoogleSql.Tree
