import Flowtract.GoogleSql.Tree.Stages

/-!
# Flowtract.GoogleSql.Tree.Limits — what a statement leaves to a proof of normal execution

Two things a reader of the SQL easily overlooks, found in the resolved statement: what is computed although a condition seems to avoid it,
and calls that fail only for data beyond a limit of BigQuery (`DataLimit`). `flowtract assess` and the work package name both kinds from here.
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
  | .withExpr _ _ _ b, _, h => by
    simp only [Expr.conv, bind, Except.bind] at h
    split at h
    · cases h
    · exact Expr.hoists_conv D W o cur b h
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
/-- 意味: 式の中のどこかに、関数と引数が `p` に当たる呼び出しがあるか。 -/
def Expr.anyCall (p : Fn → List Expr → Bool) : Expr → Bool
  | .lit .. | .col .. => false
  | .call f _ as => p f as || Exprs.anyCall p as
  | .makeStruct _ as => Exprs.anyCall p as
  | .cast _ a _ | .getField _ a _ => a.anyCall p
  | .withExpr _ _ _ b => b.anyCall p
  | .subquery _ _ _ none s => s.anyCall p
  | .subquery _ _ _ (some a) s => a.anyCall p || s.anyCall p
def Exprs.anyCall (p : Fn → List Expr → Bool) : List Expr → Bool
  | [] => false
  | a :: as => a.anyCall p || Exprs.anyCall p as
def Expr.anyCall? (p : Fn → List Expr → Bool) : Option Expr → Bool
  | none => false
  | some a => a.anyCall p
def Computed.anyCall (p : Fn → List Expr → Bool) : List (Col × Expr) → Bool
  | [] => false
  | (_, a) :: as => a.anyCall p || Computed.anyCall p as
def Aggs.anyCall (p : Fn → List Expr → Bool) : List (Col × Agg) → Bool
  | [] => false
  | (_, .mk _ _ as _ _ _ _ _) :: rest => Exprs.anyCall p as || Aggs.anyCall p rest
def Wins.anyCall (p : Fn → List Expr → Bool) : List (Col × Win) → Bool
  | [] => false
  | (_, .mk _ _ as _ _ _) :: rest => Exprs.anyCall p as || Wins.anyCall p rest
def Groups.anyCall (p : Fn → List Expr → Bool) : List WinGroup → Bool
  | [] => false
  | .mk _ _ fs :: rest => Wins.anyCall p fs || Groups.anyCall p rest
def Args.anyCall (p : Fn → List Expr → Bool) : List TvfArg → Bool
  | [] => false
  | .scalar a :: rest => a.anyCall p || Args.anyCall p rest
  | .relation s _ :: rest => s.anyCall p || Args.anyCall p rest
  | .model .. :: rest => Args.anyCall p rest
def Entries.anyCall (p : Fn → List Expr → Bool) : List (String × Scan) → Bool
  | [] => false
  | (_, s) :: rest => s.anyCall p || Entries.anyCall p rest
def Inputs.anyCall (p : Fn → List Expr → Bool) : List (Scan × List Col) → Bool
  | [] => false
  | (s, _) :: rest => s.anyCall p || Inputs.anyCall p rest
def Scan.anyCall? (p : Fn → List Expr → Bool) : Option Scan → Bool
  | none => false
  | some s => s.anyCall p
/-- 意味: 走査の中のどこかに、関数と引数が `p` に当たる呼び出しがあるか。 -/
def Scan.anyCall (p : Fn → List Expr → Bool) : Scan → Bool
  | .singleRow _ | .table .. | .withRef .. | .recursiveRef _ => false
  | .filter _ i c => i.anyCall p || c.anyCall p
  | .project _ cs i => Computed.anyCall p cs || i.anyCall p
  | .join _ _ l r on _ => l.anyCall p || r.anyCall p || Expr.anyCall? p on
  | .aggregate _ i ks as => i.anyCall p || Computed.anyCall p ks || Aggs.anyCall p as
  | .analytic _ i gs => i.anyCall p || Groups.anyCall p gs
  | .setOp _ _ is => Inputs.anyCall p is
  | .recursive _ b st => Inputs.anyCall p b || Inputs.anyCall p st
  | .array _ i as _ _ on _ => Scan.anyCall? p i || Exprs.anyCall p as || Expr.anyCall? p on
  | .grouping _ _ _ _ _ _ b | .keyed _ _ b => b.anyCall p
  | .pivot _ i .. | .unpivot _ i .. | .sample _ i .. => i.anyCall p
  | .withs _ es q => Entries.anyCall p es || q.anyCall p
  | .tvf _ _ _ _ _ as _ _ => Args.anyCall p as
  | .orderBy _ i _ => i.anyCall p
  | .limit _ i c off => i.anyCall p || Expr.anyCall? p c || Expr.anyCall? p off
end

/-- 意味: `IF`・`CASE`・`COALESCE`・`IFNULL`・`AND`・`OR` の呼び出しの、2 番目以降の部分に、その条件に守られずに計算されるものがあるか。1 番目の
部分は、どのみち計算されるので、数えない。 -/
def unprotectedCall (D : Decls) (f : Fn) (as : List Expr) : Bool := f.name ∈ lazyNames && Exprs.hoists D (as.drop 1)

/-- 意味: 走査の中に、条件に守られずに計算されるもののある式があるか。 -/
def Scan.unprotected (D : Decls) (s : Scan) : Bool := s.anyCall (unprotectedCall D)

/-- As the conversion reads the statements: with the clauses that `Tree.Plain` writes anew.

意味: ノードの、どれかの場合の、どれかの文の走査が、`p` に当たるか。 -/
def Stage.anyScan (D : Decls) (p : Scan → Bool) : Stage → Bool
  | .single _ s | .cached s => of s
  | .script s _ => s.any (of ·.stmt)
  | .update c u r w => (everyCase c u r w).any (of ·.stmt)
where
  of (s : Stmt) : Bool := p (s.plain D.externs).scan

/-- 意味: ノードの、どれかの場合の、どれかの文に、条件に守られずに計算されるもののある式があるか。 -/
def Stage.unprotected (D : Decls) (s : Stage) : Bool := s.anyScan D (·.unprotected D)

/-- **A call reads or makes something BigQuery limits, and the limit depends on the data.** Told from the types and the constants of the call. It is a
hint for the author of a proof and decides nothing: which calls can fail is what the goal says (`Core.BuiltinFn.entry`).

意味: データによっては BigQuery の上限を超えて失敗する呼び出しの種類。
* `jsonText` — STRING に書いた JSON を読む。そうする関数の名前は、`met` に手で並べたものである。入れ子が 1,000 段を超える文字列では失敗しうる。
* `jsonValue` — JSON の値を作る。入れ子が 500 段を超えれば失敗する。
* `pattern` — 定数でないパターンの LIKE。1,000 文字を超えるパターンでは失敗しうる。 -/
inductive DataLimit where
  | jsonText | jsonValue | pattern
  deriving DecidableEq

namespace DataLimit

def all : List DataLimit := [.jsonText, .jsonValue, .pattern]

/-- 意味: 式の型の、JSON にしたときの入れ子の深さの上限。型の分からない式は、上限を超えるものとする。 -/
def levels (a : Expr) : Nat := (a.type.sql?.map (·.levels)).getD (Core.valueDepth + 1)

/-- 意味: 定数の長さ。STRING では文字の数、BYTES ではバイトの数、NULL では 0。ほかの値には無い。 -/
def size : Lit → Option Nat
  | .null => some 0
  | .string s => some s.length
  | .encoded e => match e.datum? with
    | some (.bytes b) => some b.length
    | _ => none
  | _ => none

/-- 意味: 式が定数なら、その長さ。 -/
def written : Expr → Option Nat
  | .lit _ v _ _ => size v
  | _ => none

/-- 意味: パターンの引数が、短い定数か、短い定数だけの配列であること。 -/
def shortPattern : Expr → Bool
  | .lit _ (.array es) _ _ => es.all fun e => (size e).any (· ≤ Core.TextFact.likeLimit)
  | .lit _ v _ _ => (size v).any (· ≤ Core.TextFact.likeLimit)
  | .call f _ as => f.name == "GoogleSQL:$make_array" && as.all fun a => (written a).any (· ≤ Core.TextFact.likeLimit)
  | _ => false

/-- 意味: JSON の一部を変える関数の、パスと値の並びが、短い定数のパスと、浅い型の値だけであること。 -/
def shallowChange : List Expr → Bool
  | p :: v :: rest => (written p).any (fun n => decide (n / 2 + 1 + levels v ≤ Core.valueDepth)) && shallowChange rest
  | _ => true

/-- 意味: 呼び出しが、その種類に当たること。`SAFE.` を付けた呼び出しは、失敗せずに NULL を返すので当たらない。 -/
def met (k : DataLimit) (f : Fn) (as : List Expr) : Bool :=
  !f.safe && match k with
  | .jsonText => ["json_value", "json_query", "json_extract", "json_extract_scalar", "json_value_array", "json_query_array", "json_extract_array",
      "json_extract_string_array"].any (f.name == "GoogleSQL:" ++ ·) &&
    match as with
    | a :: _ => a.type.sql? == some .string && !(written a).any (· ≤ Core.textDepth)
    | [] => false
  | .jsonValue =>
    if f.name = "GoogleSQL:to_json" then (as.take 1).any fun a => decide (Core.valueDepth < levels a) && a.type.sql? != some .json
    else if f.name = "GoogleSQL:json_array" ∨ f.name = "GoogleSQL:json_object" then as.any fun a => decide (Core.valueDepth < levels a + 1)
    else ["json_set", "json_array_append", "json_array_insert"].any (f.name == "GoogleSQL:" ++ ·) && !shallowChange (as.drop 1)
  | .pattern => ["$like", "$like_any", "$like_all", "$not_like_any", "$not_like_all", "$like_any_array", "$like_all_array", "$not_like_any_array",
      "$not_like_all_array"].any (f.name == "GoogleSQL:" ++ ·) && !(as.drop 1).all shortPattern

/-- 意味: 種類ごとの説明。`assess` と作業パッケージが同じ文を使う。 -/
def text : DataLimit → String
  | .jsonText => "A function reads a JSON held as a STRING (JSON_VALUE, JSON_QUERY and the like). BigQuery can fail when arrays and objects are nested more than 1,000 deep in the text. A proof of normal execution has to exclude it: by an assumption about the column (Flowtract.GoogleSql.Core.deepText; a text of at most 1,000 characters, or with at most 1,000 opening brackets, is never that deep: deepText_short, deepText_brackets), or by reading a JSON value made with SAFE.PARSE_JSON, which gives NULL for such a text."
  | .jsonValue => "A JSON value is made from values that can hold a JSON, or at a path that is no short constant (TO_JSON, JSON_ARRAY, JSON_OBJECT, JSON_SET, JSON_ARRAY_APPEND, JSON_ARRAY_INSERT). BigQuery fails when the result is nested more than 500 deep. A proof of normal execution has to exclude it, for example by an assumption about the depth of the column (Flowtract.GoogleSql.Core.nestings, tooDeep_of_le)."
  | .pattern => "LIKE has a pattern that is no short constant. BigQuery can fail when a pattern is very long; the model permits it above 1,000 characters. A proof of normal execution has to exclude it, for example by an assumption about the length of the column (Flowtract.GoogleSql.Core.TextFact.like_succeeds)."

end DataLimit

/-- 意味: ノードの文が当たる、データによる上限の種類。 -/
def Stage.dataLimits (D : Decls) (s : Stage) : List DataLimit := DataLimit.all.filter fun k => s.anyScan D (·.anyCall k.met)

/-- 意味: パイプラインの、データによる上限の種類と、それに当たるノードの名前。当たるノードの無い種類は入らない。 -/
def DataLimit.nodes (D : Decls) (es : Stages) : List (DataLimit × List String) :=
  (DataLimit.all.map fun k => (k, (es.filter fun n => n.2.anyScan D (·.anyCall k.met)).map (·.1))).filter (!·.2.isEmpty)

/-- A node with such a call is never left out. -/
theorem DataLimit.mem_nodes {D : Decls} {es : Stages} {n : String × Stage} (hn : n ∈ es) {k : DataLimit} (h : k ∈ n.2.dataLimits D) :
    ∃ ns, (k, ns) ∈ DataLimit.nodes D es := by
  have hf : n.1 ∈ (es.filter fun n => n.2.anyScan D (·.anyCall k.met)).map (·.1) :=
    List.mem_map_of_mem (List.mem_filter.2 ⟨hn, (List.mem_filter.1 h).2⟩)
  refine ⟨_, List.mem_filter.2 ⟨List.mem_map.2 ⟨k, by cases k <;> decide, rfl⟩, ?_⟩⟩
  cases hc : (es.filter fun n => n.2.anyScan D (·.anyCall k.met)).map (·.1) with
  | nil => rw [hc] at hf; cases hf
  | cons => simp only; rfl

end Flowtract.GoogleSql.Tree
