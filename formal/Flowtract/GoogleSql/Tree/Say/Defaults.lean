import Flowtract.GoogleSql.Tree.Say.Makes

/-!
# What a default value means

"The value is computed right before the row is written" (the page on default values), not at the statement that declares it. So the reader puts a value of which only the type is known where the current time is written (`atWriting`). `DefaultSaid` says it
from the answer: the expression is the one under the official name `expression`, each call of a function of the current time in it is one of the function that gives any value of the same type (`Moved`), and nothing in it asks for the current time any more.

* `default_said`: what the reader takes for the value is that, and so is every expression that one of the answers with this copy says.
* `moment_any`: the function put there gives every value of the type and nothing else, so the moment at which the row is written is among them.

Shared with the reader, so that an error there is not noticed here: which functions ask for the current time (`nowKinds`), which text is a time zone (`Core.isZone`). The cast to the length or the precision of the column, which the analyzer adds and
`Expr.asWritten` takes off, rests on an observation (`TrustBoundary`). What is unknown (`Default.unknown`) is refused where a statement needs it.
-/

namespace Flowtract.GoogleSql.Tree.Change
open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core Flowtract.Proto

/-- 意味: `v` が、在るタイムゾーンを書いた文字列の定数であること。 -/
def ZoneText (v : Val) : Prop := ∃ a t z w1 w2, v = .msg a ∧ eraseMsg a = Say.expr leftOut.rewrites (.lit t (.string z) w1 w2) ∧ Core.isZone z = true

/-- 意味: 関数の名前の欄 `v` を、名前だけ `w` に替えたものが `v'` であること。 -/
def NamedAs (w : String) (v v' : Val) : Prop := (∃ u gs, v = .msg (.mk u gs) ∧ v' = .msg (.mk u (gs.map fun g => if g.1 = "name" then (g.1, [.str w]) else g))) ∨ (∀ m, v ≠ .msg m) ∧ v' = v

/-- 意味: シグネチャの欄 `v` から、引数を除いたものが `v'` であること。 -/
def Argless (v v' : Val) : Prop := (∃ u gs, v = .msg (.mk u gs) ∧ v' = .msg (.mk u (gs.filter (·.1 != "argument")))) ∨ (∀ m, v ≠ .msg m) ∧ v' = v

/-- 意味: 呼び出しの項目 `fs` から、引数を除き、関数の名前を `w` に替えたものが `gs` であること。型を含む、ほかの項目はそのまま。 -/
inductive Renamed (w : String) : Fields → Fields → Prop
  | nil : Renamed w [] []
  | args {vs fs gs} : Renamed w fs gs → Renamed w (("argument_list", vs) :: fs) gs
  | function {vs vs' fs gs} : Each (NamedAs w) vs vs' → Renamed w fs gs → Renamed w (("function", vs) :: fs) (("function", vs') :: gs)
  | signature {vs vs' fs gs} : Each Argless vs vs' → Renamed w fs gs → Renamed w (("signature", vs) :: fs) (("signature", vs') :: gs)
  | other {x fs gs} : x.1 ≠ "argument_list" → x.1 ≠ "function" → x.1 ≠ "signature" → Renamed w fs gs → Renamed w (x :: fs) (x :: gs)

/-- 意味: `y` が、現在の時刻を使う関数の、引数が無いか在るタイムゾーンである呼び出しで、`y'` が、その型のどの値も返しうる関数の、同じ型の呼び出しであること。 -/
def AnyMoment (y y' : Msg) : Prop := ∃ fs gs n w, y = .mk "googlesql.ResolvedFunctionCallBaseProto" fs ∧ y' = .mk "googlesql.ResolvedFunctionCallBaseProto" gs ∧
  (oneMsg y "function").bind (·.get? "name") = some [.str n] ∧ writtenNames.lookup n = some w ∧ (∀ v ∈ (y.get? "argument_list").getD [], ZoneText v) ∧ Renamed w fs gs

mutual
/-- 意味: 答えの中の、現在の時刻を使う呼び出しのいくつかを、その型のどの値も返しうる呼び出し（`AnyMoment`）に置き換えること。ほかの部分は変わらない。どれも残らないことは、`DefaultSaid` が別に求める。 -/
inductive Moved : Msg → Msg → Prop
  | now {y y'} : AnyMoment y y' → Moved y y'
  | inside {t fs gs} : MovedF fs gs → Moved (.mk t fs) (.mk t gs)
inductive MovedF : Fields → Fields → Prop
  | nil : MovedF [] []
  | cons {f vs ws fs gs} : MovedV vs ws → MovedF fs gs → MovedF ((f, vs) :: fs) ((f, ws) :: gs)
inductive MovedV : List Val → List Val → Prop
  | nil : MovedV [] []
  | msg {m m' vs ws} : Moved m m' → MovedV vs ws → MovedV (.msg m :: vs) (.msg m' :: ws)
  | same {v vs ws} : MovedV vs ws → MovedV (v :: vs) (v :: ws)
end

mutual
theorem swap_moved {f : Nat → Msg → Option Msg} (h : ∀ n y y', f n y = some y' → AnyMoment y y') : ∀ (m : Msg) (n : Nat), Moved m (swap (fun _ => false) f m n).1
  | .mk t fs, n => by
    unfold swap
    split
    · rename_i y hy; exact .now (h _ _ _ hy)
    · exact .inside (swapF_moved h fs n)
theorem swapF_moved {f : Nat → Msg → Option Msg} (h : ∀ n y y', f n y = some y' → AnyMoment y y') : ∀ (fs : Fields) (n : Nat), MovedF fs (swapF (fun _ => false) f fs n).1
  | [], _ => by unfold swapF; exact .nil
  | (g, vs) :: rest, n => by unfold swapF; exact .cons (swapV_moved h vs n) (swapF_moved h rest _)
theorem swapV_moved {f : Nat → Msg → Option Msg} (h : ∀ n y y', f n y = some y' → AnyMoment y y') : ∀ (vs : List Val) (n : Nat), MovedV vs (swapV (fun _ => false) f vs n).1
  | [], _ => by unfold swapV; exact .nil
  | .msg m :: vs, n => by unfold swapV; exact .msg (swap_moved h m n) (swapV_moved h vs _)
  | .int _ :: vs, n | .nat _ :: vs, n | .float _ :: vs, n | .str _ :: vs, n | .bool _ :: vs, n | .enum _ :: vs, n | .bytes _ :: vs, n | .double _ :: vs, n => by unfold swapV; exact .same (swapV_moved h vs _)
end

theorem each_mapped {α β : Type} {P : α → β → Prop} {f : α → β} (h : ∀ a, P a (f a)) : ∀ l : List α, Each P l (l.map f)
  | [] => trivial
  | a :: l => ⟨h a, each_mapped h l⟩

theorem renamed_of (w : String) : ∀ fs : Fields, Renamed w fs (fs.filterMap fun x =>
    if x.1 = "argument_list" then none
    else if x.1 = "function" then some (x.1, x.2.map fun v => match v with
      | .msg (.mk u gs) => .msg (.mk u (gs.map fun g => if g.1 = "name" then (g.1, [.str w]) else g))
      | v => v)
    else if x.1 = "signature" then some (x.1, x.2.map fun v => match v with
      | .msg (.mk u gs) => .msg (.mk u (gs.filter (·.1 != "argument")))
      | v => v)
    else some x)
  | [] => .nil
  | (f, vs) :: fs => by
    have ih := renamed_of w fs
    rw [List.filterMap_cons]
    dsimp only
    split
    · rename_i h
      split at h
      · rename_i e; subst e; exact .args ih
      · split at h
        · cases h
        split at h <;> cases h
    · rename_i h
      split at h
      · cases h
      rename_i h1
      split at h
      · rename_i e; subst e; cases h
        refine .function (each_mapped (fun v => ?_) vs) ih
        split
        · exact .inl ⟨_, _, rfl, rfl⟩
        · rename_i hv; exact .inr ⟨fun m e => by cases m; exact hv _ _ e, rfl⟩
      rename_i h2
      split at h
      · rename_i e; subst e; cases h
        refine .signature (each_mapped (fun v => ?_) vs) ih
        split
        · exact .inl ⟨_, _, rfl, rfl⟩
        · rename_i hv; exact .inr ⟨fun m e => by cases m; exact hv _ _ e, rfl⟩
      rename_i h3
      cases h
      exact .other h1 h2 h3 ih

theorem writing_moved {e : Rule Msg Expr} (he : e.Says (Say.expr leftOut.rewrites)) (m : Msg) : Moved m (atWriting e m) := by
  unfold atWriting
  refine swap_moved (fun n y y' h => ?_) m 0
  obtain ⟨t, fs⟩ := y
  dsimp only at h
  split at h
  · cases h
  rename_i ht
  have ht : t = "googlesql.ResolvedFunctionCallBaseProto" := by simpa using ht
  subst ht
  split at h
  · rename_i n hn
    obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · rename_i hz
      cases h
      refine ⟨fs, _, n, w, rfl, rfl, hn, hw, fun v hv => ?_, renamed_of w fs⟩
      have := List.all_eq_true.1 hz v hv
      split at this
      · rename_i a
        split at this
        · rename_i t z w1 w2 hp
          have h1 := he _ _ hp
          rw [Plain.eq (Expr.lit t (.string z) w1 w2)] at h1
          exact ⟨a, t, z, w1, w2, rfl, h1, this⟩
        · cases this
      · cases this
    · cases h
  · cases h

/-- **What a default value means.**

意味: 答えの既定の値 `m` が、写し `k` を持ち、式 `v` を意味すること。式は、公式の名前が `expression` の欄にあり、問い合わせも、変数も、列も読まない。その中の現在の時刻は、行が書かれる時点の、その型のどれでもありうる値になっていて（`Moved`）、
現在の時刻を使う所は残っていない。`vol` は、同じ引数に違う値を返しうる関数。 -/
def DefaultSaid (vol : Option (Fn → Bool)) (m : Msg) (k : Kept) (v : Expr) : Prop := ∃ x x', oneMsg m "expression" = some x ∧ k = ⟨eraseMsg x⟩ ∧ queryFree x = true ∧ tally (fun _ => false) (fun y => ["googlesql.ResolvedColumnRefProto", "googlesql.ResolvedWithExprProto"].contains y.type) x = 0 ∧ Moved x x' ∧ nowKinds x' = [] ∧ eraseMsg x' = Say.expr leftOut.rewrites v ∧ v.Said vol

/-- 題名: 列の既定の値として読むものは、答えの式の、現在の時刻を、行が書かれる時点の分からない値としたものである

**例えば、`made_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP()` の列に既定の値を書く文は、どの TIMESTAMP の値も書きうる。文の始まりの時刻と同じとは扱わない。**

述べていないこと: どの関数が現在の時刻を使うか（`nowKinds`）と、どの文字列が在るタイムゾーンか（`Core.isZone`）の誤り。読めない式は「分からない」とし（`Default.unknown`）、使う文を断る。

変数:
* `env` — 読み取りが木の外に尋ねること
* `n` — 入れ子の深さの上限
* `vol` — 同じ引数に違う値を返しうる関数
* `m` — 答えの既定の値
* `k`、`v` — 式の写しと、その意味 -/
theorem default_said {env : Env} {n : Nat} {vol : Option (Fn → Bool)} {m : Msg} {k : Kept} {v : Expr} (h : readDefault ((rules env n).1.comp (againExprRule vol)) m = .expr k v) : DefaultSaid vol m k v := by
  have hs := againExprRule_says leftOut_rewrites (rules_says leftOut_rewrites env n).1 vol
  unfold readDefault at h
  split at h
  · cases h
  rename_i x hx
  split at h
  · cases h
  rename_i hq
  split at h
  · cases h
  rename_i hn
  split at h
  · rename_i a hp
    cases h
    have h1 := hs _ _ hp
    rw [Plain.eq v] at h1
    exact ⟨x, _, hx, rfl, by simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hq; exact hq.1, by simp only [Bool.or_eq_true, not_or, bne_iff_ne, ne_eq, Classical.not_not] at hq; exact hq.2, writing_moved hs x, by simpa using hn, h1, againExpr_gives (rules_give env n).1 vol _ _ hp⟩
  · cases h

/-- 題名: 既定の値の中の、行が書かれる時点の現在の時刻は、もとの関数の型の、NULL でないどの値でもありえ、ほかの値にはならない

変数:
* `n`、`t` — 現在の時刻を使う関数の名前と、その型。例: `GoogleSQL:current_date` と DATE -/
theorem moment_any : ∀ p ∈ [("GoogleSQL:current_timestamp", SqlType.timestamp), ("GoogleSQL:current_date", .date), ("GoogleSQL:current_datetime", .datetime), ("GoogleSQL:current_time", .time)],
    ∃ w f, writtenNames.lookup p.1 = some w ∧ freshOf w = some f ∧ ∀ v : Value, f.Allows v = true ↔ ∃ d : Datum, v = some d ∧ d.HasType p.2 := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> refine ⟨_, _, rfl, rfl, fun v => ?_⟩ <;> cases v <;> simp [FreshFn.Allows, FreshFn.allowed, FreshFn.allowed.written]

end Flowtract.GoogleSql.Tree.Change
