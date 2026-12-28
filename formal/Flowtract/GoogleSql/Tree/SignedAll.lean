import Flowtract.GoogleSql.Tree.Calls
import Flowtract.GoogleSql.Tree.Reads
import Flowtract.GoogleSql.Tree.SignedMean
import Flowtract.GoogleSql.Tree.Script.UnderZone
import Flowtract.GoogleSql.Tree.Script.WiderStep

/-!
# Flowtract.GoogleSql.Tree.SignedAll — no TO_JSON_STRING of a pipeline was left out

The reader writes the argument of `TO_JSON_STRING` so that a FLOAT64 -0.0 in it may be shown as `-0` and as `0` (`Tree.Signed`). `Tree.jsonArgument_ev` is about one argument. Here:

* `Meaning.zeros M` — the meaning in which every `TO_JSON_STRING` of an argument with a FLOAT64 may show its zeros without signs, wherever the call stands and whatever its argument is;
* `Stages.bothZeros` — the check of the conversion: every such call in every statement has an argument that already gives both, or one that cannot be -0.0;
* `Pipeline.zeros_both` — where the check passes, the two meanings permit the same results of the whole pipeline. So the statements that are converted leave out no result.

Whether an argument has a FLOAT64 in it is read from the type the analyzer gave the parameter of the call. Values of a type without FLOAT64 have no zero with a sign.
-/

namespace Flowtract.GoogleSql.Core

mutual
theorem Datum.unsigned_unsigned : ∀ d : Datum, d.unsigned.unsigned = d.unsigned
  | .arr xs => congrArg Datum.arr (Datum.allUnsigned_unsigned xs)
  | .struct xs => congrArg Datum.struct (Datum.allUnsigned_unsigned xs)
  | .float x => by
    show Datum.float (plusZero (plusZero x)) = Datum.float (plusZero x)
    unfold plusZero
    split <;> simp_all
  | .bool _ | .int _ | .str _ | .date _ | .timestamp _ | .json _ | .numeric _ | .bignumeric _
  | .bytes _ | .time _ | .datetime _ | .interval .. | .geography _ | .range .. => rfl
theorem Datum.allUnsigned_unsigned : ∀ xs : List (Option Datum), Datum.allUnsigned (Datum.allUnsigned xs) = Datum.allUnsigned xs
  | [] => rfl
  | none :: xs => congrArg (none :: ·) (Datum.allUnsigned_unsigned xs)
  | some d :: xs => by
    show some d.unsigned.unsigned :: Datum.allUnsigned (Datum.allUnsigned xs) = some d.unsigned :: Datum.allUnsigned xs
    rw [Datum.unsigned_unsigned d, Datum.allUnsigned_unsigned xs]
end

theorem Value.unsigned_unsigned (v : Value) : Value.unsigned (Value.unsigned v) = v.unsigned := by
  cases v with
  | none => rfl
  | some d => exact congrArg some (Datum.unsigned_unsigned d)

end Flowtract.GoogleSql.Core

namespace Flowtract.GoogleSql.Tree

open Core (Value Err World)

/-- 意味: `TO_JSON_STRING` の呼び出しで、1 つ目の引数の型に FLOAT64 があるか、その型が値の意味を持たないこと。 -/
def Fn.showsZeros (f : Fn) : Bool :=
  decide (f.name = jsonStringName) && !((f.sig.args.head?.bind (·.type)).bind (·.sql?)).any (!·.holdsFloat)

/-- 意味: `M` のうち、FLOAT64 を含む引数の `TO_JSON_STRING` が、引数の値の中の `-0` を、どの呼び出しでも、`-0` と書いても `0` と書いてもよいとした意味。 -/
def Meaning.zeros (M : Meaning) : Meaning :=
  { M with scalar := fun f ps t vs res => M.scalar f ps t vs res ∨ (f.showsZeros = true ∧ ∃ v us, vs = v :: us ∧ M.scalar f ps t (v.unsigned :: us) res) }

/-- 意味: 値と、その中の `-0` を `0` にした値とを、どちらも結果として許すと、形から分かる式。読み取りが書く形（`signed`）である。 -/
def Expr.bothSigns : Expr → Bool
  | .call f _ [x, .call g u []] => decide (f = addedFn signedName) && decide (g = addedFn zeroName) && decide (u = .simple "DOUBLE") && (partOf x).isNone
  | _ => false

/-- 意味: 呼び出しが、FLOAT64 を含む引数の `TO_JSON_STRING` なら、その引数が、`-0` を `0` にした値も許す式か、`-0` にならない式であること。 -/
def bothZeros (f : Fn) : List Expr → Bool
  | e :: _ => !f.showsZeros || ((partOf e).isNone && (e.bothSigns || e.signless))
  | [] => true

variable {D : Decls} {w : World} {node : String}

/-- 意味: `TO_JSON_STRING` の書き換えに使う関数の名前を、プロジェクトの契約が取らないこと。 -/
structure Decls.SignsFree (D : Decls) : Prop where
  signed : scalarCallee D (addedFn signedName) = none
  zero : scalarCallee D (addedFn zeroName) = none
  sum : ∀ f : Fn, f.name = absName ∨ f.name = plusName → scalarCallee D f = none

/-- The argument the check accepts has the value without signs among its outcomes. -/
theorem signs_both (hD : D.SignsFree) {x : Ctx} {o r : Asn} {e : Expr} (hs : (e.bothSigns || e.signless) = true) {v : Value} (h : Expr.Ev (meaning D w node) x o r e (.ok v)) :
    Expr.Ev (meaning D w node) x o r e (.ok v.unsigned) := by
  rcases Bool.or_eq_true_iff.1 hs with hs | hs
  · unfold Expr.bothSigns at hs
    split at hs
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hs
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hp⟩ := hs
      obtain ⟨a, h1, h2⟩ := (signedCall_ev hD.signed hD.zero hp).1 h
      refine (signedCall_ev hD.signed hD.zero hp).2 ⟨a, h1, .inr ?_⟩
      cases a with
      | error _ => rcases h2 with h2 | h2 <;> cases h2
      | ok u =>
        rcases h2 with h2 | h2 <;> cases h2
        · rfl
        · exact congrArg Except.ok (Core.Value.unsigned_unsigned u)
    · cases hs
  · rwa [signless_ev hD.sum hs h]

theorem zeros_agree (hD : D.SignsFree) : Meaning.Agree bothZeros (meaning D w node).zeros (meaning D w node) where
  scalar := by
    intro f as x o r t vs res hp hv hm
    rcases hm with hm | ⟨hf, v, us, rfl, hm⟩
    · exact ⟨vs, hv, hm⟩
    refine ⟨v.unsigned :: us, ?_, hm⟩
    cases as with
    | nil => cases hv
    | cons e es =>
      simp only [bothZeros, hf, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hp
      have hc : valueArgs (e :: es) = e :: valueArgs es := by simp [valueArgs, hp.1]
      rw [hc] at hv ⊢
      cases hv with | cons h1 h2 => exact .cons (signs_both hD hp.2 h1) h2
  same := fun as => by cases as <;> rfl
  form := rfl
  cast := rfl
  agg := rfl
  win := rfl
  pos := rfl
  tvf := rfl
  apart := rfl
  inside := fun h => absurd h id

/-- The added freedom only adds outcomes. -/
theorem zeros_wider (M : Meaning) : M.Wider M.zeros := ⟨fun _ _ _ _ _ h => .inl h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ h => h⟩

/-- What may be read stays as it is. -/
theorem Ctx.Calls.wider {p : Fn → List Expr → Bool} {x : Ctx} (h : x.Calls p) : x.Wider x := by
  induction h with
  | @mk T w _ _ ih =>
    refine .mk (fun n => ((w.lookup n).map (·.2.2)).getD (.mk T [])) (fun _ _ h => h) (fun n s o c h => by simp [h]) fun n s o c h => ?_
    simp only [h, Option.map_some, Option.getD_some]
    exact ih n s o c h

/-- 題名: 読み取りが引数を書き換えた `TO_JSON_STRING` の呼び出しは、SQL に書かれた呼び出しに許される結果を、-0 を -0 と書いたものも 0 と書いたものも、どれも許す

`Meaning.zeros` は、-0 をどちらに書いてもよいとした意味である。`e` の中の呼び出しと、書き換えた後の呼び出しが、変換の検査を通ることを前提とする。検査は、渡される変換のすべての呼び出しで行う。

変数:
* `D` — 変換が使う宣言
* `x` — 見えるテーブル
* `o` — 外側の行
* `r` — 行
* `f` — `TO_JSON_STRING` の関数
* `e` — SQL に書かれた 1 つ目の引数
* `as` — 残りの引数
* `res` — 結果の値かエラー -/
theorem json_written (hD : D.SignsFree) {x : Ctx} (hx : x.Calls bothZeros) {o r : Asn} {f : Fn} {t : Ty} {e : Expr} {as : List Expr} (hp : partOf e = none)
    (he : e.calls bothZeros = true) (hc : (Expr.call f t (jsonArgument e :: as)).calls bothZeros = true) {res : Except Err Value}
    (h : Expr.Ev (meaning D w node).zeros x o r (.call f t (e :: as)) res) : Expr.Ev (meaning D w node) x o r (.call f t (jsonArgument e :: as)) res := by
  have same : ∀ a : Expr, Onto x (meaning D w node).zeros o r (meaning D w node).zeros o r a a := fun a => ⟨rfl, rfl, id, id⟩
  have first : Onto x (meaning D w node).zeros o r (meaning D w node).zeros o r e (jsonArgument e) := by
    unfold jsonArgument
    split
    · refine ⟨rfl, hp, fun h => ?_, fun ⟨p, h1, h2⟩ => ⟨p, .call (a := e) (by simp [valueArgs, hp]) h1, h2⟩⟩
      exact ((signed_ev hD.signed hD.zero hp).2 ⟨_, h.agree (zeros_agree hD) he hx, .inl rfl⟩).wider (zeros_wider _) hx.wider
    · exact same e
  exact ((call_onto t (fun _ _ _ h => h) (fun _ _ _ h => h) (fun h => h) (fun _ h => absurd h id) (as := e :: as) (bs := jsonArgument e :: as) ⟨first, Each.self same as⟩).ev h).agree (zeros_agree hD) hc hx

/-! ## Whole pipelines -/

/-- 意味: 文の並びのどの文でも、FLOAT64 を含む引数の `TO_JSON_STRING` が、すべて書き換えられているか、書き換えの要らないものであること。 -/
def nodesZeros (ns : List Node) : Bool := ns.all fun n => n.stmt.scan.calls bothZeros

/-- 意味: パイプラインのどの場合の文でも、`nodesZeros` が成り立つこと。 -/
def Stages.bothZeros (es : Stages) : Bool := es.all fun e => match e.2 with
  | .single _ s | .cached s => s.scan.calls Tree.bothZeros
  | .script s _ => nodesZeros s
  | .update c u r => nodesZeros (everyCase c u r)

theorem Stages.bothZeros_nodes {es : Stages} (h : es.bothZeros = true) (p : String → Core.Branch) : nodesZeros (es.nodes p) = true := by
  refine List.all_eq_true.2 fun n hn => ?_
  obtain ⟨e, he, hn⟩ := List.mem_flatMap.1 hn
  have h := List.all_eq_true.1 h e he
  obtain ⟨m, st⟩ := e
  cases st with
  | single v s => cases List.mem_singleton.1 hn; exact h
  | cached s =>
    rcases List.mem_cons.1 hn with rfl | hn
    · exact h
    · cases List.mem_singleton.1 hn; exact h
  | script s outs => exact List.all_eq_true.1 h n hn
  | update c u r =>
    refine List.all_eq_true.1 h n ?_
    simp only [Stage.nodes] at hn
    simp only [everyCase, List.mem_append]
    cases r <;> simp only [Option.getD_none, Option.getD_some] at hn ⊢ <;> split at hn <;> (try split at hn) <;> simp [hn]

section
variable {M' M : String → Meaning} {T : String → Tables} {good : Stmt → Bool}

/-- 意味: ビューの文が、どれも性質 `good` を持つこと。 -/
def ViewsGood (good : Stmt → Bool) (its : List (String × Item)) : Prop := ∀ n s, (n, Item.view s) ∈ its → good s = true

variable (H : ∀ n {T T' : Tables} {s : Stmt} {res}, (∀ m r, T m r → T' m r) → good s = true → Stmt.Ev (M' n) T s res → Stmt.Ev (M n) T' s res)
include H

theorem seen_more {n : String} : ∀ {its : List (String × Item)}, ViewsGood good its → ∀ m r, seen (T n) (M' n) its m r → seen (T n) (M n) its m r
  | [], _, _, _, h => h
  | (k, i) :: its, hg, m, r, h => by
    have hg' : ViewsGood good its := fun n s h => hg n s (List.mem_cons_of_mem _ h)
    unfold seen at h ⊢
    split at h
    · rename_i e
      rw [ite_eq_left e]
      cases i with
      | table rows => exact h
      | view s => obtain ⟨res, h1, h2⟩ := h; exact ⟨res, H n (seen_more hg') (hg k s List.mem_cons_self) h1, h2⟩
    · rename_i e; rw [ite_eq_right e]; exact seen_more hg' m r h

theorem written_more {n : String} {its : List (String × Item)} (hg : ViewsGood good its) {s : Stmt} (hs : good s = true) {r} (h : Written (T n) (M' n) its s r) :
    Written (T n) (M n) its s r := by
  obtain ⟨res, h1, h2⟩ := h; exact ⟨res, H n (seen_more H hg) hs h1, h2⟩

theorem ran_more (hk : ∀ s b, good s = true → good (s.keeps b) = true) {n : String} {its : List (String × Item)} (hg : ViewsGood good its) {s : Stmt} (hs : good s = true) {g r}
    (h : Ran (T n) (M' n) its g s r) : Ran (T n) (M n) its g s r := by
  cases g with
  | none => exact written_more H hg hs h
  | some g =>
    obtain ⟨res, h1, h2⟩ := h
    refine ⟨res, seen_more H hg _ _ h1, ?_⟩
    cases res with
    | error e => exact h2
    | ok l =>
      rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact .inl ⟨h2, written_more H hg hs h3⟩
      · refine .inr ⟨h2, ?_⟩
        cases hb : g.before with
        | none => rw [hb] at h3; exact h3
        | some b => rw [hb] at h3; exact written_more H hg (hk s b hs) h3

theorem nodes_more (hk : ∀ s b, good s = true → good (s.keeps b) = true) {its ns res} (h : Nodes.EvAt T M' its ns res) :
    ViewsGood good its → (∀ n ∈ ns, good n.stmt = true) → Nodes.EvAt T M its ns res ∧ ∀ out, res = .ok out → ViewsGood good out := by
  induction h with
  | nil => exact fun hg _ => ⟨.nil, fun _ e => by cases e; exact hg⟩
  | view _ ih =>
    intro hg hn
    have := ih (fun k s hm => (List.mem_cons.1 hm).elim (fun e => by cases e; exact hn _ (.head _)) (hg k s)) fun n h => hn n (List.mem_cons_of_mem _ h)
    exact ⟨.view this.1, this.2⟩
  | table h _ ih =>
    intro hg hn
    have := ih (fun k s hm => (List.mem_cons.1 hm).elim (fun e => by cases e) (hg k s)) fun n h => hn n (List.mem_cons_of_mem _ h)
    exact ⟨.table (ran_more H hk hg (hn _ (.head _)) h) this.1, this.2⟩
  | fail h => exact fun hg hn => ⟨.fail (ran_more H hk hg (hn _ (.head _)) h), nofun⟩

theorem content_more (hr : ∀ s, good s = true → good s.read = true) {n : String} : ∀ {its : List (String × Item)}, ViewsGood good its → ∀ m r, Content (T n) (M' n) its m r →
    Content (T n) (M n) its m r
  | [], _, _, _, h => h
  | (k, i) :: its, hg, m, r, h => by
    have hg' : ViewsGood good its := fun n s h => hg n s (List.mem_cons_of_mem _ h)
    unfold Content at h ⊢
    split at h
    · rename_i e
      rw [ite_eq_left e]
      cases i with
      | table rows => exact h
      | view s => exact written_more H hg' (hr s (hg k s List.mem_cons_self)) h
    · rename_i e; rw [ite_eq_right e]; exact content_more hr hg' m r h

theorem pipeline_more (hk : ∀ s b, good s = true → good (s.keeps b) = true) (hr : ∀ s, good s = true → good s.read = true) {ns : List Node} (hn : ∀ n ∈ ns, good n.stmt = true)
    {target res} (h : Pipeline.EvAt T M' ns target res) : Pipeline.EvAt T M ns target res := by
  cases h with
  | content h1 h2 =>
    have := nodes_more H hk h1 nofun hn
    exact .content this.1 (content_more H hr (this.2 _ rfl) _ _ h2)
  | fail h1 => exact .fail (nodes_more H hk h1 nofun hn).1
end

/-- 題名: 検査を通ったパイプラインでは、`TO_JSON_STRING` のどの呼び出しも、引数の中の -0 を、-0 とも 0 とも書いた結果を許す

どの `TO_JSON_STRING` の呼び出しにも、-0 を 0 と書く自由を加えた意味（`Meaning.zeros`）と、変換が使う意味とで、パイプラインの全体に許される結果が同じである。引数の書き換えの漏れは無い。

変数:
* `D` — ノードごとの、変換が使う宣言
* `W` — ノードごとの、外部の関数の答え
* `T` — ノードごとの、見つける入力テーブルの内容
* `ns` — 文の並び
* `target` — 対象の名前
* `res` — 対象の行の集まりか、エラー -/
theorem Pipeline.zeros_both {D : Decls} (hD : D.SignsFree) {W : String → World} {T : String → Tables} {ns : List Node} (hn : nodesZeros ns = true) {target res} :
    Pipeline.EvAt T (fun n => (meaning D (W n) n).zeros) ns target res ↔ Pipeline.EvAt T (fun n => meaning D (W n) n) ns target res := by
  constructor
  · refine pipeline_more (good := fun s => s.scan.calls bothZeros) (fun n T T' s res hT hs h => ?_) (fun _ _ _ => rfl) (fun _ h => h) (List.all_eq_true.1 hn)
    exact (h.agree (zeros_agree hD) hs).wider ⟨fun _ _ _ _ _ h => h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ h => h⟩ hT
  · exact pipeline_more (good := fun _ => true) (fun n T T' s res hT _ h => h.wider (zeros_wider _) hT) (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

end Flowtract.GoogleSql.Tree
