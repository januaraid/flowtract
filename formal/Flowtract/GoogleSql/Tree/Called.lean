import Flowtract.GoogleSql.Tree.Preserve
import Flowtract.GoogleSql.Tree.Stages

/-!
# Flowtract.GoogleSql.Tree.Called — what a converted statement calls and reads is known

`uses` lists the functions a statement calls and the tables it reads, wherever they stand in what is converted. The conversion succeeds only if every function has a meaning or a
contract, and every table is a declared one or one a node before makes, with the columns under the names the analyzer uses.
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.GoogleSql.Core (Rel SqlType Views Closure)

/-- 意味: 文が使うもの 1 つ。呼び出される関数か、読むテーブルの名前と、読む列の、解析木での列と、テーブルの列の位置。値の意味を持つ列だけが入る。 -/
inductive Used where
  | fn (f : Fn)
  | table (name : String) (cols : List Col) (places : List Nat)

mutual
/-- 意味: 式の中の、どの深さにあるものも含めた、呼び出される関数と、読むテーブル。副問い合わせの中も入る。 -/
def Expr.uses : Expr → List Used
  | .lit .. | .col .. => []
  | .call f _ as => .fn f :: Exprs.uses as
  | .makeStruct _ as => Exprs.uses as
  | .cast _ a _ | .getField _ a _ => a.uses
  | .withExpr _ _ _ b => b.uses
  | .subquery _ _ _ none s => s.uses
  | .subquery _ _ _ (some a) s => a.uses ++ s.uses
def Exprs.uses : List Expr → List Used
  | [] => []
  | a :: as => a.uses ++ Exprs.uses as
def Expr.uses? : Option Expr → List Used
  | none => []
  | some a => a.uses
def Computed.uses : List (Col × Expr) → List Used
  | [] => []
  | (_, a) :: as => a.uses ++ Computed.uses as
def Aggs.uses : List (Col × Agg) → List Used
  | [] => []
  | (_, .mk f _ as _ _ _ _ _) :: rest => .fn f :: (Exprs.uses as ++ Aggs.uses rest)
def Wins.uses : List (Col × Win) → List Used
  | [] => []
  | (_, .mk f _ as _ _ _) :: rest => .fn f :: (Exprs.uses as ++ Wins.uses rest)
def Groups.uses : List WinGroup → List Used
  | [] => []
  | .mk _ _ fs :: rest => Wins.uses fs ++ Groups.uses rest
def TvfArgs.uses : List TvfArg → List Used
  | [] => []
  | .scalar a :: rest => a.uses ++ TvfArgs.uses rest
  | .relation s _ :: rest => s.uses ++ TvfArgs.uses rest
  | .model .. :: rest => TvfArgs.uses rest
def Entries.uses : List (String × Scan) → List Used
  | [] => []
  | (_, s) :: rest => s.uses ++ Entries.uses rest
def Inputs.uses : List (Scan × List Col) → List Used
  | [] => []
  | (s, _) :: rest => s.uses ++ Inputs.uses rest
def Scan.uses? : Option Scan → List Used
  | none => []
  | some s => s.uses
/-- 意味: 走査の中の、どの深さにあるものも含めた、呼び出される関数と、読むテーブル。関数には、行ごとの式、集約関数、窓関数のどれも入る。表関数は入らない。別の書き方に
書き直して読む走査（GROUPING SETS など）では、書き直したほうの中を見る。 -/
def Scan.uses : Scan → List Used
  | .singleRow _ | .withRef .. | .recursiveRef _ => []
  | .table h n _ is => [.table n h.cols (h.at is)]
  | .filter _ i c => i.uses ++ c.uses
  | .project _ cs i => Computed.uses cs ++ i.uses
  | .join _ _ l r on _ => l.uses ++ r.uses ++ Expr.uses? on
  | .aggregate _ i ks as => i.uses ++ Computed.uses ks ++ Aggs.uses as
  | .analytic _ i gs => i.uses ++ Groups.uses gs
  | .setOp _ _ is => Inputs.uses is
  | .recursive _ b st => Inputs.uses b ++ Inputs.uses st
  | .array _ i as _ _ on _ => Scan.uses? i ++ Exprs.uses as ++ Expr.uses? on
  | .grouping _ _ _ _ _ _ b | .keyed _ _ b => b.uses
  | .pivot _ i .. | .unpivot _ i .. | .sample _ i .. => i.uses
  | .withs _ es q => Entries.uses es ++ q.uses
  | .tvf _ _ _ _ _ as _ _ => TvfArgs.uses as
  | .orderBy _ i _ => i.uses
  | .limit _ i c off => i.uses ++ Expr.uses? c ++ Expr.uses? off
end

/-- 意味: 呼び出された関数 `f` に、変換が契約なしで意味を与えるか、宣言 `D` の契約のどれかが答えること。 -/
def Decls.Grounded (D : Decls) (f : Fn) : Prop := f.Meant ∨ (D.extern? f.name f.sig).isSome = true

/-- 意味: 列 `cs` と位置 `is` の数が同じで、どの列の、解析木での名前も、名前の並び `names` の、同じ番目の位置の名前であること。 -/
def NamedAt (names : List String) (cs : List Col) (is : List Nat) : Prop := cs.length = is.length ∧ ∀ c ∈ cs.zip is, names[c.2]? = some c.1.name

/-- 意味: 宣言 `D` が、文の使うもの `u` を知っていること。関数なら `Decls.Grounded`。テーブルなら、宣言の中にあり、読む列の名前が、宣言の、その位置の名前であるか、再帰する問い合わせの作業テーブルであること。 -/
def Decls.Serves (D : Decls) : Used → Prop
  | .fn f => D.Grounded f
  | .table n cs is => n = Core.workName ∨ ∃ l, D.tables n = some l ∧ NamedAt l.names cs is

theorem Decls.serves_fn {D : Decls} {f : Fn} (h : D.extern? f.name f.sig = none → f.Meant) : D.Serves (.fn f) := by
  show D.Grounded f
  cases hd : D.extern? f.name f.sig with
  | none => exact .inl (h hd)
  | some => exact .inr (by rw [hd]; rfl)

theorem Decls.bind_serves {D : Decls} {ts : List SqlType} {u : Used} (h : (D.bind ts).Serves u) : D.Serves u := by
  cases u with
  | fn => exact h
  | table n cs is =>
    rcases h with h | ⟨l, h1, h2⟩
    · exact .inl h
    · by_cases hn : n = Core.workName
      · exact .inl hn
      · exact .inr ⟨l, by simpa [Decls.bind, hn] using h1, h2⟩

private theorem all_nil {p : Used → Prop} : ∀ u ∈ ([] : List Used), p u := nofun
private theorem all_app {p : Used → Prop} {a b : List Used} (h : ∀ u ∈ a, p u) (h' : ∀ u ∈ b, p u) : ∀ u ∈ a ++ b, p u :=
  fun f hf => (List.mem_append.1 hf).elim (h f) (h' f)
private theorem all_cons {p : Used → Prop} {a : Used} {b : List Used} (h : p a) (h' : ∀ u ∈ b, p u) : ∀ u ∈ a :: b, p u :=
  fun f hf => (List.mem_cons.1 hf).elim (fun e => e ▸ h) (h' f)

theorem partOf_uses {a : Expr} (h : (partOf a).isSome = true) : a.uses = [] := by
  unfold partOf at h
  split at h
  · rfl
  · cases h

mutual
theorem constOf_uses : ∀ {a : Expr} {v : Core.Value}, constOf a = some v → a.uses = []
  | .lit .., _, _ => rfl
  | .makeStruct _ as, _, h => by
    simp only [constOf, Option.map_eq_some_iff] at h
    obtain ⟨_, h, -⟩ := h
    exact constsOf_uses h
  | .col .., _, h | .call .., _, h | .cast .., _, h | .getField .., _, h | .subquery .., _, h | .withExpr .., _, h => by simp [constOf] at h
theorem constsOf_uses : ∀ {as : List Expr} {vs : List Core.Value}, constsOf as = some vs → Exprs.uses as = []
  | [], _, _ => rfl
  | a :: as, _, h => by
    simp only [constsOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨v, h1, vs, h2, -⟩ := h
    simp only [Exprs.uses, constOf_uses h1, constsOf_uses h2, List.append_nil]
end

theorem countOf_uses {a : Expr} {n : Nat} (h : countOf a = .ok n) : a.uses = [] := by
  unfold countOf at h
  split at h
  · rfl
  · cases h

theorem limitSpan_uses {c off : Option Expr} {n : Core.Span} (h : limitSpan c off = .ok n) : Expr.uses? c = [] ∧ Expr.uses? off = [] := by
  unfold limitSpan at h
  obtain ⟨k, hk, h'⟩ := bind_ok.1 h
  obtain ⟨e, he, hk⟩ := bind_ok.1 hk
  clear h
  cases c with
  | none => cases orRefuse_ok.1 he
  | some c =>
    cases orRefuse_ok.1 he
    refine ⟨countOf_uses hk, ?_⟩
    cases off with
    | none => rfl
    | some e =>
      obtain ⟨_, h1, -⟩ := bind_ok.1 h'
      exact countOf_uses h1

theorem winsConv_grounded {D : Decls} {o : Outer} : ∀ {ws : List (List (Col × Bool) × List OrderItem × Col × Win)} {ass : List (List Core.Expr)} {cur : Slots}
    {q : Rel} {x : Slots × Rel}, winsConv D o ws ass cur q = .ok x → ∀ w ∈ ws, match w.2.2.2 with | .mk f .. => D.Serves (.fn f)
  | [], _, _, _, _, _ => nofun
  | (_, _, _, .mk ..) :: _, [], _, _, _, h => by simp [winsConv, bad] at h
  | (p, is, c, .mk f t as d nulls fr) :: ws, es :: ass, cur, q, x, h => by
    simp only [winsConv, bind_ok, bad_else] at h
    obtain ⟨_, _, order, _, w, hw, _, h⟩ := h
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact Decls.serves_fn fun hd => .inr (.inr (.inl ⟨D, t, d, nulls, is, fr, es, order, w, hd, hw⟩))
    · exact winsConv_grounded h y hy

/-- The parts of a call, taken from its windows. -/
theorem Wins.uses_of {p : Used → Prop} : ∀ {ws : List (Col × Win)}, (∀ w ∈ ws, match w.2 with | .mk f _ as .. => p (.fn f) ∧ ∀ g ∈ Exprs.uses as, p g) → ∀ u ∈ Wins.uses ws, p u
  | [], _ => all_nil
  | (_, .mk ..) :: _, h => all_cons (h _ (List.mem_cons_self ..)).1
    (all_app (h _ (List.mem_cons_self ..)).2 (Wins.uses_of fun w hw => h w (List.mem_cons_of_mem _ hw)))

mutual
theorem Expr.conv_uses (D : Decls) (W : Withs) (o : Outer) (cur : Slots) : ∀ (a : Expr) {x}, a.conv D W o cur = .ok x → ∀ u ∈ a.uses, D.Serves u
  | .lit .., _, _ | .col .., _, _ => all_nil
  | .call f t as, x, h => by
    refine all_cons (Decls.serves_fn fun hd => .inl ⟨D, W, o, cur, t, as, x, hd, h⟩) ?_
    simp only [Expr.conv] at h
    obtain ⟨_, h1, -⟩ := bind_ok.1 h
    exact Exprs.conv_uses D W o cur as h1
  | .makeStruct _ as, _, h => by
    simp only [Expr.conv] at h
    obtain ⟨_, h1, -⟩ := bind_ok.1 h
    exact Exprs.conv_uses D W o cur as h1
  | .cast _ a _, _, h | .getField _ a _, _, h => by
    simp only [Expr.conv] at h
    obtain ⟨_, h1, -⟩ := bind_ok.1 h
    exact Expr.conv_uses D W o cur a h1
  | .withExpr _ _ _ b, _, h => by simp only [Expr.conv] at h; obtain ⟨_, -, h⟩ := bind_ok.1 h; exact Expr.conv_uses D W o cur b h
  | .subquery _ _ _ (some a) s, _, h => by
    simp only [Expr.conv, bind_ok, refuse_else, bad_else] at h
    obtain ⟨-, _, h1, _, -, _, -, _, -, _, -, _, h2, -⟩ := h
    exact all_app (Expr.conv_uses D W o cur a h1) (Scan.conv_uses D W _ s h2)
  | .subquery _ _ _ none s, _, h => by
    rcases subquery_ok h with ⟨-, -, _, -, _, _, _, h1, -⟩ | ⟨-, _, -, _, _, _, _, _, h1, -⟩ | ⟨_, -, _, -, _, _, h1, -⟩
    · exact Scan.conv_uses D W _ s h1
    · exact Scan.sorted_uses D W _ s h1
    · exact Scan.conv_uses D W _ s h1
theorem Exprs.conv_uses (D : Decls) (W : Withs) (o : Outer) (cur : Slots) : ∀ (as : List Expr) {x}, Exprs.conv D W o cur as = .ok x → ∀ u ∈ Exprs.uses as, D.Serves u
  | [], _, _ => all_nil
  | a :: as, _, h => by
    unfold Exprs.conv at h
    split at h
    · rename_i hp
      exact all_app (by rw [partOf_uses hp]; exact all_nil) (Exprs.conv_uses D W o cur as h)
    · obtain ⟨_, h1, h⟩ := bind_ok.1 h
      obtain ⟨_, h2, -⟩ := bind_ok.1 h
      exact all_app (Expr.conv_uses D W o cur a h1) (Exprs.conv_uses D W o _ as h2)
theorem Computed.conv_uses (D : Decls) (W : Withs) (o : Outer) (cur : Slots) : ∀ (as : List (Col × Expr)) {x}, Computed.conv D W o cur as = .ok x → ∀ u ∈ Computed.uses as, D.Serves u
  | [], _, _ => all_nil
  | (_, a) :: as, _, h => by
    unfold Computed.conv at h
    obtain ⟨_, h1, h⟩ := bind_ok.1 h
    obtain ⟨_, h2, -⟩ := bind_ok.1 h
    exact all_app (Expr.conv_uses D W o cur a h1) (Computed.conv_uses D W o _ as h2)
theorem Aggs.conv_uses (D : Decls) (W : Withs) (o : Outer) (cur : Slots) : ∀ (as : List (Col × Agg)) {x}, Aggs.conv D W o cur as = .ok x → ∀ u ∈ Aggs.uses as, D.Serves u
  | [], _, _ => all_nil
  | (_, .mk f t as d nulls having order limit) :: rest, _, h => by
    simp only [Aggs.conv, bind_ok, refuse_else] at h
    obtain ⟨m, _, es, h1, _, a, ha, _, h2, _⟩ := h
    exact all_cons (Decls.serves_fn fun hd => .inr (.inl ⟨D, t, d, m, es.1, a, hd, ha⟩))
      (all_app (Exprs.conv_uses D W o cur as h1) (Aggs.conv_uses D W o _ rest h2))
theorem Wins.conv_uses (D : Decls) (W : Withs) (o : Outer) (cur : Slots) : ∀ (ws : List (Col × Win)) {x}, Wins.conv D W o cur ws = .ok x →
    ∀ w ∈ ws, match w.2 with | .mk _ _ as .. => ∀ g ∈ Exprs.uses as, D.Serves g
  | [], _, _ => nofun
  | (_, .mk f _ as _ _ _) :: rest, _, h => by
    simp only [Wins.conv, bind_ok, refuse_else] at h
    obtain ⟨_, h1, _, _, h2, _⟩ := h
    intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · exact Exprs.conv_uses D W o cur as h1
    · exact Wins.conv_uses D W o _ rest h2 w hw
theorem Groups.conv_uses (D : Decls) (W : Withs) (o : Outer) (cur : Slots) : ∀ (gs : List WinGroup) {x}, Groups.conv D W o cur gs = .ok x →
    (∀ w ∈ gs.flatMap WinGroup.flat, match w.2.2.2 with | .mk f .. => D.Serves (.fn f)) → ∀ u ∈ Groups.uses gs, D.Serves u
  | [], _, _, _ => all_nil
  | .mk p is fs :: rest, _, h, hw => by
    unfold Groups.conv at h
    obtain ⟨_, h1, h⟩ := bind_ok.1 h
    obtain ⟨_, h2, -⟩ := bind_ok.1 h
    have h1 := Wins.conv_uses D W o cur fs h1
    refine all_app (Wins.uses_of fun w hm => ?_) (Groups.conv_uses D W o _ rest h2 fun w hm => hw w (List.mem_append_right _ hm))
    have := hw _ (List.mem_append_left _ (List.mem_map_of_mem (f := fun f => (p.getD [], is.getD [], f)) hm))
    have h1 := h1 w hm
    obtain ⟨c, w⟩ := w
    cases w
    exact ⟨this, h1⟩
theorem Scan.conv_uses (D : Decls) (W : Withs) (o : Outer) : ∀ (s : Scan) {x}, s.conv D W o = .ok x → ∀ u ∈ s.uses, D.Serves u
  | .singleRow _, _, _ | .withRef .., _, _ | .recursiveRef _, _, _ => all_nil
  | .table h' n _ is, _, h => by
    simp only [Scan.conv, bind_ok, bad_else, refuse_else, orRefuse_ok] at h
    obtain ⟨l, h1, -, e, -, h2, -⟩ := h
    refine all_cons (show D.Serves (.table n _ _) from .inr ⟨l, h1, Decidable.not_not.1 e, fun c hc => ?_⟩) all_nil
    simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true, beq_iff_eq] at h2
    exact h2 c hc
  | .filter _ i p, _, h => by
    unfold Scan.conv at h
    obtain ⟨_, h1, h⟩ := bind_ok.1 h
    obtain ⟨_, h2, -⟩ := bind_ok.1 h
    exact all_app (Scan.conv_uses D W o i h1) (Expr.conv_uses D W o _ p h2)
  | .project _ [] i, _, h => by
    unfold Scan.conv at h
    obtain ⟨_, h1, -⟩ := bind_ok.1 h
    exact all_app all_nil (Scan.conv_uses D W o i h1)
  | .project _ (c :: cs) i, _, h => by
    unfold Scan.conv at h
    obtain ⟨_, h1, h⟩ := bind_ok.1 h
    obtain ⟨_, h2, -⟩ := bind_ok.1 h
    exact all_app (Computed.conv_uses D W o _ (c :: cs) h2) (Scan.conv_uses D W o i h1)
  | .join _ _ l r on _, _, h => by
    simp only [Scan.conv, bind_ok, bad_else, both_ok] at h
    obtain ⟨_, ⟨h1, h2⟩, _, _, _, _, h3, _⟩ := h
    exact all_app (all_app (Scan.conv_uses D W o l h1) (Scan.conv_uses D W o r h2)) (On.conv_uses D W o _ on h3)
  | .aggregate _ i ks as, _, h => by
    unfold Scan.conv at h
    obtain ⟨_, h1, h⟩ := bind_ok.1 h
    obtain ⟨_, h2, h⟩ := bind_ok.1 h
    obtain ⟨_, h3, -⟩ := bind_ok.1 h
    exact all_app (all_app (Scan.conv_uses D W o i h1) (Computed.conv_uses D W o _ ks h2)) (Aggs.conv_uses D W o _ as h3)
  | .analytic _ i gs, _, h => by
    unfold Scan.conv at h
    obtain ⟨_, h1, h⟩ := bind_ok.1 h
    obtain ⟨_, h2, h⟩ := bind_ok.1 h
    obtain ⟨_, h3, -⟩ := bind_ok.1 h
    exact all_app (Scan.conv_uses D W o i h1) (Groups.conv_uses D W o _ gs h2 (winsConv_grounded h3))
  | .setOp _ _ is, _, h => by
    simp only [Scan.conv, bind_ok, bad_else, refuse_else] at h
    obtain ⟨_, _, _, _, _, h1, _⟩ := h
    exact Inputs.conv_uses D W o is h1
  | .array _ i [a] [c] _ on _, _, h => by
    simp only [Scan.conv, bind_ok, bad_else] at h
    obtain ⟨_, h1, _, h2, _, _, h3, _⟩ := h
    exact all_app (all_app (Input.conv_uses D W o i h1) (all_app (Expr.conv_uses D W o _ a h2) all_nil)) (Cond.conv_uses D W o _ _ on h3)
  | .array _ _ [] _ _ _ _, _, h | .array _ _ [_] [] _ _ _, _, h | .array _ _ [_] (_ :: _ :: _) _ _ _, _, h | .array _ _ (_ :: _ :: _) _ _ _ _, _, h => by
    simp [Scan.conv, refuse, bind_ok] at h
  | .pivot .., _, h | .unpivot .., _, h | .sample .., _, h => by simp [Scan.conv, refuse] at h
  | .grouping _ _ _ _ _ _ b, _, h | .keyed _ _ b, _, h => by
    unfold Scan.conv at h
    obtain ⟨_, h1, -⟩ := bind_ok.1 h
    exact Scan.conv_uses D W o b h1
  | .withs _ es q, _, h => by
    unfold Scan.conv at h
    obtain ⟨_, h1, h⟩ := bind_ok.1 h
    obtain ⟨_, h2, -⟩ := bind_ok.1 h
    exact all_app (Entries.conv_uses D W es h1) (Scan.conv_uses D _ o q h2)
  | .recursive _ b st, _, h => by
    simp only [Scan.conv, bind_ok, bad_else, refuse_else] at h
    obtain ⟨-, -, -, -, -, ts, -, _, h1, _, -, _, h2, -⟩ := h
    exact all_app (Inputs.conv_uses D W o b h1) (fun u hu => Decls.bind_serves (Inputs.conv_uses (D.bind ts) W o st h2 u hu))
  | .tvf _ _ _ _ _ as _ _, _, h => by
    unfold Scan.conv at h
    obtain ⟨_, h1, -⟩ := bind_ok.1 h
    exact TvfArgs.conv_uses D W o as h1
  | .orderBy _ i _, _, h => by
    unfold Scan.conv at h
    obtain ⟨_, h1, -⟩ := bind_ok.1 h
    exact Scan.conv_uses D W o i h1
  | .limit _ i c off, _, h => by
    rw [Scan.conv.eq_def] at h
    simp only [bind_ok] at h
    obtain ⟨n, h1, h⟩ := h
    obtain ⟨e1, e2⟩ := limitSpan_uses h1
    refine all_app (all_app ?_ (by rw [e1]; exact all_nil)) (by rw [e2]; exact all_nil)
    match i, h with
    | .orderBy _ i' _, h =>
      obtain ⟨_, h1, -⟩ := bind_ok.1 h
      exact Scan.conv_uses D W o i' h1
    | .singleRow .., h | .table .., h | .filter .., h | .project .., h | .join .., h | .aggregate .., h | .grouping .., h | .keyed .., h | .pivot .., h | .unpivot .., h | .sample .., h
    | .analytic .., h | .setOp .., h | .array .., h | .withs .., h | .withRef .., h | .recursive .., h | .recursiveRef .., h | .tvf .., h | .limit .., h =>
      dsimp only at h
      split at h
      · obtain ⟨_, h1, -⟩ := bind_ok.1 h
        exact Scan.sorted_uses D W o _ h1
      · obtain ⟨_, h1, -⟩ := bind_ok.1 h
        exact Scan.conv_uses D W o _ h1
theorem Scan.sorted_uses (D : Decls) (W : Withs) (o : Outer) : ∀ (s : Scan) {x}, s.sorted D W o = .ok x → ∀ u ∈ s.uses, D.Serves u
  | .orderBy _ i _, _, h => by
    simp only [Scan.sorted, bind_ok, bad_else] at h
    obtain ⟨_, _, h1, _⟩ := h
    exact Scan.conv_uses D W o i h1
  | .limit _ i c off, _, h => by
    simp only [Scan.sorted, bind_ok, bad_else] at h
    obtain ⟨_, _, h1, _, h2, _⟩ := h
    obtain ⟨e1, e2⟩ := limitSpan_uses h1
    exact all_app (all_app (Scan.sorted_uses D W o i h2) (by rw [e1]; exact all_nil)) (by rw [e2]; exact all_nil)
  | .project _ cs i, _, h => by
    simp only [Scan.sorted, bind_ok, bad_else] at h
    obtain ⟨_, _, h1, _, h2, _⟩ := h
    exact all_app (Computed.conv_uses D W o _ cs h2) (Scan.sorted_uses D W o i h1)
  | .singleRow _, _, h | .table .., _, h | .filter .., _, h | .join .., _, h | .aggregate .., _, h | .grouping .., _, h | .keyed .., _, h | .pivot .., _, h | .unpivot .., _, h
  | .sample .., _, h | .analytic .., _, h | .setOp .., _, h | .array .., _, h | .withs .., _, h | .withRef .., _, h | .recursive .., _, h | .recursiveRef _, _, h | .tvf .., _, h => by
    simp [Scan.sorted, refuse] at h
theorem On.conv_uses (D : Decls) (W : Withs) (o : Outer) (cur : Slots) : ∀ (a : Option Expr) {x}, On.conv D W o cur a = .ok x → ∀ u ∈ Expr.uses? a, D.Serves u
  | none, _, _ => all_nil
  | some a, _, h => by unfold On.conv at h; exact Expr.conv_uses D W o cur a h
theorem Input.conv_uses (D : Decls) (W : Withs) (o : Outer) : ∀ (a : Option Scan) {x}, Input.conv D W o a = .ok x → ∀ u ∈ Scan.uses? a, D.Serves u
  | none, _, _ => all_nil
  | some a, _, h => by unfold Input.conv at h; exact Scan.conv_uses D W o a h
theorem Cond.conv_uses (D : Decls) (W : Withs) (o : Outer) (cur : Slots) (outer : Bool) : ∀ (a : Option Expr) {x}, Cond.conv D W o cur outer a = .ok x →
    ∀ u ∈ Expr.uses? a, D.Serves u
  | none, _, _ => all_nil
  | some a, _, h => by
    simp only [Cond.conv, bind_ok, refuse_else] at h
    obtain ⟨_, _, h1, _⟩ := h
    exact Expr.conv_uses D W o cur a h1
theorem Entries.conv_uses (D : Decls) (W : Withs) : ∀ (es : List (String × Scan)) {x}, Entries.conv D W es = .ok x → ∀ u ∈ Entries.uses es, D.Serves u
  | [], _, _ => all_nil
  | (_, s) :: es, _, h => by
    unfold Entries.conv at h
    obtain ⟨_, h1, h⟩ := bind_ok.1 h
    exact all_app (Scan.conv_uses D W {} s h1) (Entries.conv_uses D _ es h)
theorem Inputs.conv_uses (D : Decls) (W : Withs) (o : Outer) : ∀ (is : List (Scan × List Col)) {x}, Inputs.conv D W o is = .ok x → ∀ u ∈ Inputs.uses is, D.Serves u
  | [], _, _ => all_nil
  | (s, _) :: is, _, h => by
    unfold Inputs.conv at h
    obtain ⟨_, h1, -⟩ := bind_ok.1 h
    obtain ⟨h1, h2⟩ := both_ok.1 h1
    obtain ⟨_, h1, -⟩ := bind_ok.1 h1
    exact all_app (Scan.conv_uses D W o s h1) (Inputs.conv_uses D W o is h2)
theorem TvfArgs.conv_uses (D : Decls) (W : Withs) (o : Outer) : ∀ (as : List TvfArg) {x}, TvfArgs.conv D W o as = .ok x → ∀ u ∈ TvfArgs.uses as, D.Serves u
  | [], _, _ => all_nil
  | .scalar e :: as, _, h => by
    unfold TvfArgs.conv at h
    obtain ⟨_, h1, h⟩ := bind_ok.1 h
    obtain ⟨_, h2, -⟩ := bind_ok.1 h
    exact all_app (by rw [constOf_uses (orRefuse_ok.1 h1)]; exact all_nil) (TvfArgs.conv_uses D W o as h2)
  | .model .. :: as, _, h => by
    unfold TvfArgs.conv at h
    obtain ⟨_, h2, -⟩ := bind_ok.1 h
    exact TvfArgs.conv_uses D W o as h2
  | .relation s _ :: as, _, h => by
    simp only [TvfArgs.conv, bind_ok, refuse_else] at h
    obtain ⟨_, _, h1, _, _, _, h2, _⟩ := h
    exact all_app (Scan.conv_uses D W o s h1) (TvfArgs.conv_uses D W o as h2)
end

/-- 意味: 文の、変換が読む形（`Stmt.plain`）の中で使うもの。 -/
def Stmt.uses (D : Decls) (s : Stmt) : List Used := (s.plain D.externs).scan.uses

theorem Stmt.conv_uses {D : Decls} {s : Stmt} {r : List (String × SqlType) × Rel} (h : s.conv D = .ok r) :
    (∀ u ∈ s.uses D, D.Serves u) ∧ r.1.map (·.1) = s.output.map (·.1) := by
  have h := Stmt.conv_ok h
  simp only [Stmt.convPlain, bind_ok] at h
  obtain ⟨_, h1, ts, h2, _, _, h3⟩ := h
  refine ⟨Scan.conv_uses D _ _ _ h1, ?_⟩
  have e : r.1 = (s.output.map (·.1)).zip ts := by
    split at h3 <;> split at h3 <;> first | (cases h3; rfl) | cases h3
  rw [e, List.map_fst_zip (by simp [mapM_length _ _ _ h2, Stmt.plain])]

/-- 意味: パイプラインのノードの文が使うもの `u` を、宣言 `D` か、それより前のノード `before` が知っていること。テーブルなら、宣言の中のテーブルか、前のノードの作るもので、読む列の名前が、その、同じ位置の列の名前である。 -/
def Decls.ServesAfter (D : Decls) (before : List Node) : Used → Prop
  | .fn f => D.Grounded f
  | .table n cs is => n = Core.workName ∨ (∃ l, D.tables n = some l ∧ NamedAt l.names cs is) ∨ ∃ y ∈ before, y.name = n ∧ NamedAt (y.stmt.output.map (·.1)) cs is

theorem nodesConv_uses : ∀ {before : List Node} {x : Node} {after : List Node} {D : Decls} {C : Core.Decls} {vs : Views} {r : Closure},
    nodesConv D C vs (before ++ x :: after) = .ok r → ∀ u ∈ x.stmt.uses D, D.ServesAfter before u
  | [], x, _, D, _, _, _, h => by
    rw [List.nil_append, nodesConv] at h
    simp only [bind_ok, bad_else] at h
    obtain ⟨-, _, h1, -⟩ := h
    intro u hu
    have := (Stmt.conv_uses h1).1 u hu
    cases u with
    | fn => exact this
    | table => exact this.elim .inl fun h => .inr (.inl h)
  | y :: before, x, after, D, _, _, _, h => by
    rw [List.cons_append] at h
    unfold nodesConv at h
    simp only [bind_ok, bad_else] at h
    obtain ⟨-, a, h1, -, -, -, h⟩ := h
    have key : ∀ u ∈ x.stmt.uses D, (D.add y.name (a.1.map (·.1)) (a.1.map (·.2))).ServesAfter before u := by
      split at h <;> obtain ⟨_, h2, -⟩ := bind_ok.1 h <;> exact nodesConv_uses h2
    intro u hu
    have := key u hu
    cases u with
    | fn => exact this
    | table n cs is =>
      rcases this with h | ⟨l, h2, h3⟩ | ⟨z, hz, h3⟩
      · exact .inl h
      · by_cases hn : n = y.name
        · simp only [Decls.add, hn, ite_true, Option.some.injEq] at h2
          subst h2
          exact .inr (.inr ⟨y, List.mem_cons_self .., hn.symm, (Stmt.conv_uses h1).2 ▸ h3⟩)
        · exact .inr (.inl ⟨l, by simpa [Decls.add, hn] using h2, h3⟩)
      · exact .inr (.inr ⟨z, List.mem_cons_of_mem _ hz, h3⟩)

theorem Pipeline.conv_uses {D : Decls} {before : List Node} {x : Node} {after : List Node} {target : String} {r : Closure}
    (h : Pipeline.conv D (before ++ x :: after) target = .ok r) : ∀ u ∈ x.stmt.uses D, D.ServesAfter before u := by
  unfold Pipeline.conv at h
  split at h
  · cases h
  · simp only [refuse_else] at h
    exact nodesConv_uses h.2

end Flowtract.GoogleSql.Tree
