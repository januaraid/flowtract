import Flowtract.GoogleSql.Tree.Script.Aim
import Flowtract.GoogleSql.Tree.Script.Said.Calls

/-!
# Flowtract.GoogleSql.Tree.Script.Said.Texts — EXECUTE IMMEDIATE of a text that was computed

The reader guesses the text, and what it reads begins with `ASSERT (e) = 'the text'` (`textPieces`): no result rests on how the text was guessed. Then come the values of USING, each in a table of its own, the checks
of the values behind LIMIT, and what was read for the text. Here the condition is stated on these statements as they were read:

* `TextOf` — the ASSERT on the text. `Meaning.Comparing` is what it needs of a meaning: `=` compares.
* `Used` — a value of USING.
* `Tried` — a check that the reader adds.
* `Before` — all of them together; `prologue_matched` — they are the `Prologue` of the statement.
* `text_matched`, `text_query_matched`, `text_into_matched` — the EXECUTE IMMEDIATE of a statement, of a query, and of a query with INTO and one variable.

Premises that stay: BigQuery reads in the text the statement that the analyzer read (`World.read`), as for every statement that is written; and the text and the values have a value or an error (`total`).
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each)

/-- 意味: `M` で、`=` が、2 つの値を比べた結果を値に持つこと。 -/
def Meaning.Comparing (M : Meaning) : Prop := ∀ (f : Fn) (t : Ty) (a b : Value), f.name = "GoogleSQL:$equal" → f.safe = false → M.scalar f [] t [a, b] (Core.equal [a, b])

namespace Reference

open Control (Flow)

variable {α : Type} {W : World} {S : Meaning → Tables} {P : String → Bool} {rd wr : String → Prop} {Q : Meaning → Prop} {Γ Γ' : Scene}

/-! ## The statements before the text -/

/-- 意味: 式 `c` が、`e = '…'` の形で、定数の値が `v` であること。 -/
def Equates (c e : Expr) (v : Value) : Prop := ∃ f u t l s i, c = .call f u [e, .lit t l s i] ∧ (f.name = "GoogleSQL:$equal" ∧ f.safe = false) ∧ l.value? = some v ∧ partOf e = none ∧ partOf (.lit t l s i) = none

theorem Equates.ev {c e : Expr} {v : Value} (h : Equates c e v) {M : Meaning} (hM : M.Comparing) {V : Values} {x : Ctx} {r : Except Err Value} (he : Expr.Ev (M.reading V) x .empty .empty e r) :
    ∃ y, Expr.Ev (M.reading V) x .empty .empty c y ∧ (∀ d, r = .error d → y = .error d) ∧ ∀ w, r = .ok w → y = Core.equal [w, v] := by
  obtain ⟨f, u, t, l, s, i, rfl, ⟨hf, hs⟩, hl, h1, h2⟩ := h
  have hn : f.name ∉ lazyNames := by rw [hf]; decide
  have ha : valueArgs [e, .lit t l s i] = [e, .lit t l s i] := by simp [valueArgs, h1, h2]
  have hp : [e, Expr.lit t l s i].filterMap partOf = [] := by simp [h1, h2]
  cases r with
  | error d => exact ⟨_, .callErr hn (by rw [ha]; exact .err List.mem_cons_self he), fun d h => by cases h; rfl, fun _ h => by cases h⟩
  | ok w =>
    refine ⟨Core.equal [w, v], .call hn (by rw [ha]; exact .cons he (.cons (.lit hl) .nil)) ?_, ⟨(fun _ h => by cases h), fun _ h => by cases h; rfl⟩⟩
    rw [hp]
    have hv : f.variable? = none := by unfold Fn.variable?; rw [hf]; decide +kernel
    have hd : definition V.defs f = none := ite_eq_right fun h => absurd h.2.2 (by rw [hf]; decide +kernel)
    simp only [Meaning.reading, hv, hd]
    exact hM f u w v hf hs

/-- 意味: 読んだ文 `x` が、式 `e` の値が文字列 `t` であることを確かめる ASSERT であること。`total` は、`e` に、値かエラーがあること。 -/
structure TextOf (W : World) (S : Meaning → Tables) (P : String → Bool) (wr : String → Prop) (Q : Meaning → Prop) (Γ : Scene) (x : Reading α) (e : Expr) (t : String) : Prop where
  on : x.on = true
  sees : VarTypes.Sees x.vars Γ
  type : ∃ q, e.type.sql? = some q ∧ q.storedAsIs = true
  total : ∀ m s M, Like W S P wr Γ m s → Q M → ∃ r, W.Eval M m e r
  stmt : ∃ c k b, x.stmt = .other c ∧ (Original.other c).value? = some (k, b) ∧ Equates b e (some (.str t))

theorem equal_text {v : Value} {t : String} : Core.equal [v, some (.str t)] = .ok (some (.bool true)) ↔ v = some (.str t) := by
  rcases v with _ | v
  · exact ⟨nofun, nofun⟩
  · cases v <;> simp [Core.equal, Core.cmp, Core.strict2, Core.eqD]

theorem TextOf.tells {Can : List Nat × Reading α → Nat → Meaning → Prop} {a : List Nat × Reading α} (hL : ∀ k M, a.2.on = true → Can a k M → M.Comparing ∧ Q M) {e : Expr} {t : String} (h : TextOf W S P wr Q Γ a.2 e t) :
    Tells W S P wr Can (places α) Γ a e t := by
  obtain ⟨c, k, b, h1, h2, h3⟩ := h.stmt
  refine ⟨h.sees, h.type, fun m s k M hm hM => h.total m s M hm (hL k M h.on hM).2, c, h1, fun k M E st T r hM hr => ?_⟩
  obtain ⟨y, h4, h5, h6⟩ := h3.ev (hL k M h.on hM).1 hr
  obtain ⟨h7, h8⟩ := assert_step (M := M) (τ := a.2.vars) (E := E) (T := T) (st := st) h2
  refine ⟨fun e => ?_, fun hne => ?_⟩
  · subst e
    rw [h6 _ rfl, equal_text.2 rfl] at h4
    cases h7 h4 with | other h => exact h
  · obtain ⟨d, h9⟩ := h8 y h4 fun e => by
      cases r with
      | error d => cases (h5 d rfl).symm.trans e
      | ok w => exact hne (congrArg _ (equal_text.1 ((h6 w rfl).symm.trans e)))
    cases h9 with | other h => exact ⟨d, h⟩

/-- 意味: 読んだ文 `x` が、USING の値 `u` を、文字列がその値を読む名前のテーブルに入れるものであること。 -/
structure Used (W : World) (S : Meaning → Tables) (P : String → Bool) (wr : String → Prop) (Q : Meaning → Prop) (Γ : Scene) (x : Reading α) (u : String × Expr) : Prop where
  on : x.on = true
  sees : VarTypes.Sees x.vars Γ
  own : P u.1 = true
  value : ∃ e', Assigns u.2.type .keep u.2 e' ∧ Puts u.1 u.2.type e' x.stmt
  total : ∀ m s M, Like W S P wr Γ m s → Q M → ∃ r, W.Eval M m u.2 r

theorem Used.hands (hS : W.Fixed S) (hP : ∀ M n r, P n = true → ¬ S M n r) {Can : List Nat × Reading α → Nat → Meaning → Prop} {a : List Nat × Reading α} (hL : ∀ k M, a.2.on = true → Can a k M → M.Limiting ∧ Q M)
    {u : String × Expr} (h : Used W S P wr Q Γ a.2 u) : Hands W S P wr Can (places α) Γ a (.of W u.1 u.2) := by
  obtain ⟨e', h2, h3⟩ := h.value
  obtain ⟨d, hd⟩ := h3.assign
  rw [hd] at h3
  obtain ⟨c1, c2, c3⟩ := h3.computes h2.type
  exact hands_given hS hP h.sees h.own h2.type h2.steady (fun m s k M hm hM => total_given (h.total m s M hm (hL k M h.on hM).2)) hd c1 c2 c3 fun k M hM => h2.takes (hL k M h.on hM).1

/-- 意味: 読んだ文 `x` が、`Γ` の変数だけを読む条件 `b` の ASSERT で、条件に、値かエラーがあること。 -/
structure Tried (W : World) (S : Meaning → Tables) (P : String → Bool) (wr : String → Prop) (Q : Meaning → Prop) (Γ : Scene) (x : Reading α) : Prop where
  on : x.on = true
  sees : VarTypes.Sees x.vars Γ
  stmt : ∃ c k b, x.stmt = .other c ∧ (Original.other c).value? = some (k, b) ∧ ∀ m s M, Like W S P wr Γ m s → Q M → ∃ r, W.Eval M m b r

theorem Tried.tests (hS : W.Fixed S) (hP : ∀ M n r, P n = true → ¬ S M n r) {Can : List Nat × Reading α → Nat → Meaning → Prop} {a : List Nat × Reading α} (hL : ∀ k M, a.2.on = true → Can a k M → Q M)
    (hN : ∀ m N, m.zone = Γ.zone → m.saved = Γ.saved → m.funs = Γ.funs → W.At m N → ∃ M, Can a m.clock M) (h : Tried W S P wr Q Γ a.2) : Tests W S P wr Can (places α) Γ a := by
  obtain ⟨c, k, b, h1, h2, h3⟩ := h.stmt
  refine ⟨fun m s k M hm hM => ?_, fun m N hz hs hf hA => (hN m N hz hs hf hA).imp fun M h => ⟨h, fun _ h => h.elim⟩⟩
  obtain ⟨r, h4⟩ := h3 m s M hm (hL k M h.on hM)
  have h5 := hm.eval hS h.sees hP h4
  obtain ⟨h6, h7⟩ := assert_step (M := M) (τ := a.2.vars) (E := W.there) (T := S M) (st := s) h2
  by_cases hr : r = .ok (some (.bool true))
  · subst hr
    cases h6 h5 with | other h => exact ⟨c, _, h1, h, .inl rfl⟩
  · obtain ⟨d, h8⟩ := h7 r h5 hr
    cases h8 with | other h => exact ⟨c, _, h1, h, .inr ⟨d, rfl⟩⟩

/-- 意味: `EXECUTE IMMEDIATE` の文字列の前に読んだ文が、文字列の値を確かめる `x`、USING の値を入れる `xs`、加えた検査 `ys` であること。値の名前は、互いに違い、見える変数とも違う。 -/
structure Before (W : World) (S : Meaning → Tables) (P : String → Bool) (wr : String → Prop) (Q : Meaning → Prop) (Γ : Scene) (x : Reading α) (xs ys : List (Reading α)) (e : Expr) (us : List (String × Expr)) (t : String) : Prop where
  told : TextOf W S P wr Q Γ x e t
  used : Each (Used W S P wr Q Γ) xs us
  tried : ∀ y ∈ ys, ∀ C, Tried W S P wr Q (Γ.inside (us.map fun u => (u.1, u.2.type)) C) y
  names : (us.map (·.1)).Nodup
  fresh : ∀ n ∈ us.map (·.1), n ∉ Γ.vars.map (·.1)

/-- 題名: 文字列の値の ASSERT、USING の値の代入と、加えた検査として読んだものは、書かれた `EXECUTE IMMEDIATE` の文字列と値に合っている

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 変数のテーブルの名前であること
* `Γ` — 前に見えるもの
* `Can` — 場所ごとの、選べる意味
* `a` — ASSERT の場所
* `as`、`bs` — 値の代入と、検査の場所
* `e` — 文字列の式
* `us` — USING の値
* `t` — 文字列 -/
theorem prologue_matched (hS : (W.frozen S).Fixed S) (hP : ∀ M n r, P n = true → ¬ S M n r) {Can : List Nat × Reading α → Nat → Meaning → Prop} (hC : ∀ a j k, a.2.on = true → Can a j (W.meaning j k none))
    (hL : ∀ a k M, a.2.on = true → Can a k M → M.Limiting ∧ M.Comparing ∧ Q M) (hz : Γ.zone = none) {a : List Nat × Reading α} {as bs : List (List Nat × Reading α)} {e : Expr} {us : List (String × Expr)} {t : String}
    (h : Before (W.frozen S) S P wr Q Γ a.2 (as.map (·.2)) (bs.map (·.2)) e us t) : Prologue W S P wr Can (places α) Γ a (as ++ bs) e us t := by
  have used : ∀ b ∈ as, b.2.on = true := fun b hb => by
    obtain ⟨u, _, hu⟩ := each_partner h.used b.2 (List.mem_map_of_mem hb); exact hu.on
  refine ⟨as, bs, rfl, ⟨h.told.tells fun k M ho hM => (hL a k M ho hM).2, ?_, ?_, h.names, h.fresh⟩, fun c hc C => ?_⟩
  · exact Each.mono (fun b u hb => hb.hands hS hP fun k M ho hM => ⟨(hL b k M ho hM).1, (hL b k M ho hM).2.2⟩) (Each.map_left.2 h.used)
  · refine timely_all (W := W.frozen S) fun j k _ b hb => ?_
    rw [hz]
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hC _ j k h.told.on
    · exact hC b j k (used b hb)
  · have ht := h.tried c.2 (List.mem_map_of_mem hc) C
    have key := ht.tests (Can := Can) (a := c) hS hP (fun k M ho hM => (hL c k M ho hM).2.2) fun m N h1 h2 h3 h4 => by
      obtain ⟨M, hM, -⟩ := timely_all (W := W.frozen S) (Γ := Γ.inside (us.map fun u => (u.1, u.2.type)) C) (Can := Can c) (Q := fun _ _ (_ : Unit) => False)
        (fun j k _ => by rw [show (Γ.inside _ C).zone = none from hz]; exact hC c j k ht.on) m N h1 h2 h3 h4
      exact ⟨M, hM⟩
    exact ⟨fun m s k N hl => key.total m s k N (Like.frozen.1 hl), key.now⟩

/-- 意味: 読んだ文 `x` が、幅 `w` のテーブル `n` のただ 1 つの行の、位置 `i` の値を、変数 `y`（名前、型、制限）に入れるものであること。 -/
structure Receives (P : String → Bool) (Γ : Scene) (n : String) (w i : Nat) (x : Reading α) (y : String × Ty × Core.Conv) : Prop where
  on : x.on = true
  own : P y.1 = true
  var : y ∈ Γ.vars
  held : heldIn y.2.1 = y.2.1
  value : ∃ s e', s.isHeld ⟨n, i, w⟩ = true ∧ Assigns y.2.1 y.2.2 (.subquery y.2.1 "SCALAR" [] none s) e' ∧ Puts y.1 y.2.1 e' x.stmt

theorem gets_receivers {Can : List Nat × Reading α → Nat → Meaning → Prop} (hL : ∀ a k M, a.2.on = true → Can a k M → M.Limiting) {n : String} {w : Nat} : ∀ {cs : List (List Nat × Reading α)} {ys : List (String × Ty × Core.Conv)} {j : Nat},
    cs.length = ys.length → (∀ i c y, cs[i]? = some c → ys[i]? = some y → Receives P Γ n w (j + i) c.2 y) →
    ∃ rs : List (Receiver (List Nat × Reading α)), rs.map (·.place) = cs ∧ rs.map (fun x => (x.name, x.type)) = ys.map (fun y => (y.1, y.2.1)) ∧
      (∀ x ∈ rs, x.Fits (Can x.place) P (places α) Γ ∧ heldIn x.type = x.type ∧ x.place.2.on = true) ∧ ∀ i x, rs[i]? = some x → Taken n w (j + i) x.value
  | [], [], _, _, _ => ⟨[], rfl, rfl, nofun, fun i x h => by simp at h⟩
  | c :: cs, y :: ys, j, hl, h => by
    obtain ⟨rs, h1, h2, h3, h4⟩ := gets_receivers hL (n := n) (w := w) (j := j + 1) (cs := cs) (ys := ys) (by simpa using hl) fun i c y hc hy => by
      have := h (i + 1) c y (by simpa using hc) (by simpa using hy)
      rwa [show j + (i + 1) = j + 1 + i by omega] at this
    have hg := h 0 c y rfl rfl
    obtain ⟨q, e', g1, g2, g3⟩ := hg.value
    obtain ⟨b, hb⟩ := g3.assign
    rw [hb] at g3
    obtain ⟨c1, c2, c3⟩ := g3.computes g2.type
    refine ⟨⟨c, b, y.1, y.2.1, y.2.2, .subquery y.2.1 "SCALAR" [] none q, e'⟩ :: rs, by simp [h1], by simp [h2], fun x hx => ?_, fun i x hx => ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨⟨hb, c1, c2, c3, fun k M hM => g2.takes (hL c k M hg.on hM), ⟨rfl, coercion_own (.subquery y.2.1 "SCALAR" [] none q)⟩, hg.var, hg.own, g2.type, steady_ok g2.steady⟩, hg.held, hg.on⟩
      · exact h3 x hx
    · cases i with
      | zero => cases hx; exact Taken.subquery g1
      | succ i => rw [show j + (i + 1) = j + 1 + i by omega]; exact h4 i x (by simpa using hx)

/-! ## The statement -/

section

variable (hS : (W.frozen S).Fixed S) (hP : ∀ M n r, P n = true → ¬ S M n r) {Can : List Nat × Reading α → Nat → Meaning → Prop} (hC : ∀ a j k, a.2.on = true → Can a j (W.meaning j k none))
  (hL : ∀ a k M, a.2.on = true → Can a k M → M.Limiting ∧ M.Comparing ∧ Q M) (hz : Γ.zone = none) (hd : Γ.depth + 1 < depthLimit) {a : List Nat × Reading α} {as bs : List (List Nat × Reading α)} {e : Expr}
  {us : List (String × Expr)} {t : String} (he : e.Meets (.within rd)) (hu : ∀ u ∈ us, u.2.Meets (.within rd)) (h : Before (W.frozen S) S P wr Q Γ a.2 (as.map (·.2)) (bs.map (·.2)) e us t)

include hS hP hC hL hz hd he hu h

/-- 題名: 計算した文字列の文を行う `EXECUTE IMMEDIATE` は、文字列が、読んだとおりの文なら、文字列の値の ASSERT、USING の値の代入、加えた検査と、その文として読んだものに対応する

変数:
* `W` — スクリプトの周り
* `Can` — 場所ごとの、選べる意味
* `a` — ASSERT の場所
* `as`、`bs` — 値の代入と、検査の場所
* `e` — 文字列の式
* `us` — USING の値
* `t` — 文字列
* `p`、`f` — 文字列の文と、その、読んだもの -/
theorem text_matched {p : Code} {f : Flow (List Nat × Reading α)} (hr : ∀ C m s, Like W S P wr (Γ.inside (us.map fun u => (u.1, u.2.type)) C) m s → W.read m t = .other p)
    (hp : ∀ C, Matched W S P rd wr Can (places α) (Γ.inside (us.map fun u => (u.1, u.2.type)) C) p f { Γ' with callers := C }) (hf : Γ'.funs = Γ.funs) (hg : Γ'.saved = Γ.saved)
    (hk : ∀ x ∈ Γ.vars, Spares (places α) x.1 f) :
    Matched W S P rd wr Can (places α) Γ (.execute e [] us) (.stmt a (Flow.append ((as ++ bs).foldr .stmt .done) f)) { Γ with procs := Γ'.procs, zone := Γ'.zone, holds := Γ'.holds } :=
  .execute he hu (prologue_matched hS hP hC hL hz h) hd hr hp hf hg hk

/-- 題名: 計算した文字列の問い合わせを、INTO 無しで行う `EXECUTE IMMEDIATE` は、文字列が、読んだとおりの問い合わせなら、文字列の前の文と、その問い合わせとして読んだものに対応する

変数:
* `W` — スクリプトの周り
* `Can` — 場所ごとの、選べる意味
* `a` — ASSERT の場所
* `as`、`bs` — 値の代入と、検査の場所
* `b` — 問い合わせの場所
* `e` — 文字列の式
* `us` — USING の値
* `t` — 文字列
* `q` — 問い合わせ -/
theorem text_query_matched {b : List Nat × Reading α} {q : Stmt} {x : Bool} (hr : ∀ C m s, Like W S P wr (Γ.inside (us.map fun u => (u.1, u.2.type)) C) m s → W.read m t = .query q)
    (hq : q.scan.Meets (.within rd)) (ho : b.2.on = true) (hb : b.2.stmt = .other (.query x q)) (hv : ∀ C, VarTypes.Sees b.2.vars (Γ.inside (us.map fun u => (u.1, u.2.type)) C)) :
    Matched W S P rd wr Can (places α) Γ (.execute e [] us) (.stmt a (Flow.append ((as ++ bs).foldr .stmt .done) (.stmt b .done))) Γ :=
  .lookup he hu (prologue_matched hS hP hC hL hz h) hd hr hq hb hv fun C => timely_all (W := W.frozen S) fun j k _ => by rw [show (Γ.inside _ C).zone = none from hz]; exact hC b j k ho

/-- 題名: 計算した文字列の問い合わせの値を、INTO で 1 つの変数に入れる `EXECUTE IMMEDIATE` は、文字列が、読んだとおりの問い合わせなら、文字列の前の文と、副問い合わせの値の代入として読んだものに対応する

変数の型は、問い合わせの列の型と同じで、配列ではない。

変数:
* `W` — スクリプトの周り
* `Can` — 場所ごとの、選べる意味
* `a` — ASSERT の場所
* `as`、`bs` — 値の代入と、検査の場所
* `b` — 変数への代入の場所
* `e` — 文字列の式
* `us` — USING の値
* `t` — 文字列
* `q` — 問い合わせ
* `n`、`u`、`l` — 変数の名前、型、制限 -/
theorem text_into_matched {b : List Nat × Reading α} {q : Stmt} {n : String} {u : Ty} {l : Core.Conv} {e' : Expr} (hr : ∀ C m s, Like W S P wr (Γ.inside (us.map fun u => (u.1, u.2.type)) C) m s → W.read m t = .query q)
    (hq : q.scan.Meets (.within rd)) (ho : b.2.on = true) (hv : ∀ C, VarTypes.Sees b.2.vars (Γ.inside (us.map fun u => (u.1, u.2.type)) C)) (hx : (n, u, l) ∈ Γ.vars) (hn : P n = true)
    (hc : q.output.map (·.2.type) = [u]) (hi : q.output.map (·.2.id) = q.scan.head.ids) (hg : Assigns u l (.subquery u "SCALAR" [] none q.scan) e') (hs : Puts n u e' b.2.stmt) :
    Matched W S P rd wr Can (places α) Γ (.execute e [n] us) (.stmt a (Flow.append ((as ++ bs).foldr .stmt .done) (.stmt b .done))) Γ := by
  obtain ⟨c, hb⟩ := hs.assign
  rw [hb] at hs
  obtain ⟨c1, c2, c3⟩ := hs.computes hg.type
  exact .into (x := ⟨b, c, n, u, l, .subquery u "SCALAR" [] none q.scan, e'⟩) he hu (prologue_matched hS hP hC hL hz h) hd hr hq hv
    (fun C => timely_all (W := W.frozen S) fun j k _ => by rw [show (Γ.inside _ C).zone = none from hz]; exact hC b j k ho) (.subquery hc hi)
    ⟨hb, c1, c2, c3, fun k M hM => hg.takes (hL b k M ho hM).1, ⟨rfl, coercion_own (.subquery u "SCALAR" [] none q.scan)⟩, hx, hn, hg.type, steady_ok hg.steady⟩

/-- 題名: 計算した文字列の問い合わせの値を、INTO でいくつもの変数に入れる `EXECUTE IMMEDIATE` は、文字列が、読んだとおりの問い合わせなら、文字列の前の文と、問い合わせの行を持つ一時テーブルと、そこからの代入として読んだものに対応する

変数の型は、問い合わせの列の型と同じである。

変数:
* `W` — スクリプトの周り
* `Can` — 場所ごとの、選べる意味
* `a` — ASSERT の場所
* `as`、`bs` — 値の代入と、検査の場所
* `d` — 一時テーブルを作る文の場所
* `cs` — 変数への代入の場所
* `e` — 文字列の式
* `us` — USING の値
* `t` — 文字列
* `q`、`q'` — 問い合わせと、一時テーブルを作る文の問い合わせ
* `n` — 一時テーブル
* `ys` — 変数の名前、型、制限 -/
theorem text_intos_matched {d : List Nat × Reading α} {cs : List (List Nat × Reading α)} {ys : List (String × Ty × Core.Conv)} {q q' : Stmt} {n : String} {p : Bool}
    (hr : ∀ C m s, Like W S P wr (Γ.inside (us.map fun u => (u.1, u.2.type)) C) m s → W.read m t = .query q) (hq : q.scan.Meets (.within rd)) (ho : d.2.on = true)
    (hv : ∀ C, VarTypes.Sees d.2.vars (Γ.inside (us.map fun u => (u.1, u.2.type)) C)) (hs : d.2.stmt = .other (.create n .replace p q'))
    (hc : q'.scan = q.scan ∧ q'.output.map (·.2.id) = q.output.map (·.2.id)) (ht : q.output.map (·.2.type) = ys.map (·.2.1)) (ht' : q'.types = (ys.map (·.2.1)).filterMap Ty.sql?)
    (hn : P n = true) (hx : n ∉ Γ.vars.map (·.1)) (hy : ys ≠ []) (hy' : (ys.map (·.1)).Nodup) (hl : cs.length = ys.length)
    (hg : ∀ i c y, cs[i]? = some c → ys[i]? = some y → Receives P Γ n ys.length i c.2 y) :
    Matched W S P rd wr Can (places α) Γ (.execute e (ys.map (·.1)) us) (.stmt a (Flow.append ((as ++ bs).foldr .stmt .done) (.stmt d (cs.foldr .stmt .done)))) Γ := by
  obtain ⟨rs, h1, h2, h3, h4⟩ := gets_receivers (fun a k M h h' => (hL a k M h h').1) (j := 0) hl fun i c y h h' => by rw [Nat.zero_add]; exact hg i c y h h'
  have n1 : rs.map (·.name) = ys.map (·.1) := by simpa [Function.comp_def] using congrArg (List.map Prod.fst) h2
  have n2 : rs.map (·.type) = ys.map (·.2.1) := by simpa [Function.comp_def] using congrArg (List.map Prod.snd) h2
  have n3 : rs.length = ys.length := by simpa using congrArg List.length n1
  have key := Matched.intos (rs := rs) he hu (prologue_matched hS hP hC hL hz h) hd hr hq hv
    (fun C => timely_all (W := W.frozen S) fun j k _ => by rw [show (Γ.inside _ C).zone = none from hz]; exact hC d j k ho) hs hc (ht.trans n2.symm) (ht'.trans (by rw [n2])) hn hx
    (fun h => hy (List.length_eq_zero_iff.1 (by rw [← n3, h]; rfl))) (n1 ▸ hy')
    (fun x hx => ⟨(h3 x hx).1, (h3 x hx).2.1, fun C => timely_all fun j k _ => by rw [show (Γ.inside _ C).zone = none from hz]; exact hC _ j k (h3 x hx).2.2⟩)
    fun i x hi => by have := h4 i x hi; rwa [Nat.zero_add, ← n3] at this
  have f1 : (rs.foldr (fun x f => Flow.stmt x.place f) .done : Flow (List Nat × Reading α)) = cs.foldr .stmt .done := by rw [← h1, List.foldr_map]
  rwa [n1, f1] at key

end

/-! ## The check -/

/-- 意味: 読んだ文 `x` が、`TextOf` の形なら、確かめる文字列の式と文字列。式は、`settledB` を通るものだけ。 -/
def toldB (n : Nat) (ok : Fn → List Int → Ty → Nat → Bool) (okc : Ty → Ty → Bool → Bool) (Γ : Scene) (x : Reading α) : Option (Expr × String) :=
  if x.on then
    match x.stmt with
    | .other c => match (Original.other c).value? with
      | some (_, .call f _ [e, .lit _ (.string t) _ _]) =>
        if (f.name = "GoogleSQL:$equal" ∧ f.safe = false) ∧ partOf e = none ∧ (e.type.sql?.any (·.storedAsIs)) = true ∧ settledB ok okc (Γ.vars.map fun y => (y.1, y.2.1)) n e = true then some (e, t) else none
      | _ => none
    | _ => none
  else none

theorem toldB_ok {n : Nat} {ok : Fn → List Int → Ty → Nat → Bool} {okc : Ty → Ty → Bool → Bool} (hQ : ∀ M, Q M → M.Settles ok okc) {x : Reading α} {y : Expr × String} (h : toldB n ok okc Γ x = some y)
    (hv : VarTypes.Sees x.vars Γ) : TextOf W S P wr Q Γ x y.1 y.2 := by
  unfold toldB at h
  split at h
  · rename_i h0
    split at h
    · rename_i c h1
      split at h
      · rename_i h2
        split at h
        · rename_i h3
          cases h
          obtain ⟨h3, h4, h5, h6⟩ := h3
          obtain ⟨q, h5, h7⟩ := (Option.any_eq_true _ _).1 h5
          exact ⟨h0, hv, ⟨q, h5, h7⟩, fun _ _ M hm hM => settledB_ok (hQ M hM) hm h6, c, _, _, h1, h2, _, _, _, _, _, _, rfl, h3, rfl, h4, rfl⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-- 意味: 読んだ文 `x` が、`Used` の形なら、値の変数の名前と、値の式。式の型は、変数の型と同じで、式は、`settledB` を通るものだけ。 -/
def usedB (P : String → Bool) (n : Nat) (ok : Fn → List Int → Ty → Nat → Bool) (okc : Ty → Ty → Bool → Bool) (Γ : Scene) (x : Reading α) : Option (String × Expr) :=
  if x.on then
    match putsOf x.stmt with
    | some (d, t, e) => if P d = true ∧ t.sql?.isSome = true ∧ Ty.steady t = true ∧ e.type = t ∧ settledB ok okc (Γ.vars.map fun y => (y.1, y.2.1)) n e = true then some (d, e) else none
    | none => none
  else none

theorem usedB_ok {n : Nat} {ok : Fn → List Int → Ty → Nat → Bool} {okc : Ty → Ty → Bool → Bool} (hQ : ∀ M, Q M → M.Settles ok okc) {x : Reading α} {u : String × Expr} (h : usedB P n ok okc Γ x = some u)
    (hv : VarTypes.Sees x.vars Γ) : Used W S P wr Q Γ x u := by
  unfold usedB at h
  split at h
  · rename_i h0
    split at h
    · rename_i h1
      split at h
      · rename_i h2
        cases h
        obtain ⟨h2, h3, h4, rfl, h5⟩ := h2
        exact ⟨h0, hv, h2, ⟨_, ⟨h3, h4, .inl (coercion_own _), taken_keep (coercion_own _)⟩, putsOf_ok h1⟩, fun _ _ M hm hM => settledB_ok (hQ M hM) hm h5⟩
      · cases h
    · cases h
  · cases h

/-- 意味: 読んだ文 `x` が、`Tried` の形であること。`vars` は、見える変数の名前と型。 -/
def triedB (n : Nat) (ok : Fn → List Int → Ty → Nat → Bool) (okc : Ty → Ty → Bool → Bool) (vars : List (String × Ty)) (x : Reading α) : Bool :=
  x.on && match x.stmt with
    | .other c => ((Original.other c).value?).any fun y => settledB ok okc vars n y.2
    | _ => false

theorem triedB_ok {n : Nat} {ok : Fn → List Int → Ty → Nat → Bool} {okc : Ty → Ty → Bool → Bool} (hQ : ∀ M, Q M → M.Settles ok okc) {x : Reading α}
    (h : triedB n ok okc (Γ.vars.map fun y => (y.1, y.2.1)) x = true) (hv : VarTypes.Sees x.vars Γ) : Tried W S P wr Q Γ x := by
  unfold triedB at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h0, h⟩ := h
  split at h
  · rename_i c h1
    obtain ⟨⟨k, b⟩, h2, h3⟩ := (Option.any_eq_true _ _).1 h
    exact ⟨h0, hv, c, k, b, h1, h2, fun _ _ M hm hM => settledB_ok (hQ M hM) hm h3⟩
  · cases h

end Reference

end Flowtract.GoogleSql.Tree
