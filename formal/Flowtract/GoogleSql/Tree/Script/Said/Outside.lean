import Flowtract.GoogleSql.Tree.Script.Said.Jobs

/-!
# Flowtract.GoogleSql.Tree.Script.Said.Outside — processing outside the script, by its contracts

`Claims` is what the contracts of the project say of one CALL or computed text, without any SQL: whose rows each function is asked for, and which table or variable has the answer. `Keeps` is the premise that the processing does
what they say; nothing in the script shows it, so it is confirmed outside. `outside_matched` is the lemma of the form: where the premise holds, the statements that were read do what the processing does, or they can fail.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each SqlType)
open Control (Flow Out)

variable {α : Type} {W : World} {S : Meaning → Tables} {P : String → Bool} {rd wr : String → Prop} {Γ : Scene} {Can : List Nat × Reading α → Nat → Meaning → Prop} {c : Nat} {Q : Meaning → Prop} {M : Meaning} {m : Memory}

/-! ## What the contracts say -/

/-- 意味: 契約が、外の処理 1 つについて述べること。`quiets` は、効果が無いと述べる契約の関数、`gets` は、変数ごとの、関数と、答えの中の位置、`writes` は、テーブルごとの、関数と、列ごとの、答えの中の位置と型。 -/
structure Claims where
  quiets : List Asked := []
  gets : List (Asked × Nat) := []
  writes : List (Asked × List Nat × List SqlType) := []

/-- 意味: 契約の関数の呼び出しの全部。 -/
def Claims.asked (C : Claims) : List Asked := C.quiets ++ (C.gets.map (·.1) ++ C.writes.map (·.1))

/-- **What it is to keep the contracts.** A failure is a failure of one of the functions: a contract without a failure is kept only by processing that does not fail.

意味: 引数の値が `vs`、始まる前のテーブルの内容が `T` のとき、処理の結果 `x` が、契約の述べるとおりであること。処理が終われば、どの関数にも許される行があり、変数の値とテーブルの内容は、その行からのものである。失敗すれば、どの関数にも
許される答えがあり、そのどれかには、エラーが許される。 -/
def Claims.Fulfils (C : Claims) (M : Meaning) (T : Tables) (vs : List Value) : Except Err (List (Option (List (List Value))) × List Value) → Prop
  | .ok x => (∀ a ∈ C.quiets, ∃ t, a.Answers M T vs (.ok t)) ∧ Each (fun (g : Asked × Nat) w => ∃ t, g.1.Answers M T vs (.ok t) ∧ Only g.2 t w) C.gets x.2 ∧
      Each (fun (j : Asked × List Nat × List SqlType) d => ∃ e t, d = some e ∧ j.1.Answers M T vs (.ok t) ∧ Becomes j.2.1 j.2.2 t e) C.writes x.1
  | .error _ => (∀ a ∈ C.asked, ∃ r, a.Answers M T vs r) ∧ ∃ a ∈ C.asked, ∃ e, a.Answers M T vs (.error e)

/-- **The premise on the processing**, to be confirmed outside.

意味: 既定の時間帯もトランザクションも無い所で、処理 `name` が、`wr` の名前だけが書かれているどの内容と、どの引数の値についても、どの時刻でも、契約 `C` の述べるとおりにすること。契約の
関数が読むテーブルが無いか、読む列が無い内容は、解析器が受け付けたスクリプトの実行には現れない。そのような内容では、どの結果も許されない。 -/
def World.Keeps (W : World) (wr : String → Prop) (name : String) (C : Claims) : Prop := ∀ (st : State) (k : Nat) (vs : List Value) x, Wrote wr st →
  W.outside name vs (st.tables (W.before st (W.meaning k k none))) x → C.Fulfils (W.meaning k k none) (st.tables (W.before st (W.meaning k k none))) vs x

/-! ## What was read -/

/-- 意味: 効果の無い処理のために読んだ確認。 -/
structure Quiet (α : Type) where
  place : List Nat × Reading α
  asked : Asked

/-- 意味: `x` が、関数 `asked` の答えに行かエラーがあることを確かめるだけの文であること。 -/
def Quiet.Read (hs : List (String × Ty)) (x : Quiet α) : Prop := x.place.2.on = true ∧ Holding hs x.place.2 ∧
  ∃ cmd k b q ps, x.place.2.stmt = .other cmd ∧ (Original.other cmd).value? = some (k, b) ∧ Exists b q ∧ Shown hs (.asked x.asked) q ps

/-- 意味: 変数 `name`（型 `type`）に、関数 `asked` のただ 1 行の、位置 `at` の値を入れるために読んだ代入。 -/
structure Get (α : Type) where
  place : List Nat × Reading α
  asked : Asked
  index : Nat
  name : String
  type : Ty

/-- 意味: `x` が、述べるとおりの代入であること。変数には、制限が無い。 -/
structure Get.Read (P : String → Bool) (Γ : Scene) (hs : List (String × Ty)) (x : Get α) : Prop where
  on : x.place.2.on = true
  holds : Holding hs x.place.2
  own : P x.name = true
  sees : (x.name, x.type, .keep) ∈ Γ.vars
  type : x.type.sql?.isSome = true ∧ Ty.steady x.type = true ∧ heldIn x.type = x.type
  inside : x.index < x.asked.width
  reads : ∃ q d ps, Puts x.name x.type (.subquery x.type "SCALAR" [] none q) x.place.2.stmt ∧ q.head.cols = [d] ∧ ps.lookup d.id = some x.index ∧ Shown hs (.asked x.asked) q ps

/-- 意味: 状態 `t` で、取っておいた引数の値と、変数でない名前の内容が、`s` のとおりであること。 -/
def Steadfast (P : String → Bool) (hs : List (String × Ty)) (s t : State) : Prop := (∀ h ∈ hs, t.lookup h.1 = s.lookup h.1) ∧ ∀ n, P n = false → t.lookup n = s.lookup n

variable {hs : List (String × Ty)} {vs : List Value} {s : State}

theorem Steadfast.ready (hvs : Each (fun (h : String × Ty) v => s.lookup h.1 = some (some [[heldAs h.2 v]])) hs vs) {a : Asked} (ha : ∀ n ∈ (Source.asked a).names, P n = false) {r} (hr : a.Answers M (s.tables (S M)) vs r)
    {t : State} (ht : Steadfast P hs s t) : AtHand S M hs vs (.asked a) r t := AtHand.same (s := s) ⟨hvs, hr⟩ ht.1 fun n hn => ht.2 n (ha n hn)

theorem Steadfast.over (hd : ∀ h ∈ hs, h.1 ∉ Γ.vars.map (·.1)) {n : String} {u : Ty} {l : Core.Conv} (hn : (n, u, l) ∈ Γ.vars) (hP : P n = true) {t : State} {w} (ht : Steadfast P hs s t) : Steadfast P hs s ((n, w) :: t) :=
  ⟨fun h hh => (lookup_past fun e => hd h hh (by rw [e]; exact List.mem_map_of_mem (f := fun x : String × Ty × Core.Conv => x.1) hn)).trans (ht.1 h hh), fun k hk => (lookup_past fun e => by rw [e, hP] at hk; cases hk).trans (ht.2 k hk)⟩

/-- 意味: 契約の関数の答えとして許されるもの。 -/
abbrev Given? (S : Meaning → Tables) (M : Meaning) (s : State) (vs : List Value) (a : Asked) : Except Err (List (List Value)) → Prop := a.Answers M (s.tables (S M)) vs

theorem goes_quiets (hJ : M.Judging) (hvs : Each (fun (h : String × Ty) v => s.lookup h.1 = some (some [[heldAs h.2 v]])) hs vs) :
    ∀ {l : List (Quiet α × Except Err (List (List Value)))}, (∀ x ∈ l, x.1.Read hs ∧ Can x.1.place c M ∧ (∀ n ∈ (Source.asked x.1.asked).names, P n = false) ∧ Given? S M s vs x.1.asked x.2) →
      Goes W S P wr Γ Can c (Steadfast P hs s) (Steadfast P hs s) m m (∀ x ∈ l, ∃ t, x.2 = .ok t) ((l.map (·.1.place)).foldr .stmt .done)
  | [], _ => (Goes.nil fun _ h => h).weaken (fun _ h => h) fun _ => nofun
  | x :: l, h => by
    obtain ⟨⟨_, h2, cmd, k, b, q, ps, h3, h4, h5, h6⟩, hM, h7, h8⟩ := h x List.mem_cons_self
    exact Goes.weaken (Goes.append (f := .stmt x.1.place .done) (goes_quiet hJ hM h2 h3 h4 h5 h6 fun t ht => ht.ready hvs h7 h8) (goes_quiets hJ hvs fun y hy => h y (List.mem_cons_of_mem _ hy))) (fun _ h => h)
      fun h y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ h.1) (h.2 y)

theorem goes_all_gets (hd : ∀ h ∈ hs, h.1 ∉ Γ.vars.map (·.1)) (hvs : Each (fun (h : String × Ty) v => s.lookup h.1 = some (some [[heldAs h.2 v]])) hs vs) :
    ∀ {l : List (Get α × Value × Prop)} {m : Memory}, (∀ x ∈ l, x.1.Read P Γ hs ∧ Can x.1.place c M ∧ (∀ n ∈ (Source.asked x.1.asked).names, P n = false) ∧ Comes (Given? S M s vs x.1.asked) (Only x.1.index) x.2.1 x.2.2) →
      Goes W S P wr Γ Can c (Steadfast P hs s) (Steadfast P hs s) m (m.put (l.map fun x => (x.1.name, x.2.1))) (∀ x ∈ l, x.2.2) ((l.map (·.1.place)).foldr .stmt .done)
  | [], _, _ => (Goes.nil fun _ h => h).weaken (fun _ h => h) fun _ => nofun
  | x :: l, m, h => by
    obtain ⟨h1, hM, h2, h3⟩ := h x List.mem_cons_self
    obtain ⟨q, d, ps, h4, h5, h6, h7⟩ := h1.reads
    refine Goes.weaken (Goes.append (f := .stmt x.1.place .done) (goes_gets hM h1.holds h1.own h1.sees h1.type.1 (steady_ok h1.type.2.1) h4 h5 h6 h7 (fun t ht r hr => ht.ready hvs h2 hr) (fun t w ht => ht.over hd h1.sees h1.own) h3
      fun t ht r hr => by rw [ht.2 t rfl r hr]; exact h1.inside) (goes_all_gets hd hvs fun y hy => h y (List.mem_cons_of_mem _ hy))) (fun _ h => h) fun h y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ h.1) (h.2 y)

/-- 意味: 状態 `t` で、`l` のどの取っておく結果も、一時テーブルにあること。 -/
def KeptIn (l : List (Job α × Fate)) (t : State) : Prop := ∀ x ∈ l, ∀ n, x.1.temp = some n → t.lookup n.1 = some (some x.2.kept)

/-- 意味: 結果を取っておく一時テーブルの名前。 -/
def temps (l : List (Job α)) : List String := l.filterMap fun j => j.temp.map (·.1)

theorem goes_firsts (hvs : Each (fun (h : String × Ty) v => s.lookup h.1 = some (some [[heldAs h.2 v]])) hs vs) :
    ∀ {l : List (Job α × Fate)} {K : State → Prop}, (∀ x ∈ l, x.1.Read P wr Γ hs ∧ (∀ a ∈ x.1.first, Can a c M) ∧ (∀ n ∈ (Source.asked x.1.asked).names, P n = false) ∧ x.2.Of (Given? S M s vs x.1.asked) x.1) → (temps (l.map (·.1))).Nodup →
      (∀ t, K t → Steadfast P hs s t) → (∀ t t' : State, (∀ k, t'.lookup k = t.lookup k) → K t → K t') → (∀ t, ∀ n ∈ temps (l.map (·.1)), ∀ w, K t → K ((n, w) :: t)) →
      Goes W S P wr Γ Can c K (fun t => K t ∧ KeptIn l t) m m (∀ x ∈ l, x.1.temp.isSome = true → x.2.held) ((l.flatMap (·.1.first)).foldr .stmt .done)
  | [], K, _, _, _, _, _ => (Goes.nil fun _ h => ⟨h, nofun⟩).weaken (fun _ h => h) fun _ => nofun
  | (j, f) :: l, K, h, hn, hK, hq, hw => by
    obtain ⟨h1, hM, h2, h3⟩ := h (j, f) List.mem_cons_self
    dsimp only at h1 hM h2 h3
    have h4 := h1.first
    unfold Fate.Of at h3
    rw [List.flatMap_cons, foldr_append]
    cases ht : j.temp with
    | none =>
      rw [ht] at h4
      have e : temps (((j, f) :: l).map (·.1)) = temps (l.map (·.1)) := by simp [temps, ht]
      rw [e] at hn hw
      have rest := goes_firsts hvs (fun x hx => h x (List.mem_cons_of_mem _ hx)) hn hK hq hw
      dsimp only
      rw [h4]
      intro t i hi hm hk
      rcases rest t i hi hm hk with ⟨h5, u, i', h6, h7, h8, h9, h10⟩ | h5
      · refine .inl ⟨fun x hx => (List.mem_cons.1 hx).elim (fun e => by subst e; intro h; rw [ht] at h; cases h) (h5 x), u, i', h6, h7, h8, h9, fun x hx => (List.mem_cons.1 hx).elim (fun e => by subst e; intro n h; rw [ht] at h; cases h) (h10 x)⟩
      · exact .inr h5
    | some n =>
      rw [ht] at h3 h4
      obtain ⟨n, w⟩ := n
      obtain ⟨h5, h6, h7, h8, h9, -, -, -, h10, -⟩ := h4
      have e : temps (((j, f) :: l).map (·.1)) = n :: temps (l.map (·.1)) := by simp [temps, ht]
      rw [e] at hn hw
      obtain ⟨hn1, hn2⟩ := List.nodup_cons.1 hn
      have rest := goes_firsts (K := fun t => K t ∧ t.lookup n = some (some f.kept)) hvs (fun x hx => h x (List.mem_cons_of_mem _ hx)) hn2 (fun t ht => hK t ht.1)
        (fun t t' he h => ⟨hq t t' he h.1, (he n).trans h.2⟩) fun t k hk w h => ⟨hw t k (List.mem_cons_of_mem _ hk) w h.1, (lookup_past fun e => hn1 (by rw [e]; exact hk)).trans h.2⟩
      have first : Goes W S P wr Γ Can c K (fun t => K t ∧ t.lookup n = some (some f.kept)) m m f.held (j.first.foldr .stmt .done) :=
        goes_writes h5 hM (fun t hk r hr => (hK t hk).ready hvs h2 hr) (fun t hk => ⟨hw t n List.mem_cons_self _ hk, by simp⟩) (fun t _ hm => hm.beside h6 h7) (fun t t' he h => ⟨hq t t' he h.1, (he n).trans h.2⟩) h3.1
          fun t h r hr p hp => by rw [h.2 t rfl r hr]; exact h10 p hp
      intro t i hi hm hk
      rcases (first.append rest) t i hi hm hk with ⟨h11, u, i', h12, h13, h14, h15, h16⟩ | h11
      · refine .inl ⟨fun x hx => (List.mem_cons.1 hx).elim (fun e => by subst e; exact fun _ => h11.1) (h11.2 x), u, i', h12, h13, h14, h15.1, fun x hx => (List.mem_cons.1 hx).elim (fun e => ?_) (h16 x)⟩
        subst e; intro n' h; dsimp only at h; rw [ht] at h; cases h; exact h15.2
      · exact .inr h11

/-! ## The form -/

/-- 意味: 引数の式 `e` の値を、テーブル `h.1` に、型 `h.2` で入れるものとして、`x` を読んだこと。`total` は、式に、値かエラーのどちらかがあること。 -/
structure Argued (W : World) (S : Meaning → Tables) (P : String → Bool) (wr : String → Prop) (Q : Meaning → Prop) (Γ : Scene) (e : Expr) (x : Reading α) (h : String × Ty) : Prop where
  on : x.on = true
  sees : VarTypes.Sees x.vars Γ
  own : P h.1 = true
  type : h.2 = e.type
  reads : ∃ e', Assigns e.type .keep e e' ∧ Puts h.1 e.type e' x.stmt
  total : ∀ m s M, Like W S P wr Γ m s → Q M → ∃ r, W.Eval M m e r

/-- 意味: 条件 `b` が `e IS NOT NULL` であること。`e` は、日付の部分の名前ではない。 -/
def NotNull (b e : Expr) : Prop := partOf e = none ∧ ∃ f h u v, b = .call f u [.call h v [e]] ∧ (f.name = "GoogleSQL:$not" ∧ f.safe = false) ∧ h.name = "GoogleSQL:$is_null" ∧ h.safe = false

/-- **The text of an EXECUTE IMMEDIATE that rests on contracts** is computed in every run: this can fail, and NULL is no statement.

意味: 外の処理の文字列が `text` のとき、最初に読んだ文 `as` が、文字列が NULL でないことを確かめる ASSERT 1 つであること。文字列の無い CALL では、何も無い。`total` は、文字列に、値かエラーのどちらかがあること。 -/
inductive Wording (W : World) (S : Meaning → Tables) (P : String → Bool) (wr : String → Prop) (Q : Meaning → Prop) (Γ : Scene) : Option Expr → List (List Nat × Reading α) → Prop
  | call : Wording W S P wr Q Γ none []
  | text {e : Expr} {a : List Nat × Reading α} (on : a.2.on = true) (sees : VarTypes.Sees a.2.vars Γ)
      (stmt : ∃ c k b, a.2.stmt = .other c ∧ (Original.other c).value? = some (k, b) ∧ NotNull b e) (total : ∀ m s M, Like W S P wr Γ m s → Q M → ∃ r, W.Eval M m e r) : Wording W S P wr Q Γ (some e) [a]

/-- 題名: 契約による `EXECUTE IMMEDIATE` の文字列の確認は、文字列に NULL でない値があれば、何も変えずに終わり、NULL かエラーがあれば、失敗する

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 変数のテーブルの名前であること
* `Γ` — 見えるもの
* `a` — 確認の場所
* `c` — 確認の時刻
* `b` — 確かめる条件
* `e` — 文字列の式
* `r` — その値かエラー -/
theorem worded_ends (hS : W.Fixed S) (hP : ∀ M n r, P n = true → ¬ S M n r) {M : Meaning} (hJ : M.Judging) {Can : List Nat × Reading α → Nat → Meaning → Prop} {a : List Nat × Reading α} {c : Nat} (hM : Can a c M) {m : Memory} {s : State} {j : Nat}
    (hj : j ≤ c) (hm : Like W S P wr Γ m s) (hv : VarTypes.Sees a.2.vars Γ) {cmd : Command} {k : Col} {b e : Expr} (h1 : a.2.stmt = .other cmd) (h2 : (Original.other cmd).value? = some (k, b)) (h3 : NotNull b e) {r : Except Err Value}
    (hr : W.Eval M m e r) : ((∃ v, r = .ok (some v)) ∧ (readsAny Can (W.Off P) (places α) W.there S).Ends (.stmt a .done) (s, j) (.on (s, c))) ∨ ∃ u, (readsAny Can (W.Off P) (places α) W.there S).Ends (.stmt a .done) (s, j) (.fail u) := by
  have h4 := hm.eval hS hv hP hr
  obtain ⟨h5, h6⟩ := assert_step (M := M) (τ := a.2.vars) (E := W.there) (T := S M) (st := s) h2
  obtain ⟨hn, f, h, u, v, rfl, ⟨hf, hf'⟩, hh, hh'⟩ := h3
  obtain ⟨n1, n2⟩ := one_ev (M := M) (V := s.values a.2.vars) (x := .mk (s.tables (S M)) []) (f := f) (u := u) (e := .call h v [e]) (by rw [hf]; decide +kernel) rfl
  obtain ⟨i1, i2⟩ := one_ev (M := M) (V := s.values a.2.vars) (x := .mk (s.tables (S M)) []) (f := h) (u := v) (by rw [hh]; decide +kernel) hn
  have val : ∀ x, r = .ok x → Expr.Ev (M.reading (s.values a.2.vars)) (.mk (s.tables (S M)) []) .empty .empty (.call f u [.call h v [e]]) (.ok (some (.bool !x.isNone))) := fun x hx =>
    n1 _ _ (i1 _ _ (hx ▸ h4) (hJ.isNull h v _ hh hh')) (hJ.negates f u _ hf hf')
  match r, h4, val with
  | .error d, h4, _ => obtain ⟨d, h7⟩ := h6 _ (n2 _ (i2 _ h4)) nofun; exact .inr (step_fail hM hj (h1 ▸ h7))
  | .ok none, _, val => obtain ⟨d, h7⟩ := h6 _ (val _ rfl) nofun; exact .inr (step_fail hM hj (h1 ▸ h7))
  | .ok (some x), _, val => exact .inl ⟨⟨x, rfl⟩, step_on hM hj (h1 ▸ h5 (val _ rfl))⟩

/-- **What was read for processing outside the script.**

意味: 文字列が `text`（CALL では無い）、引数が `args` で、テーブル `ts` と変数 `ns` に書く処理のために読んだ文が、契約 `C` の述べることをするものであること。`as` は、文字列が NULL でないことを確かめる。`xs` は、引数の値を `hs` のテーブルに入れる。`qs`、`gs`、`js` は、契約ごとの文である。契約の関数は、`rd` の、変数でない名前だけを
読む。先に書くテーブルを、後の関数が読むことはない。 -/
structure Serves (W : World) (S : Meaning → Tables) (P : String → Bool) (rd wr : String → Prop) (Q : Meaning → Prop) (Γ : Scene) (text : Option Expr) (args : List Expr) (ts ns : List String) (C : Claims) (as xs : List (List Nat × Reading α)) (hs : List (String × Ty))
    (qs : List (Quiet α)) (gs : List (Get α)) (js : List (Job α)) : Prop where
  worded : Wording (W.frozen S) S P wr Q Γ text as
  args : Each (fun (y : (List Nat × Reading α) × (String × Ty)) e => Argued (W.frozen S) S P wr Q Γ e y.1.2 y.2) (xs.zip hs) args
  length : xs.length = hs.length
  names : (hs.map (·.1)).Nodup
  fresh : ∀ h ∈ hs, h.1 ∉ Γ.vars.map (·.1)
  quiets : ∀ x ∈ qs, x.Read hs
  gets : ∀ x ∈ gs, x.Read P Γ hs
  jobs : ∀ j ∈ js, j.Read P wr Γ hs ∧ ∀ a ∈ j.first ++ j.writes, a.2.on = true
  temps : (temps js).Nodup
  tables : (js.map (·.table)).Nodup
  apart : Apart js
  reads : ∀ a ∈ C.asked, ∀ n ∈ (Source.asked a).names, rd n ∧ P n = false
  claims : C = ⟨qs.map (·.asked), gs.map (fun x => (x.asked, x.index)), js.map fun j => (j.asked, j.pos, j.types)⟩
  targets : ts = js.map (·.table) ∧ ns = gs.map (·.name)

/-- 意味: 外の処理のために読んだ文の、場所の並び。文字列の確認、引数、効果の無い処理の確認、変数への代入、取っておく結果、テーブルの順。 -/
def served (as xs : List (List Nat × Reading α)) (qs : List (Quiet α)) (gs : List (Get α)) (js : List (Job α)) : List (List Nat × Reading α) :=
  as ++ (xs ++ (qs.map (·.place) ++ (gs.map (·.place) ++ (js.flatMap (·.first) ++ js.flatMap (·.writes)))))

theorem tagged {β γ : Type} {R : β → γ → Prop} : ∀ {l : List β}, (∀ a ∈ l, ∃ b, R a b) → ∃ l' : List (β × γ), l'.map (·.1) = l ∧ ∀ x ∈ l', R x.1 x.2
  | [], _ => ⟨[], rfl, nofun⟩
  | a :: l, h => by
    obtain ⟨b, h1⟩ := h a List.mem_cons_self
    obtain ⟨l', rfl, h2⟩ := tagged fun a ha => h a (List.mem_cons_of_mem _ ha)
    exact ⟨(a, b) :: l', rfl, fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ h1) (h2 x)⟩

theorem tagged_each {β γ δ : Type} {R : β → γ → Prop} {R' : β → δ → Prop} {f : δ → γ} : ∀ {l : List β} {m : List γ}, Each R l m → (∀ a ∈ l, ∀ b, R a b → ∃ c, R' a c ∧ f c = b) →
    ∃ l' : List (β × δ), l'.map (·.1) = l ∧ l'.map (fun x => f x.2) = m ∧ ∀ x ∈ l', R' x.1 x.2
  | [], [], _, _ => ⟨[], rfl, rfl, nofun⟩
  | a :: l, b :: m, ⟨h1, h2⟩, h => by
    obtain ⟨d, h3, rfl⟩ := h a List.mem_cons_self b h1
    obtain ⟨l', rfl, rfl, h4⟩ := tagged_each h2 fun a ha => h a (List.mem_cons_of_mem _ ha)
    exact ⟨(a, d) :: l', rfl, rfl, fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ h3) (h4 x)⟩

/-- An answer, and an error where one is permitted. -/
theorem worst {A : Except Err (List (List Value)) → Prop} (h : ∃ r, A r) : ∃ r, A r ∧ ((∃ e, A (.error e)) → ∃ e, r = .error e) := by
  by_cases h' : ∃ e, A (.error e)
  · obtain ⟨e, h'⟩ := h'; exact ⟨_, h', fun _ => ⟨e, rfl⟩⟩
  · obtain ⟨r, h⟩ := h; exact ⟨r, h, fun h1 => absurd h1 h'⟩

theorem args_hands (hS : W.Fixed S) (hP : ∀ M n r, P n = true → ¬ S M n r) (hL : ∀ a k M, a.2.on = true → Can a k M → M.Limiting ∧ Q M) :
    ∀ {xs : List (List Nat × Reading α)} {hs : List (String × Ty)} {args : List Expr}, xs.length = hs.length → Each (fun (y : (List Nat × Reading α) × (String × Ty)) e => Argued W S P wr Q Γ e y.1.2 y.2) (xs.zip hs) args →
      ∃ us : List Handed, us.map (fun u => (u.table, u.type)) = hs ∧ Each (Hands W S P wr Can (places α) Γ) xs us ∧ ∀ {M m rs}, Each (fun e r => told (W.Eval M m e) r) args rs → Each (fun (u : Handed) r => u.value M m r) us rs
  | [], [], [], _, _ => ⟨[], rfl, trivial, fun {_ _ rs} h => by cases rs <;> exact h⟩
  | x :: xs, h :: hs, e :: args, hl, ⟨h1, h2⟩ => by
    obtain ⟨n, t⟩ := h
    obtain ⟨us, rfl, h3, h4⟩ := args_hands hS hP hL (by simpa using hl) h2
    obtain ⟨ho, hv, hn, rfl, ⟨e', ha, hp⟩, ht⟩ := h1
    obtain ⟨d, hd⟩ := hp.assign
    dsimp only at hd
    rw [hd] at hp
    obtain ⟨c1, c2, c3⟩ := hp.computes ha.type
    refine ⟨⟨n, e.type, fun M m => W.Given M m e.type .keep e⟩ :: us, rfl, ⟨hands_given hS hP hv hn ha.type ha.steady (fun m s k M hm hM => total_given (ht m s M hm (hL x k M ho hM).2)) hd c1 c2 c3 fun k M hM => ha.takes (hL x k M ho hM).1, h3⟩,
      fun {M m rs} h => ?_⟩
    match rs, h with
    | r :: rs, ⟨h5, h6⟩ =>
      refine ⟨given_own ⟨r, h5, ?_⟩, h4 h6⟩
      match r with
      | some (.ok v) => exact ⟨_, .inl rfl, rfl⟩
      | some (.error _) => rfl
      | none => rfl
  | [], [], _ :: _, _, h => h.elim
  | _ :: _, _ :: _, [], _, h => h.elim

theorem lookup_back {β : Type} : ∀ {l r : List (String × β)} {n : String}, (l.map (·.1)).Nodup → (l.reverse ++ r).lookup n = (l ++ r).lookup n
  | [], _, _, _ => rfl
  | (k, x) :: l, r, n, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, lookup_back h2, List.cons_append, List.lookup_append, List.lookup_cons, List.lookup_cons, List.lookup_append]
    split
    · rename_i e
      have : l.lookup n = none := List.lookup_eq_none_iff.2 fun p hp => by
        obtain ⟨a, b⟩ := p; rw [bne_iff_ne]; intro e'; exact h1 (by rw [← beq_iff_eq.1 e, e']; exact List.mem_map.2 ⟨(a, b), hp, rfl⟩)
      rw [this]; rfl
    · rfl

theorem wrote_eq : ∀ (l : List (Job α × Fate)) (m : Memory), m.wrote l = { m with tables := (l.map fun x => (x.1.table, some x.2.content)).reverse ++ m.tables }
  | [], _ => rfl
  | x :: l, m => by
    show Memory.wrote _ l = _
    rw [wrote_eq l]; simp

/-- What the variables get is the value itself. -/
theorem held_itself (hm : Like W S P wr Γ m s) {l : List (Get α)} (hl : ∀ x ∈ l, x.Read P Γ hs) {vs : List Value} (h1 : vs.length = l.length) {r : Except Err (List Value)} (h : Held m (l.map (·.name)) vs (some r)) : r = .ok vs := by
  have hh : Holds Γ.vars (l.map (·.name)) (l.map fun x => (x.type, .keep)) := by
    clear h h1
    induction l with
    | nil => trivial
    | cons x l ih => exact ⟨(hl x List.mem_cons_self).sees, ih fun y hy => hl y (List.mem_cons_of_mem _ hy)⟩
  obtain ⟨xs, h2, h3⟩ := hm.found hh
  unfold Held at h
  rw [h2] at h
  obtain ⟨zs, h4, h5⟩ := h
  have h6 : zs = vs.map fun v => some (.ok v) := by
    clear h5 h2 hh
    induction l generalizing xs vs zs with
    | nil => match xs, vs, zs, h3, h1, h4 with | [], [], [], _, _, _ => rfl
    | cons x l ih =>
      match xs, vs, zs, h3, h1, h4 with
      | y :: xs, v :: vs, z :: zs, h3, h1, ⟨⟨b, w, h5, h6⟩, h7⟩ =>
        simp only [List.map_cons, List.cons.injEq] at h3
        rw [ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) (by simpa using h1) xs h3.2 zs h7, h6, List.map_cons]
        obtain ⟨e1, e2⟩ := Prod.mk.inj h3.1
        have h8 := (hl x List.mem_cons_self).type
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h8.1
        have hw : w = .ok v := by
          rw [e1, e2, ite_self] at h5
          have h9 : Core.Row.write [v] [q] = some [v] := by
            refine write_same ?_ v
            have h10 := h8.2.1
            have h11 := h8.2.2
            revert hq h10 h11
            cases x.type <;> intro hq h10 h11 <;> first | (simp only [Ty.steady, hq, Option.all_some] at h10; exact h10) | cases h11
          replace h5 : w = .ok v ∨ w = writtenAs x.type v := by cases v <;> exact h5
          rcases h5 with h5 | h5
          · exact h5
          · unfold writtenAs at h5; rw [hq] at h5; dsimp only at h5; rw [h9] at h5; exact h5
        rw [hw]
  rcases h5 with ⟨us, h7, h8⟩ | ⟨e, h7, _⟩ | ⟨h7, _⟩
  · cases h8
    rw [h6] at h7
    exact congrArg _ ((List.map_inj_right fun a b h => by cases h; rfl).1 h7).symm
  · rw [h6] at h7; obtain ⟨_, _, h⟩ := List.mem_map.1 h7; cases h
  · rw [h6] at h7; obtain ⟨_, _, h⟩ := List.mem_map.1 h7; cases h

/-- **Processing outside the script, by the statements that were read for its contracts.**

題名: 文字列が NULL でないことを確かめ、引数の値を取っておき、契約の関数の呼び出しの答えを、変数とテーブルに入れると読んだものは、外の処理が契約の述べるとおりにするなら、その処理に対応する

変数:
* `name`、`text`、`args` — 外の処理の名前と、`EXECUTE IMMEDIATE` ならその文字列の式と、引数の式
* `ts`、`ns` — 契約が、書くと述べるテーブルと変数
* `C` — 契約の述べること
* `as` — 文字列を確かめる文の場所
* `xs` — 引数の値を入れる文の場所
* `qs`、`gs`、`js` — 契約ごとに読んだ文
* `Can` — 場所ごとの、選べる意味 -/
theorem outside_matched (hS : W.Still rd wr S) (hP : ∀ M n r, P n = true → ¬ S M n r) (hC : ∀ a j k, a.2.on = true → Can a j (W.meaning j k none)) (hL : ∀ a k M, a.2.on = true → Can a k M → M.Limiting ∧ Q M) (hJ : ∀ j k, (W.meaning j k none).Judging)
    {name : String} {text : Option Expr} {args : List Expr} {ts ns : List String} {C : Claims} (hk : W.Keeps wr name C) (hz : Γ.zone = none) (hg : Γ.saved = none) (hd : text.isSome = true → Γ.depth + 1 < depthLimit) (hu : ∀ e ∈ text.toList ++ args, e.Meets (.within rd))
    {as xs : List (List Nat × Reading α)} {hs : List (String × Ty)} {qs : List (Quiet α)} {gs : List (Get α)} {js : List (Job α)} (hr : Serves W S P rd wr Q Γ text args ts ns C as xs hs qs gs js) :
    Matched W S P rd wr Can (places α) Γ (.outside name text args ts ns) ((served as xs qs gs js).foldr .stmt .done) Γ := by
  refine .outside (Sim.of fun n m σ hm o ho => ?_)
  obtain ⟨below, -, e⟩ := run_below W n
  rw [e] at ho
  change W.Outside m name text args ts ns o at ho
  rcases ho with ⟨h, -⟩ | ⟨m', N, ha', hN, ho⟩
  · rcases h with h | ⟨h1, h2⟩
    · rw [hm.1.choose_spec.2.saved.trans hg] at h; cases h
    · have r2 : m.depth = Γ.depth := congrArg (·.2.1) hm.1.choose_spec.2.rest
      have := hd h1
      omega
  obtain ⟨st, hl0, hm1, hpast, -⟩ := hm.even ha'
  refine Meets.lag (s0 := (st, m'.clock)) ?_ hl0
  have hms : m'.saved = none := hm1.saved.trans hg
  obtain ⟨k, hk1⟩ : ∃ k, k = m'.now := ⟨_, rfl⟩
  have hc : m'.clock = k := by unfold Memory.clock; rw [hms]; exact hk1.symm
  have hN : N = W.meaning k k none := by
    unfold World.At at hN; rw [hms] at hN
    rw [hN, hk1]; exact congrArg _ (hm1.zone.trans hz)
  have hj : m'.clock ≤ k := Nat.le_of_eq hc
  have can : ∀ {a : List Nat × Reading α}, a.2.on = true → Can a k N := fun h => hN ▸ hC _ k k h
  -- what follows the text
  suffices main : ∀ o, answered (All (fun e => told (W.Eval N m' e)) args) (fun r o => match r with
      | .error _ => o = .failed m'
      | .ok vs => answered (told (W.outside name vs (m'.tables.tables (W.before m'.tables N)))) (fun x o => match x with
        | .ok x => answered (Held m' ns x.2) (fun r o => match r with
          | .ok vs => o = .on ({ m' with tables := ts.zip x.1 ++ m'.tables }.put (ns.zip vs))
          | .error _ => Spoilt m' ts ns o) o
        | .error _ => Spoilt m' ts ns o) o) o → Meets (Level W S P wr Γ) (readsAny Can (W.Off P) (places α) W.there S) ((served [] xs qs gs js).foldr .stmt .done) (st, m'.clock) o by
    have he : ∀ e, text = some e → ∀ r, W.Eval N m' e r → (W.frozen S).Eval N m' e r := fun e h r h' => by rwa [eval_same hS hm1.wrote (hu e (by rw [h]; exact List.mem_cons_self))] at h'
    have hw := hr.worded
    revert he ho hw
    generalize as = l
    intro ho he hw
    cases hw with
    | call =>
      rcases ho with ⟨r, h, ho⟩ | ⟨h, -⟩
      · cases h; exact main o ho
      · cases h
    | @text e a h1 h2 h3 h4 =>
      obtain ⟨cmd, kc, b, h5, h6, h7⟩ := h3
      have hv : ∀ r, W.Eval N m' e r → _ := fun r h => worded_ends (W := W.frozen S) (Can := Can) (fun _ => rfl) hP (hN ▸ hJ k k) (can h1) hj (Like.frozen.1 hm1) h2 h5 h6 h7 (he e rfl r h)
      have fails : (∃ u, (readsAny Can (W.Off P) (places α) W.there S).Ends (.stmt a .done) (st, m'.clock) (.fail u)) → Meets (Level W S P wr Γ) (readsAny Can (W.Off P) (places α) W.there S) ((Flow.stmt a .done).append ((served [] xs qs gs js).foldr .stmt .done)) (st, m'.clock) o :=
        fun ⟨u, h⟩ => .fail ⟨u, Walk.ends_append.2 (.inl ⟨u, rfl, h⟩)⟩
      show Meets _ _ ((Flow.stmt a .done).append ((served [] xs qs gs js).foldr .stmt .done)) _ _
      rcases ho with ⟨r, ⟨x, h8, h9⟩, ho⟩ | ⟨-, rfl⟩
      rotate_left
      · exact Meets.quiet nofun nofun
      match x, h8, h9 with
      | some (.ok x), h8, h9 =>
        rcases hv _ h8 with ⟨⟨v, e1⟩, h10⟩ | h10
        · cases e1; cases h9
          have h11 := main o ho
          rw [← hc] at h10
          exact ⟨fun t e => (h11.1 t e).imp (fun ⟨u, h, h'⟩ => ⟨u, Walk.ends_append.2 (.inr ⟨_, h10, h⟩), h'⟩) fun ⟨u, h⟩ => ⟨u, Walk.ends_append.2 (.inr ⟨_, h10, h⟩)⟩,
            fun h => (h11.2 h).imp fun u h => Walk.ends_append.2 (.inr ⟨_, h10, h⟩)⟩
        · exact fails h10
      | some (.error d), h8, _ =>
        rcases hv _ h8 with ⟨⟨v, e1⟩, -⟩ | h10
        · cases e1
        · exact fails h10
      | none, _, h9 => cases h9
  clear ho o
  intro o ho
  obtain ⟨us, hus, hh, hval⟩ := args_hands (W := W.frozen S) (fun _ => rfl) hP hL hr.length hr.args
  have hxs : ∀ a ∈ xs, a.2.on = true := fun a ha => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
    obtain ⟨_, _, h⟩ := each_index hr.args (i := i) (a := (xs[i], hs[i]'(hr.length ▸ hi))) (List.getElem?_zip_eq_some.2 ⟨List.getElem?_eq_getElem hi, List.getElem?_eq_getElem _⟩)
    exact h.on
  rcases ho with ⟨r, ⟨rs, h1, h2⟩, h3⟩ | ⟨-, rfl⟩
  rotate_left
  · exact Meets.quiet nofun nofun
  have h1' : Each (fun e r => told ((W.frozen S).Eval N m' e) r) args rs := Each.mono_mem (fun e he r h => by rwa [eval_same hS hm1.wrote (hu e (List.mem_append_right _ he))] at h) h1
  have h4 := hval h1'
  have h5 : none ∉ rs := fun hn => by
    obtain ⟨i, hi, h6⟩ := List.mem_iff_getElem.1 hn
    have hl : i < us.length := by rw [Each.length h4]; exact hi
    have hx : i < xs.length := by rw [Each.length hh]; exact hl
    obtain ⟨u, h7, h8⟩ := each_index hh (List.getElem?_eq_getElem hx)
    obtain ⟨r, h9, h10⟩ := each_index h4 h7
    rw [List.getElem?_eq_getElem hi, h6] at h9
    cases h9
    exact h8.total _ _ k N (Like.frozen.1 hm1) (can (hxs _ (List.getElem_mem hx))) h10
  have hus1 : us.map (·.table) = hs.map (·.1) := by rw [← hus, List.map_map]; rfl
  unfold served
  rw [List.nil_append, foldr_append]
  have ends := hands_ends (W := W.frozen S) (s := st) hh (fun a ha => can (hxs a ha)) (by rw [hus1]; exact hr.names) (fun n hn => by rw [hus1] at hn; obtain ⟨h, h6, rfl⟩ := List.mem_map.1 hn; exact hr.fresh h h6) (Like.frozen.1 hm1) hj h4 h5
  have early : ∀ {f}, (∃ u, (readsAny Can (W.Off P) (places α) W.there S).Ends (xs.foldr Flow.stmt Flow.done) (st, m'.clock) (.fail u)) → Meets (Level W S P wr Γ) (readsAny Can (W.Off P) (places α) W.there S) ((xs.foldr Flow.stmt Flow.done).append f) (st, m'.clock) o := fun {f} ⟨u, h⟩ =>
    .fail ⟨u, Walk.ends_append.2 (.inl ⟨u, rfl, h⟩)⟩
  rcases ends with ⟨vs, ⟨s1, i⟩, rfl, hl, h6, h7, h8, h9, h10⟩ | h6
  rotate_left
  · exact early h6
  replace h8 := Like.frozen.2 h8
  dsimp only at h7 h8 h9 h10
  -- the arguments have values
  obtain ⟨rfl⟩ : r = .ok vs := by
    rcases h2 with ⟨vs', h11, h12⟩ | ⟨e, h11, _⟩ | ⟨h11, _⟩
    · cases h12; exact congrArg _ ((List.map_inj_right fun a b h => by cases h; rfl).1 h11).symm
    · obtain ⟨_, _, h⟩ := List.mem_map.1 h11; cases h
    · obtain ⟨_, _, h⟩ := List.mem_map.1 h11; cases h
  have hvs : Each (fun (h : String × Ty) v => s1.lookup h.1 = some (some [[heldAs h.2 v]])) hs vs := by
    rw [← hus]
    clear hus hus1 hh hval h4 h1 h1' h2 h5 h6 h10 h3
    induction us generalizing vs with
    | nil => cases vs with | nil => trivial | cons _ _ => simp at hl
    | cons u us ih =>
      match vs, hl with
      | v :: vs, hl => exact ⟨h9 (u, v) List.mem_cons_self, ih vs (by simpa using hl) fun x hx => h9 x (List.mem_cons_of_mem _ hx)⟩
  have moves : ∀ a ∈ C.asked, ∀ r, a.Answers N (m'.tables.tables (W.before m'.tables N)) vs r → Given? S N s1 vs a r := fun a ha r h =>
    Source.Answers.moves (a := .asked a) (fun n hn r h => h8.tables.tables hP N ((tables_same hS hm1.wrote.1 N n r (hr.reads a ha n hn).1).1 h)) h
  have low : ∀ a ∈ C.asked, ∀ n ∈ (Source.asked a).names, P n = false := fun a ha n hn => (hr.reads a ha n hn).2
  have hC1 : (∀ x ∈ qs, x.asked ∈ C.asked) ∧ (∀ x ∈ gs, x.asked ∈ C.asked) ∧ ∀ j ∈ js, j.asked ∈ C.asked := by
    rw [hr.claims]; unfold Claims.asked
    refine ⟨fun x hx => List.mem_append_left _ (List.mem_map_of_mem hx), fun x hx => List.mem_append_right _ (List.mem_append_left _ ?_), fun x hx => List.mem_append_right _ (List.mem_append_right _ ?_)⟩
    · rw [List.map_map]; exact List.mem_map_of_mem (f := fun x : Get α => x.asked) hx
    · rw [List.map_map]; exact List.mem_map_of_mem (f := fun x : Job α => x.asked) hx
  -- the statements for the contracts, for any choice of what is permitted
  have go : ∀ (lq : List (Quiet α × Except Err (List (List Value)))) (lg : List (Get α × Value × Prop)) (lj : List (Job α × Fate)), lq.map (·.1) = qs → lg.map (·.1) = gs → lj.map (·.1) = js →
      (∀ x ∈ lq, Given? S N s1 vs x.1.asked x.2) → (∀ x ∈ lg, Comes (Given? S N s1 vs x.1.asked) (Only x.1.index) x.2.1 x.2.2) → (∀ x ∈ lj, x.2.Of (Given? S N s1 vs x.1.asked) x.1 ∧ x.2.Even x.1) →
      Goes W S P wr Γ Can k (Steadfast P hs s1) (fun _ => True) m' ((m'.put (lg.map fun x => (x.1.name, x.2.1))).wrote lj) ((∀ x ∈ lq, ∃ t, x.2 = .ok t) ∧ (∀ x ∈ lg, x.2.2) ∧ ∀ x ∈ lj, x.2.Fine x.1)
        ((qs.map (·.place) ++ (gs.map (·.place) ++ (js.flatMap (·.first) ++ js.flatMap (·.writes)))).foldr .stmt .done) := by
    intro lq lg lj eq eg ej h1 h2 h3
    have mq : ∀ x ∈ lq, x.1 ∈ qs := fun x hx => eq ▸ List.mem_map_of_mem hx
    have mg : ∀ x ∈ lg, x.1 ∈ gs := fun x hx => eg ▸ List.mem_map_of_mem hx
    have mj : ∀ x ∈ lj, x.1 ∈ js := fun x hx => ej ▸ List.mem_map_of_mem hx
    have a1 := goes_quiets (W := W) (S := S) (P := P) (wr := wr) (Γ := Γ) (Can := Can) (c := k) (m := m') (hN ▸ hJ k k) hvs (l := lq) fun x hx =>
      ⟨hr.quiets _ (mq x hx), can (hr.quiets _ (mq x hx)).1, low _ (hC1.1 _ (mq x hx)), h1 x hx⟩
    have a2 := goes_all_gets (W := W) (S := S) (P := P) (wr := wr) (Γ := Γ) (Can := Can) (c := k) hr.fresh hvs (l := lg) (m := m') fun x hx =>
      ⟨hr.gets _ (mg x hx), can (hr.gets _ (mg x hx)).on, low _ (hC1.2.1 _ (mg x hx)), h2 x hx⟩
    have a3 := goes_firsts (W := W) (S := S) (P := P) (wr := wr) (Γ := Γ) (Can := Can) (c := k) (m := m'.put (lg.map fun x => (x.1.name, x.2.1))) hvs (l := lj) (K := Steadfast P hs s1)
      (fun x hx => ⟨(hr.jobs _ (mj x hx)).1, fun a ha => can ((hr.jobs _ (mj x hx)).2 a (List.mem_append_left _ ha)), low _ (hC1.2.2 _ (mj x hx)), (h3 x hx).1⟩) (by rw [ej]; exact hr.temps) (fun _ h => h)
      (fun t t' he h => ⟨fun x hx => (he _).trans (h.1 x hx), fun n hn => (he n).trans (h.2 n hn)⟩) fun t n hn w h => by
        rw [ej] at hn
        obtain ⟨j, hj, h11⟩ := List.mem_filterMap.1 hn
        obtain ⟨⟨n', w'⟩, h12, rfl⟩ := Option.map_eq_some_iff.1 h11
        have h13 := (hr.jobs j hj).1.first
        rw [h12] at h13
        exact ⟨fun x hx => (lookup_past fun e => h13.2.2.2.1 (List.mem_map.2 ⟨x, hx, e⟩)).trans (h.1 x hx), fun k hk => (lookup_past fun e => by rw [e, h13.2.1] at hk; cases hk).trans (h.2 k hk)⟩
    have hP' : ∀ h ∈ hs, P h.1 = true := fun h hh' => by
      rw [← hus] at hh'
      obtain ⟨u, h11, rfl⟩ := List.mem_map.1 hh'
      obtain ⟨_, _, h12⟩ := Each.of_mem hh u h11
      exact h12.own
    have a4 := goes_tables (W := W) (S := S) (P := P) (wr := wr) (Γ := Γ) (Can := Can) (c := k) (M := N) hvs hP' (l := lj) (m := m'.put (lg.map fun x => (x.1.name, x.2.1)))
      (fun x hx => ⟨(hr.jobs _ (mj x hx)).1, fun a ha => can ((hr.jobs _ (mj x hx)).2 a (List.mem_append_right _ ha)), (h3 x hx).2⟩) (by rw [ej]; exact hr.apart) fun x hx => (h3 x hx).1
    have e1 : lq.map (·.1.place) = qs.map (·.place) := by rw [← eq, List.map_map]; rfl
    have e2 : lg.map (·.1.place) = gs.map (·.place) := by rw [← eg, List.map_map]; rfl
    have e3 : lj.flatMap (·.1.first) = js.flatMap (·.first) := by rw [← ej, List.flatMap_map]
    have e4 : lj.flatMap (·.1.writes) = js.flatMap (·.writes) := by rw [← ej, List.flatMap_map]
    rw [e1] at a1; rw [e2] at a2; rw [e3] at a3; rw [e4] at a4
    rw [foldr_append, foldr_append, foldr_append]
    intro t i hi hm hK
    -- what was kept stands only where it did not fail
    rcases a1 t i hi hm hK with ⟨g1, t1, i1, q1, q2, q3, q4⟩ | ⟨u, q1⟩
    rotate_left
    · exact .inr ⟨u, Walk.ends_append.2 (.inl ⟨u, rfl, q1⟩)⟩
    rcases a2 t1 i1 q1 q3 q4 with ⟨g2, t2, i2, w1, w2, w3, w4⟩ | ⟨u, w1⟩
    rotate_left
    · exact .inr ⟨u, Walk.ends_append.2 (.inr ⟨_, q2, Walk.ends_append.2 (.inl ⟨u, rfl, w1⟩)⟩)⟩
    rcases a3 t2 i2 w1 w3 w4 with ⟨g3, t3, i3, z1, z2, z3, z4⟩ | ⟨u, z1⟩
    rotate_left
    · exact .inr ⟨u, Walk.ends_append.2 (.inr ⟨_, q2, Walk.ends_append.2 (.inr ⟨_, w2, Walk.ends_append.2 (.inl ⟨u, rfl, z1⟩)⟩)⟩)⟩
    have st : Standing s1 hs lj t3 := ⟨z4.1.1, fun x hx => by
      have h11 := z4.2 x hx
      have h12 := g3 x hx
      cases ht : x.1.temp with
      | none => exact fun n hn => z4.1.2 n (low _ (hC1.2.2 _ (mj x hx)) n hn)
      | some n => rw [ht] at h12; exact ⟨h12 rfl, h11 n ht⟩⟩
    rcases a4 t3 i3 z1 z3 st with ⟨g4, t4, i4, y1, y2, y3, y4⟩ | ⟨u, y1⟩
    · exact .inl ⟨⟨g1, g2, fun x hx => ⟨g4 x hx, g3 x hx⟩⟩, t4, i4, y1, Walk.ends_append.2 (.inr ⟨_, q2, Walk.ends_append.2 (.inr ⟨_, w2, Walk.ends_append.2 (.inr ⟨_, z2, y2⟩)⟩)⟩), y3, y4⟩
    · exact .inr ⟨u, Walk.ends_append.2 (.inr ⟨_, q2, Walk.ends_append.2 (.inr ⟨_, w2, Walk.ends_append.2 (.inr ⟨_, z2, y1⟩)⟩)⟩)⟩
  have join : ∀ {f x}, (readsAny Can (W.Off P) (places α) W.there S).Ends f (s1, i) x → (readsAny Can (W.Off P) (places α) W.there S).Ends ((xs.foldr Flow.stmt Flow.done).append f) (st, m'.clock) x := fun h => Walk.ends_append.2 (.inr ⟨_, h6, h⟩)
  have stay : Steadfast P hs s1 s1 := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  rcases h3 with ⟨x, hx, h3⟩ | ⟨-, rfl⟩
  rotate_left
  · exact Meets.quiet nofun nofun
  have hful := hk m'.tables k vs x hm1.wrote.1 (by rw [← hN]; exact hx)
  rw [← hN] at hful
  cases x with
  | error e =>
    obtain ⟨h11, a, ha, e', h12⟩ := hful
    have pick : ∀ a ∈ C.asked, ∃ r, Given? S N s1 vs a r ∧ ((∃ e, Given? S N s1 vs a (.error e)) → ∃ e, r = .error e) := fun a ha => worst ((h11 a ha).imp fun r => moves a ha r)
    obtain ⟨lq, eq, hq⟩ := tagged fun x hx => pick _ (hC1.1 x hx)
    obtain ⟨lg, eg, hg'⟩ := tagged (l := gs) (γ := Value × Prop) (R := fun x y => Comes (Given? S N s1 vs x.asked) (Only x.index) y.1 y.2 ∧ ((∃ e, Given? S N s1 vs x.asked (.error e)) → ¬ y.2)) fun x hx => by
      obtain ⟨r, h13, h14⟩ := pick _ (hC1.2.1 x hx)
      obtain ⟨v, g, h15, h16⟩ := comes_some (F := Only x.index) h13
      exact ⟨(v, g), h15, fun he hg => by obtain ⟨e, he⟩ := h14 he; obtain ⟨_, h, _⟩ := h16 hg; rw [he] at h; cases h⟩
    obtain ⟨lj, ej, hj'⟩ := tagged (l := js) (γ := Fate) (R := fun x f => (f.Of (Given? S N s1 vs x.asked) x ∧ f.Even x) ∧ ((∃ e, Given? S N s1 vs x.asked (.error e)) → ¬ f.Fine x)) fun x hx => by
      obtain ⟨r, h13, h14⟩ := pick _ (hC1.2.2 x hx)
      obtain ⟨f, h15, h16, h17⟩ := fate_some (hr.jobs x hx).1 h13
      exact ⟨f, ⟨h15, h16⟩, fun he => h17 (h14 he)⟩
    rcases go lq lg lj eq eg ej (fun x hx => (hq x hx).1) (fun x hx => (hg' x hx).1) (fun x hx => (hj' x hx).1) s1 i h7 h8 stay with ⟨⟨g1, g2, g3⟩, -⟩ | ⟨u, h13⟩
    · exfalso
      have h12 := moves a ha _ h12
      rw [hr.claims] at ha
      unfold Claims.asked at ha
      rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
        rw [← eq] at hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        obtain ⟨e, he⟩ := (hq y hy).2 ⟨_, h12⟩
        obtain ⟨t, ht⟩ := g1 y hy
        rw [he] at ht; cases ht
      rw [List.map_map, List.map_map] at ha
      rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
        rw [← eg] at hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact (hg' y hy).2 ⟨_, h12⟩ (g2 y hy)
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
        rw [← ej] at hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact (hj' y hy).2 ⟨_, h12⟩ (g3 y hy)
    · exact .fail ⟨u, join h13⟩
  | ok x =>
    obtain ⟨h11, h12, h13⟩ := hful
    rw [hr.claims] at h11 h12 h13
    obtain ⟨lq, eq, hq⟩ := tagged (l := qs) (R := fun x r => Given? S N s1 vs x.asked r) fun x hx => by
      obtain ⟨t, h⟩ := h11 _ (List.mem_map_of_mem hx)
      exact ⟨_, moves _ (hC1.1 x hx) _ h⟩
    have h12' : Each (fun (g : Get α) w => ∃ t, g.asked.Answers N (m'.tables.tables (W.before m'.tables N)) vs (.ok t) ∧ Only g.index t w) gs x.2 := Each.map_left.2 h12
    have h13' : Each (fun (j : Job α) d => ∃ e t, d = some e ∧ j.asked.Answers N (m'.tables.tables (W.before m'.tables N)) vs (.ok t) ∧ Becomes j.pos j.types t e) js x.1 := Each.map_left.2 h13
    obtain ⟨lg, eg, ev, hg'⟩ := tagged_each (f := fun y : Value × Prop => y.1) (R' := fun (x : Get α) y => Comes (Given? S N s1 vs x.asked) (Only x.index) y.1 y.2) h12' fun x hx w ⟨t, h14, h15⟩ =>
      ⟨(w, True), .inl ⟨trivial, t, moves _ (hC1.2.1 x hx) _ h14, h15⟩, rfl⟩
    obtain ⟨lj, ej, ec, hj'⟩ := tagged_each (f := fun f : Fate => some f.content) (R' := fun (x : Job α) f => f.Of (Given? S N s1 vs x.asked) x ∧ f.Even x) h13' fun x hx d ⟨e, t, h14, h15, h16⟩ => by
      obtain ⟨f, h17, h18, h19⟩ := fate_of (hr.jobs x hx).1 (A := Given? S N s1 vs x.asked) (moves _ (hC1.2.2 x hx) _ h15) h16
      exact ⟨f, ⟨h17, h18⟩, by rw [h19, h14]⟩
    rcases go lq lg lj eq eg ej hq hg' hj' s1 i h7 h8 stay with ⟨-, t, i', h14, h15, h16, -⟩ | ⟨u, h14⟩
    rotate_left
    · exact .fail ⟨u, join h14⟩
    rcases h3 with ⟨r, h17, h3⟩ | ⟨-, rfl⟩
    rotate_left
    · exact Meets.quiet nofun nofun
    obtain rfl := held_itself hm1 hr.gets (by rw [← ev, ← eg]; simp) (hr.targets.2 ▸ h17)
    subst h3
    refine ⟨fun t' ht' => .inl ⟨(t, i'), join h15, Like.level (s := (t, i')) ?_ ?_⟩, nofun⟩
    · cases ht'
      have e1 : ns.zip x.2 = lg.map fun x => (x.1.name, x.2.1) := by rw [hr.targets.2, ← eg, ← ev, List.map_map, List.zip_map']; rfl
      have e2 : ts.zip x.1 = lj.map fun x => (x.1.table, some x.2.content) := by rw [hr.targets.1, ← ej, ← ec, List.map_map, List.zip_map']; rfl
      rw [e1, e2]
      rw [wrote_eq] at h16
      exact h16.same (st := (lj.map fun x => (x.1.table, some x.2.content)) ++ m'.tables) fun n => (lookup_back (by rw [List.map_map]; have := hr.tables; rw [← ej, List.map_map] at this; exact this)).symm
    · cases ht'
      exact ⟨Nat.le_trans h14 (Nat.le_of_eq hc.symm), Nat.le_of_eq (hc.trans hk1)⟩

end Flowtract.GoogleSql.Tree.Reference
