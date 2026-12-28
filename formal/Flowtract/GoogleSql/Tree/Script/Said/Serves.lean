import Flowtract.GoogleSql.Tree.Script.Said.Outside
import Flowtract.GoogleSql.Tree.Script.Said.Meanings

/-!
# Flowtract.GoogleSql.Tree.Script.Said.Serves — the check that statements serve the contracts of processing outside the script

`servesB` computes, from the trees the analyzer gave, what `outside_matched` asks of the statements that were read for a CALL or a computed text: the claims of the contracts and the parts of `Serves`. What it does not decide are the
sets of tables that are read and written (`rd`, `wr`), which are hypotheses of `servesB_ok`. Nothing applies it to a delivered translation yet, and the statement `ASSERT (e) IS NOT NULL`, which is written before those of an EXECUTE IMMEDIATE, belongs to none of its lists. `judging_meaning`: the meaning of a node knows IS NULL and NOT.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each SqlType)

/-- 題名: 契約が宣言していなければ、`IS NULL` と `NOT` は、どの世界でもその意味を持つ

変数:
* `D` — 登録された宣言
* `w` — 世界
* `node` — ノード -/
theorem judging_meaning {D : Decls} {w : Core.World} {node : String} (hD : ∀ e ∈ D.externs, e.name ≠ "GoogleSQL:$is_null" ∧ e.name ≠ "GoogleSQL:$not") : (meaning D w node).Judging := by
  constructor
  · intro f t v hf hs
    have h1 : scalarCallee D f = none := leaf_of (List.all_eq_true.2 fun e he => decide_eq_true (by rw [hf]; exact (hD e he).1))
    have h2 : freshOf f.name = none := by rw [hf]; decide +kernel
    have h3 : typedOf f = none := by
      unfold typedOf
      rw [hf]
      cases f.sig.ret.type.bind (·.sql?) with
      | none => rfl
      | some u => cases (expand f.sig.args []).mapM (·.bind (·.sql?)) <;> rfl
    simp only [meaning, h1, h2]
    refine ⟨.fn .isNull, ?_, rfl⟩
    unfold calledFor
    rw [h3, hf, hs]
    rfl
  · intro f t b hf hs
    have h1 : scalarCallee D f = none := leaf_of (List.all_eq_true.2 fun e he => decide_eq_true (by rw [hf]; exact (hD e he).2))
    have h2 : freshOf f.name = none := by rw [hf]; decide +kernel
    have h3 : typedOf f = none := by
      unfold typedOf
      rw [hf]
      cases f.sig.ret.type.bind (·.sql?) with
      | none => rfl
      | some u => cases (expand f.sig.args []).mapM (·.bind (·.sql?)) <;> rfl
    simp only [meaning, h1, h2]
    refine ⟨.fn .not, ?_, rfl⟩
    unfold calledFor
    rw [h3, hf, hs]
    rfl

variable {α : Type} {W : World} {S : Meaning → Tables} {P : String → Bool} {rd wr : String → Prop} {Γ : Scene} {Q : Meaning → Prop} {hs : List (String × Ty)}

/-- 意味: `Holding` の検査。 -/
def holdingB (hs : List (String × Ty)) (x : Reading α) : Bool := hs.all fun h => decide (x.vars h.1 = some h.2)

theorem holdingB_ok {x : Reading α} (h : holdingB hs x = true) : Holding hs x := fun a ha => of_decide_eq_true (List.all_eq_true.1 h a ha)

/-- 意味: 引数の式 `e` のために読んだ文 `x` が、`Argued` の形なら、値を入れるテーブルと型。 -/
def arguedB (P : String → Bool) (n : Nat) (ok : Fn → List Int → Ty → Nat → Bool) (okc : Ty → Ty → Bool → Bool) (Γ : Scene) (e : Expr) (x : Reading α) : Option (String × Ty) :=
  if x.on then
    match putsOf x.stmt with
    | some (d, t, e') => if P d = true ∧ t.sql?.isSome = true ∧ Ty.steady t = true ∧ e.type = t ∧ Expr.same n e e' = true ∧ settledB ok okc (Γ.vars.map fun y => (y.1, y.2.1)) n e = true then some (d, t) else none
    | none => none
  else none

theorem arguedB_ok {n : Nat} {ok : Fn → List Int → Ty → Nat → Bool} {okc : Ty → Ty → Bool → Bool} (hQ : ∀ M, Q M → M.Settles ok okc) {e : Expr} {x : Reading α} {h : String × Ty} (hx : arguedB P n ok okc Γ e x = some h)
    (hv : VarTypes.Sees x.vars Γ) : Argued W S P wr Q Γ e x h := by
  unfold arguedB at hx
  split at hx
  · rename_i h0
    split at hx
    · rename_i h1
      split at hx
      · rename_i h2
        cases hx
        obtain ⟨h2, h3, h4, rfl, h5, h6⟩ := h2
        cases Expr.same_eq _ _ _ h5
        exact ⟨h0, hv, h2, rfl, ⟨_, ⟨h3, h4, .inl (coercion_own _), taken_keep (coercion_own _)⟩, putsOf_ok h1⟩, fun _ _ M hm hM => settledB_ok (hQ M hM) hm h6⟩
      · cases hx
    · cases hx
  · cases hx

/-- 意味: `Exists` の検査。行があるかを調べる走査を返す。 -/
def existsB : Expr → Option Scan
  | .call f _ [.call h _ [.subquery _ "EXISTS" [] none s]] => if (f.name = "GoogleSQL:$not" ∧ f.safe = false) ∧ h.name = "GoogleSQL:$is_null" ∧ h.safe = false then some s else none
  | _ => none

theorem existsB_ok {b : Expr} {s : Scan} (h : existsB b = some s) : Exists b s := by
  unfold existsB at h
  split at h
  · split at h
    · rename_i h0; cases h; exact ⟨_, _, _, _, _, rfl, h0⟩
    · cases h
  · cases h

/-- 意味: 効果の無い処理のために読んだ文 `x` から、関数の呼び出し。 -/
def quietB (hs : List (String × Ty)) (n : Nat) (x : List Nat × Reading α) : Option (Quiet α) :=
  if x.2.on = true ∧ holdingB hs x.2 = true then
    match x.2.stmt with
    | .other cmd => match ((Original.other cmd).value?.bind fun y => existsB y.2).bind (showsB hs n) with
      | some (.asked a, _) => some ⟨x, a⟩
      | _ => none
    | _ => none
  else none

theorem quietB_ok {n : Nat} {x : List Nat × Reading α} {q : Quiet α} (h : quietB hs n x = some q) : q.place = x ∧ q.Read hs := by
  unfold quietB at h
  split at h
  · rename_i h0
    split at h
    · rename_i cmd h1
      split at h
      · rename_i a ps h2
        cases h
        obtain ⟨s, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
        obtain ⟨⟨k, b⟩, h5, h6⟩ := Option.bind_eq_some_iff.1 h3
        exact ⟨rfl, h0.1, holdingB_ok h0.2, cmd, k, b, s, ps, h1, h5, existsB_ok h6, showsB_ok h4⟩
      · cases h
    · cases h
  · cases h

/-- 意味: 変数に入れるために読んだ文 `x` から、関数の呼び出し、答えの中の位置、変数。 -/
def getB (P : String → Bool) (Γ : Scene) (hs : List (String × Ty)) (n : Nat) (x : List Nat × Reading α) : Option (Get α) :=
  if x.2.on = true ∧ holdingB hs x.2 = true then
    match putsOf x.2.stmt with
    | some (d, t, .subquery t' "SCALAR" [] none s) => match s.head.cols, showsB hs n s with
      | [c], some (.asked a, ps) => match ps.lookup c.id with
        | some i => if t' = t ∧ P d = true ∧ (d, t, Core.Conv.keep) ∈ Γ.vars ∧ (t.sql?.isSome = true ∧ Ty.steady t = true ∧ heldIn t = t) ∧ i < a.width then some ⟨x, a, i, d, t⟩ else none
        | none => none
      | _, _ => none
    | _ => none
  else none

theorem getB_ok {n : Nat} {x : List Nat × Reading α} {g : Get α} (h : getB P Γ hs n x = some g) : g.place = x ∧ g.Read P Γ hs := by
  unfold getB at h
  split at h
  · rename_i h0
    split at h
    · rename_i h1
      split at h
      · rename_i h2 h3
        split at h
        · rename_i h4
          split at h
          · rename_i h5
            cases h
            obtain ⟨rfl, h5, h6, h7, h8⟩ := h5
            exact ⟨rfl, h0.1, holdingB_ok h0.2, h5, h6, h7, h8, _, _, _, putsOf_ok h1, h2, h4, showsB_ok h3⟩
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- 意味: 入れる値の式が、計算しない列だけなら、その列。 -/
def plainB : List Expr → Option (List Col)
  | [] => some []
  | .col c false :: es => (plainB es).map (c :: ·)
  | _ => none

theorem plainB_ok : ∀ {es : List Expr} {cs : List Col}, plainB es = some cs → es = cs.map fun c => .col c false
  | [], _, h => by cases h; rfl
  | .col c false :: es, _, h => by
    obtain ⟨cs, h1, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [plainB_ok h1]; rfl

/-- 意味: `Writes` の検査。書くテーブル、読むもの、列ごとの位置と型を返す。 -/
def writesB (hs : List (String × Ty)) (n : Nat) : List (Reading α) → Option (String × Source × List Nat × List SqlType)
  | [x] => if x.on = true ∧ holdingB hs x = true then
      match x.stmt with
      | .other (.create t .replace _ q) => (relaysB hs n q).map fun y => (t, y.1, y.2, q.types)
      | _ => none
    else none
  | [x, y] => if x.on = true ∧ y.on = true ∧ holdingB hs y = true then
      match x.stmt, y.stmt with
      | .other (.dml t .truncate), .other (.dml t' (.insert [(s, es)])) =>
        match showsB hs n s, plainB es with
        | some (src, ps), some cs => match cs.mapM fun c => ps.lookup c.id with
          | some pos => if t = t' ∧ t.name ∉ src.names ∧ t.name ∉ hs.map (·.1) then some (t.name, src, pos, t.types) else none
          | none => none
        | _, _ => none
      | _, _ => none
    else none
  | _ => none

theorem writesB_ok {n : Nat} {as : List (Reading α)} {t : String} {src : Source} {pos : List Nat} {ts : List SqlType} (h : writesB hs n as = some (t, src, pos, ts)) : Writes hs src pos ts t as := by
  unfold writesB at h
  split at h
  · split at h
    · rename_i h0
      split at h
      · rename_i h1
        obtain ⟨y, h2, h3⟩ := Option.map_eq_some_iff.1 h
        cases h3
        exact .makes h0.1 (holdingB_ok h0.2) h1 rfl (relaysB_ok h2)
      · cases h
    · cases h
  · split at h
    · rename_i h0
      split at h
      · rename_i h1 h2
        split at h
        · rename_i h3 h4
          split at h
          · rename_i h5
            split at h
            · rename_i h6
              cases h
              obtain ⟨rfl, h6, h7⟩ := h6
              rw [plainB_ok h4] at h2
              exact .refills h0.1 h0.2.1 (holdingB_ok h0.2.2) h1 h2 rfl rfl (showsB_ok h3) h5 h6 h7
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- 意味: テーブル 1 つのために読んだ文 `first`（どのテーブルに書くよりも先のもの）と `writes` から、`Job`。 -/
def jobB (P : String → Bool) (Γ : Scene) (hs : List (String × Ty)) (n : Nat) (x : List (List Nat × Reading α) × List (List Nat × Reading α)) : Option (Job α) :=
  if (x.1 ++ x.2).all (·.2.on) = true then
    match x.1, writesB hs n (x.2.map (·.2)) with
    | [], some (t, .asked a, pos, ts) => if pos.length = ts.length ∧ P t = false ∧ ∀ p ∈ pos, p < a.width then some { writes := x.2, asked := a, pos, types := ts, table := t } else none
    | _ :: _, some (t, .kept k w, pos1, ts) => match writesB hs n (x.1.map (·.2)) with
      | some (k', .asked a, pos0, ts0) => match pos1.mapM (pos0[·]?) with
        | some pos =>
          if k' = k ∧ (P t = false ∧ ∀ p ∈ pos, p < a.width) ∧ P k = true ∧ k ∉ Γ.vars.map (·.1) ∧ k ∉ hs.map (·.1) ∧ pos0.length = ts0.length ∧ w ≤ ts0.length ∧
              pos1.mapM (ts0[·]?) = some ts ∧ (∀ p ∈ pos0, p < a.width) ∧ ∀ p ∈ pos1, p < ts0.length then
            some { first := x.1, writes := x.2, asked := a, pos, types := ts, table := t, temp := some (k, w), pos0, types0 := ts0, pos1 } else none
        | none => none
      | _ => none
    | _, _ => none
  else none

theorem jobB_ok {n : Nat} {x : List (List Nat × Reading α) × List (List Nat × Reading α)} {j : Job α} (h : jobB P Γ hs n x = some j) (hw : wr j.table) (hf : ∀ c, Even j.types c → Γ.holds j.table (some (some c))) :
    j.first = x.1 ∧ j.writes = x.2 ∧ j.Read P wr Γ hs ∧ ∀ a ∈ j.first ++ j.writes, a.2.on = true := by
  unfold jobB at h
  split at h
  · rename_i h0
    replace h0 := List.all_eq_true.1 h0
    split at h
    · rename_i h1 h2
      split at h
      · rename_i h3
        cases h
        rw [h1] at h0
        exact ⟨h1.symm, rfl, ⟨writesB_ok h2, ⟨h3.2.1, hw⟩, h3.2.2, h3.1, hf, rfl⟩, h0⟩
      · cases h
    · rename_i h2
      split at h
      · rename_i h3
        split at h
        · rename_i h4
          split at h
          · rename_i h5
            cases h
            obtain ⟨rfl, h5, h6⟩ := h5
            exact ⟨rfl, rfl, ⟨writesB_ok h2, ⟨h5.1, hw⟩, h5.2, Each.length (mapM_some.1 h6.2.2.2.2.2.1), hf, writesB_ok h3, h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.1, h4, h6.2.2.2.2.2⟩, h0⟩
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- 意味: `Apart` の検査。 -/
def apartB : List (Job α) → Bool
  | [] => true
  | j :: l => l.all (fun i => i.temp.isSome || decide (j.table ∉ (Source.asked i.asked).names)) && apartB l

theorem apartB_ok : ∀ {l : List (Job α)}, apartB l = true → Apart l
  | [], _ => trivial
  | _ :: _, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    refine ⟨fun i hi ht => ?_, apartB_ok h2⟩
    have := List.all_eq_true.1 h1 i hi
    rw [ht] at this
    exact of_decide_eq_true (by simpa using this)

/-- 意味: `NotNull` の検査。NULL でないことを確かめる式を返す。 -/
def notNullB : Expr → Option Expr
  | .call f _ [.call h _ [e]] => if (f.name = "GoogleSQL:$not" ∧ f.safe = false) ∧ (h.name = "GoogleSQL:$is_null" ∧ h.safe = false) ∧ (partOf e).isNone = true then some e else none
  | _ => none

theorem notNullB_ok {b e : Expr} (h : notNullB b = some e) : NotNull b e := by
  unfold notNullB at h
  split at h
  · split at h
    · rename_i h0; cases h; exact ⟨Option.isNone_iff_eq_none.1 h0.2.2, _, _, _, _, rfl, h0.1, h0.2.1⟩
    · cases h
  · cases h

/-- 意味: `Wording` のうち、読んだ文から計算できるもの。 -/
def wordingB (n : Nat) : Option Expr → List (List Nat × Reading α) → Bool
  | none, [] => true
  | some e, [a] => a.2.on && match a.2.stmt with
    | .other cmd => match (Original.other cmd).value?.bind fun y => notNullB y.2 with
      | some e' => Expr.same n e e'
      | none => false
    | _ => false
  | _, _ => false

theorem wordingB_ok {n : Nat} {text : Option Expr} {as : List (List Nat × Reading α)} (h : wordingB n text as = true) (hv : ∀ x ∈ as, VarTypes.Sees x.2.vars Γ)
    (ht : ∀ e, text = some e → ∀ m s M, Like W S P wr Γ m s → Q M → ∃ r, W.Eval M m e r) : Wording W S P wr Q Γ text as := by
  unfold wordingB at h
  split at h
  · exact .call
  · rename_i e a
    obtain ⟨h0, h⟩ := Bool.and_eq_true_iff.1 h
    split at h
    · rename_i cmd h1
      split at h
      · rename_i e' h2
        obtain ⟨⟨k, b⟩, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
        cases Expr.same_eq _ _ _ h
        exact .text h0 (hv a List.mem_cons_self) ⟨cmd, k, b, h1, h3, notNullB_ok h4⟩ (ht e rfl)
      · cases h
    · cases h
  · cases h

/-- 意味: 契約の述べることのうち、読んだ文が使うもの。 -/
def claimsOf (qs : List (Quiet α)) (gs : List (Get α)) (js : List (Job α)) : Claims := ⟨qs.map (·.asked), gs.map (fun x => (x.asked, x.index)), js.map fun j => (j.asked, j.pos, j.types)⟩

/-- 意味: `Serves` のうち、読んだ文から計算できるもの。`text` は `EXECUTE IMMEDIATE` の文字列の式、`as` はその確認、`xs` は引数、`ys` は効果の無い処理の確認、`zs` は変数への代入、`ts` はテーブルごとの文。 -/
def servesB (P : String → Bool) (n : Nat) (ok : Fn → List Int → Ty → Nat → Bool) (okc : Ty → Ty → Bool → Bool) (Γ : Scene) (text : Option Expr) (args : List Expr) (as xs ys zs : List (List Nat × Reading α))
    (ts : List (List (List Nat × Reading α) × List (List Nat × Reading α))) : Option (List (String × Ty) × List (Quiet α) × List (Get α) × List (Job α)) :=
  match pairedB (fun e (x : List Nat × Reading α) => arguedB P n ok okc Γ e x.2) args xs with
  | none => none
  | some hs => match ys.mapM (quietB hs n), zs.mapM (getB P Γ hs n), ts.mapM (jobB P Γ hs n) with
    | some qs, some gs, some js =>
      if wordingB n text as = true ∧ (hs.map (·.1)).Nodup ∧ (∀ h ∈ hs, h.1 ∉ Γ.vars.map (·.1)) ∧ (temps js).Nodup ∧ (js.map (·.table)).Nodup ∧ apartB js = true ∧
          ∀ a ∈ (claimsOf qs gs js).asked, ∀ k ∈ (Source.asked a).names, P k = false then some (hs, qs, gs, js) else none
    | _, _, _ => none

/-- 題名: 検査を通った文は、契約の述べることをするものである

変数:
* `text`、`args` — 外の処理の文字列の式と、引数の式
* `as`、`xs`、`ys`、`zs`、`ts` — 読んだ文。文字列の確認、引数、効果の無い処理の確認、変数への代入、テーブルごと
* `r` — 検査の答え
* `ht` — 文字列の式に、値かエラーのどちらかがあること。問い合わせを含まない式については `settledB_ok` が示す
* `hr`、`hw` — 契約の関数が読むテーブルと、書くテーブルが、スクリプトの読み書きするテーブルのうちにあること
* `hf` — 書かれる行が、テーブルの内容について分かっていることに反しないこと -/
theorem servesB_ok {n : Nat} {ok : Fn → List Int → Ty → Nat → Bool} {okc : Ty → Ty → Bool → Bool} (hQ : ∀ M, Q M → M.Settles ok okc) {text : Option Expr} {args : List Expr} {as xs ys zs : List (List Nat × Reading α)}
    {ts : List (List (List Nat × Reading α) × List (List Nat × Reading α))} {r : List (String × Ty) × List (Quiet α) × List (Get α) × List (Job α)} (h : servesB P n ok okc Γ text args as xs ys zs ts = some r)
    (ht : ∀ e, text = some e → ∀ m s M, Like (W.frozen S) S P wr Γ m s → Q M → ∃ r, (W.frozen S).Eval M m e r) (hv : ∀ x ∈ as ++ xs, VarTypes.Sees x.2.vars Γ) (hr : ∀ a ∈ (claimsOf r.2.1 r.2.2.1 r.2.2.2).asked, ∀ k ∈ (Source.asked a).names, rd k) (hw : ∀ j ∈ r.2.2.2, wr j.table)
    (hf : ∀ j ∈ r.2.2.2, ∀ c, Even j.types c → Γ.holds j.table (some (some c))) :
    Serves W S P rd wr Q Γ text args (r.2.2.2.map (·.table)) (r.2.2.1.map (·.name)) (claimsOf r.2.1 r.2.2.1 r.2.2.2) as xs r.1 r.2.1 r.2.2.1 r.2.2.2 ∧
      served as xs r.2.1 r.2.2.1 r.2.2.2 = as ++ (xs ++ (ys ++ (zs ++ (ts.flatMap (·.1) ++ ts.flatMap (·.2))))) := by
  unfold servesB at h
  split at h
  · cases h
  rename_i hs h1
  split at h
  · rename_i qs gs js h2 h3 h4
    split at h
    · rename_i h5
      cases h
      obtain ⟨h0, h5, h6, h7, h8, h9, h10⟩ := h5
      obtain ⟨e1, e2⟩ := pairedB_ok h1
      replace h2 := mapM_some.1 h2
      replace h3 := mapM_some.1 h3
      replace h4 := mapM_some.1 h4
      have k2 : ys = qs.map (·.place) := by
        clear hr hw hf h10 h1 e1 e2
        induction ys generalizing qs with
        | nil => match qs, h2 with | [], _ => rfl
        | cons y ys ih => match qs, h2 with | q :: qs, ⟨a, b⟩ => rw [List.map_cons, (quietB_ok a).1, ← ih _ b]
      have k3 : zs = gs.map (·.place) := by
        clear hr hw hf h10 h7 h8 h9 h1 e1 e2
        induction zs generalizing gs with
        | nil => match gs, h3 with | [], _ => rfl
        | cons y ys ih => match gs, h3 with | q :: qs, ⟨a, b⟩ => rw [List.map_cons, (getB_ok a).1, ← ih _ b]
      have k4 : ts.flatMap (·.1) = js.flatMap (·.first) ∧ ts.flatMap (·.2) = js.flatMap (·.writes) := by
        clear hr h10 h1 e1 e2 h7 h8 h9
        induction ts generalizing js with
        | nil => match js, h4 with | [], _ => exact ⟨rfl, rfl⟩
        | cons y ys ih =>
          match js, h4 with
          | q :: qs, ⟨a, b⟩ =>
            obtain ⟨c1, c2⟩ := ih _ (fun j hj => hw j (List.mem_cons_of_mem _ hj)) (fun j hj => hf j (List.mem_cons_of_mem _ hj)) b
            obtain ⟨c3, c4, -⟩ := jobB_ok a (hw q List.mem_cons_self) (hf q List.mem_cons_self)
            simp only [List.flatMap_cons, c1, c2, c3, c4, and_self]
      refine ⟨⟨wordingB_ok h0 (fun x hx => hv x (List.mem_append_left _ hx)) ht, ?_, e1, h5, h6, fun q hq => ?_, fun g hg => ?_, fun j hj => ?_, h7, h8, apartB_ok h9, fun a ha k hk => ⟨hr a ha k hk, h10 a ha k hk⟩, rfl, rfl, rfl⟩, ?_⟩
      · exact Each.flip (each_imp (fun _ _ _ _ h => arguedB_ok hQ h.2 (hv _ (List.mem_append_right _ h.1))) e2)
      · obtain ⟨_, _, h⟩ := Each.of_mem h2 q hq; exact (quietB_ok h).2
      · obtain ⟨_, _, h⟩ := Each.of_mem h3 g hg; exact (getB_ok h).2
      · obtain ⟨_, _, h⟩ := Each.of_mem h4 j hj; exact (jobB_ok h (hw j hj) (hf j hj)).2.2
      · unfold served; rw [k2, k3, k4.1, k4.2]
    · cases h
  · cases h

end Flowtract.GoogleSql.Tree.Reference
