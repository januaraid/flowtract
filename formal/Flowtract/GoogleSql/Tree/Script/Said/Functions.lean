import Flowtract.GoogleSql.Tree.Script.ReferenceSaid
import Flowtract.GoogleSql.Tree.Script.NodeWorlds
import Flowtract.GoogleSql.Tree.Script.Read

/-!
# Flowtract.GoogleSql.Tree.Script.Said.Functions — statements that call functions of the script, in JavaScript too

The body of a function in JavaScript is text that no semantics here reads. What is known of it is a contract. In the written script it is a function whose definition calls the external
processing of that contract on all parameters (`HandsOver`): this file says what such a definition means, and that the places that use functions of the script correspond to what was read.

* `handed_ev` — a call has exactly the outcomes the outside gives for the values of the arguments: nothing is added (the same result for the same input, no failure, no NULL), nothing is lost.
* `handed_permitted` — so every outcome is one the contract permits, if the outside keeps the contract.
* `functions_matched` — what was read for one statement, whose calls have names of their own (`siteName`), permits what the functions of the script, under their own names (`functionOwn`), permit
  (`VarTypes.Sees`, which `Says` asks for at every place).
* **Every place has the meaning of its own time** (`timely_all` in `said_matched`): two statements that pass the same values may get different answers, and no `World.Agrees` is used. A built-in function of
  which only properties are known is such a case, too: its value is a part of the meaning.
* `RunWorld.with_conforms` — the answers of all statements are those of one world, and it keeps the contracts exactly if the worlds of the statements do so together (`Together`). A promise about a
  whole run is asked across the statements; it does not follow from the worlds one by one.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: ノードごとの世界 `v` での外部の答えが、合わせて契約 `cs` に従うこと。どの答えも契約が許すもので、`same` を宣言していれば、その範囲で引数が同じ 2 つの成功した呼び出しの結果は、
別のノードの世界の間でも、同じである。 -/
def Together (cs : List Contract) (v : String → World) : Prop := ∀ c ∈ cs,
  (∀ s a, c.TypedArgs a → c.Permits a ((v s.node).ext s c.callee a)) ∧
    ∀ k, c.same = some k → ∀ s s' a b t u, k.scope.Covers s s' → c.TypedArgs a → c.TypedArgs b → c.Alike k a b → (v s.node).ext s c.callee a = .ok t → (v s'.node).ext s' c.callee b = .ok u →
      c.SameResult t u

/-- 題名: 文ごとの世界の外部の答えが、合わせて契約に従うなら、答えをまとめた 1 つの世界も契約に従い、逆も言える

変数:
* `E` — もとの、実行の世界
* `ns` — 世界を替えるノード
* `w` — ノードごとの世界
* `cs` — 契約の全体 -/
theorem RunWorld.with_conforms {E : RunWorld} {ns : List String} {w : String → World} {cs : List Contract} :
    (E.with ns w).Conforms cs ↔ Together cs fun n => if n ∈ ns then w n else E.at n := by
  have e : ∀ (n : String) (s : Site) (c : Callee) (a : Args), ((E.with ns w).at n).ext s c a = (if s.node ∈ ns then w s.node else E.at s.node).ext s c a := fun n s c a => by
    simp only [RunWorld.with, RunWorld.at]; split <;> rfl
  constructor
  · intro h c hc
    obtain ⟨h1, h2⟩ := h "" c hc
    refine ⟨fun s a ha => ?_, fun k hk s s' a b t u g1 g2 g3 g4 g5 g6 => ?_⟩
    · have := h1 s a ha; rwa [e] at this
    · exact h2 k hk s s' a b t u g1 g2 g3 g4 (by rw [e]; exact g5) (by rw [e]; exact g6)
  · intro h n c hc
    obtain ⟨h1, h2⟩ := h c hc
    refine ⟨fun s a ha => ?_, fun k hk s s' a b t u g1 g2 g3 g4 g5 g6 => ?_⟩
    · rw [e]; exact h1 s a ha
    · rw [e] at g5 g6; exact h2 k hk s s' a b t u g1 g2 g3 g4 g5 g6

/-- 題名: どの契約も、1 つの文の中を超える約束をしていないなら、文ごとの世界がそれぞれ契約に従うだけで、合わせて従う

変数:
* `cs` — 契約の全体
* `v` — ノードごとの世界 -/
theorem together_of {cs : List Contract} {v : String → World} (hv : ∀ n, (v n).Conforms cs) (hs : ∀ c ∈ cs, ∀ k, c.same = some k → k.scope = .statement) : Together cs v := by
  refine fun c hc => ⟨fun s a ha => (hv s.node c hc).permits s a ha, fun k hk s s' a b t u h1 h2 h3 h4 h5 h6 => ?_⟩
  have e : s.node = s'.node := by rw [hs c hc k hk] at h1; exact h1
  exact (hv s.node c hc).same k hk s s' a b t u h1 h2 h3 h4 h5 (e ▸ h6)

end Flowtract.GoogleSql.Core

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Contract World)

variable {M : Meaning}

/-- 意味: 関数 `d` の本体が、関数 `g` を、`d` のすべての引数で、書かれた順に 1 度だけ呼び出すだけのものであること。引数の列は、どれも違う。 -/
structure FunDef.HandsOver (d : FunDef) (g : Fn) : Prop where
  body : d.body = .call g d.type (d.params.map fun c => .col c false)
  ids : (d.params.map (·.id)).Nodup
  plain : g.name ∉ lazyNames

/-- The parameters, read in their order, are the values of the arguments. -/
theorem params_read {x : Ctx} (ps : List Col) : ∀ {vs : List Value} {res : Except Err (List Value)} {r : Asn}, vs.length = ps.length →
    (∀ (i : Nat) (c : Col), ps[i]? = some c → r c.id = vs[i]?) → (Exprs.Ev M x .empty r (ps.map fun c => .col c false) res ↔ res = .ok vs) := by
  induction ps with
  | nil =>
    intro vs res r hl _
    cases vs with
    | cons => cases hl
    | nil => exact ⟨fun h => by cases h with | nil => rfl | err h => (cases h), fun h => h ▸ .nil⟩
  | cons c ps ih =>
    intro vs res r hl hr
    cases vs with
    | nil => cases hl
    | cons v vs =>
      have h0 : r c.id = some v := hr 0 c rfl
      have ih := fun res => ih (res := res) (r := r) (Nat.succ.inj hl) fun i d h => hr (i + 1) d h
      refine ⟨fun h => ?_, fun h => h ▸ .cons (.col h0) ((ih _).2 rfl)⟩
      cases h with
      | cons h1 h2 =>
        cases (ih _).1 h2
        cases h1 with | col h1 => rw [h0] at h1; cases h1; rfl
      | err hm he =>
        obtain ⟨d, -, rfl⟩ := List.mem_map.1 (show _ ∈ List.map (fun c => Expr.col c false) (c :: ps) from hm)
        cases he

theorem asn_place : ∀ {ps : List Col} {vs : List Value}, vs.length = ps.length → (ps.map (·.id)).Nodup → ∀ (i : Nat) (c : Col), ps[i]? = some c → Asn.of (ps.map (·.id)) vs c.id = vs[i]?
  | [], [], _, _, _, _, h => by simp at h
  | d :: ps, v :: vs, _, _, 0, c, h => by cases h; simp [Asn.of]
  | d :: ps, v :: vs, hl, hn, i + 1, c, h => by
    have h : ps[i]? = some c := h
    have : c.id ≠ d.id := fun e => (List.nodup_cons.1 hn).1 (List.mem_map.2 ⟨c, List.mem_of_getElem? h, e⟩)
    simp only [List.map_cons, Asn.of, this, ↓reduceIte, List.getElem?_cons_succ]
    exact asn_place (Nat.succ.inj hl) (List.nodup_cons.1 hn).2 i c h
  | [], _ :: _, hl, _, _, _, _ | _ :: _, [], hl, _, _, _, _ => by cases hl

/-- 題名: 本体が関数 `g` をすべての引数で呼び出すだけの関数を、値 `vs` で呼んだ結果は、`g` を同じ値で呼んだ結果と、ちょうど同じである

変数:
* `M` — 関数の意味
* `d` — 関数の定義
* `g` — 本体が呼び出す関数
* `vs` — 引数の値
* `res` — 結果 -/
theorem FunDef.HandsOver.ev {d : FunDef} {g : Fn} (h : d.HandsOver g) (hf : ∀ ps rs r, ¬ M.form g ps rs r) {vs : List Value} {res : Except Err Value} :
    d.Ev M vs res ↔ vs.length = d.params.length ∧ M.scalar g [] d.type vs res := by
  unfold FunDef.Ev
  refine and_congr_right fun hl => ?_
  rw [h.body]
  have hv : valueArgs (d.params.map fun c => .col c false) = d.params.map fun c => .col c false := by
    unfold valueArgs; rw [List.filter_eq_self]; intro a ha; obtain ⟨c, -, rfl⟩ := List.mem_map.1 ha; rfl
  have hp : (d.params.map fun c => Expr.col c false).filterMap partOf = [] := by simp [List.filterMap_eq_nil_iff, partOf]
  have ha : ∀ {x : Ctx} {res}, Exprs.Ev M x .empty (.of (d.params.map (·.id)) vs) (d.params.map fun c => .col c false) res ↔ res = .ok vs :=
    params_read _ hl (asn_place hl h.ids)
  have hz := h.plain
  constructor
  · intro he
    generalize hw : (d.params.map fun c => Expr.col c false) = as at he hv hp ha
    generalize hq : Expr.call g d.type as = q at he
    cases he <;> cases hq
    case mp.call.refl _ h1 h2 => rw [hv] at h1; cases ha.1 h1; rwa [hp] at h2
    case mp.callErr.refl _ h1 => rw [hv] at h1; cases ha.1 h1
    case mp.callForm.refl _ _ h2 => exact absurd h2 (hf _ _ _)
    case mp.conn.refl => exact absurd (lazy_conn ‹(isAnd g ∧ _) ∨ _›) hz
    case mp.connBad.refl => exact absurd (lazy_either ‹isAnd g ∨ _›) hz
    all_goals exact absurd (by simp_all [lazyNames]) hz
  · intro hs
    exact .call hz (by rw [hv]; exact ha.2 rfl) (by rw [hp]; exact hs)

/-! ## What the script knows of such a function -/

/-- **A call of the function, among all functions of the script and the variables, is a call of what its body names.**

題名: スクリプトの関数 `f` の本体が、スクリプトの関数でない `g` をすべての引数で呼び出すだけなら、変数と関数の見える所での `f` の結果は、`g` の結果と、ちょうど同じである

変数:
* `M` — スクリプトの外での、関数の意味
* `F` — 見える関数の定義
* `v` — 変数の値
* `f`、`d` — スクリプトの関数と、その定義
* `g` — 本体が呼び出す関数
* `t` — 呼び出しの結果の型 -/
theorem handed_call {F : List (String × FunDef)} {v : String → Option (Ty × Value)} {f g : Fn} {d : FunDef} (hd : definition F f = some d) (h : d.HandsOver g)
    (hg : Outside F g) (hf : ∀ ps rs r, ¬ M.form g ps rs r) {ps : List Int} {t : Ty} {vs : List Value} {res : Except Err Value} :
    ((M.define F).reading ⟨v, F⟩).scalar f ps t vs res ↔ d.type = t ∧ vs.length = d.params.length ∧ M.scalar g [] t vs res := by
  simp only [Meaning.reading, (definition_ok hd).1, hd]
  refine and_congr_right fun ht => ?_
  subst ht
  rw [h.ev fun ps rs r hr => hf ps rs r (define_form hr), define_scalar hg]

/-- 題名: 契約の相手をすべての引数で呼び出すだけの関数の結果は、どれも、相手がその引数の値に対して返した答えの 1 つであり、相手が返しうる答えは、どれも結果になりうる

結果が同じ引数で同じであること、失敗しないこと、NULL でないことは、契約が述べない限り、どれも言えない。

変数:
* `D` — 宣言されたもの
* `w` — 時計と、外部の処理の答え
* `node` — ノードの名前
* `F` — 見える関数の定義
* `v` — 変数の値
* `f`、`d` — スクリプトの関数と、その定義
* `g`、`c` — 本体が呼び出す関数と、その契約の相手
* `t` — 呼び出しの結果の型 -/
theorem handed_ev {D : Decls} {w : World} {node : String} {F : List (String × FunDef)} {v : String → Option (Ty × Value)} {f g : Fn} {d : FunDef} {c : Core.Callee}
    (hd : definition F f = some d) (h : d.HandsOver g) (hg : Outside F g) (hc : scalarCallee D g = some c) {ps : List Int} {t : Ty} {vs : List Value} {res : Except Err Value} :
    (((meaning D w node).define F).reading ⟨v, F⟩).scalar f ps t vs res ↔ d.type = t ∧ vs.length = d.params.length ∧ ∃ s : Core.Site, s.node = node ∧ res = oneRes (w.ext s c ⟨[], [vs]⟩) := by
  rw [handed_call hd h hg fun ps rs r hr => by have := hr.1; rw [hc] at this; cases this]
  simp only [meaning, hc]

/-- 題名: 相手が契約に従うなら、契約の相手を呼び出すだけの関数の結果は、契約が許す答えの 1 つである

変数:
* `D` — 宣言されたもの
* `w` — 契約に従う世界
* `cs`、`k` — 契約の全体と、相手 `c` についての契約
* `node` — ノードの名前
* `F` — 見える関数の定義
* `v` — 変数の値
* `f`、`d` — スクリプトの関数と、その定義
* `g`、`c` — 本体が呼び出す関数と、その契約の相手
* `vs` — 引数の値
* `res` — 結果 -/
theorem handed_permitted {D : Decls} {w : World} {cs : List Contract} (hw : w.Conforms cs) {k : Contract} (hk : k ∈ cs) {node : String} {F : List (String × FunDef)}
    {v : String → Option (Ty × Value)} {f g : Fn} {d : FunDef} (hd : definition F f = some d) (h : d.HandsOver g) (hg : Outside F g) (hc : scalarCallee D g = some k.callee)
    {ps : List Int} {t : Ty} {vs : List Value} (ha : k.TypedArgs ⟨[], [vs]⟩) {res : Except Err Value}
    (hr : (((meaning D w node).define F).reading ⟨v, F⟩).scalar f ps t vs res) : ∃ o, k.Permits ⟨[], [vs]⟩ o ∧ res = oneRes o := by
  obtain ⟨-, -, s, -, rfl⟩ := (handed_ev hd h hg hc).1 hr
  exact ⟨_, (hw k hk).permits s _ ha, rfl⟩

namespace Reference

open Core (Each)
open Control (Flow)

/-! ## Bodies that call no function of the script -/

mutual
/-- 意味: 式が、変数を読まず、`F` にある関数を呼ばず、問い合わせを含まないことの検査。 -/
def outsideB (F : List (String × FunDef)) : Expr → Bool
  | .lit .. | .col .. => true
  | .call f _ as => f.variable?.isNone && (definition F f).isNone && outsidesB F as
  | .makeStruct _ as => outsidesB F as
  | .cast _ a _ | .getField _ a _ => outsideB F a
  | .withExpr _ _ _ b => outsideB F b
  | .subquery .. => false
/-- 意味: どの式も、`outsideB` の検査を通ること。 -/
def outsidesB (F : List (String × FunDef)) : List Expr → Bool
  | [] => true
  | a :: as => outsideB F a && outsidesB F as
end

theorem outsideB_meets {F : List (String × FunDef)} (a : Expr) : outsideB F a = true → a.Meets (.outside F) := by
  induction a using outsideB.induct (motive_2 := fun as => outsidesB F as = true → Exprs.Meets (.outside F) as) <;>
    simp_all [outsideB, outsidesB, Expr.Meets, Exprs.Meets, Asks.outside]
  intro h1 h2 _
  exact .self ⟨h1, h2⟩

/-- 意味: 見える関数 `fs` の、どの本体も読めて、名前が互いに違い、どの本体も、`fs` の関数を呼ばず、問い合わせを含まないこと。JavaScript の関数の本体は、契約のある外部の処理の呼び出しである。 -/
structure Functions (env : Env) (fs : List ScopeFun) : Prop where
  names : (fs.map fun f => functionOwn f.name).Nodup
  read : ∀ f ∈ fs, ∃ d, f.written env = .ok d
  flat : ∀ x ∈ ownedDefs env fs, x.2.body.Meets (.outside (ownedDefs env fs))

/-- 意味: 見える関数 `fs` が、`Functions` の条件を満たすことの検査。 -/
def functionsB (env : Env) (fs : List ScopeFun) : Bool :=
  decide (fs.map fun f => functionOwn f.name).Nodup && fs.all (fun f => (f.written env).toOption.isSome) && (ownedDefs env fs).all fun x => outsideB (ownedDefs env fs) x.2.body

/-- 題名: 検査を通った関数は、どの本体も読めて、名前が互いに違い、呼び合わない

変数:
* `env` — 読み取りが木の外に尋ねること
* `fs` — 見える関数 -/
theorem functionsB_ok {env : Env} {fs : List ScopeFun} (h : functionsB env fs = true) : Functions env fs := by
  simp only [functionsB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1.1, fun f hf => ?_, fun x hx => outsideB_meets _ (h.2 x hx)⟩
  have := h.1.2 f hf
  cases hw : f.written env with
  | ok d => exact ⟨d, rfl⟩
  | error e => rw [hw] at this; cases this

theorem Functions.flats {env : Env} {fs : List ScopeFun} (h : Functions env fs) : Flat (ownedDefs env fs) := by
  intro f d hd
  obtain ⟨x, hx, h1⟩ := definition_mem hd
  have e : x.2 = d := by
    unfold definition at h1
    split at h1
    · rw [List.find?_cons] at h1; split at h1 <;> cases h1; rfl
    · cases h1
  exact e ▸ h.flat x hx

/-! ## The calls of one statement, and the functions of the script -/

/-- 意味: 定義 `d` が、定義 `e` か、その列の番号を付け替えただけのものであること。 -/
inductive AlikeDef (e : FunDef) : FunDef → Prop
  | same : AlikeDef e e
  | moved (π : Renumber) : AlikeDef e (e.renumber π)

theorem reads_renumber (π : Renumber) : ∀ a : Expr, (a.renumber π).reads = a.reads.map π.to := by
  have ps_ : ∀ ps : List (Col × Bool), ((renumberMarked π ps).filter (!·.2)).map (·.1.id) = ((ps.filter (!·.2)).map (·.1.id)).map π.to := fun ps => by
    induction ps with
    | nil => rfl
    | cons p ps ih => obtain ⟨c, k⟩ := p; cases k <;> simp_all [renumberMarked, Col.renumber]
  intro a
  induction a using Expr.reads.induct (motive_2 := fun as => Expr.readsAll (Expr.renumbers π as) = (Expr.readsAll as).map π.to) <;>
    simp_all [Expr.renumber, Expr.renumbers, Expr.reads, Expr.readsAll, Col.renumber]

theorem places_renumber (π : Renumber) (e : FunDef) (q : Expr) : (e.renumber π).places (q.renumber π) = e.places q := by
  unfold FunDef.places FunDef.renumber
  simp only [List.length_map, List.getElem?_map]
  congr 1; funext i
  cases e.params[i]? with
  | none => rfl
  | some c =>
    simp only [Option.map_some, Option.any_some, reads_renumber, Col.renumber]
    exact decide_eq_decide.2 ⟨fun h => by obtain ⟨j, h1, h2⟩ := List.mem_map.1 h; exact π.inj h2 ▸ h1, List.mem_map_of_mem⟩

/-- 意味: `ds` の定義が、`F` の定義と同じ名前に答え、どれも、`F` の定義の列の番号を付け替えただけのものであること。 -/
def SameDefs (F ds : List (String × FunDef)) : Prop := ∀ f, match definition F f, definition ds f with
  | some e, some d => AlikeDef e d
  | none, none => True
  | _, _ => False

theorem fun_hides {M : Meaning} (π : Renumber) {e : FunDef} {is : List Nat} (h : e.Hides M is) : (e.renumber π).Hides M is := by
  obtain ⟨q, h1, h2⟩ := h
  exact ⟨q.renumber π, h1.renumber, h2.trans (places_renumber π e q).symm⟩

theorem fun_hidden {M : Meaning} (π : Renumber) {e : FunDef} {is : List Nat} {vs : List Value} {er : Err} (h : e.Hidden M is vs er) : (e.renumber π).Hidden M is vs er := by
  obtain ⟨q, h1, h2, h3, h4⟩ := h
  refine ⟨q.renumber π, h1.renumber, h2.trans (places_renumber π e q).symm, h3, ?_⟩
  have h5 := (Expr.ev_renumber π M _ _ _ q _).2 h4
  rw [of_renumber, empty_renumber] at h5
  have hi : is.filterMap (fun i => ((e.renumber π).params[i]?).map (·.id)) = (is.filterMap fun i => (e.params[i]?).map (·.id)).map π.to := by
    simp only [FunDef.renumber, List.getElem?_map, List.map_filterMap, Option.map_map]; rfl
  rw [hi]; exact h5

theorem AlikeDef.facts {M : Meaning} {e d : FunDef} (h : AlikeDef e d) : d.type = e.type ∧ (∀ vs res, d.Ev M vs res ↔ e.Ev M vs res) ∧ (∀ is, e.Hides M is → d.Hides M is) ∧
    ∀ is vs er, e.Hidden M is vs er → d.Hidden M is vs er := by
  cases h with
  | same => exact ⟨rfl, fun _ _ => .rfl, fun _ h => h, fun _ _ _ h => h⟩
  | moved π => exact ⟨rfl, fun _ _ => e.ev_renumber .., fun _ => fun_hides π, fun _ _ _ => fun_hidden π⟩

theorem same_wider {F ds : List (String × FunDef)} (h : SameDefs F ds) (M : Meaning) (v : String → Option (Ty × Value)) : (M.reading ⟨v, F⟩).Wider (M.reading ⟨v, ds⟩) := by
  have none_ : ∀ f, definition F f = none ↔ definition ds f = none := fun f => by
    have := h f; split at this <;> simp_all
  have some_ : ∀ {f e}, definition F f = some e → ∃ d, definition ds f = some d ∧ AlikeDef e d := fun {f e} he => by
    have := h f; rw [he] at this; split at this <;> simp_all
  refine ⟨fun f ps t vs r hr => ?_, ?_, rfl, rfl, rfl, rfl, rfl, ?_, fun f is hi => ?_⟩
  · simp only [Meaning.reading] at hr ⊢
    split at hr
    · refine hr.imp_right fun ⟨g, is, h1, h2, h3⟩ => ⟨g, is, h1, h2, ?_⟩
      split at h3
      · rename_i e he
        obtain ⟨d, hd, ha⟩ := some_ he
        obtain ⟨er, h4, h5⟩ := h3
        rw [hd]; exact ⟨er, h4, ha.facts.2.2.2 _ _ _ h5⟩
      · rename_i he; rw [(none_ _).1 he]; exact h3
    · split at hr
      · rename_i e he
        obtain ⟨d, hd, ha⟩ := some_ he
        rw [hd]; exact ⟨(ha.facts (M := M)).1.trans hr.1, (ha.facts.2.1 _ _).2 hr.2⟩
      · rename_i he; rw [(none_ _).1 he]; exact hr
  · funext f ps rs r; exact propext (by simp only [Meaning.reading, none_])
  · funext f; exact propext (by simp only [Meaning.reading, none_])
  · simp only [Meaning.reading] at hi ⊢
    split at hi
    · rename_i e he
      obtain ⟨d, hd, ha⟩ := some_ he
      rw [hd]; exact ha.facts.2.2.1 _ hi
    · rename_i he; rw [(none_ _).1 he]; exact hi

/-- 題名: 関数どうしが呼び合わないなら、呼び出しごとの定義で読んだ文は、スクリプトの関数の、書かれた定義に許される結果を、どれも許す

変数:
* `τ` — 読んだ文が読める変数と、呼び出しごとの定義
* `Γ` — 見える変数と、書かれた関数の定義 -/
theorem VarTypes.Sees.calls {τ : VarTypes} {Γ : Scene} (hV : ∀ x ∈ Γ.vars, τ x.1 = some x.2.1) (hF : Flat Γ.funs) (hd : SameDefs Γ.funs τ.defs) : VarTypes.Sees τ Γ :=
  ⟨hV, fun M v => (define_wider hF M v).trans (same_wider hd M v)⟩

/-- 題名: 読んだ文の定義が、呼び出しごとの定義と、見える関数の、書かれた定義からなるなら（`SitesMean`）、それは、書かれた定義と同じ名前に答え、列の番号のほかは同じものである

どの関数の本体も読めることを前提とする。読めない本体の関数を呼ぶ文は、変換が断る。

変数:
* `env` — 読み取りが木の外に尋ねること
* `fs` — 見える関数
* `sites` — 文の中の呼び出し
* `ds` — 読んだ文の定義 -/
theorem sites_same {env : Env} {fs : List ScopeFun} {sites : List CallSite} {ds : List (String × FunDef)} (h : SitesMean env fs none sites ds) (hn : (fs.map fun f => functionOwn f.name).Nodup) :
    SameDefs (ownedDefs env fs) ds := by
  obtain ⟨ks, rfl, h1, h2, h3⟩ := h
  intro f
  have own : ∀ {x}, x ∈ ownedDefs env fs → ∃ g ∈ fs, g.written env = .ok x.2 ∧ x.1 = functionOwn g.name := fun {x} hx => by
    obtain ⟨g, hg, hx⟩ := List.mem_filterMap.1 hx
    split at hx
    · rename_i d hd; cases hx; exact ⟨g, hg, hd, rfl⟩
    · cases hx
  unfold definition
  by_cases hc : f.variable? = none ∧ f.name ∉ lazyNames ∧ calledPrefix.toList.isPrefixOf f.name.toList = true
  rotate_left
  · rw [ite_eq_right hc, ite_eq_right hc]; trivial
  rw [ite_eq_left hc, ite_eq_left hc, List.find?_append]
  cases hk : ks.find? fun x => answersTo x.1 f.name with
  | none =>
    rw [Option.none_or]
    cases (ownedDefs env fs).find? fun x => answersTo x.1 f.name with
    | none => trivial
    | some y => exact .same
  | some k =>
    have hm := List.mem_of_find?_eq_some hk
    have ha := List.find?_some hk
    obtain ⟨s, hs, hsn⟩ := List.mem_map.1 (h2 ▸ List.mem_map_of_mem (f := fun y : String × FunDef => y.1) hm)
    obtain ⟨h4, h5, d, h6, -, h7⟩ := h3 s hs
    simp only [CallSite.namedB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h5
    obtain ⟨e, π, h8, rfl⟩ := h7 h4.1
    have hd : k.2 = e.renumber π := congrArg Prod.snd (nodup_inj h1 hm h6 hsn.symm)
    have away : ∀ n, s.name ≠ calledOwn n := fun n hx => h5.2 s.name (List.mem_map_of_mem hs) (h5.1.1 ▸ hx ▸ (calledOwn_twice n).symm)
    simp only [answersTo, Bool.or_eq_true, beq_iff_eq] at ha
    have hf : f.name = s.name := (ha.resolve_right fun hx => away _ (hsn.trans hx)).symm.trans hsn.symm
    have he : ((ownedDefs env fs).find? fun x => answersTo x.1 f.name).map (·.2) = some e := by
      cases ho : (ownedDefs env fs).find? fun x => answersTo x.1 f.name with
      | none =>
        have h10 : (functionOwn s.fn.name, e) ∈ ownedDefs env fs := List.mem_filterMap.2 ⟨s.fn, h4.2.1, by rw [h8]⟩
        exact absurd (List.find?_eq_none.1 ho _ h10) (by simp [answersTo, hf, h5.1.1])
      | some y =>
        obtain ⟨g, hg, h11, h12⟩ := own (List.mem_of_find?_eq_some ho)
        have h13 := List.find?_some ho
        simp only [answersTo, Bool.or_eq_true, beq_iff_eq, hf, h5.1.1] at h13
        have h14 : y.1 = functionOwn s.fn.name := h13.resolve_left fun hx => away (functionOwn g.name) (by rw [calledOwn_own, ← h12, hx])
        cases nodup_inj hn hg h4.2.1 (h12.symm.trans h14)
        rw [h8] at h11; cases h11; rfl
    rw [Option.some_or, he, Option.map_some, hd]
    exact .moved π

/-- **The lemma of this form.** No constructor of `Matched` belongs to it: `Stands` asks for `VarTypes.Sees` at every place, whatever the statement is.

題名: 呼び合わない関数の見える所で、呼び出しを残して読んだ文は、書かれた関数に許される結果を、どれも許す

既定のタイムゾーンを決めていない所について述べる。

変数:
* `env` — 読み取りが木の外に尋ねること
* `fs` — 見える関数
* `sites` — 文の中の呼び出し
* `τ` — 読んだ文が読める変数と、定義
* `Γ` — 見える変数と、書かれた関数の定義 -/
theorem functions_matched {env : Env} {fs : List ScopeFun} {sites : List CallSite} {τ : VarTypes} {Γ : Scene} (h : Functions env fs) (hs : SitesMean env fs none sites τ.defs)
    (hf : Γ.funs = ownedDefs env fs) (hV : ∀ x ∈ Γ.vars, τ x.1 = some x.2.1) : VarTypes.Sees τ Γ :=
  .calls hV (hf ▸ h.flats) (hf ▸ sites_same hs h.names)

end Reference

/-- 意味: 関数 `d` の本体が、すべての引数で呼び出す関数。本体がその形でなければ「なし」。 -/
def FunDef.handed (d : FunDef) : Option Fn := match d.body with
  | .call g t as => if t = d.type ∧ sameAll (Expr.same 2) as (d.params.map fun c => .col c false) = true ∧ (d.params.map (·.id)).Nodup ∧ g.name ∉ lazyNames then some g else none
  | _ => none

/-- 題名: 検査が関数 `g` を返すなら、本体は、`g` をすべての引数で呼び出すだけである

変数:
* `d` — 関数の定義
* `g` — 本体が呼び出す関数 -/
theorem FunDef.handed_ok {d : FunDef} {g : Fn} (h : d.handed = some g) : d.HandsOver g := by
  unfold FunDef.handed at h
  split at h
  · rename_i g' t as hb
    split at h
    · rename_i hc
      cases h
      refine ⟨by rw [hb, hc.1, sameAll_eq (fun a b h => Expr.same_eq _ a b h) hc.2.1], hc.2.2.1, hc.2.2.2⟩
    · cases h
  · cases h

end Flowtract.GoogleSql.Tree
