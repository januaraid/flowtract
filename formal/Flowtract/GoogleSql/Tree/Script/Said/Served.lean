import Flowtract.GoogleSql.Tree.Script.Said.Texts

/-!
# Flowtract.GoogleSql.Tree.Script.Said.Served — a query that calls the function of a contract

What a contract says of processing outside the script is read as `SELECT * FROM f(…)`. `Asked` states, without any query, what such a call asks: the function and, for each table that is handed to it, whose rows it has and which
values stand in them. `Shown` says that a scan gives the rows of the answer; `showsB` computes it from the tree the analyzer gave.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each)

/-- 意味: 外の処理の契約の関数に渡す表の、列 1 つの値。`column` は、テーブルの列の位置、`arg` は、処理の引数の番号（どちらも先頭が 0）。 -/
inductive Field where
  | column (i : Nat)
  | arg (j : Nat)
  deriving DecidableEq, Repr

/-- 意味: 処理の引数の値が `vs` で、テーブルの行が `r` のときの、列の値。 -/
def Field.of (vs : List Value) (r : Tree.Stored) : Field → Option Value
  | .column i => r i
  | .arg j => vs[j]?

/-- 意味: 契約の関数に渡す表 1 つ。行は、テーブル `table` の行のそれぞれから、`fields` の値を並べて作る。テーブルが無ければ、1 行だけ。 -/
structure Handout where
  table : Option String
  fields : List Field
  deriving DecidableEq, Repr

/-- 意味: テーブルの内容が `T`、処理の引数の値が `vs` のときの、渡す表の行。 -/
def Handout.Rows (T : Tables) (vs : List Value) (i : Handout) (rows : List (List Value)) : Prop :=
  ∃ l : List Tree.Stored, (match i.table with | none => l = [fun _ => none] | some t => T t (.ok l)) ∧ l.mapM (fun r => i.fields.mapM (Field.of vs r)) = some rows

/-- 意味: 契約の関数の呼び出し。`name`、`sig`、`resolved` は関数、`inputs` は渡す表、`width` は、結果の列の数。 -/
structure Asked where
  name : String
  sig : Sig
  resolved : List Tree.Kept
  inputs : List Handout
  width : Nat

/-- 意味: `M` で、契約の関数の呼び出しに許される答え。行は、どれも、結果の列の数だけ値を持つ。 -/
def Asked.Answers (a : Asked) (M : Meaning) (T : Tables) (vs : List Value) (r : Except Err (List (List Value))) : Prop :=
  (∃ ts, Each (Handout.Rows T vs) a.inputs ts ∧ M.tvf a.name a.sig a.resolved (ts.map .relation) r) ∧ ∀ t, r = .ok t → ∀ u ∈ t, u.length = a.width

/-- 意味: 問い合わせが行を読むもの。契約の関数の呼び出しか、前に結果を取っておいたテーブル `name`（読む列は、初めの `width` 個のうち）。 -/
inductive Source where
  | asked (a : Asked)
  | kept (name : String) (width : Nat)

/-- 意味: 読むものに許される行かエラー。 -/
def Source.Answers (M : Meaning) (T : Tables) (vs : List Value) : Source → Except Err (List (List Value)) → Prop
  | .asked a, r => a.Answers M T vs r
  | .kept n w, r => ∃ t, T n (.ok (t.map store)) ∧ (∀ u ∈ t, w ≤ u.length) ∧ r = .ok t

/-- 意味: 読むテーブルの名前。 -/
def Source.names : Source → List String
  | .asked a => a.inputs.filterMap (·.table)
  | .kept n _ => [n]

theorem Handout.Rows.moves {T T' : Tables} {vs : List Value} {i : Handout} (h : ∀ n, i.table = some n → ∀ r, T n r → T' n r) {rows : List (List Value)} (hr : i.Rows T vs rows) : i.Rows T' vs rows := by
  obtain ⟨l, h1, h2⟩ := hr
  refine ⟨l, ?_, h2⟩
  cases hi : i.table with
  | none => rw [hi] at h1; exact h1
  | some n => rw [hi] at h1; exact h n hi _ h1

/-- 題名: 読むテーブルの内容が同じなら、許される行も同じである

変数:
* `T` — テーブルの内容
* `T'` — ほかの内容
* `a` — 読むもの -/
theorem Source.Answers.moves {M : Meaning} {T T' : Tables} {vs : List Value} {a : Source} (h : ∀ n ∈ a.names, ∀ r, T n r → T' n r) {r : Except Err (List (List Value))} (hr : a.Answers M T vs r) : a.Answers M T' vs r := by
  cases a with
  | asked a =>
    obtain ⟨⟨ts, h1, h2⟩, h3⟩ := hr
    refine ⟨⟨ts, ?_, h2⟩, h3⟩
    have h : ∀ i ∈ a.inputs, ∀ n, i.table = some n → ∀ r, T n r → T' n r := fun i hi n hn => h n (List.mem_filterMap.2 ⟨i, hi, hn⟩)
    exact Each.mono_mem (l := a.inputs) (fun i hi _ h1 => h1.moves (h i hi)) h1
  | kept n w => exact hr.imp fun t ht => ⟨h n (List.mem_singleton.2 rfl) _ ht.1, ht.2⟩

/-- 意味: 関数の意味 `V` が、処理の引数 `args`（変数の名前と型）の値として `vs` を持つこと。 -/
def Knows (V : Values) (args : List (String × Ty)) (vs : List Value) : Prop := Each (fun (a : String × Ty) v => V a.1 = some (a.2, v)) args vs

/-- 意味: 走査 `s` が、呼び出し `a` の答えの行ごとに 1 行を渡し、その列の値が、`ps`（列と、答えの中の位置）のとおりであること。答えがエラーなら、エラー。 -/
def Shown (args : List (String × Ty)) (a : Source) (s : Scan) (ps : List (ColId × Nat)) : Prop :=
  ∀ (M : Meaning) (V : Values) (T : Tables) (vs : List Value), Knows V args vs →
    (∀ t, a.Answers M T vs (.ok t) → ∃ l, Scan.Ev (M.reading V) (.mk T []) .empty s (.ok l) ∧ Each (fun (u : List Value) (r : Asn) => ∀ p ∈ ps, r p.1 = u[p.2]?) t l) ∧
      ∀ e, a.Answers M T vs (.error e) → Scan.Ev (M.reading V) (.mk T []) .empty s (.error e)

/-! ## The tables that are handed over -/

/-- 意味: 渡す表の列 `c` の値。`cs` は、計算した列。それ以外は、テーブル `g` の列。 -/
def fieldB (args : List (String × Ty)) (cs : List (Col × Expr)) (g : List (ColId × Nat)) (c : ColId) : Option Field :=
  match cs.find? (·.1.id = c) with
  | some (_, .call f t []) => (args.findIdx? fun a => decide (f.variable? = some a.1 ∧ a.2 = t)).map .arg
  | some _ => none
  | none => (g.lookup c).map .column

/-- 意味: 計算した列 `c` が、処理の引数の変数を読むだけであること。 -/
def argB (args : List (String × Ty)) (c : Col × Expr) : Bool := match c.2 with
  | .call f t [] => args.any fun a => decide (f.variable? = some a.1 ∧ a.2 = t)
  | _ => false

/-- 意味: 解析器が述べた引数から、渡す表を求める。求められなければ「なし」。 -/
def handoutB (args : List (String × Ty)) : TvfArg → Option Handout
  | .relation (.project h cs i) cols =>
    if (cs.all (argB args) && decide (cs.map (·.1.id)).Nodup && cols.all fun c => decide (c.id ∈ h.ids)) = true then
      match i with
      | .singleRow _ => (cols.mapM fun c => fieldB args cs [] c.id).map (⟨none, ·⟩)
      | .table g n _ is =>
        let ps := g.ids.zip (g.at is)
        (cols.mapM fun c => fieldB args cs ps c.id).bind fun fs =>
          if (g.ids.length = (g.at is).length ∧ g.ids.Nodup ∧ ∀ k ∈ g.at is, Field.column k ∈ fs) then some ⟨some n, fs⟩ else none
      | _ => none
    else none
  | _ => none

variable {M : Meaning} {V : Values} {T : Tables} {vs : List Value} {args : List (String × Ty)}

theorem knows_get (h : Knows V args vs) {j : Nat} {a : String × Ty} (ha : args[j]? = some a) : ∃ v, vs[j]? = some v ∧ V a.1 = some (a.2, v) := by
  induction args generalizing vs j with
  | nil => simp at ha
  | cons b args ih =>
    match vs, h with
    | v :: vs, ⟨h1, h2⟩ =>
      cases j with
      | zero => cases ha; exact ⟨v, rfl, h1⟩
      | succ j => exact ih h2 (by simpa using ha)

/-- A computed column that reads a variable has its value. -/
theorem arg_ev (h : Knows V args vs) {f : Fn} {t : Ty} {j : Nat} (hj : (args.findIdx? fun a => decide (f.variable? = some a.1 ∧ a.2 = t)) = some j) {r : Asn} :
    ∃ v, vs[j]? = some v ∧ Expr.Ev (M.reading V) (.mk T []) .empty r (.call f t []) (.ok v) := by
  obtain ⟨hl, h1, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hj
  obtain ⟨h2, h3⟩ := of_decide_eq_true h1
  obtain ⟨v, h4, h5⟩ := knows_get h (List.getElem?_eq_getElem hl)
  refine ⟨v, h4, .call (fun hn => ?_) .nil ?_⟩
  · have key : ∀ n ∈ lazyNames, variablePrefix.toList.isPrefixOf n.toList = false := by decide +kernel
    unfold Fn.variable? at h2
    rw [key _ hn] at h2
    cases h2
  · simp only [Meaning.reading, h2]
    exact .inl ⟨trivial, v, by rw [h5, h3], rfl⟩

theorem args_ev (h : Knows V args vs) {r : Asn} : ∀ {cs : List (Col × Expr)}, cs.all (argB args) = true → ∃ ws, Exprs.Ev (M.reading V) (.mk T []) .empty r (cs.map (·.2)) (.ok ws) ∧
    Each (fun (c : Col × Expr) w => ∀ f t j, c.2 = .call f t [] → (args.findIdx? fun a => decide (f.variable? = some a.1 ∧ a.2 = t)) = some j → vs[j]? = some w) cs ws
  | [], _ => ⟨[], .nil, trivial⟩
  | (c, e) :: cs, hc => by
    simp only [List.all_cons, Bool.and_eq_true] at hc
    obtain ⟨ws, h1, h2⟩ := args_ev h hc.2
    have h3 := hc.1
    unfold argB at h3
    split at h3
    · rename_i f t he
      cases hj : args.findIdx? fun a => decide (f.variable? = some a.1 ∧ a.2 = t) with
      | none => 
        obtain ⟨a, h4, h5⟩ := List.any_eq_true.1 h3
        rw [List.findIdx?_eq_none_iff.1 hj a h4] at h5; cases h5
      | some j =>
        obtain ⟨v, h4, h5⟩ := arg_ev (M := M) (T := T) (r := r) h hj
        dsimp only at he
        subst he
        exact ⟨v :: ws, .cons h5 h1, fun f' t' j' e hj' => by cases e; rw [hj] at hj'; cases hj'; exact h4, h2⟩
    · cases h3

theorem of_get : ∀ {is : List ColId} {ws : List Value} {k : Nat} {i : ColId}, is.Nodup → is[k]? = some i → Asn.of is ws i = ws[k]?
  | [], _, _, _, _, h => by simp at h
  | i :: is, [], k, j, _, h => by cases k <;> simp [Asn.of, Asn.empty]
  | i :: is, w :: ws, 0, j, _, h => by cases h; simp [Asn.of]
  | i :: is, w :: ws, k + 1, j, hn, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hn
    have h3 : is[k]? = some j := by simpa using h
    have : j ≠ i := fun e => h1 (e ▸ List.mem_of_getElem? h3)
    simp only [Asn.of, this, ite_false, List.getElem?_cons_succ]
    exact of_get h2 h3

theorem of_none : ∀ {is : List ColId} {ws : List Value} {i : ColId}, i ∉ is → Asn.of is ws i = none
  | [], _, _, _ => by cases ‹List Value› <;> rfl
  | _ :: _, [], _, _ => rfl
  | i :: is, w :: ws, j, h => by
    have h1 : j ≠ i := fun e => h (e ▸ List.mem_cons_self)
    simp only [Asn.of, h1, ite_false]
    exact of_none fun h2 => h (List.mem_cons_of_mem _ h2)

theorem each_index {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {m : List β}, Each R l m → ∀ {i : Nat} {a : α}, l[i]? = some a → ∃ b, m[i]? = some b ∧ R a b
  | _ :: _, b :: _, ⟨h, _⟩, 0, _, rfl => ⟨b, rfl, h⟩
  | _ :: _, _ :: _, ⟨_, h⟩, i + 1, _, ha => each_index h (i := i) (by simpa using ha)

theorem lookup_zip_at {is : List ColId} {ks : List Nat} {c : ColId} {k : Nat} (h : (is.zip ks).lookup c = some k) : ∃ m : Nat, is[m]? = some c ∧ ks[m]? = some k := by
  induction is generalizing ks with
  | nil => simp at h
  | cons i is ih =>
    cases ks with
    | nil => simp at h
    | cons j ks =>
      rw [List.zip_cons_cons, List.lookup_cons] at h
      split at h
      · rename_i e; cases h; exact ⟨0, by simpa using (beq_iff_eq.1 e).symm, rfl⟩
      · obtain ⟨m, h1, h2⟩ := ih h; exact ⟨m + 1, h1, h2⟩

/-- The columns of a row that is handed over. -/
theorem field_ok {cs : List (Col × Expr)} {ws : List Value} {ps : List (ColId × Nat)} {b : Asn} {r : Tree.Stored} (hn : (cs.map (·.1.id)).Nodup)
    (hw : Each (fun (c : Col × Expr) w => ∀ f t j, c.2 = .call f t [] → (args.findIdx? fun a => decide (f.variable? = some a.1 ∧ a.2 = t)) = some j → vs[j]? = some w) cs ws)
    (hb : ∀ c k, ps.lookup c = some k → b c = r k) {c : ColId} {f : Field} (h : fieldB args cs ps c = some f) : (b.with (.of (cs.map (·.1.id)) ws)) c = Field.of vs r f := by
  unfold fieldB at h
  split at h
  · rename_i c' f' t' h1
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 (List.mem_of_find?_eq_some h1)
    have hc : c'.id = c := by simpa using List.find?_some h1
    obtain ⟨w, h2, h3⟩ := each_index hw hm
    have h4 : Asn.of (cs.map (·.1.id)) ws c = ws[m]? := of_get hn (by rw [List.getElem?_map, hm, ← hc]; rfl)
    simp only [Asn.with, h4, h2, Option.some_or, Field.of]
    exact (h3 _ _ _ rfl hj).symm
  · cases h
  · rename_i h1
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
    have h4 : Asn.of (cs.map (·.1.id)) ws c = none := of_none fun hm => by
      obtain ⟨x, hx, e⟩ := List.mem_map.1 hm
      exact absurd (List.find?_eq_none.1 h1 x hx) (by simpa using e)
    simp only [Asn.with, h4, Option.none_or, Field.of]
    exact hb _ _ hk

theorem mapM_ids {a : Asn} {cols : List Col} {v : List Value} (h : cols.mapM (fun c => a c.id) = some v) : a.vals (cols.map (·.id)) = some v := by
  unfold Asn.vals
  rw [List.mapM_map]; exact h

theorem delivered_only (h : Head) (l : List Asn) : Delivered h l (l.map (Asn.only h.ids)) := by
  unfold Delivered; split
  · rfl
  · exact .refl _

/-- The rows of a table that is handed over, computed from rows `bs` of the scan below. -/
theorem project_rows (h : Knows V args vs) {hd : Head} {cs : List (Col × Expr)} {i : Scan} {cols : List Col} {fs : List Field} {ps : List (ColId × Nat)} {l : List Tree.Stored} {bs : List Asn} {rows : List (List Value)}
    (ha : cs.all (argB args) = true) (hn : (cs.map (·.1.id)).Nodup) (hc : ∀ c ∈ cols, c.id ∈ hd.ids) (hf : cols.mapM (fun c => fieldB args cs ps c.id) = some fs)
    (hi : Scan.Ev (M.reading V) (.mk T []) .empty i (.ok bs)) (hb : Each (fun (r : Tree.Stored) (b : Asn) => ∀ c k, ps.lookup c = some k → b c = r k) l bs)
    (hr : l.mapM (fun r => fs.mapM (Field.of vs r)) = some rows) :
    ∃ k, Scan.Ev (M.reading V) (.mk T []) .empty (.project hd cs i) (.ok k) ∧ k.mapM (Asn.vals · (cols.map (·.id))) = some rows := by
  have key : ∀ {l : List Tree.Stored} {bs : List Asn} {rows : List (List Value)}, Each (fun (r : Tree.Stored) (b : Asn) => ∀ c k, ps.lookup c = some k → b c = r k) l bs →
      Each (fun r v => fs.mapM (Field.of vs r) = some v) l rows →
      ∃ k, Computed.Ev (M.reading V) (.mk T []) .empty cs bs (.ok k) ∧ Each (fun (a : Asn) v => (a.only hd.ids).vals (cols.map (·.id)) = some v) k rows := by
    intro l
    induction l with
    | nil =>
      intro bs rows h1 h2
      match bs, rows, h1, h2 with
      | [], [], _, _ => exact ⟨[], .nil, trivial⟩
    | cons r l ih =>
      intro bs rows h1 h2
      match bs, rows, h1, h2 with
      | b :: bs, v :: rows, ⟨h1, h1'⟩, ⟨h2, h2'⟩ =>
        obtain ⟨k, h3, h4⟩ := ih h1' h2'
        obtain ⟨ws, h5, h6⟩ := args_ev (M := M) (T := T) (r := b) h ha
        refine ⟨_, .cons h5 h3, ?_, h4⟩
        have hf := mapM_some.1 hf
        have h2 := mapM_some.1 h2
        refine mapM_ids (mapM_some.2 ?_)
        have go : ∀ {cols : List Col} {fs : List Field} {v : List Value}, (∀ c ∈ cols, c.id ∈ hd.ids) → Each (fun (c : Col) f => fieldB args cs ps c.id = some f) cols fs →
            Each (fun f w => Field.of vs r f = some w) fs v → Each (fun (c : Col) w => (Asn.only hd.ids (b.with (.of (cs.map (·.1.id)) ws))) c.id = some w) cols v := by
          intro cols
          induction cols with
          | nil => intro fs v _ h1 h2; cases fs <;> cases v <;> first | trivial | cases h1 | cases h2
          | cons c cols ih =>
            intro fs v hc h1 h2
            match fs, v, h1, h2 with
            | f :: fs, w :: v, ⟨h1, h1'⟩, ⟨h2, h2'⟩ =>
              refine ⟨?_, ih (fun c h => hc c (List.mem_cons_of_mem _ h)) h1' h2'⟩
              simp only [Asn.only, hc c List.mem_cons_self, ite_true]
              rw [← h2]
              exact field_ok hn h6 (fun c k hk => ‹∀ c k, ps.lookup c = some k → b c = r k› c k hk) h1
        exact go hc hf h2
  obtain ⟨k, h1, h2⟩ := key hb (mapM_some.1 hr)
  refine ⟨_, .project hi h1 (delivered_only hd k), ?_⟩
  rw [List.mapM_map]; exact mapM_some.2 h2

/-- 題名: 検査を通った引数の走査は、渡す表の行を渡す

変数:
* `x` — 解析器が述べた引数
* `i` — 渡す表
* `rows` — その行 -/
theorem handoutB_ok (h : Knows V args vs) {x : TvfArg} {i : Handout} (hx : handoutB args x = some i) {rows : List (List Value)} (hr : i.Rows T vs rows) :
    ∃ s cols l, x = .relation s cols ∧ Scan.Ev (M.reading V) (.mk T []) .empty s (.ok l) ∧ l.mapM (Asn.vals · (cols.map (·.id))) = some rows := by
  unfold handoutB at hx
  split at hx
  · rename_i hd cs i' cols
    split at hx
    · rename_i h0
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h0
      obtain ⟨⟨h1, h2⟩, h3⟩ := h0
      obtain ⟨l, h4, h5⟩ := hr
      split at hx
      · obtain ⟨fs, h6, rfl⟩ := Option.map_eq_some_iff.1 hx
        dsimp only at h4 h5
        subst h4
        obtain ⟨k, h7, h8⟩ := project_rows (M := M) (T := T) h (hd := hd) (List.all_eq_true.2 h1) h2 h3 h6 (.singleRow (h := _)) (l := [fun _ => none]) ⟨fun c k hk => by simp at hk, trivial⟩ h5
        exact ⟨_, _, k, rfl, h7, h8⟩
      · rename_i g n a is
        obtain ⟨fs, h6, hx⟩ := Option.bind_eq_some_iff.1 hx
        split at hx
        · rename_i h9
          cases hx
          obtain ⟨h9, h10, h11⟩ := h9
          dsimp only at h4 h5
          -- every column that the scan reads is asked for, so it is there
          have get : ∀ {l : List Tree.Stored} {rows : List (List Value)}, Each (fun r v => fs.mapM (Field.of vs r) = some v) l rows → ∃ us : List (List Value), Each (fun r u => (g.at is).mapM r = some u) l us := by
            intro l
            induction l with
            | nil => intro _ _; exact ⟨[], trivial⟩
            | cons r l ih =>
              intro rows hh
              match rows, hh with
              | v :: rows, ⟨hh, hh'⟩ =>
                obtain ⟨us, h12⟩ := ih hh'
                have hv := mapM_some.1 hh
                have : ∀ ks : List Nat, (∀ k ∈ ks, Field.column k ∈ fs) → ∃ u, ks.mapM r = some u := by
                  intro ks
                  induction ks with
                  | nil => exact fun _ => ⟨[], rfl⟩
                  | cons k ks ih =>
                    intro hk
                    obtain ⟨u, hu⟩ := ih fun k h => hk k (List.mem_cons_of_mem _ h)
                    obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 (hk k List.mem_cons_self)
                    obtain ⟨w, _, hw⟩ := each_index hv hm
                    exact ⟨w :: u, by simp [show r k = some w from hw, hu]⟩
                obtain ⟨u, hu⟩ := this _ h11
                exact ⟨u :: us, hu, h12⟩
          obtain ⟨us, h12⟩ := get (mapM_some.1 h5)
          have h13 : Each (fun (r : Tree.Stored) (b : Asn) => ∀ c k, (g.ids.zip (g.at is)).lookup c = some k → b c = r k) l (us.map (Asn.of g.ids)) := by
            clear h4 h5
            induction l generalizing us with
            | nil => cases us with | nil => trivial | cons _ _ => cases h12
            | cons r l ih =>
              match us, h12 with
              | u :: us, ⟨h12, h12'⟩ =>
                refine ⟨fun c k hk => ?_, ih us h12'⟩
                obtain ⟨m, e1, e2⟩ := lookup_zip_at hk
                obtain ⟨w, e3, e4⟩ := each_index (mapM_some.1 h12) e2
                rw [of_get h10 e1, e3, e4]
          obtain ⟨k, h7, h8⟩ := project_rows (M := M) (T := T) h (hd := hd) (List.all_eq_true.2 h1) h2 h3 h6 (.table (a := a) h4 (mapM_some.2 h12) (.refl _)) h13 h5
          exact ⟨_, _, k, rfl, h7, h8⟩
        · cases hx
      · cases hx
    · cases hx
  · cases hx

/-! ## The call -/

/-- 意味: 走査が、契約の関数の呼び出しの答えの列を渡すだけなら、その呼び出しと、列と、答えの中の位置。`n` は、深さの上限。 -/
def showsB (args : List (String × Ty)) : Nat → Scan → Option (Source × List (ColId × Nat))
  | _ + 1, .table h n _ is =>
    if h.ids.length = (h.at is).length ∧ h.ids.Nodup then some (.kept n ((h.at is).foldr (fun k w => max (k + 1) w) 0), h.ids.zip (h.at is)) else none
  | _ + 1, .tvf h n _ rs out as is sig =>
    if h.ids.length = is.length ∧ h.ids.Nodup ∧ ∀ k ∈ is, k < out.length then (as.mapM (handoutB args)).map fun i => (.asked ⟨n, sig, rs, i, out.length⟩, h.ids.zip is) else none
  | n + 1, .project h [] i => (showsB args n i).map fun x => (x.1, x.2.filter fun p => decide (p.1 ∈ h.ids))
  | _, _ => none

theorem handouts_ok (h : Knows V args vs) : ∀ {as : List TvfArg} {is : List Handout} {ts : List (List (List Value))}, as.mapM (handoutB args) = some is → Each (Handout.Rows T vs) is ts →
    TvfArgs.Ev (M.reading V) (.mk T []) .empty as (.ok (ts.map .relation))
  | [], is, ts, h1, h2 => by cases h1; cases ts with | nil => exact .nil | cons _ _ => cases h2
  | a :: as, is, ts, h1, h2 => by
    match is, ts, mapM_some.1 h1, h2 with
    | i :: is, t :: ts, ⟨h3, h3'⟩, ⟨h4, h4'⟩ =>
      obtain ⟨s, cols, l, rfl, h5, h6⟩ := handoutB_ok (M := M) h h3 h4
      exact .relation h5 h6 (.refl _) (handouts_ok h (mapM_some.2 h3') h4')

theorem rows_at {is : List Nat} : ∀ {t : List (List Value)}, (∀ u ∈ t, ∀ k ∈ is, k < u.length) → ∃ rows : List (List Value), Each (fun (u : List Value) r => is.mapM (u[·]?) = some r) t rows
  | [], _ => ⟨[], trivial⟩
  | u :: t, h => by
    obtain ⟨rows, hr⟩ := rows_at fun u hu => h u (List.mem_cons_of_mem _ hu)
    have : ∀ is : List Nat, (∀ k ∈ is, k < u.length) → ∃ r, is.mapM (u[·]?) = some r := by
      intro is
      induction is with
      | nil => exact fun _ => ⟨[], rfl⟩
      | cons k is ih =>
        intro hk
        obtain ⟨r, hr⟩ := ih fun k h => hk k (List.mem_cons_of_mem _ h)
        exact ⟨u[k]'(hk k List.mem_cons_self) :: r, by simp [List.getElem?_eq_getElem (hk k List.mem_cons_self), hr]⟩
    obtain ⟨r, h⟩ := this is (h u List.mem_cons_self)
    exact ⟨r :: rows, h, hr⟩

theorem below_max : ∀ {is : List Nat} {k : Nat}, k ∈ is → k < is.foldr (fun k w => max (k + 1) w) 0
  | i :: is, k, h => by
    rw [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := below_max h; omega

theorem shown_rows {ids : List ColId} {is : List Nat} (hn : ids.Nodup) : ∀ {t rows : List (List Value)}, Each (fun (u : List Value) r => is.mapM (u[·]?) = some r) t rows →
    Each (fun (u : List Value) (r : Asn) => ∀ p ∈ ids.zip is, r p.1 = u[p.2]?) t (rows.map (Asn.of ids))
  | [], [], _ => trivial
  | u :: t, r :: rows, ⟨h, h'⟩ => ⟨fun p hp => by
      obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 hp
      obtain ⟨e1, e2⟩ := List.getElem?_zip_eq_some.1 hm
      obtain ⟨w, e3, e4⟩ := each_index (mapM_some.1 h) e2
      rw [of_get hn e1, e3, e4], shown_rows hn h'⟩

/-- 題名: 検査を通った走査は、契約の関数の呼び出しの答えを渡す

変数:
* `n` — 深さの上限
* `s` — 走査
* `args` — 処理の引数の値の変数
* `y` — 呼び出しと、列の位置 -/
theorem showsB_ok : ∀ {n : Nat} {s : Scan} {y : Source × List (ColId × Nat)}, showsB args n s = some y → Shown args y.1 s y.2
  | n + 1, .table hd nm _ is, y, h => by
    unfold showsB at h
    split at h
    · rename_i h0
      cases h
      intro M V T vs _
      refine ⟨fun t ⟨t', h1, h2, e⟩ => ?_, fun e ⟨_, _, _, h⟩ => by cases h⟩
      cases e
      obtain ⟨rows, h3⟩ := rows_at (is := hd.at is) (t := t) fun u hu k hk => Nat.lt_of_lt_of_le (below_max hk) (h2 u hu)
      refine ⟨_, .table h1 ?_ (.refl _), shown_rows h0.2 h3⟩
      rw [List.mapM_map]
      exact mapM_some.2 h3
    · cases h
  | n + 1, .tvf hd nm _ rs out as is sig, y, h => by
    unfold showsB at h
    split at h
    · rename_i h0
      obtain ⟨h1, h2, h3⟩ := h0
      obtain ⟨i, h4, rfl⟩ := Option.map_eq_some_iff.1 h
      intro M V T vs hv
      refine ⟨fun t ⟨⟨ts, h5, h6⟩, h7⟩ => ?_, fun e ⟨⟨ts, h5, h6⟩, _⟩ => .tvfErr (handouts_ok hv h4 h5) h6⟩
      have h7 : ∀ u ∈ t, u.length = out.length := h7 t rfl
      obtain ⟨rows, h8⟩ := rows_at (is := is) (t := t) fun u hu k hk => by rw [h7 u hu]; exact h3 k hk
      refine ⟨rows.map (Asn.of hd.ids), .tvf (handouts_ok hv h4 h5) h6 h7 (mapM_some.2 h8) (.refl _), ?_⟩
      exact shown_rows h2 h8
    · cases h
  | n + 1, .project hd [] i, y, h => by
    unfold showsB at h
    obtain ⟨x, h1, rfl⟩ := Option.map_eq_some_iff.1 h
    have key := showsB_ok h1
    intro M V T vs hv
    obtain ⟨k1, k2⟩ := key M V T vs hv
    refine ⟨fun t ht => ?_, fun e he => .input (by simp [Scan.inputs]) (k2 e he)⟩
    obtain ⟨l, h2, h3⟩ := k1 t ht
    have comp : ∀ l : List Asn, Computed.Ev (M.reading V) (.mk T []) .empty [] l (.ok (l.map (Asn.with · (.of [] [])))) := fun l => by
      induction l with
      | nil => exact .nil
      | cons a l ih => exact .cons .nil ih
    refine ⟨_, .project h2 (comp l) (delivered_only hd _), ?_⟩
    clear h2 comp ht
    induction t generalizing l with
    | nil => cases l with | nil => trivial | cons _ _ => cases h3
    | cons u t ih =>
      match l, h3 with
      | a :: l, ⟨h3, h3'⟩ =>
        refine ⟨fun p hp => ?_, ih l h3'⟩
        obtain ⟨hp, hq⟩ := List.mem_filter.1 hp
        have hq : p.1 ∈ hd.ids := of_decide_eq_true hq
        simp only [Asn.only, hq, ite_true, Asn.with, Asn.of, Asn.empty, Option.none_or]
        exact h3 p hp

/-- 意味: 問い合わせが、契約の関数の呼び出しの答えの行から、決まった位置の値を並べたものを返すなら、その呼び出しと、位置。 -/
def asksB (args : List (String × Ty)) (n : Nat) (q : Stmt) : Option (Source × List Nat) :=
  (showsB args n q.scan).bind fun x => (q.output.mapM fun c => x.2.lookup c.2.id).map (x.1, ·)

/-- 意味: 問い合わせ `q` が、呼び出し `a` の答えの行から、位置 `pos` の値を並べた行を返すこと。行の順は、どれでもよい。答えがエラーなら、エラー。 -/
def Relays (args : List (String × Ty)) (q : Stmt) (a : Source) (pos : List Nat) : Prop := ∀ (M : Meaning) (V : Values) (T : Tables) (vs : List Value), Knows V args vs →
  (∀ t rows us, a.Answers M T vs (.ok t) → t.mapM (fun u => pos.mapM (u[·]?)) = some rows → us.Perm rows → Stmt.Ev (M.reading V) T q (.ok us)) ∧
    ∀ e, a.Answers M T vs (.error e) → Stmt.Ev (M.reading V) T q (.error e)

theorem lookup_mem_pair {ps : List (ColId × Nat)} {c : ColId} {k : Nat} (h : ps.lookup c = some k) : (c, k) ∈ ps := by
  induction ps with
  | nil => cases h
  | cons p ps ih =>
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; rw [beq_iff_eq.1 e]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem outputs_row {ps : List (ColId × Nat)} {u : List Value} {r : Asn} (h1 : ∀ p ∈ ps, r p.1 = u[p.2]?) : ∀ {out : List (String × Col)} {pos : List Nat} {v : List Value},
    Each (fun c k => ps.lookup c.2.id = some k) out pos → Each (fun k w => u[k]? = some w) pos v → r.vals (out.map (·.2.id)) = some v
  | [], [], [], _, _ => rfl
  | _ :: _, _ :: _, _ :: _, ⟨h3, h3'⟩, ⟨h4, h4'⟩ => mapM_some.2 ⟨(h1 _ (lookup_mem_pair h3)).trans h4, mapM_some.1 (outputs_row h1 h3' h4')⟩

/-- The values at the places of a query, from the rows of the scan below it. -/
theorem outputs_ok {ps : List (ColId × Nat)} {out : List (String × Col)} {pos : List Nat} (h : out.mapM (fun c => ps.lookup c.2.id) = some pos) {t : List (List Value)} {l : List Asn} {rows : List (List Value)}
    (hl : Each (fun (u : List Value) (r : Asn) => ∀ p ∈ ps, r p.1 = u[p.2]?) t l) (hr : t.mapM (fun u => pos.mapM (u[·]?)) = some rows) : l.mapM (Asn.vals · (out.map (·.2.id))) = some rows := by
  replace hr := mapM_some.1 hr
  rw [mapM_some]
  induction t generalizing l rows with
  | nil => match l, rows, hl, hr with | [], [], _, _ => trivial
  | cons u t ih =>
    match l, rows, hl, hr with
    | r :: l, v :: rows, ⟨h1, h1'⟩, ⟨h2, h2'⟩ =>
      refine ⟨?_, ih h1' h2'⟩
      have h := mapM_some.1 h
      have h2 := mapM_some.1 h2
      exact outputs_row h1 h h2

/-- 題名: 検査を通った問い合わせは、契約の関数の呼び出しの答えの、決まった位置の値を返す

変数:
* `args` — 処理の引数の値の変数
* `n` — 深さの上限
* `q` — 問い合わせ
* `y` — 呼び出しと、位置 -/
theorem asksB_ok {n : Nat} {q : Stmt} {y : Source × List Nat} (h : asksB args n q = some y) : Relays args q y.1 y.2 := by
  obtain ⟨x, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨pos, h2, rfl⟩ := Option.map_eq_some_iff.1 h
  intro M V T vs hv
  obtain ⟨k1, k2⟩ := showsB_ok h1 M V T vs hv
  refine ⟨fun t rows us ht hr hp => ?_, fun e he => .err (k2 e he)⟩
  obtain ⟨l, h3, h4⟩ := k1 t ht
  exact .rows h3 (outputs_ok h2 h4 hr) hp

theorem Shown.length {ps : List (ColId × Nat)} : ∀ {t : List (List Value)} {l : List Asn}, Each (fun (u : List Value) (r : Asn) => ∀ p ∈ ps, r p.1 = u[p.2]?) t l → l.length = t.length := fun h => (Each.length h).symm

/-- 題名: 値としての副問い合わせは、答えが 1 行なら、その決まった位置の値である。行が無ければ NULL、エラーならエラーである

変数:
* `s` — 副問い合わせの走査
* `c` — そのただ 1 つの列
* `p` — 答えの中の位置
* `a` — 読むもの -/
theorem Shown.scalar {a : Source} {s : Scan} {ps : List (ColId × Nat)} (h : Shown args a s ps) {c : Col} {p : Nat} (hc : s.head.cols = [c]) (hp : ps.lookup c.id = some p) {u : Ty} (hv : Knows V args vs) :
    (∀ t v, a.Answers M T vs (.ok t) → (t = [] ∧ v = none ∨ ∃ r, t = [r] ∧ r[p]? = some v) → Expr.Ev (M.reading V) (.mk T []) .empty .empty (.subquery u "SCALAR" [] none s) (.ok v)) ∧
      ∀ e, a.Answers M T vs (.error e) → Expr.Ev (M.reading V) (.mk T []) .empty .empty (.subquery u "SCALAR" [] none s) (.error e) := by
  have hp' : Params .empty .empty [] .empty := ⟨[], rfl, rfl⟩
  obtain ⟨k1, k2⟩ := h M V T vs hv
  refine ⟨fun t v ht hr => ?_, fun e he => .subErr hp' (k2 e he)⟩
  obtain ⟨l, h1, h2⟩ := k1 t ht
  rcases hr with ⟨rfl, rfl⟩ | ⟨r, rfl, hr⟩
  · cases l with
    | nil => exact .scalarNone hp' h1
    | cons _ _ => cases h2
  · match l, h2 with
    | [b], ⟨h2, _⟩ =>
      refine .scalarOne hp' h1 ?_
      have : b c.id = some v := (h2 _ (lookup_mem_pair hp)).trans hr
      simp [Head.ids, hc, Asn.vals, this]

/-- 題名: 結果を使わない呼び出しの EXISTS は、答えに行があるかどうかである。答えがエラーならエラーである

変数:
* `s` — 副問い合わせの走査
* `a` — 読むもの -/
theorem Shown.any {a : Source} {s : Scan} {ps : List (ColId × Nat)} (h : Shown args a s ps) {u : Ty} (hv : Knows V args vs) :
    (∀ t, a.Answers M T vs (.ok t) → ∃ b, Expr.Ev (M.reading V) (.mk T []) .empty .empty (.subquery u "EXISTS" [] none s) (.ok (some (.bool b)))) ∧
      ∀ e, a.Answers M T vs (.error e) → Expr.Ev (M.reading V) (.mk T []) .empty .empty (.subquery u "EXISTS" [] none s) (.error e) := by
  have hp' : Params .empty .empty [] .empty := ⟨[], rfl, rfl⟩
  obtain ⟨k1, k2⟩ := h M V T vs hv
  refine ⟨fun t ht => ?_, fun e he => .subErr hp' (k2 e he)⟩
  obtain ⟨l, h1, _⟩ := k1 t ht
  exact ⟨_, .exists hp' h1⟩

/-- 題名: 答えの行を加える INSERT は、答えの行から、決まった位置の値を並べた行を加える。答えがエラーなら、エラーである

変数:
* `s` — INSERT のソースの走査
* `cs` — 加える値の列
* `pos` — 答えの中の位置
* `a` — 読むもの -/
theorem Shown.added {a : Source} {s : Scan} {ps : List (ColId × Nat)} (h : Shown args a s ps) {cs : List Col} {pos : List Nat} (hc : cs.mapM (fun c => ps.lookup c.id) = some pos) (hv : Knows V args vs) :
    (∀ t rows, a.Answers M T vs (.ok t) → t.mapM (fun u => pos.mapM (u[·]?)) = some rows → Added.Ev (M.reading V) (.mk T []) [(s, cs.map fun c => .col c false)] (.ok rows)) ∧
      ∀ e, a.Answers M T vs (.error e) → Added.Ev (M.reading V) (.mk T []) [(s, cs.map fun c => .col c false)] (.error e) := by
  obtain ⟨k1, k2⟩ := h M V T vs hv
  refine ⟨fun t rows ht hr => ?_, fun e he => .scanErr List.mem_cons_self (k2 e he)⟩
  obtain ⟨l, h1, h2⟩ := k1 t ht
  have := outputs_ok (out := cs.map fun c => ("", c)) (by rw [List.mapM_map]; exact hc) h2 hr
  rw [List.map_map] at this
  have key : Each (fun r v => Exprs.Ev (M.reading V) (.mk T []) .empty r (cs.map fun c => .col c false) (.ok v)) l rows := by
    refine Each.mono (fun r v h => ?_) (mapM_some.1 this)
    clear this h1 h2 hc
    induction cs generalizing v with
    | nil => cases h; exact .nil
    | cons c cs ih =>
      match v, mapM_some.1 h with
      | v :: vs, ⟨h1, h2⟩ => exact .cons (.col h1) (ih vs (mapM_some.2 h2))
  simpa using Added.Ev.cons h1 key .nil

end Flowtract.GoogleSql.Tree.Reference
