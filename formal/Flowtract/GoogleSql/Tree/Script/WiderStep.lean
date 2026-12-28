import Flowtract.GoogleSql.Tree.Script.Wider
import Flowtract.GoogleSql.Tree.Script.VariablesScript

/-!
# Flowtract.GoogleSql.Tree.Script.WiderStep — the statements of a script where more names have a content

`Script.Wider` for whole statements: what a statement does in a state, it can do in a state that holds more variables.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each)

variable {M M' : Meaning} {x y : Ctx}

theorem Stmt.Ev.wider (hM : M.Wider M') {T T' : Tables} (hT : ∀ n r, T n r → T' n r) {q : Stmt} {res} (h : Stmt.Ev M T q res) : Stmt.Ev M' T' q res := by
  have hc : (Ctx.mk T []).Wider (.mk T' []) := .mk (fun _ => .mk T []) hT nofun nofun
  cases h with
  | rows h1 h2 h3 => exact .rows (h1.wider hM hc) h2 h3
  | err h => exact .err (h.wider hM hc)

theorem Put.mono {A B : Except Err (List (List Value)) → Prop} (h : ∀ r, A r → B r) {ts r} (hp : Put ts A r) : Put ts B r :=
  let ⟨r, h1, h2⟩ := hp; ⟨r, h _ h1, h2⟩

theorem Added.Ev.wider (hM : M.Wider M') (hc : x.Wider y) {as res} (h : Added.Ev M x as res) : Added.Ev M' y as res := by
  induction h with
  | nil => exact .nil
  | cons h1 h2 _ ih => exact .cons (h1.wider hM hc) (Each.mono (fun _ _ h => h.wider hM hc) h2) ih
  | scanErr hm h => exact .scanErr hm (h.wider hM hc)
  | err hm h1 hr h2 => exact .err hm (h1.wider hM hc) hr (h2.wider hM hc)

theorem Chosen.Ev.wider (hM : M.Wider M') (hc : x.Wider y) {r cs res} (h : Chosen.Ev M x r cs res) : Chosen.Ev M' y r cs res := by
  induction h with
  | nil => exact .nil
  | hit h => exact .hit (h.wider hM hc)
  | miss h hv _ ih => exact .miss (h.wider hM hc) hv ih
  | err h => exact .err (h.wider hM hc)
  | bad h hv => exact .bad (h.wider hM hc) hv

theorem Dml.Ev.wider (hM : M.Wider M') (hc : x.Wider y) {t : Target} {d : Dml} {res} (h : Dml.Ev M x t d res) : Dml.Ev M' y t d res := by
  have ex : ∀ {c : Expr} {ts vs}, Each (fun r v => Expr.Ev M x .empty r c (.ok v)) ts vs → Each (fun r v => Expr.Ev M' y .empty r c (.ok v)) ts vs :=
    Each.mono fun _ _ h => h.wider hM hc
  have nv : ∀ {cs : List (Col × Option Expr)} {ps new}, Each (fun (p : Asn × Value) r => Each (NewValue M x p.1 p.2) cs r) ps new →
      Each (fun p r => Each (NewValue M' y p.1 p.2) cs r) ps new := by
    refine Each.mono fun _ _ => Each.mono fun c _ h => ?_
    unfold NewValue at h ⊢
    cases hc2 : c.2 with
    | none => rw [hc2] at h; exact h
    | some e =>
      rw [hc2] at h
      dsimp only at h ⊢
      split at h
      · rename_i hv; rw [ite_eq_left hv]; exact h.wider hM hc
      · rename_i hv; rw [ite_eq_right hv]; exact h
  have src : ∀ {s ss}, Source M x s ss → Source M' y s ss := fun ⟨l, h1, h2⟩ => ⟨l, h1.wider hM hc, h2⟩
  have on : ∀ {p : Expr} {ss ts hits}, Each (fun r bs => OnEach.Ev M x .empty (some p) r ss (.ok bs)) ts hits → Each (fun r bs => OnEach.Ev M' y .empty (some p) r ss (.ok bs)) ts hits :=
    Each.mono fun _ _ h => h.wider hM hc
  have ch : ∀ {cs : List Clause} {js : List (Joined Nat)} {ns}, Each (fun j n => Chosen.Ev M x j.row (clausesFor j.side cs) (.ok n)) js ns →
      Each (fun j n => Chosen.Ev M' y j.row (clausesFor j.side cs) (.ok n)) js ns := Each.mono fun _ _ h => h.wider hM hc
  have wr : ∀ {cs : List Clause} {ps : List (Joined Nat × Nat)} {ws}, Each (fun p v => Wrote M x cs p.1.row p.2 v) ps ws → Each (fun p v => Wrote M' y cs p.1.row p.2 v) ps ws := by
    refine Each.mono fun p _ h => ?_
    unfold Wrote at h ⊢
    split at h
    · obtain ⟨vs, h1, h2⟩ := h; exact ⟨vs, h1, h2.wider hM hc⟩
    · exact h
  cases h with
  | insert h1 h2 h3 h4 h5 => exact .insert (h1.wider hM hc) h2 (h3.wider hM hc) h4 h5
  | insertErr h => exact .insertErr (h.wider hM hc)
  | insertUnfit h h1 h2 => exact .insertUnfit (h.wider hM hc) h1 h2
  | update h1 h2 h3 h4 h5 => exact .update (h1.wider hM hc) (ex h2) (nv h3) h4 h5
  | updateCond h1 h2 h3 => exact .updateCond (h1.wider hM hc) h2 (h3.wider hM hc)
  | updateErr h1 h2 h3 h4 h5 => exact .updateErr (h1.wider hM hc) (ex h2) h3 h4 (h5.wider hM hc)
  | updateEarly h1 h2 h3 h4 h5 h6 => exact .updateEarly (h1.wider hM hc) (ex h2) h3 h4 (h5.wider hM) (h6.wider hM hc)
  | updateBad h1 h2 h3 h4 => exact .updateBad (h1.wider hM hc) (ex h2) h3 h4
  | updateUnfit h1 h2 h3 h4 h5 => exact .updateUnfit (h1.wider hM hc) (ex h2) (nv h3) h4 h5
  | delete h1 h2 h3 h4 => exact .delete (h1.wider hM hc) (ex h2) h3 h4
  | deleteCond h1 h2 h3 => exact .deleteCond (h1.wider hM hc) h2 (h3.wider hM hc)
  | deleteBad h1 h2 h3 h4 => exact .deleteBad (h1.wider hM hc) (ex h2) h3 h4
  | truncate => exact .truncate
  | merge h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 => exact .merge (h1.wider hM hc) h2 (src h3) (on h4) h5 (ch h6) (wr h7) h8 h9 h10 h11
  | mergeMany h1 h2 => exact .mergeMany (h1.wider hM hc) h2
  | mergeSource h1 h2 => exact .mergeSource (h1.wider hM hc) (h2.wider hM hc)
  | mergeOn h1 h2 h3 h4 => exact .mergeOn (h1.wider hM hc) (src h2) h3 (h4.wider hM hc)
  | mergeCond h1 h2 h3 h4 h5 => exact .mergeCond (h1.wider hM hc) (src h2) (on h3) h4 (h5.wider hM hc)
  | mergeCondEarly h1 h2 h3 h4 h5 h6 h7 => exact .mergeCondEarly (h1.wider hM hc) (src h2) (on h3) h4 h5 (h6.wider hM) (h7.wider hM hc)
  | mergeErr h1 h2 h3 h4 h5 h6 h7 h8 => exact .mergeErr (h1.wider hM hc) (src h2) (on h3) h4 (ch h5) h6 h7 (h8.wider hM hc)
  | mergeEarly h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => exact .mergeEarly (h1.wider hM hc) (src h2) (on h3) h4 (ch h5) h6 h7 h8 (h9.wider hM) (h10.wider hM hc)
  | mergeUnfit h1 h2 h3 h4 h5 h6 h7 => exact .mergeUnfit (h1.wider hM hc) (src h2) (on h3) h4 (ch h5) (wr h6) h7
  | scanErr h1 h2 => exact .scanErr h1 (h2.wider hM hc)

theorem Command.Ev.wider (hM : M.Wider M') {T T' : Tables} (hT : ∀ n r, T n r → T' n r) {c : Command} {res} (h : Command.Ev M T c res) : Command.Ev M' T' c res := by
  have hc : (Ctx.mk T []).Wider (.mk T' []) := .mk (fun _ => .mk T []) hT nofun nofun
  have q : ∀ {ts q r}, Put ts (Stmt.Ev M T q) r → Put ts (Stmt.Ev M' T' q) r := Put.mono fun _ => .wider hM hT
  have d : ∀ {t d r}, Dml.Put M (.mk T []) t d r → Dml.Put M' (.mk T' []) t d r := Put.mono fun _ => .wider hM hc
  induction h with
  | dml h => exact .dml (d h)
  | dmlErr h => exact .dmlErr (d h)
  | create h => exact .create (q h)
  | createErr h => exact .createErr (q h)
  | empty => exact .empty
  | set h => exact .set (q h)
  | setErr h => exact .setErr (q h)
  | assert h => exact .assert (h.wider hM hT)
  | assertFails h hv => exact .assertFails (h.wider hM hT) hv
  | assertErr h => exact .assertErr (h.wider hM hT)
  | query h => exact .query (q h)
  | queryErr h => exact .queryErr (q h)
  | taken h1 h2 _ ih => exact .taken (hT _ _ h1) h2 ih
  | shut h1 h2 h3 h4 =>
    refine .shut (hT _ _ h1) h2 h3 ?_
    clear h3
    induction h4 with
    | nil => exact .nil
    | cons h _ ih => exact .cons (q h) ih
    | err h => exact .err (q h)
    | later h _ ih => exact .later (q h) ih
  | flagErr h => exact .flagErr (hT _ _ h)

/-! ## The state -/

/-- 意味: 状態 `st'` に、状態 `st` にあるものがどれもあること。違ってよいのは、`st` に値の無い変数（`P` の名前）と、`st'` が、スクリプトの前からある内容をそのまま持つ
テーブルだけである。`E` は、テーブルが前からあるか、`S` は、前の内容。 -/
def State.More (P : String → Bool) (E : String → Option Bool) (S : Meaning → Tables) (st st' : State) : Prop := ∀ n,
  st'.lookup n = st.lookup n ∨ (st.lookup n = none ∧ P n = true) ∨
    (st.lookup n = none ∧ E n = some true ∧ ∃ rows, st'.lookup n = some (some rows) ∧ ∀ M r, S M n r ↔ r = .ok (rows.map store))

variable {P : String → Bool} {E : String → Option Bool} {S : Meaning → Tables} {st st' : State}

theorem State.More.tables (h : st.More P E S st') (hP : ∀ M n r, P n = true → ¬ S M n r) (M : Meaning) {n r} (hr : st.tables (S M) n r) : st'.tables (S M) n r := by
  unfold State.tables at hr ⊢
  rcases h n with e | ⟨e, h1⟩ | ⟨e, _, rows, h1, h2⟩
  · rw [e]; exact hr
  · rw [e] at hr; exact absurd hr (hP M n r h1)
  · rw [e] at hr; rw [h1]; exact (h2 M r).1 hr

theorem State.More.has (h : st.More P E S st') {n : String} (hn : P n = false) (p : Bool) : st'.has E n p = st.has E n p := by
  unfold State.has
  rcases h n with e | ⟨_, h1⟩ | ⟨e, h1, rows, h2, _⟩
  · rw [e]
  · rw [hn] at h1; cases h1
  · rw [e, h2, h1]; rfl

/-- 意味: 変数の型 `τ'` に、`τ` の変数がどれも同じ型であり、関数の定義が同じであること。 -/
structure VarTypes.More (τ τ' : VarTypes) : Prop where
  type : τ.Within τ'
  defs : τ'.defs = τ.defs

theorem State.More.reading {τ τ' : VarTypes} (h : st.More P E S st') (ht : τ.More τ') (M : Meaning) :
    (M.reading (st.values τ)).Wider (M.reading (st'.values τ')) := by
  have e : definition (st'.values τ').defs = definition (st.values τ).defs := by show definition τ'.defs = definition τ.defs; rw [ht.defs]
  refine ⟨fun f ps t vs r hr => ?_, by simp only [Meaning.reading, e], rfl, rfl, rfl, rfl, rfl, by simp only [Meaning.reading, e], by simp only [Meaning.reading, e]; exact fun _ _ h => h⟩
  simp only [Meaning.reading, e] at hr ⊢
  split at hr
  · refine hr.imp_left fun ⟨h1, v, h2, h3⟩ => ⟨h1, v, ?_, h3⟩
    simp only [State.values] at h2 ⊢
    split at h2
    · rename_i k _ _ _ _ u w h4 h5
      cases h2
      rw [ht.type _ _ h4]
      rcases h k with e | ⟨e, _⟩ | ⟨e, _⟩
      · rw [e, h5]
      · rw [h5] at e; cases e
      · rw [h5] at e; cases e
    · cases h2
  · exact hr

/-- 題名: 文がある状態でしうることは、変数がもっとある状態でもしうる。書き加えるものも同じである

条件の付いた代入は、スクリプトには書かれない文なので、除いてある。

変数:
* `M` — 関数の意味
* `τ` — 文が読める変数の型
* `τ'` — もっとある変数の型
* `P` — 変数のテーブルの名前であること
* `E` — テーブルが前からあるか
* `S` — 前の内容
* `st` — 状態
* `st'` — もっとある状態
* `w` — 文
* `u` — 文の後の状態 -/
theorem Original.Step.wider {τ τ' : VarTypes} {w : Original} (h : st.More P E S st') (hP : ∀ M n r, P n = true → ¬ S M n r) (ht : τ.More τ')
    (hw : match w with | .set _ => True | .setIf .. => False | .other c => ∀ n ∈ c.writes ++ c.dropped, P n = false) :
    (∀ u, Original.Step M τ E (S M) st w (.ok u) → ∃ l, u = l ++ st ∧ Original.Step M τ' E (S M) st' w (.ok (l ++ st')) ∧
      (∀ a, w = .set a → ∃ vs : List Value, l = a.tables.zip (vs.map fun v => some [[v]])) ∧ ∀ c, w = .other c → ∀ n, l.lookup n ≠ none → n ∈ c.writes ++ c.dropped) ∧
    ∀ e, Original.Step M τ E (S M) st w (.error e) → Original.Step M τ' E (S M) st' w (.error e) := by
  have hM := h.reading (τ := τ) (τ' := τ') ht M
  have hT : ∀ n r, st.tables (S M) n r → st'.tables (S M) n r := fun _ _ => h.tables hP M
  have named : ∀ {ns : List String} {vs : List (Option (List (List Value)))} {n}, (ns.zip vs).lookup n ≠ none → n ∈ ns := fun hn => Classical.byContradiction fun hm => hn (lookup_miss hm)
  constructor
  · intro u hu
    cases hu with
    | set h1 h0 h2 => exact ⟨_, rfl, .set (h1.wider hM hT) h0 h2, fun _ e => by cases e; exact ⟨_, rfl⟩, nofun⟩
    | setOpen | setShut => exact hw.elim
    | @other c _ hu =>
      cases hu with
      | run hr h1 =>
        refine ⟨_, rfl, .other (.run ?_ (h1.wider hM hT)), nofun, fun _ e n hn => by cases e; exact List.mem_append_left _ (named hn)⟩
        cases c <;> try exact hr
        all_goals
          simp only [Command.runs] at hr ⊢
          rw [h.has (hw _ (by simp [Command.writes]))]; exact hr
      | keep hc h1 =>
        rename_i n p
        have hn : n ∈ c.writes := by cases c <;> simp_all [Command.creates, Command.writes]
        exact ⟨[], rfl, .other (.keep hc (by rw [h.has (hw _ (List.mem_append_left _ hn))]; exact h1)), nofun, fun _ _ n hn => by simp at hn⟩
      | drop h1 =>
        rename_i n quiet
        refine ⟨[(n, none)], rfl, .other (.drop (by rw [h.has (hw n (by simp [Command.dropped]))]; exact h1)), nofun, fun _ e m hm => ?_⟩
        cases e
        simp only [List.lookup_cons, List.lookup_nil] at hm
        split at hm
        · rename_i e; simp [Command.dropped, beq_iff_eq.1 e]
        · exact absurd rfl hm
  · intro e hu
    cases hu with
    | unfit h1 h0 h2 => exact .unfit (h1.wider hM hT) h0 h2
    | setErr h1 => exact .setErr (h1.wider hM hT)
    | setOpen | setFlagErr => exact hw.elim
    | @other c _ hu =>
      cases hu with
      | fail hr h1 =>
        refine .other (.fail ?_ (h1.wider hM hT))
        cases c <;> try exact hr
        all_goals
          simp only [Command.runs] at hr ⊢
          rw [h.has (hw _ (by simp [Command.writes]))]; exact hr
      | there hc h1 =>
        rename_i n p
        have hn : n ∈ c.writes := by cases c <;> simp_all [Command.creates, Command.writes]
        exact .other (.there hc (by rw [h.has (hw _ (List.mem_append_left _ hn))]; exact h1))
      | dropErr h1 =>
        exact .other (.dropErr (by rw [h.has (hw _ (by simp [Command.dropped]))]; exact h1))

end Flowtract.GoogleSql.Tree
