import Flowtract.GoogleSql.Tree.Script.ReferenceCall
import Flowtract.GoogleSql.Tree.Script.ReferenceCalm
import Flowtract.GoogleSql.Tree.Script.Undone

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceUndo — transactions

* `sim_committed` — BEGIN TRANSACTION, statements and COMMIT are read as the statements. Inside, the current time is that of BEGIN (`Memory.clock`), and a statement on what is permanent fails.
* `sim_undone` — with ROLLBACK, the rows of every table that is changed are kept before the first statement and put back behind the last one. What the documents leave open for variables, functions and the default time zone
  (they are as they are, or as they were at BEGIN) makes no difference, because the reader accepts no statement inside that changes one that was there before (`Skirts`, and the premises on `Γ'`).

**Rows that expire** go before BEGIN, between the statements inside, and behind the end (`World.Ages`). For ROLLBACK that matters: a row the read script has lost inside from a table that is not put back stays away, so what
the written script leaves must be the same (`Memory.restored`), and only the tables in `ss` may be written inside (`Code.Writes`; `Code.Plain.writes` shows it).

**A premise on the tables**: the rows a table holds at BEGIN fit the columns by which it was read, or reading it fails (`rows_begun`). For a table the script wrote before, this follows from the statement that wrote it: `Undoes.written` asks it of
`Γ.holds`, the condition on the written tables at BEGIN, which every statement up to there has to keep (`Command.Leaves`, `Matched.holds`). For a table that the script may not have written by then it is the outside premise on its columns, and that it holds one certain content (`Undoes.before`). Neither is asked of states in which only the names
of the written tables are right: no script comes to them, and there it is false.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each)
open Control (Flow Out)

variable {W : World} {α : Type} {S : Meaning → Tables} {P : String → Bool} {wr : String → Prop} {Γ : Scene} {m : Memory} {s : State} {R : Parts α}
  {Can : α → Nat → Meaning → Prop}

/-! ## Copies of tables -/

/-- What is there is read as it is. -/
theorem put_all {t : Target} {M : Meaning} {T : Tables} {K : List (List Value)} (ha : AllKept t.cols) (hi : t.ids.Nodup) (hT : ∀ r, T t.name r ↔ r = .ok (K.map store))
    (hK : ∀ r ∈ K, r.length = t.cols.length ∧ Core.Row.write r t.types = some r) : Put t.types (Stmt.Ev M T t.all) (.ok K) := by
  have e2 : (⟨t.cols, false, []⟩ : Head).ids = t.ids := by
    unfold Head.ids Head.cols kept Target.ids; rw [List.filter_eq_self.2 ha]
  have h6 := (stored_ok (M := M) (x := .mk T []) (o := .empty) (h := ⟨t.cols, false, []⟩) (a := "") (is := List.range t.cols.length) hT (g := id)
    (fun r hr => by rw [at_all ha, ← (hK r hr).1]; exact store_range) (l := K.map fun r => .of t.ids r)).2 (by rw [e2]; exact .refl _)
  have h7 : (K.map fun r => Asn.of t.ids r).mapM (Asn.vals · (t.all.output.map (·.2.id))) = some K := by
    rw [List.mapM_map]
    refine mapM_id fun r hr => ?_
    simp only [Function.comp, Target.all, List.map_map]
    exact vals_of hi (by simpa [Target.ids] using (hK r hr).1.symm)
  refine ⟨_, .rows h6 h7 (.refl _), ?_⟩
  show _ = stored _ _
  unfold stored writeAll
  rw [mapM_id fun r hr => (hK r hr).2]

/-- 意味: 状態 `s` で、テーブル `t` を読むと、いつも行の並び `K` になりうること。 -/
def Gets (S : Meaning → Tables) (s : State) (t : Target) (K : List (List Value)) : Prop := ∀ M N, Put t.types (Stmt.Ev N (s.tables (S M)) t.all) (.ok K)

/-- 意味: 状態 `s` で、テーブル `t` を読むと、いつも失敗しうること。 -/
def Fails (S : Meaning → Tables) (s : State) (t : Target) : Prop := ∀ M N, ∃ y, Put t.types (Stmt.Ev N (s.tables (S M)) t.all) (.error y)

theorem put_same {t : Target} {M : Meaning} {T T' : Tables} (h : ∀ r, T t.name r ↔ T' t.name r) {r} : Put t.types (Stmt.Ev M T t.all) r → Put t.types (Stmt.Ev M T' t.all) r :=
  fun ⟨x, h1, h2⟩ => ⟨x, Tree.all_same h h1, h2⟩

/-- 意味: 行の並び `K` のどの行も、テーブル `t` の列の数の値を持ち、もう一度書き込んでも変わらないこと。 -/
def _root_.Flowtract.GoogleSql.Tree.Target.Fits (t : Target) (K : List (List Value)) : Prop := ∀ r ∈ K, r.length = t.cols.length ∧ Core.Row.write r t.types = some r

/-- **The outside premise on a table from before the script.**

意味: スクリプトの前のテーブル `t` を読むと、いつも失敗しうるか、`t` が在って、内容がどの時刻にも同じ 1 つで、行が `t` の列に合うこと。 -/
def Stood (W : World) (S : Meaning → Tables) (t : Target) : Prop :=
  Fails S [] t ∨ ∃ K, t.Fits K ∧ W.there t.name = some true ∧ ∀ M r, S M t.name r ↔ r = .ok (K.map store)

theorem store_inj {r r' : List Value} (h : store r = store r') : r = r' := List.ext_getElem? fun i => congrFun h i

/-- 題名: スクリプトが書いた行がテーブルの列に合い、前からあるテーブルの行も合うなら、書かれたスクリプトに対応するどの状態でも、テーブルの行は列に合うか、読むと失敗しうる

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 変数のテーブルの名前であること
* `Γ` — 前に見えるものと、それまでに書いたテーブルの内容の条件
* `m` — 書かれたスクリプトの状態
* `s` — 読んだものの状態
* `t` — テーブル -/
theorem rows_begun {t : Target} (hm : Like W S P wr Γ m s) (hP : P t.name = false) (hw : ∀ K, Γ.holds t.name (some (some K)) → t.Fits K) (hb : Γ.holds t.name none → Stood W S t) :
    Fails S s t ∨ ∃ K, t.Fits K ∧ (s.lookup t.name = some (some K) ∨ (s.lookup t.name = none ∧ W.there t.name = some true ∧ ∀ M r, S M t.name r ↔ r = .ok (K.map store))) := by
  have old : (∀ M r, State.tables (S M) s t.name r ↔ S M t.name r) → Fails S [] t → Fails S s t := fun e h M N => (h M N).imp fun _ h => put_same (fun r => (e M r).symm) h
  have hh := hm.holds t.name
  rcases hm.tables t.name with e | ⟨_, h⟩ | ⟨h1, _, rows, h2, h3⟩
  · cases h : m.tables.lookup t.name with
    | none =>
      rw [h] at e hh
      exact (hb hh).imp (old fun M r => by unfold State.tables; rw [e]) fun ⟨K, h1, h2, h3⟩ => ⟨K, h1, .inr ⟨e, h2, h3⟩⟩
    | some c =>
      rw [h] at e hh
      cases c with
      | some K => exact .inr ⟨K, hw K hh, .inl e⟩
      | none => exact .inl fun M N => ⟨.argument, .error .argument, .err (.tableErr (by simp [Ctx.tables, State.tables, e])), rfl⟩
  · rw [hP] at h; cases h
  · refine (hb (h1 ▸ hh)).imp (old fun M r => ?_) fun ⟨K, h4, _, h5⟩ => ⟨K, h4, .inl ?_⟩
    · unfold State.tables; rw [h2]; exact (h3 M r).symm
    · have e : rows.map store = K.map store := Except.ok.inj ((h5 (W.meaning 0 0 none) _).1 ((h3 _ _).2 rfl))
      rw [h2, (List.map_inj_right fun _ _ => store_inj).1 e]

/-- 題名: テーブルの行を別のテーブルに写す文を順に行うと、どの写し先も、始まりに読める行を持って終わりうるか、失敗しうる

変数:
* `src` — 写すテーブル
* `dst` — 写し先の名前
* `temp` — 写し先が、スクリプトの間だけのテーブルかどうか
* `Q` — 写した行の性質
* `ss` — 写すものの並び
* `as` — 文の場所
* `s` — 始まりの状態 -/
theorem keeps_end {β : Type} {src : β → Target} {dst : β → String} {temp : β → Bool} {Q : β → List (List Value) → Prop} (hC : ∀ a k, ∃ M, Can a k M) : ∀ {ss : List β} {as : List α} {s : State × Nat},
    Each (fun a x => R.stmt a = .other ((src x).copy (dst x) (temp x))) as ss → (ss.map dst).Nodup → (∀ x ∈ ss, ∀ y ∈ ss, dst x ≠ (src y).name) → (∀ x ∈ ss, Fails S s.1 (src x) ∨ ∃ K, Q x K ∧ Gets S s.1 (src x) K) →
    (∃ u, (readsAny Can (W.Off P) R W.there S).Ends (as.foldr .stmt .done) s (.on u) ∧ u.2 = s.2 ∧ (∀ x ∈ ss, ∃ K, Q x K ∧ u.1.lookup (dst x) = some (some K)) ∧ ∀ n, n ∉ ss.map dst → u.1.lookup n = s.1.lookup n) ∨
      ∃ u, (readsAny Can (W.Off P) R W.there S).Ends (as.foldr .stmt .done) s (.fail u)
  | [], [], s, _, _, _, _ => .inl ⟨s, rfl, rfl, nofun, fun _ _ => rfl⟩
  | x :: ss, a :: as, s, ⟨h1, h2⟩, hd, ha, h => by
    obtain ⟨M, hM⟩ := hC a s.2
    obtain ⟨hd1, hd2⟩ := List.nodup_cons.1 hd
    rcases h x List.mem_cons_self with h3 | ⟨K, hq, h3⟩
    · obtain ⟨y, h3⟩ := h3 M (M.reading (s.1.values (R.vars a)))
      refine .inr ⟨_, (Walk.ends_append (f := .stmt a .done)).2 (.inl ⟨_, rfl, ends_any (o := .fail s.1) hM (Nat.le_refl _) (ends_stmt.2 ⟨rfl, .inl ⟨y, ?_⟩⟩)⟩)⟩
      show Original.Step _ _ _ _ _ (R.stmt a) _
      rw [h1]; exact .other (.fail (.inl rfl) (.createErr (by rw [all_types]; exact h3)))
    · have h4 : (readsAny Can (W.Off P) R W.there S).Ends (.stmt a .done) s (.on ((dst x, some K) :: s.1, s.2)) := by
        refine ends_any (o := .on _) hM (Nat.le_refl _) (ends_stmt.2 ?_)
        show Original.Step _ _ _ _ _ (R.stmt a) _
        rw [h1]; exact .other (Step.Ev.run (rs := [K]) (.inl rfl) (.create (by rw [all_types]; exact h3 M _)))
      have look : ∀ n, n ≠ dst x → ((dst x, some K) :: s.1 : State).lookup n = s.1.lookup n := fun n hn => by rw [List.lookup_cons, beq_false_of_ne hn]
      have same : ∀ y ∈ ss, ∀ M r, State.tables (S M) s.1 (src y).name r ↔ State.tables (S M) ((dst x, some K) :: s.1) (src y).name r := fun y hy M r => by
        unfold State.tables; rw [look _ fun e => ha x List.mem_cons_self y (List.mem_cons_of_mem _ hy) e.symm]
      rcases keeps_end hC h2 hd2 (fun y hy z hz => ha y (List.mem_cons_of_mem _ hy) z (List.mem_cons_of_mem _ hz)) (s := ((dst x, some K) :: s.1, s.2)) (fun y hy =>
          (h y (List.mem_cons_of_mem _ hy)).imp (fun h M N => (h M N).imp fun _ h => put_same (same y hy M) h) fun ⟨K, h5, h6⟩ => ⟨K, h5, fun M N => put_same (same y hy M) (h6 M N)⟩) with
        ⟨u, h5, h6, h7, h8⟩ | ⟨u, h5⟩
      · refine .inl ⟨u, (Walk.ends_append (f := .stmt a .done)).2 (.inr ⟨_, h4, h5⟩), h6, fun y hy => ?_, fun n hn => ?_⟩
        · rcases List.mem_cons.1 hy with rfl | hy
          · exact ⟨K, hq, (h8 _ hd1).trans (by simp)⟩
          · exact h7 y hy
        · have hn : n ≠ dst x ∧ n ∉ ss.map dst := by simpa using hn
          exact (h8 n hn.2).trans (look n hn.1)
      · exact .inr ⟨u, (Walk.ends_append (f := .stmt a .done)).2 (.inr ⟨_, h4, h5⟩)⟩

/-! ## BEGIN TRANSACTION -/

theorem run_begun {p : Code} {n : Nat} {o : Outcome} (hs : m.saved = none) (h : (Code.seq .start p).Run W n m o) : ∃ m', W.Ages m m' ∧ p.Run W n m'.begun o := by
  have key : ∀ {o}, Code.Run W n .start m o → ∃ m', W.Ages m m' ∧ o = .on m'.begun := fun {o} h => by
    have h : W.Started m o := by cases n <;> exact h
    unfold World.Started at h; rw [hs] at h; exact h
  rcases run_seq.1 h with ⟨t, h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨k, hk, e⟩ := key h1
    cases e; exact ⟨k, hk, h2⟩
  · obtain ⟨k, _, rfl⟩ := key h1
    exact absurd h2 (by unfold Outcome.stops; nofun)

/-- The state behind BEGIN is one in which the statements inside begin. -/
theorem Level.begun {s : State × Nat} (h : Like W S P wr Γ m s.1) (hs : m.Past s.2) : Level W S P wr { Γ with saved := m.begun.saved } m.begun s :=
  Like.level ⟨h.tables, h.clean, h.scope, h.names, h.vars, h.funs, h.rest, rfl, h.zone, ⟨h.wrote.1, fun _ e => by cases e; exact h.wrote.1⟩, h.holds⟩ ⟨Nat.le_trans hs.1 hs.2, Nat.le_refl _⟩

/-- 題名: `COMMIT` で終わるトランザクションは、中の文を順に読んだものが、許すか、失敗しうる

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 変数のテーブルの名前であること
* `Γ` — 前に見えるもの
* `Γ'` — 後に見えるもの
* `R` — 読んだ部分
* `Can` — 場所ごとの、選べる意味
* `p` — 中の文
* `f` — その、読んだもの -/
theorem sim_committed {Γ' : Scene} {p : Code} {f : Flow α} (hs : Γ.saved = none)
    (hp : ∀ v, Sim W (Level W S P wr { Γ with saved := some v }) (Level W S P wr { Γ' with saved := some v }) (readsAny Can (W.Off P) R W.there S) p f) :
    Sim W (Level W S P wr Γ) (Level W S P wr { Γ' with saved := none }) (readsAny Can (W.Off P) R W.there S) (.seq .start (.seq p .commit)) f := .of fun n m s hm o ho => by
  obtain ⟨m, ha, ho⟩ := run_begun (hm.1.choose_spec.2.saved.trans hs) ho
  obtain ⟨st, hl, hm1, hk, _⟩ := hm.even ha
  refine Meets.lag (s0 := (st, m.clock)) ?_ hl
  have hb := Level.begun (s := (st, m.clock)) hm1 hk
  rcases run_seq.1 ho with ⟨t, h1, h2⟩ | ⟨h1, h2⟩
  · have h2 : o = if t.saved.isSome then .on { t with saved := none } else .failed t := by cases n <;> exact h2
    rcases ((hp _).meets hb h1).1 t rfl with ⟨u, h3, h4⟩ | h3
    · obtain ⟨⟨w, h6, h5⟩, h7⟩ := h4
      rw [h5.saved] at h2
      subst h2
      exact ⟨fun _ e => by cases e; exact .inl ⟨u, h3, ⟨w, Worn.later h7.2 h6 .refl, ⟨h5.tables, h5.clean, h5.scope, h5.names, h5.vars, h5.funs, h5.rest, rfl, h5.zone, ⟨h5.wrote.1, nofun⟩, h5.holds⟩⟩,
        ⟨Nat.le_trans h7.1 h7.2, Nat.le_refl _⟩⟩, fun h => h.elim⟩
    · exact .fail h3
  · exact ⟨fun t e => by subst e; exact h2.elim, fun h => ((hp _).meets hb h1).2 h⟩

/-! ## ROLLBACK -/

theorem heldAs_inj {t : Ty} {v w : Value} (h : heldAs t v = heldAs t w) : v = w := by
  unfold heldAs at h
  split at h
  · cases v <;> cases w <;> simp_all
  · exact h

theorem each_eq {β : Type} {Q : β → β → Prop} : ∀ {l l' : List β}, (∀ x ∈ l, ∀ y, Q x y → y = x) → Each Q l l' → l' = l
  | [], [], _, _ => rfl
  | x :: l, y :: l', h, h' => by rw [h x List.mem_cons_self y h'.1, each_eq (fun x hx => h x (List.mem_cons_of_mem _ hx)) h'.2]

/-- An arm that always fails is not looked at: what it did is behind no statement that runs. The reader leaves its statements unread.

意味: 読んだスクリプト `f` が普通に終わるなら、どの文もテーブル `n` に書かず、`n` を消さないこと。必ず失敗する枝の文は問わない。 -/
def Skirts (R : Parts α) (n : String) : Flow α → Prop
  | .done | .raise .. => True
  | .stmt a r => (R.stmt a).Spares n ∧ Skirts R n r
  | .ifs _ _ _ yes no r => (yes.fails = true ∨ Skirts R n yes) ∧ (no.fails = true ∨ Skirts R n no) ∧ Skirts R n r
  | .guarded b _ h r => Skirts R n b ∧ (h.fails = true ∨ (Spares R n b ∧ Skirts R n h)) ∧ Skirts R n r

/-- 題名: 読んだスクリプトが普通に終わるなら、普通に終わりうる道のどの文も書かないテーブルの内容は、変わらない

変数:
* `R` — 読んだ部分
* `Can` — 場所ごとの、選べる意味
* `E` — テーブルが前からあるか
* `S` — 前の内容
* `n` — テーブルの名前
* `f` — 読んだスクリプト
* `s` — 始まりの状態
* `u` — 終わりの状態 -/
theorem ends_skirts {E : String → Option Bool} {n : String} {g : Nat → String → List Value → Prop} (hg : ∀ k r, ¬ g k n r) : ∀ {f : Flow α} {s u : State × Nat}, Skirts R n f → (readsAny Can g R E S).Ends f s (.on u) → u.1.lookup n = s.1.lookup n
  | .done, _, _, _, h => by cases h; rfl
  | .raise .., _, _, _, h => by cases h
  | .stmt a r, s, u, hn, h => by
    rcases h with ⟨t, e, _⟩ | ⟨t, ⟨k, M, st, x, _, _, hw, h1, e⟩, h2⟩
    · cases e
    · cases x <;> cases e
      exact (ends_skirts hg hn.2 h2).trans ((step_spares hn.1 h1).trans (hw.same (hg k)))
  | .ifs c _ _ yes no r, s, u, hn, h => by
    have test : ∀ {b t}, (readsAny Can g R E S).test c s b t → t.1.lookup n = s.1.lookup n := by rintro _ _ ⟨k, _, _, _, _, hw, _, rfl⟩; exact hw.same (hg k)
    rcases h with ⟨t, e, _⟩ | ⟨t, h1, h2⟩
    · cases e
    · refine (ends_skirts hg hn.2.2 h2).trans ?_
      rcases h1 with ⟨t, _, e⟩ | ⟨t, h1, h3⟩ | ⟨t, h1, h3⟩
      · cases e
      · rcases hn.1 with hf | hn
        · exact absurd h3 (Walk.fails_never_on _ _ hf _ _)
        · rw [ends_skirts hg hn h3, test h1]
      · rcases hn.2.1 with hf | hn
        · exact absurd h3 (Walk.fails_never_on _ _ hf _ _)
        · rw [ends_skirts hg hn h3, test h1]
  | .guarded b _ g r, s, u, hn, h => by
    rcases h with ⟨t, e, _⟩ | ⟨t, h1, h2⟩
    · cases e
    · refine (ends_skirts hg hn.2.2 h2).trans ?_
      rcases h1 with ⟨t, h1, e⟩ | ⟨t, h1, h3⟩
      · cases e; exact ends_skirts hg hn.1 h1
      · rcases hn.2.1 with hf | ⟨hb, hn⟩
        · exact absurd h3 (Walk.fails_never_on _ _ hf _ _)
        · exact (ends_skirts hg hn h3).trans (ends_keeps hg hb h1)

/-- **What the reader adds to a transaction that ends with ROLLBACK.** `ss`: the tables that are put back.

意味: 文 `as` が、`ss` のテーブルの行を控え、文 `bs` が、それを元に戻すもので、中の文 `f` が、`ss` のほかのテーブルにも、控えにも、前からある変数にも書かないこと。`BEGIN` までにスクリプトが `ss` のテーブルに書いた行は、`BEGIN` での列に合い、書いていないかもしれないテーブルでは、前からある行が合うこと。 -/
structure Undoes (W : World) (S : Meaning → Tables) (P : String → Bool) (R : Parts α) (Γ : Scene) (ss : List Tree.Saved) (as bs : List α) (f : Flow α) : Prop where
  fine : Tree.Saved.Fine ss
  saves : Each (fun a x => R.stmt a = .other x.save) as ss
  backs : Each (fun a x => R.stmt a = .other x.back) bs ss
  held : ∀ x ∈ ss, P x.kept = true ∧ x.kept ∉ Γ.vars.map (·.1) ∧ P x.target.name = false
  written : ∀ x ∈ ss, ∀ K, Γ.holds x.target.name (some (some K)) → x.target.Fits K
  before : ∀ x ∈ ss, Γ.holds x.target.name none → Stood W S x.target
  still : ∀ n, n ∉ ss.map (·.target.name) → P n = false → Skirts R n f
  kept : ∀ x ∈ ss, Skirts R x.kept f
  vars : ∀ x ∈ Γ.vars, Skirts R x.1 f

theorem lookup_mapped {f : String → Option (List (List Value))} {st : State} {n : String} : ∀ {l : List String}, (l.map (fun k => (k, f k)) ++ st).lookup n = if n ∈ l then some (f n) else st.lookup n
  | [] => by simp
  | k :: l => by
    rw [List.map_cons, List.cons_append, List.lookup_cons, lookup_mapped (l := l)]
    by_cases h : n = k
    · subst h; simp
    · simp [h, beq_false_of_ne h]

/-- 題名: `ROLLBACK` で終わるトランザクションは、変えるテーブルの行を控え、中の文を行い、控えた行を戻すと読んだものが、許すか、失敗しうる

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 変数のテーブルの名前であること
* `Γ` — 前に見えるもの
* `Γ'` — 中の文の後に見えるもの
* `R` — 読んだ部分
* `Can` — 場所ごとの、選べる意味
* `ss` — 元に戻すテーブル
* `as` — 行を控える文の場所
* `bs` — 行を戻す文の場所
* `X` — 中の文が書いてよい名前。元に戻すテーブルのものか、行が期限で消えない周りなら、何でもよい
* `p` — 中の文
* `f` — その、読んだもの -/
theorem sim_undone (hC : ∀ a k, ∃ M, Can a k M) {Γ' : Scene} {p : Code} {f : Flow α} {ss : List Tree.Saved} {as bs : List α} (hs : Γ.saved = none) (hu : Undoes W S P R Γ ss as bs f)
    (hc : Γ.callers = []) (hc' : Γ'.callers = []) (hf : Γ'.funs = Γ.funs) (hz : Γ'.zone = Γ.zone)
    {X : String → Prop} (hX : ∀ n, X n → n ∈ ss.map (·.target.name) ∨ W.Lasting) (hq : p.Writes W Γ.procs X)
    (hp : ∀ v, Sim W (Level W S P wr { Γ with saved := some v }) (Level W S P wr { Γ' with saved := some v }) (readsAny Can (W.Off P) R W.there S) p f) :
    Sim W (Level W S P wr Γ) (Level W S P wr { Γ' with saved := none, holds := Γ.holds }) (readsAny Can (W.Off P) R W.there S) (.seq .start (.seq p .rollback)) (Flow.append (as.foldr .stmt .done) (Flow.append f (bs.foldr .stmt .done))) :=
    .of fun n m s hm o ho => by
  obtain ⟨m, ha, ho⟩ := run_begun (hm.1.choose_spec.2.saved.trans hs) ho
  obtain ⟨st, hl, hm0, hk, _⟩ := hm.even ha
  refine Meets.lag (s0 := (st, m.clock)) ?_ hl
  generalize hs' : (st, m.clock) = s
  have hk : m.Past s.2 := hs' ▸ hk
  have hm0 : Like W S P wr Γ m s.1 := hs' ▸ hm0
  -- the rows are kept
  rcases keeps_end (W := W) (S := S) (R := R) (src := fun x : Tree.Saved => x.target) (dst := fun x => x.kept) (temp := fun _ => true) (Q := fun x K => (∀ r ∈ K, r.length = x.target.cols.length ∧ Core.Row.write r x.target.types = some r) ∧
      (s.1.lookup x.target.name = some (some K) ∨ (s.1.lookup x.target.name = none ∧ W.there x.target.name = some true ∧ ∀ M r, S M x.target.name r ↔ r = .ok (K.map store)))) hC (s := s) hu.saves hu.fine.kepts hu.fine.apart
      (fun x hx => (rows_begun hm0 (hu.held x hx).2.2 (hu.written x hx) (hu.before x hx)).imp id fun ⟨K, h1, h2⟩ => ⟨K, ⟨h1, h2⟩, fun M N => put_all (hu.fine.typed x hx) (hu.fine.ids x hx) (fun r => by
        unfold State.tables
        rcases h2 with h2 | ⟨h2, _, h3⟩ <;> rw [h2]
        exact h3 M r) h1⟩) with ⟨u, h1, h2, h3, h4⟩ | ⟨u, h1⟩
  rotate_left
  · exact .fail ⟨u, Walk.ends_append.2 (.inl ⟨u, rfl, h1⟩)⟩
  have own : ∀ x ∈ m.vars, x.name ∉ ss.map (·.kept) := fun x hx h => by
    obtain ⟨y, hy, e⟩ := List.mem_map.1 h
    exact (hu.held y hy).2.1 (e ▸ hm0.scope ▸ List.mem_map.2 ⟨_, List.mem_map_of_mem hx, rfl⟩)
  have hm1 : Like W S P wr Γ m u.1 := by
    refine hm0.turn (fun n hn => h4 n fun h => ?_) (fun x hx => ?_)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
      rw [(hu.held y hy).1] at hn; cases hn
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (hm0.scope ▸ hx)
      exact h4 _ (own y hy)
  have hb := Level.begun hm1 (h2 ▸ hk)
  refine Meets.append (L1 := fun t v => t = m ∧ v = u) (t := m) ⟨fun t e => by cases e; exact .inl ⟨u, h1, rfl, rfl⟩, fun h => h.elim⟩ fun v hv => ?_
  obtain ⟨_, rfl⟩ := hv
  rcases run_seq.1 ho with ⟨t, h5, h6⟩ | ⟨h5, h6⟩
  rotate_left
  · exact ⟨fun t e => by subst e; exact h6.elim, fun h => by
      obtain ⟨u, h7⟩ := ((hp _).meets hb h5).2 h
      exact ⟨u, Walk.ends_append.2 (.inl ⟨u, rfl, h7⟩)⟩⟩
  rcases ((hp _).meets hb h5).1 t rfl with ⟨w, h7, h8⟩ | ⟨w, h7⟩
  rotate_left
  · exact .fail ⟨w, Walk.ends_append.2 (.inl ⟨w, rfl, h7⟩)⟩
  have hI := hq _ _ _ _ rfl (congrArg (·.1) hm0.rest) rfl h5
  obtain ⟨⟨w', h7', h8'⟩, h8⟩ := h8
  have own' : ∀ n, P n = true → w'.lookup n = w.1.lookup n := fun n hn => h7'.same fun r hr => by rw [hr.1] at hn; cases hn
  -- the rows are put back
  rcases keeps_end (W := W) (S := S) (R := R) (src := fun x : Tree.Saved => x.held) (dst := fun x => x.target.name) (temp := fun x => x.temp) (Q := fun x K =>
      s.1.lookup x.target.name = some (some K) ∨ (s.1.lookup x.target.name = none ∧ W.there x.target.name = some true ∧ ∀ M r, S M x.target.name r ↔ r = .ok (K.map store))) hC (s := w) hu.backs hu.fine.names
      (fun x hx y hy e => hu.fine.apart y hy x hx e.symm)
      (fun x hx => by
        obtain ⟨K, ⟨h9, h10⟩, h11⟩ := h3 x hx
        refine .inr ⟨K, h10, fun M N => put_all (t := x.held) (hu.fine.typed x hx) (hu.fine.ids x hx) (fun r => ?_) h9⟩
        unfold State.tables
        rw [show w.1.lookup x.held.name = some (some K) from (ends_skirts (World.Off.own (hu.held x hx).1) (hu.kept x hx) h7).trans h11]) with ⟨z, h9, h10, h11, h12⟩ | ⟨z, h9⟩
  rotate_left
  · exact .fail ⟨z, Walk.ends_append.2 (.inr ⟨w, h7, h9⟩)⟩
  have h6 : RolledBack t o := by cases n <;> exact h6
  unfold RolledBack at h6
  rw [h8'.saved] at h6
  obtain ⟨vs, cs, fs, zo, e1, e2, e3, e4, rfl⟩ := h6
  have c1 : m.callers = [] := (congrArg (·.2.2) hm0.rest).trans hc
  have c2 : t.callers = [] := (congrArg (·.2.2) h8'.rest).trans hc'
  have e3 : fs = t.funs := e3.elim id fun h => h.trans (hm0.funs.trans (hf.symm.trans h8'.funs.symm))
  have e4 : zo = t.zone := e4.elim id fun h => h.trans (hm0.zone.trans (hz.symm.trans h8'.zone.symm))
  have e2 : cs = t.callers := by rw [c2] at e2 ⊢; cases cs; rfl; exact e2.elim
  -- no variable has another value than at the beginning
  have nd := h8'.names
  have e1 : vs = t.vars := by
    have one : ∀ x ∈ t.vars, ∀ y, Undone (m.vars ++ m.callers.flatten) x y → y = x := fun x hx y ⟨a1, a2, a3, a4⟩ => by
      have : y.value = x.value := a4.elim id fun ⟨v, hv, b1, b2, b3⟩ => by
        rw [c1, List.flatten_nil, List.append_nil] at hv
        have k1 : (v.name, v.type, v.limit) ∈ Γ.vars := hm0.scope ▸ List.mem_map_of_mem (f := fun x : Var => (x.name, x.type, x.limit)) hv
        have k2 := (hm0.vars v hv).2
        have k3 := (own' _ (h8'.vars x hx).1).symm.trans (h8'.vars x hx).2
        rw [← b1, ends_skirts (World.Off.own (hm0.vars v hv).1) (hu.vars _ k1) h7, h4 _ (own v hv), k2, b2] at k3
        simp only [Option.some.injEq, List.cons.injEq, and_true] at k3
        exact b3.trans (heldAs_inj k3)
      cases x; cases y; simp_all
    exact each_eq one e1
  subst e1 e2 e3 e4
  refine ⟨fun _ e => ?_, fun h => h.elim⟩
  cases e
  have out : ∀ x ∈ t.vars, x.name ∉ ss.map (·.target.name) := fun x hx h => by
    obtain ⟨y, hy, e⟩ := List.mem_map.1 h
    have := (h8'.vars x hx).1
    rw [← e, (hu.held y hy).2.2] at this; cases this
  -- the tables behind ROLLBACK are those at the beginning, less rows that have gone by their age
  obtain ⟨hR, hN⟩ := hI.restored
  have hn0 : m.saved = none := hm0.saved.trans hs
  have hA : W.Ages m { m with tables := t.restored m.tables } := ⟨m.now, _, Nat.le_refl _, by
    have : (m.at m.now).clock = m.now := by simp only [Memory.clock, Memory.at, hn0, Option.elim]
    rw [this]; exact hR, rfl⟩
  have hJ : Γ.holds.Met (t.restored m.tables) := hm0.holds.ages hA
  obtain ⟨st0, l1, l2⟩ := hm0.ages hA
  have c3 : m.clock = m.now := by simp only [Memory.clock, hn0, Option.elim]
  have c4 : t.clock = m.now := by simp only [Memory.clock, h8'.saved, Option.elim]
  have late : ∀ n r, W.Off P m.now n r → W.Off P t.now n r := fun _ _ => World.Off.later (c4 ▸ h8.2)
  have l1 : s.1.Worn (W.Off P t.now) st0 := by
    have : ({ m with tables := t.restored m.tables } : Memory).clock = m.now := c3
    exact (this ▸ l1).mono late
  have h7' : w.1.Worn (W.Off P t.now) w' := (c4 ▸ h7').mono late
  let T0 : State := (ss.map (·.target.name)).map (fun n => (n, ((st0.lookup n).or (z.1.lookup n)).getD none)) ++ w'
  have out0 : ∀ n, n ∉ ss.map (·.target.name) → T0.lookup n = w'.lookup n := fun n hn => by simp only [T0]; rw [lookup_mapped, ite_eq_right hn]
  have key : ∀ n, n ∈ ss.map (·.target.name) → (T0.lookup n = z.1.lookup n ∨ ∃ rows rows', z.1.lookup n = some (some rows) ∧ T0.lookup n = some (some rows') ∧ (∃ r ∈ rows, W.Off P t.now n r) ∧ Lost (W.Off P t.now n) rows rows') ∧
      (T0.lookup n = (t.restored m.tables).lookup n ∨ ((t.restored m.tables).lookup n = none ∧ P n = true) ∨
        ((t.restored m.tables).lookup n = none ∧ W.there n = some true ∧ ∃ rows, T0.lookup n = some (some rows) ∧ ∀ M r, S M n r ↔ r = .ok (rows.map store))) := fun n hn => by
    have e : T0.lookup n = some (((st0.lookup n).or (z.1.lookup n)).getD none) := by simp only [T0]; rw [lookup_mapped, ite_eq_left hn]
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hn
    obtain ⟨K, h13, h14⟩ := h11 x hx
    rcases h13 with h13 | ⟨h13, h16, h17⟩
    · have e1 : T0.lookup x.target.name = st0.lookup x.target.name := by
        rw [e]
        rcases l1 x.target.name with h | ⟨_, _, _, h, _⟩
        · rw [h, h13]; rfl
        · rw [h]; rfl
      rw [e1, h14, ← h13]
      exact ⟨l1 _, l2.tables _⟩
    · have e2 : st0.lookup x.target.name = none := by
        rcases l1 x.target.name with h | ⟨_, _, h, _⟩
        · exact h.trans h13
        · rw [h13] at h; cases h
      have e1 : T0.lookup x.target.name = z.1.lookup x.target.name := by rw [e, e2, h14]; rfl
      refine ⟨.inl e1, .inr (.inr ⟨(hA.lookup _).2 ?_, h16, K, e1.trans h14, h17⟩)⟩
      have h15 := hm0.tables x.target.name
      rw [h13] at h15
      rcases h15 with h15 | ⟨h15, _⟩ | ⟨h15, _⟩
      · exact h15.symm
      all_goals exact h15
  refine .inl ⟨z, Walk.ends_append.2 (.inr ⟨w, h7, h9⟩), ⟨T0, fun n => ?_, fun n => ?_, fun n hn => (hA.lookup n).2 (hm0.clean n hn), h8'.scope, nd, fun x hx => ⟨(h8'.vars x hx).1, (out0 _ (out x hx)).trans (h8'.vars x hx).2⟩, h8'.funs,
    h8'.rest, rfl, h8'.zone, ⟨fun n hn => hm0.wrote.1 n (t.restored_name hn), nofun⟩, hJ⟩, h10 ▸ Nat.le_trans h8.1 h8.2, Nat.le_refl _⟩
  · by_cases hn : n ∈ ss.map (·.target.name)
    · exact (key n hn).1
    · rw [out0 n hn, h12 n hn]; exact h7' n
  · show T0.lookup n = (t.restored m.tables).lookup n ∨ _
    by_cases hn : n ∈ ss.map (·.target.name)
    · exact (key n hn).2
    · rw [out0 n hn]
      cases hP : P n with
      | true => exact .inr (.inl ⟨(hA.lookup n).2 (hm0.clean n hP), rfl⟩)
      | false =>
        by_cases hx : X n
        · have hL := (hX n hx).resolve_left hn
          have h13 : n ∉ ss.map (·.kept) := fun h => by
            obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
            rw [(hu.held y hy).1] at hP; cases hP
          rw [h7'.same fun _ => hL.off, ends_skirts (fun _ _ h => World.Lasting.off hL h) (hu.still n hn hP) h7, h4 n h13, (hA.worn (W := W)).same fun r ⟨j, _, h⟩ => hL j n r h]
          have := hm0.tables n
          rw [hP] at this; exact this
        · have := h8'.tables n
          rw [hP] at this
          rw [hN n hx]; exact this

end Flowtract.GoogleSql.Tree.Reference
