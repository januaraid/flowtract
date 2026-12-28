import Flowtract.GoogleSql.Tree.Script.ReferenceRun
import Flowtract.GoogleSql.Tree.Script.ReferenceParts

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceTables — only the names a script reads and writes matter

A view that was there before is evaluated when it is read, so what a script writes can change it (`World.before`). The read statements take what was there before as unchanged. Both agree if **no view that is read depends
on a table that is written**; views nobody reads do not matter, whatever they are.

* `Code.Uses rd wr` — every statement and expression of the script reads names of `rd` only and writes names of `wr` only. It is about forms whose statements are in the script; for CALL, EXECUTE IMMEDIATE and external
  processing it is false, because what they read is not in their text: `Reference.Matched` asks the same of the arguments, of the text, and of the body and the statement of the text.
* `World.Still rd wr S` — whatever is written among `wr`, the content of a name of `rd` is `S`. `still_of_reads` derives this from what each name depends on.
* `run_frozen` — then every run of the script is also a run in the world in which everything that was there before keeps its content `S` (`World.frozen`).
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each)

/-- 意味: 読むテーブルの名前が、どれも `rd` に当たること。関数には何も求めない。 -/
def Asks.within (rd : String → Prop) : Asks where
  call _ _ _ := True
  cast _ _ _ := True
  agg _ _ := True
  win _ _ _ _ := True
  tvf _ _ _ _ := True
  table := rd

theorem Meaning.Follows.refl (rd : String → Prop) (M : Meaning) : M.Follows (.within rd) M where
  scalar _ _ _ _ _ _ _ h := h
  form _ _ _ _ _ _ h := h
  apart _ _ _ _ h := h
  inside _ _ _ _ _ h := ⟨h, trivial⟩
  cast _ _ _ _ _ _ h := h
  agg _ _ _ _ _ h := h
  win _ _ _ _ _ _ h := h
  pos _ _ _ _ _ _ _ h := h
  framed _ _ _ _ _ _ h := h
  tvf _ _ _ _ _ _ _ _ h := h

namespace Reference

variable {W : World} {rd wr : String → Prop} {S : Meaning → Tables}

/-- 意味: `W` と同じで、前からあるものの内容だけが、スクリプトが何を書いても `S` のままであるもの。 -/
def World.frozen (W : World) (S : Meaning → Tables) : World := { W with before := fun _ => S }

/-- 意味: 書いたテーブルの名前が、どれも `wr` に当たること。 -/
def Wrote (wr : String → Prop) (st : State) : Prop := ∀ n, st.lookup n ≠ none → wr n

/-- **What a statement leaves in the tables it writes**, by name and content.

意味: 文 `c` が、書くテーブルに残しうるどの内容も、消すどのテーブル（内容は「なし」）も、`J` に当たること。 -/
def _root_.Flowtract.GoogleSql.Tree.Command.Leaves (J : String → Option (List (List Value)) → Prop) (c : Command) : Prop :=
  (∀ n ∈ c.dropped, J n none) ∧ ∀ (M : Meaning) (T : Tables) rs, Command.Ev M T c (.ok rs) → ∀ p ∈ c.writes.zip rs, J p.1 (some p.2)

/-- **A condition on the tables at a place of the script**, by name. It is asked of every name, also of one the script has not written: whether it has is a part of what is known at the place. Rows can disappear by their age between any two
statements (`World.Ages`), so it is one that the loss of rows cannot break (`fewer`).

意味: テーブルの名前と、スクリプトがそこまでに書いた内容についての条件。書いていなければ「なし」、消したなら、内容が「なし」。行が消えても、成り立ったままである。

フィールド:
* `of` — 条件
* `fewer` — 行が消えても成り立つこと -/
structure AtPlace where
  of : String → Option (Option (List (List Value))) → Prop
  fewer : ∀ {n} {g : List Value → Prop} {l l'}, Thinned g l l' → of n (some (some l)) → of n (some (some l'))

instance : CoeFun AtPlace fun _ => String → Option (Option (List (List Value))) → Prop := ⟨AtPlace.of⟩

/-- 意味: いつも成り立つ条件。 -/
def AtPlace.any : AtPlace := ⟨fun _ _ => True, fun _ _ => trivial⟩

/-- 意味: 内容が `y` だったテーブルの、行がいくつか消えた後の内容が `x` でありうること。 -/
def Since : Option (Option (List (List Value))) → Option (Option (List (List Value))) → Prop
  | some (some l), x => ∃ l', x = some (some l') ∧ l'.Sublist l
  | y, x => x = y

theorem Since.refl : ∀ x, Since x x
  | some (some l) => ⟨l, rfl, .refl l⟩
  | some none | none => rfl

theorem Thinned.sublist {g : List Value → Prop} {l l' : List (List Value)} (h : Thinned g l l') : l'.Sublist l := by
  induction h with
  | nil => exact .slnil
  | keep _ ih => exact ih.cons_cons _
  | lose _ _ ih => exact ih.cons _

/-- Where the script starts with nothing, this says that it has written nothing yet.

意味: スクリプトが、まだ何も書いておらず、状態は始まりの `O` のままか、そこから行が消えたものであること。 -/
def AtPlace.since (O : State) : AtPlace := ⟨fun n x => Since (O.lookup n) x, fun {n g l l'} hg h => by
  cases hO : O.lookup n with
  | none => rw [hO] at h; cases h
  | some y => cases y with
    | none => rw [hO] at h; cases h
    | some k => rw [hO] at h; obtain ⟨_, e, h⟩ := h; cases e; exact ⟨l', rfl, hg.sublist.trans h⟩⟩

/-- 意味: 状態 `st` で、どの名前についても、条件が成り立つこと。 -/
def AtPlace.Met (J : AtPlace) (st : State) : Prop := ∀ n, J n (st.lookup n)

theorem AtPlace.since_met (O : State) : (AtPlace.since O).Met O := fun n => Since.refl (O.lookup n)

/-- 意味: 条件のうち、文が書いた直後の内容についての部分。 -/
def AtPlace.written (J : AtPlace) : String → Option (List (List Value)) → Prop := fun n c => J n (some c)

/-- 補助定理: 時間がたって行が消えても、条件は成り立ったままである。 -/
theorem AtPlace.Met.ages {J : AtPlace} {m m' : Memory} (h : J.Met m.tables) (h' : W.Ages m m') : J.Met m'.tables := fun n => by
  obtain ⟨_, _, _, h2, rfl⟩ := h'
  have h1 := h n
  rcases lookup_aged (n := n) h2 with e | ⟨l, l', e1, e2, e3⟩
  · exact e ▸ h1
  · rw [e1] at h1; show J n (List.lookup n _); rw [e2]; exact J.fewer e3 h1

/-- 補助定理: 書くものも消すものも無い文は、何も残さない。 -/
theorem leaves_nothing {J : String → Option (List (List Value)) → Prop} {c : Command} (h : c.writes ++ c.dropped = []) : c.Leaves J := by
  obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.1 h
  exact ⟨fun n hn => (by rw [h2] at hn; cases hn), fun _ _ _ _ x hx => by rw [h1] at hx; cases hx⟩

/-- 補助定理: どの内容にも当たる条件なら、どの文が残すものも当たる。 -/
theorem leaves_any {J : String → Option (List (List Value)) → Prop} (h : ∀ n c, J n c) (c : Command) : c.Leaves J := ⟨fun _ _ => h _ _, fun _ _ _ _ _ _ => h _ _⟩

/-- **The premise about views.**

意味: スクリプトが `wr` の名前だけを書いているどの時点でも、`rd` の名前で、まだ書いていないものの内容が、`S` のとおりであること。 -/
def World.Still (W : World) (rd wr : String → Prop) (S : Meaning → Tables) : Prop :=
  ∀ st, Wrote wr st → ∀ M n, rd n → st.lookup n = none → ∀ r, W.before st M n r ↔ S M n r

/-- **The premise from dependencies**: no view that is read depends on a table that is written.

題名: 前からあるものの内容が、それが依存する名前に書かれたものだけで決まり、読むどの名前も、書く名前に依存しないなら、読むものの内容は、スクリプトが何を書いても、始まる前のままである

変数:
* `W` — スクリプトの周り
* `dep` — 前からあるもの（1 つ目）が、間接にでも依存する名前（2 つ目）
* `rd` — 読む名前
* `wr` — 書く名前 -/
theorem still_of_reads {dep : String → String → Prop} (hd : ∀ st st' M n, (∀ k, dep n k → st.lookup k = st'.lookup k) → ∀ r, W.before st M n r ↔ W.before st' M n r)
    (h : ∀ n, rd n → ∀ k, dep n k → ¬ wr k) : W.Still rd wr (W.before []) := fun st hs M n hn _ r =>
  hd st [] M n (fun k hk => (Classical.byContradiction fun h1 => h n hn k hk (hs k h1) : st.lookup k = none)) r

/-! ## What a script reads and writes -/

/-- 意味: FOR の行の並びが読む名前が、どれも `rd` に当たること。 -/
def Rows.Uses (rd : String → Prop) : Rows → Prop
  | .query q _ => q.scan.Meets (.within rd)

/-- 意味: スクリプトのどの文と式も、`rd` の名前だけを読み、`wr` の名前だけを書くこと。CALL、EXECUTE IMMEDIATE、外の処理では、偽。 -/
def Code.Uses (rd wr : String → Prop) : Code → Prop
  | .skip | .leave | .next | .return | .start | .commit | .rollback | .raise _ | .function .. | .procedure .. | .passed .. => True
  | .seq p q | .guarded p q => p.Uses rd wr ∧ q.Uses rd wr
  | .tables cs => ∀ c ∈ cs, c.Meets (.within rd) ∧ ∀ n ∈ c.writes ++ c.dropped, wr n
  | .alter n _ _ => rd n ∧ wr n
  | .declare _ _ _ v => ∀ e ∈ v, e.Meets (.within rd)
  | .set _ e | .fields _ e | .zone e => e.Meets (.within rd)
  | .ifs c p q => c.Meets (.within rd) ∧ p.Uses rd wr ∧ q.Uses rd wr
  | .hold _ e p => e.Meets (.within rd) ∧ p.Uses rd wr
  | .block p | .loop p => p.Uses rd wr
  | .whilst c p | .repeats p c => c.Meets (.within rd) ∧ p.Uses rd wr
  | .each _ rows p => rows.Uses rd ∧ p.Uses rd wr
  | .call .. | .execute .. | .outside .. => False

/-- 意味: 書いたテーブルの名前が、開いているトランザクションの始まりのものも含めて、どれも `wr` に当たること。 -/
def Memory.Wrote (wr : String → Prop) (m : Memory) : Prop := Reference.Wrote wr m.tables ∧ ∀ s, m.saved = some s → Reference.Wrote wr s.tables

/-- Rolling back leaves the names that were there. -/
theorem Memory.restored_name (m : Memory) {st : State} {n : String} : (m.restored st).lookup n ≠ none → st.lookup n ≠ none := by
  unfold Memory.restored
  dsimp only
  generalize m.tables.length - st.length = k
  generalize (m.tables.take k).map (·.1) = N
  generalize m.tables.drop k = l
  induction st generalizing l with
  | nil => exact id
  | cons x st ih => cases l with
    | nil => exact fun h => absurd rfl h
    | cons y l =>
      rw [List.zip_cons_cons, List.map_cons, List.lookup_cons, List.lookup_cons]
      cases n == x.1 with
      | true => exact fun _ h => by cases h
      | false => exact ih l

theorem Memory.Wrote.ages {W : World} {m m' : Memory} (h : m.Wrote wr) (h' : W.Ages m m') : m'.Wrote wr :=
  ⟨fun n hn => h.1 n fun e => hn ((h'.lookup n).2 e), by obtain ⟨_, _, _, _, rfl⟩ := h'; exact h.2⟩

/-- 意味: 終わり方の状態で書いたテーブルの名前が、どれも `wr` に当たること。 -/
def Outcome.Wrote (wr : String → Prop) : Outcome → Prop
  | .on m | .failed m | .returned m | .broke m | .again m => m.Wrote wr
  | .unknown | .going => True

theorem Memory.Wrote.start (fs : List (String × FunDef)) : Memory.Wrote wr { funs := fs } := ⟨fun _ h => absurd rfl h, nofun⟩

/-! ## Expressions and statements -/

section
variable {m : Memory} {M : Meaning}

theorem tables_same (hS : W.Still rd wr S) {st : State} (hs : Wrote wr st) (M : Meaning) : ∀ n r, rd n → (st.tables (W.before st M) n r ↔ st.tables (S M) n r) := by
  intro n r hn
  unfold State.tables
  cases h : st.lookup n with
  | none => exact hS st hs M n hn h r
  | some c => cases c <;> exact Iff.rfl

theorem eval_same (hS : W.Still rd wr S) (hm : m.Wrote wr) {e : Expr} (he : e.Meets (.within rd)) : W.Eval M m e = (W.frozen S).Eval M m e :=
  funext fun _ => propext ⟨fun h => Expr.Ev.still (.refl _ _) h _ (.plain fun n r hn => (tables_same hS hm.1 M n r hn).1) he,
    fun h => Expr.Ev.still (.refl _ _) h _ (.plain fun n r hn => (tables_same hS hm.1 M n r hn).2) he⟩

theorem query_same (hS : W.Still rd wr S) (hm : m.Wrote wr) {q : Stmt} (hq : q.scan.Meets (.within rd)) : W.Query M m q = (W.frozen S).Query M m q :=
  funext fun _ => propext ⟨fun h => Stmt.Ev.still (.refl _ _) (fun n r hn => (tables_same hS hm.1 M n r hn).1) h hq, fun h => Stmt.Ev.still (.refl _ _) (fun n r hn => (tables_same hS hm.1 M n r hn).2) h hq⟩

theorem all_same {β γ : Type} {A B : β → Answer γ} {l : List β} (h : ∀ a ∈ l, A a = B a) : All A l = All B l := by
  have key : ∀ {l : List β} {A B : β → Answer γ}, (∀ a ∈ l, A a = B a) → ∀ rs, Each A l rs → Each B l rs := by
    intro l
    induction l with
    | nil => exact fun _ rs h => by cases rs <;> exact h
    | cons a l ih =>
      intro A B h rs h1
      cases rs with
      | nil => exact h1
      | cons r rs => exact ⟨h a List.mem_cons_self ▸ h1.1, ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) rs h1.2⟩
  exact funext fun r => propext ⟨fun ⟨rs, h1, h2⟩ => ⟨rs, key h rs h1, h2⟩, fun ⟨rs, h1, h2⟩ => ⟨rs, key (fun a ha => (h a ha).symm) rs h1, h2⟩⟩

theorem test_same (hS : W.Still rd wr S) (hm : m.Wrote wr) {e : Expr} (he : e.Meets (.within rd)) : W.Test M m e = (W.frozen S).Test M m e := by
  unfold World.Test; rw [eval_same hS hm he]

theorem given_same (hS : W.Still rd wr S) (hm : m.Wrote wr) {u : Ty} {l : Core.Conv} {e : Expr} (he : e.Meets (.within rd)) : W.Given M m u l e = (W.frozen S).Given M m u l e := by
  unfold World.Given; rw [eval_same hS hm he]

theorem text_same (hS : W.Still rd wr S) (hm : m.Wrote wr) {e : Expr} {us : List (String × Expr)} (he : e.Meets (.within rd)) (hu : ∀ u ∈ us, u.2.Meets (.within rd)) :
    W.Text M m e us = (W.frozen S).Text M m e us := by
  unfold World.Text
  refine congrArg (fun A => Answer.next A _) (all_same fun a ha => ?_)
  have : a.Meets (.within rd) := by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact he
    · obtain ⟨u, hu', rfl⟩ := List.mem_map.1 ha; exact hu u hu'
  rw [eval_same hS hm this]

/-- 意味: CALL の引数の式が、`rd` の名前だけを読むこと。 -/
def Argument.Uses (rd : String → Prop) : Argument → Prop
  | .value e => e.Meets (.within rd)
  | .variable _ => True

theorem passes_same (hS : W.Still rd wr S) (hm : m.Wrote wr) {ps : List Param} {as : List Argument} (ha : ∀ a ∈ as, a.Uses rd) :
    All (W.Passes M m) (ps.zip as) = All ((W.frozen S).Passes M m) (ps.zip as) := all_same fun a h => by
  obtain ⟨q, a⟩ := a
  have h1 := ha a (List.of_mem_zip h).2
  unfold World.Passes
  match a, h1 with
  | .value e, h1 => simp only [given_same hS hm (show e.Meets (.within rd) from h1)]
  | .variable _, _ => rfl

theorem listed_same (hS : W.Still rd wr S) (hm : m.Wrote wr) : ∀ {rows : Rows}, rows.Uses rd → W.Listed M m rows = (W.frozen S).Listed M m rows
  | .query q false, h => by unfold World.Listed; exact congrArg told (query_same hS hm h)
  | .query q true, h => by
    unfold World.Listed
    refine congrArg (fun R => Answer.next (told R) _) (funext fun _ => propext ⟨fun h1 => ?_, fun h1 => ?_⟩)
    · exact Scan.Ev.still (.refl _ _) h1 _ (.plain fun n r hn => (tables_same hS hm.1 M n r hn).1) h
    · exact Scan.Ev.still (.refl _ _) h1 _ (.plain fun n r hn => (tables_same hS hm.1 M n r hn).2) h

theorem all_congr {α β : Type} {R R' : α → Answer β} {l : List α} (h : ∀ a ∈ l, ∀ r, R a r ↔ R' a r) : All R l = All R' l := by
  have go : ∀ {l : List α} {R R' : α → Answer β}, (∀ a ∈ l, ∀ r, R a r → R' a r) → ∀ {xs}, Each R l xs → Each R' l xs := by
    intro l R R' h
    induction l with
    | nil => intro xs h1; cases xs <;> exact h1
    | cons a l ih => intro xs h1; cases xs with
      | nil => exact h1
      | cons x xs => exact ⟨h a List.mem_cons_self x h1.1, ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) h1.2⟩
  exact funext fun r => propext ⟨fun ⟨xs, h1, h2⟩ => ⟨xs, go (fun a ha r => (h a ha r).1) h1, h2⟩, fun ⟨xs, h1, h2⟩ => ⟨xs, go (fun a ha r => (h a ha r).2) h1, h2⟩⟩

theorem declared_same (hS : W.Still rd wr S) {ns : List String} {ms : List Memory} (hm : ∀ m ∈ ms, m.Wrote wr) {t : Option Ty} {l : Core.Conv} : ∀ {v : Option Expr}, (∀ e ∈ v, e.Meets (.within rd)) →
    W.Declared ns ms t l v = (W.frozen S).Declared ns ms t l v
  | none, _ => rfl
  | some e, h => by
    unfold World.Declared
    have key : ∀ k ∈ ms, ∀ M, W.Given M k (t.getD e.type) l e = (W.frozen S).Given M k (t.getD e.type) l e := fun k hk M => given_same hS (hm k hk) (h e rfl)
    exact all_congr fun a ha r => ⟨fun ⟨M, h1, h2⟩ => ⟨M, h1, congrFun (key a.2 (List.of_mem_zip ha).2 M) r ▸ h2⟩,
      fun ⟨M, h1, h2⟩ => ⟨M, h1, congrFun (key a.2 (List.of_mem_zip ha).2 M) r ▸ h2⟩⟩

theorem command_same (hS : W.Still rd wr S) {st : State} (hs : Wrote wr st) {c : Command} (hc : c.Meets (.within rd)) :
    Step.Ev (m.meaning M) W.there (W.before st M) st c = Step.Ev (m.meaning M) W.there (S M) st c := by
  have go : ∀ {T T' : Tables}, (∀ n r, rd n → st.tables T n r → st.tables T' n r) → ∀ r, Step.Ev (m.meaning M) W.there T st c r → Step.Ev (m.meaning M) W.there T' st c r := by
    intro T T' hT r h
    cases h with
    | run h1 h2 => exact .run h1 (h2.still (.refl _ _) hT hc)
    | fail h1 h2 => exact .fail h1 (h2.still (.refl _ _) hT hc)
    | there h1 h2 => exact .there h1 h2
    | keep h1 h2 => exact .keep h1 h2
    | drop h1 => exact .drop h1
    | dropErr h1 => exact .dropErr h1
  exact funext fun r => propext ⟨go (fun n r hn => (tables_same hS hs M n r hn).1) r, go (fun n r hn => (tables_same hS hs M n r hn).2) r⟩

theorem command_wrote {E : String → Option Bool} {N : Meaning} {T : Tables} {st t : State} (hs : Wrote wr st) {c : Command} (hw : ∀ n ∈ c.writes ++ c.dropped, wr n) (h : Step.Ev N E T st c (.ok t)) :
    Wrote wr t := by
  cases h with
  | run h1 h2 =>
    intro n hn
    rw [List.lookup_append] at hn
    by_cases hm : n ∈ c.writes
    · exact hw n (List.mem_append_left _ hm)
    · rw [lookup_miss hm] at hn; exact hs n hn
  | keep => exact hs
  | drop =>
    intro n hn
    rw [List.lookup_cons] at hn
    split at hn
    · rename_i e; exact hw n (by simp [Command.dropped, beq_iff_eq.1 e])
    · exact hs n hn

/-- 補助定理: 文が残す内容が条件に当たるなら、文の後にも条件が成り立つ。書かない名前の内容は、変わらない。 -/
theorem command_met {J : AtPlace} {E : String → Option Bool} {N : Meaning} {T : Tables} {st t : State} (hs : J.Met st) {c : Command} (hw : c.Leaves J.written) (h : Step.Ev N E T st c (.ok t)) : J.Met t := by
  intro n
  cases h with
  | run h1 h2 =>
    rw [List.lookup_append]
    cases e : (c.writes.zip _).lookup n with
    | none => exact hs n
    | some y =>
      have h3 := mem_of_lookup e
      rw [List.zip_map_right] at h3
      obtain ⟨p, h4, h5⟩ := List.mem_map.1 h3
      cases h5; exact hw.2 _ _ _ h2 p h4
  | keep => exact hs n
  | drop =>
    rw [List.lookup_cons]
    split
    · rename_i e; exact hw.1 n (by simp [Command.dropped, beq_iff_eq.1 e])
    · exact hs n

theorem steps_same (hS : W.Still rd wr S) : ∀ (cs : List Command), (∀ c ∈ cs, c.Meets (.within rd) ∧ ∀ n ∈ c.writes ++ c.dropped, wr n) → ∀ st, Wrote wr st →
    ∀ r, W.Steps M m cs st r → (W.frozen S).Steps M m cs st r ∧ ∀ t, r = some (.ok t) → Wrote wr t
  | [], _, st, hs, r, h => ⟨h, fun t e => by cases h.symm.trans e; exact hs⟩
  | c :: cs, hc, st, hs, r, ⟨x, h1, h2⟩ => by
    obtain ⟨h3, h4⟩ := hc c List.mem_cons_self
    have h5 : told (Step.Ev (m.meaning M) W.there (S M) st c) x := by rw [← command_same hS hs h3]; exact h1
    match x, h1, h2, h5 with
    | some (.ok t), h1, h2, h5 =>
      obtain ⟨h6, h7⟩ := steps_same hS cs (fun c h => hc c (List.mem_cons_of_mem _ h)) t (command_wrote hs h4 h1) r h2
      exact ⟨⟨_, h5, h6⟩, h7⟩
    | some (.error e), _, h2, h5 => exact ⟨⟨_, h5, h2⟩, fun t e => by cases h2.symm.trans e⟩
    | none, _, h2, h5 => exact ⟨⟨_, h5, h2⟩, fun t e => by cases h2.symm.trans e⟩

end

/-! ## Runs -/

/-- 意味: `R` の終わり方が、どれも `R'` の終わり方で、書いたテーブルの名前が `wr` に当たること。 -/
def Carried (wr : String → Prop) (R R' : Outcome → Prop) : Prop := ∀ o, R o → R' o ∧ o.Wrote wr

namespace Carried
variable {R R' N N' : Outcome → Prop} {m : Memory}

theorem self (h : ∀ o, R o → o.Wrote wr) : Carried wr R R := fun o ho => ⟨ho, h o ho⟩

theorem or (h : Carried wr R R') (h' : Carried wr N N') : Carried wr (fun o => R o ∨ N o) (fun o => R' o ∨ N' o) :=
  fun o ho => ho.elim (fun h1 => ⟨.inl (h o h1).1, (h o h1).2⟩) fun h1 => ⟨.inr (h' o h1).1, (h' o h1).2⟩

theorem answered {β : Type} {A : Option β → Prop} {Q Q' : β → Outcome → Prop} (h : ∀ b, A (some b) → Carried wr (Q b) (Q' b)) : Carried wr (answered A Q) (answered A Q') := by
  rintro o (⟨b, h1, h2⟩ | ⟨h1, rfl⟩)
  · exact ⟨.inl ⟨b, h1, (h b h1 o h2).1⟩, (h b h1 o h2).2⟩
  · exact ⟨.inr ⟨h1, rfl⟩, trivial⟩

theorem during {Q Q' : Memory → Meaning → Outcome → Prop} (hm : m.Wrote wr) (h : ∀ m, m.Wrote wr → ∀ M, Carried wr (Q m M) (Q' m M)) : Carried wr (W.During m Q) ((W.frozen S).During m Q') :=
  fun o ⟨m', M, h0, h1, h2⟩ => ⟨⟨m', M, h0, h1, (h m' (hm.ages h0) M o h2).1⟩, (h m' (hm.ages h0) M o h2).2⟩

theorem bound {u : Ty} {v : Value} {K K' : Value → Outcome → Prop} (hm : m.Wrote wr) (h : ∀ w, Carried wr (K w) (K' w)) : Carried wr (bound u v K m) (bound u v K' m) := by
  rintro o (⟨w, h1, h2⟩ | ⟨e, h1, rfl⟩)
  · exact ⟨.inl ⟨w, h1, (h w o h2).1⟩, (h w o h2).2⟩
  · exact ⟨.inr ⟨e, h1, rfl⟩, hm⟩

theorem andThen {Q Q' : Memory → Outcome → Prop} (h : Carried wr R R') (hq : ∀ t, t.Wrote wr → Carried wr (Q t) (Q' t)) : Carried wr (andThen R Q) (andThen R' Q') := by
  rintro o (⟨t, h1, h2⟩ | ⟨h1, h2⟩)
  · obtain ⟨h3, h4⟩ := h _ h1; obtain ⟨h5, h6⟩ := hq t h4 o h2; exact ⟨.inl ⟨t, h3, h5⟩, h6⟩
  · exact ⟨.inr ⟨(h o h1).1, h2⟩, (h o h1).2⟩

theorem caught {Q Q' : Memory → Outcome → Prop} (h : Carried wr R R') (hq : ∀ t, t.Wrote wr → Carried wr (Q t) (Q' t)) : Carried wr (caught R Q) (caught R' Q') := by
  rintro o (⟨t, h1, h2⟩ | ⟨h1, h2⟩)
  · obtain ⟨h3, h4⟩ := h _ h1; obtain ⟨h5, h6⟩ := hq t h4 o h2; exact ⟨.inl ⟨t, h3, h5⟩, h6⟩
  · exact ⟨.inr ⟨(h o h1).1, h2⟩, (h o h1).2⟩

theorem turn {Q Q' : Memory → Outcome → Prop} (h : Carried wr R R') (hq : ∀ t, t.Wrote wr → Carried wr (Q t) (Q' t)) : Carried wr (turn R Q) (turn R' Q') := by
  rintro o (⟨t, h1, h2⟩ | ⟨t, h1, rfl⟩ | ⟨h1, h2⟩)
  · have h4 : t.Wrote wr := h1.elim (fun h1 => (h _ h1).2) fun h1 => (h _ h1).2
    obtain ⟨h5, h6⟩ := hq t h4 o h2
    exact ⟨.inl ⟨t, h1.imp (fun h1 => (h _ h1).1) fun h1 => (h _ h1).1, h5⟩, h6⟩
  · obtain ⟨h3, h4⟩ := h _ h1; exact ⟨.inr (.inl ⟨t, h3, rfl⟩), h4⟩
  · exact ⟨.inr (.inr ⟨(h o h1).1, h2⟩), (h o h1).2⟩

theorem after {k : Nat} (h : Carried wr R R') : Carried wr (after (Memory.within k) R) (after (Memory.within k) R') := by
  rintro o ⟨x, h1, rfl⟩
  obtain ⟨h3, h4⟩ := h x h1
  exact ⟨⟨x, h3, rfl⟩, by cases x <;> exact h4⟩

theorem withVar {x : Var} {Q Q' : Memory → Outcome → Prop} (hm : m.Wrote wr) (h : ∀ t, t.Wrote wr → Carried wr (Q t) (Q' t)) : Carried wr (withVar Q x m) (withVar Q' x m) := after (h _ hm)

theorem rounds {F F' : List Value → Memory → Outcome → Prop} (h : ∀ r t, t.Wrote wr → Carried wr (F r t) (F' r t)) : ∀ (l : List (List Value)) {m : Memory}, m.Wrote wr →
    Carried wr (rounds F l m) (rounds F' l m)
  | [], _, hm => by rintro _ rfl; exact ⟨rfl, hm⟩
  | r :: rs, _, hm => .turn (h r _ hm) fun _ ht => rounds h rs ht

theorem choice (hS : W.Still rd wr S) {e : Expr} (he : e.Meets (.within rd)) (hm : m.Wrote wr) {Y Y' N N' : Memory → Outcome → Prop} (h : ∀ t, t.Wrote wr → Carried wr (Y t) (Y' t)) (h' : ∀ t, t.Wrote wr → Carried wr (N t) (N' t)) :
    Carried wr (W.Choice m e Y N) ((W.frozen S).Choice m e Y' N') := by
  refine during hm fun m hm M => ?_
  rw [← test_same hS hm he]
  refine answered fun b _ => ?_
  match b with
  | some true => exact h m hm
  | some false => exact h' m hm
  | none => rintro _ rfl; exact ⟨rfl, hm⟩

end Carried

theorem altered_same {m : Memory} {M : Meaning} (hS : W.Still rd wr S) (hs : Reference.Wrote wr m.tables) {name : String} {before : List HeldColumn} {as : List Alteration} (hn : rd name) (M' : Meaning) :
    Altered M' (W.before m.tables M) name before as m.tables = Altered M' (S M) name before as m.tables := by
  have h := fun r => propext (tables_same hS hs M name r hn)
  unfold Altered
  simp only [h]

theorem altered_wrote {M : Meaning} {T : Tables} {st t : State} {name : String} {before : List HeldColumn} {as : List Alteration} (hs : Reference.Wrote wr st) (hn : wr name)
    (h : Altered M T name before as st (.ok t)) : Reference.Wrote wr t := by
  rcases h with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, ⟨_, h⟩ | ⟨_, _, _, _, ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, h⟩⟩⟩ <;> cases h
  · exact hs
  · intro k hk
    by_cases e : k = name
    · exact e ▸ hn
    · exact hs k fun h => hk (by rw [List.lookup_cons, beq_eq_false_iff_ne.2 e]; exact h)

theorem step_frozen (hS : W.Still rd wr S) {B B' : Code → Memory → Outcome → Prop} (hb : ∀ p, p.Uses rd wr → ∀ m, m.Wrote wr → Carried wr (B p m) (B' p m)) :
    ∀ (p : Code), p.Uses rd wr → ∀ m, m.Wrote wr → Carried wr (p.Step W B m) (p.Step (W.frozen S) B' m)
  | .skip, _, _, hm | .raise _, _, _, hm | .leave, _, _, hm | .next, _, _, hm | .return, _, _, hm => by rintro _ rfl; exact ⟨rfl, hm⟩
  | .seq p q, h, m, hm => .andThen (step_frozen hS hb p h.1 m hm) (step_frozen hS hb q h.2)
  | .tables cs, h, m, hm => by
    rintro o (⟨h1, h2, rfl⟩ | ⟨h1, h2⟩)
    · exact ⟨.inl ⟨h1, h2, rfl⟩, hm⟩
    · obtain ⟨s, M, h0, h3, h4⟩ := h2
      have h7 := hm.ages h0
      have key := fun r => steps_same (m := s) (M := M) hS cs h s.tables h7.1 r
      rcases h4 with ⟨r, h5, rfl⟩ | ⟨h5, rfl⟩
      · refine ⟨.inr ⟨h1, s, M, h0, h3, .inl ⟨r, (key _ h5).1, rfl⟩⟩, ?_⟩
        cases r with
        | ok t => exact ⟨(key _ h5).2 t rfl, h7.2⟩
        | error e => exact h7
      · exact ⟨.inr ⟨h1, s, M, h0, h3, .inr ⟨(key _ h5).1, rfl⟩⟩, trivial⟩
  | .function .., _, m, hm | .procedure .., _, m, hm => by
    have made : ∀ {b k mode t o}, Memory.Wrote wr t → Made b k mode m t o → o.Wrote wr := by
      rintro b k mode t o ht (⟨_, rfl⟩ | h)
      · exact hm
      · cases mode with
        | replace => cases h; exact ht
        | _ => rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
    refine .self fun o ho => ?_
    simp only [Code.Step] at ho
    split at ho
    · cases ho; exact hm
    · refine made ?_ ho; exact ⟨hm.1, hm.2⟩
  | .declare ns t l v, h, m, hm => by
    intro o ho
    simp only [Code.Step] at ho ⊢
    split at ho
    · rename_i h1; rw [ite_eq_left h1]; cases ho; exact ⟨rfl, trivial⟩
    split at ho
    · rename_i h1 h2; rw [ite_eq_right h1, ite_eq_left h2]; cases ho; exact ⟨rfl, hm⟩
    · rename_i h1 h2
      rw [ite_eq_right h1, ite_eq_right h2]
      obtain ⟨ms, k, h3, h4, ho⟩ := ho
      obtain ⟨h5, h6⟩ := h4.ages
      rw [declared_same hS (fun x hx => hm.ages (h5 x hx)) h] at ho
      refine ⟨⟨ms, k, h3, congrFun (congrFun (congrFun (World.Passing.same (W := W) (W' := W.frozen S) rfl) m) ms) k ▸ h4, ho⟩, ?_⟩
      have h7 := hm.ages h6
      rcases ho with ⟨r, _, ho⟩ | ⟨_, rfl⟩
      · cases r <;> cases ho <;> exact h7
      · trivial
  | .set n e, h, m, hm => by
    simp only [Code.Step]
    split
    · rintro _ rfl; exact ⟨rfl, hm⟩
    · refine .during hm fun m hm M => ?_
      rw [← given_same hS hm h]
      exact .answered fun r _ => .self fun o ho => assigned_wrote hm ho
  | .fields ns e, h, m, hm => by
    simp only [Code.Step]
    split
    · refine .during hm fun m hm M => ?_
      have e1 : W.Fields M m ns e = (W.frozen S).Fields M m ns e := by unfold World.Fields; rw [eval_same hS hm h]
      rw [← e1]
      exact .answered fun r _ => .self fun o ho => assigned_wrote hm ho
    · rintro _ rfl; exact ⟨rfl, hm⟩
  | .ifs c p q, h, m, hm => .choice hS h.1 hm (step_frozen hS hb p h.2.1) (step_frozen hS hb q h.2.2)
  | .hold n e p, h, m, hm => by
    refine .during hm fun m hm M => ?_
    rw [← eval_same hS hm h.1]
    refine .answered fun r _ => ?_
    cases r with
    | ok v => exact .bound hm fun w => .withVar hm (step_frozen hS hb p h.2)
    | error e => rintro _ rfl; exact ⟨rfl, hm⟩
  | .block p, h, m, hm => .after (step_frozen hS hb p h m hm)
  | .guarded p q, h, m, hm => .after (.caught (.after (step_frozen hS hb p h.1 m hm)) (step_frozen hS hb q h.2))
  | .whilst c p, h, m, hm => .choice hS h.1 hm (fun m hm => .turn (.after (step_frozen hS hb p h.2 m hm)) (hb (.whilst c p) h)) (by rintro _ hm _ rfl; exact ⟨rfl, hm⟩)
  | .repeats p c, h, m, hm => by
    have h1 := Carried.after (k := m.vars.length) (step_frozen hS hb p h.2 m hm)
    rintro o (h2 | ⟨t, h2, h3⟩)
    · obtain ⟨h4, h5⟩ := Carried.turn (Q' := fun t => (W.frozen S).Choice t c (fun t o => o = .on t) (B' (.repeats p c))) h1 (fun t ht => .choice hS h.1 ht (by rintro _ ht _ rfl; exact ⟨rfl, ht⟩) (hb (.repeats p c) h)) o h2
      exact ⟨.inl h4, h5⟩
    · obtain ⟨h4, h5⟩ := h1 _ h2
      obtain ⟨h6, h7⟩ := hb (.repeats p c) h t h5 o h3
      exact ⟨.inr ⟨t, h4, h6⟩, h7⟩
  | .loop p, h, m, hm => .turn (.after (step_frozen hS hb p h m hm)) (hb (.loop p) h)
  | .each n rows p, h, m, hm => by
    refine .or (by rintro _ ⟨h1, rfl⟩; exact ⟨⟨h1, rfl⟩, hm⟩) (.during hm fun m hm M => ?_)
    rw [listed_same hS hm h.1]
    refine .answered fun r _ => ?_
    cases r with
    | ok l => exact .rounds (fun _ _ ht => .bound ht fun _ => .withVar ht (step_frozen hS hb p h.2)) l hm
    | error e => rintro _ rfl; exact ⟨rfl, hm⟩
  | .start, _, m, hm => .self fun o ho => by
    simp only [Code.Step, World.Started] at ho
    split at ho
    · cases ho; exact hm
    · obtain ⟨t, h1, rfl⟩ := ho; have h2 := hm.ages h1; exact ⟨h2.1, fun s hs => by cases hs; exact h2.1⟩
  | .alter n before as, h, m, hm => by
    refine .or (by rintro _ ⟨h1, rfl⟩; exact ⟨⟨h1, rfl⟩, hm⟩) (.during hm fun m hm M => ?_)
    rw [altered_same hS hm.1 h.1]
    refine .answered fun r hr => .self fun o ho => ?_
    subst ho
    cases r with
    | ok t => exact ⟨altered_wrote hm.1 h.2 hr, hm.2⟩
    | error e => exact hm
  | .passed .., _, m, hm => .self fun o ho => by rcases ho with ⟨_, rfl⟩ | rfl <;> exact hm
  | .commit, _, m, hm => .self fun o ho => by
    simp only [Code.Step] at ho
    split at ho <;> cases ho
    · exact ⟨hm.1, nofun⟩
    · exact hm
  | .rollback, _, m, hm => .self fun o ho => by
    simp only [Code.Step, RolledBack] at ho
    split at ho
    · cases ho; exact hm
    · rename_i s hs; obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := ho; exact ⟨fun n hn => hm.2 s hs n (m.restored_name hn), nofun⟩
  | .zone e, h, m, hm => by
    refine .during hm fun m hm M => ?_
    rw [← eval_same hS hm h]
    refine .answered fun r _ => .self fun o ho => ?_
    cases r with
    | ok v => rcases ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hm
    | error e => cases ho; exact hm
where
  assigned_wrote {m : Memory} (hm : m.Wrote wr) {ns : List String} : ∀ {r : Except Err (List Value)} {o : Outcome}, Assigned m ns r o → o.Wrote wr
    | .ok _, _, rfl => hm
    | .error _, _, ⟨_, ⟨_, rfl, _⟩, rfl⟩ => hm

/-- **Only what the script reads and writes matters.**

題名: スクリプトが読むものの内容が、スクリプトが書くもので変わらないなら、スクリプトのどの実行も、前からあるすべてのものの内容が変わらない所での実行である。書くのは、書くとした名前だけである

変数:
* `W` — スクリプトの周り
* `rd` — 読む名前
* `wr` — 書く名前
* `S` — 前からあるものの内容
* `p` — 書かれたスクリプト
* `n` — 追う深さ
* `m` — 始まりの状態 -/
theorem run_frozen (hS : W.Still rd wr S) : ∀ (n : Nat) (p : Code), p.Uses rd wr → ∀ m, m.Wrote wr → Carried wr (p.Run W n m) (p.Run (W.frozen S) n m)
  | 0 => step_frozen hS fun _ _ _ _ => by rintro _ rfl; exact ⟨rfl, trivial⟩
  | n + 1 => step_frozen hS (run_frozen hS n)

end Reference

end Flowtract.GoogleSql.Tree
