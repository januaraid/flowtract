import Flowtract.GoogleSql.Tree.Script.Equiv
import Flowtract.GoogleSql.Tree.Script.Fades

/-!
# Flowtract.Whole.Renamed — the name of a table that only the script uses does not matter

A tool gives a table that it makes and drops within one script a name of its own, a new one for every run; Flowtract writes a fixed one. `Script.Ev.called`: a script has the same outcomes under other names, for the statements that make, change and drop tables as
well as for those that read. `staging_name`: for one name put in place of another which the script does not use. `beside_name`: what a script does where a table that it does not name was made and dropped before it.

The statements are those of `Script.Ev`, from which the translation starts. That the analyzer answers the text with the other name by the same tree, but for this name, is trusted.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err)

variable {M : Meaning} {T T' : Tables} {p : String → Bool} {σ τ : String → String}

/-- `Command.rename` leaves the name a statement creates or drops, because the translation gives those names itself. Here they change too.

意味: 文が読み、書き、作り、消すテーブルの名前を、どれも `σ` で置き換えたもの。 -/
def Command.called (σ : String → String) : Command → Command
  | .create n m a q => .create (σ n) m a (q.rename σ)
  | .empty n m a cs => .empty (σ n) m a cs
  | .drop n q => .drop (σ n) q
  | .gated f c => .gated (σ f) (c.called σ)
  | .dml t d => .dml (t.rename σ) (d.rename σ)
  | .set ns q => .set (ns.map σ) (q.rename σ)
  | .assert q => .assert (q.rename σ)
  | .query b q => .query b (q.rename σ)

/-- 意味: 文が書くか、作るか、消す名前。 -/
def Command.names : Command → List String
  | .drop n _ => [n]
  | .gated _ c => c.names
  | c => c.writes

theorem Command.called_kept : ∀ {c : Command}, (c.called σ).kept = (c.rename σ).kept := by intro c; cases c <;> rfl

theorem Command.called_ev : ∀ {c : Command} {res}, Command.Ev M T (c.called σ) res ↔ Command.Ev M T (c.rename σ) res := by
  intro c
  induction c with
  | create => intro res; constructor <;> intro h <;> cases h with
    | create h => exact .create h
    | createErr h => exact .createErr h
  | empty => intro res; constructor <;> intro h <;> cases h <;> exact .empty
  | drop => intro res; constructor <;> intro h <;> cases h
  | gated f c ih => intro res; constructor <;> intro h <;> cases h with
    | taken h1 h2 h3 => first | exact .taken h1 h2 (ih.1 h3) | exact .taken h1 h2 (ih.2 h3)
    | shut h1 h2 h3 h4 => first | exact .shut h1 h2 (Command.called_kept.symm.trans h3) h4 | exact .shut h1 h2 (Command.called_kept.trans h3) h4
    | flagErr h1 => exact .flagErr h1
  | _ => exact Iff.rfl

theorem Command.called_writes {c : Command} : (c.called σ).writes = c.writes.map σ := by
  induction c with
  | gated _ _ ih => exact ih
  | _ => rfl

theorem Command.writes_names {c : Command} {n : String} (h : n ∈ c.writes) : n ∈ c.names := by
  induction c with
  | gated _ _ ih => exact ih h
  | drop => cases h
  | _ => exact h

/-- 意味: `st'` が、名前を `σ` で置き換えたときの `st` であること。`p` を満たさない名前については、何も述べない。 -/
def State.Called (p : String → Bool) (σ : String → String) (st st' : State) : Prop := ∀ n, p n = true → st'.lookup (σ n) = st.lookup n

section
variable (hb : ∀ n, p n = true → τ (σ n) = n)
include hb

theorem State.Called.write {st st' : State} (h : State.Called p σ st st') : ∀ {ns : List String} {rs : List (Option (List (List Value)))}, (∀ n ∈ ns, p n = true) →
    State.Called p σ (ns.zip rs ++ st) ((ns.map σ).zip rs ++ st')
  | [], _, _ => h
  | _ :: _, [], _ => h
  | m :: ns, r :: rs, hn => fun n hp => by
    have hm := hn m (.head _)
    have ih := State.Called.write h (ns := ns) (rs := rs) (fun x hx => hn x (.tail _ hx)) n hp
    simp only [List.map_cons, List.zip_cons_cons, List.cons_append, List.lookup_cons]
    by_cases e : n = m
    · subst e; simp
    · have e' : σ n ≠ σ m := fun e' => e (by rw [← hb n hp, e', hb m hm])
      rw [beq_false_of_ne e, beq_false_of_ne e']
      exact ih

variable {E E' : String → Option Bool}

theorem Step.Ev.called {st st' : State} (hs : State.Called p σ st st') (hT : SameTables p σ T T') (hE : ∀ n, p n = true → E' (σ n) = E n) {c : Command} (hc : c.only p = true) (hn : ∀ n ∈ c.names, p n = true) {res}
    (h : Step.Ev M E T st c res) : ∃ res', Step.Ev M E' T' st' (c.called σ) res' ∧ match res, res' with
      | .ok t, .ok t' => State.Called p σ t t'
      | .error e, .error e' => e = e'
      | _, _ => False := by
  have hT' : SameTables p σ (st.tables T) (st'.tables T') := ⟨fun n hp r => by
    simp only [State.tables, hs n hp]
    cases st.lookup n with
    | none => exact hT.tables n hp r
    | some x => cases x <;> exact Iff.rfl, hT.work, hT.stays⟩
  have hh : ∀ n a, p n = true → st'.has E' (σ n) a = st.has E n a := fun n a hp => by
    simp only [State.has, hs n hp, hE n hp]
  have ev : ∀ {r}, Command.Ev M (st.tables T) c r → Command.Ev M (st'.tables T') (c.called σ) r := fun h => Command.called_ev.2 ((Command.ev_rename hT' hb hc).1 h)
  have hr : c.runs E st → (c.called σ).runs E' st' := by
    cases c with
    | create n m a q | empty n m a q => exact fun h => h.imp id fun h => by rw [hh n a (hn n (.head _))]; exact h
    | _ => exact fun h => h
  have made : ∀ {n m a}, c.creates = some (n, m, a) → (c.called σ).creates = some (σ n, m, a) ∧ p n = true := by
    intro n m a h
    cases c <;> cases h <;> exact ⟨rfl, hn _ (.head _)⟩
  cases h with
  | run h1 h2 => exact ⟨_, .run (hr h1) (ev h2), by rw [Command.called_writes]; exact hs.write hb fun n h => hn n (Command.writes_names h)⟩
  | fail h1 h2 => exact ⟨_, .fail (hr h1) (ev h2), rfl⟩
  | there h1 h2 => exact ⟨_, .there (made h1).1 (by rw [hh _ _ (made h1).2]; exact h2), rfl⟩
  | keep h1 h2 => exact ⟨_, .keep (made h1).1 (by rw [hh _ _ (made h1).2]; exact h2), hs⟩
  | @drop n quiet h1 =>
    have hp := hn n (.head _)
    exact ⟨_, .drop (h1.imp id fun h => by rw [hh n _ hp]; exact h), hs.write hb (ns := [n]) (rs := [none]) (by simpa using hp)⟩
  | @dropErr n h1 => exact ⟨_, .dropErr (by rw [hh n _ (hn n (.head _))]; exact h1), rfl⟩

/-- 題名: スクリプトの使うテーブルの名前を、別々のものが別々のままになるように置き換えても、スクリプトの結果は、置き換えた名前の下で同じである

変数:
* `p` — 置き換えの対象の名前。スクリプトの読み書きする名前は、どれもこれを満たす
* `σ`、`τ` — 名前の置き換えと、その逆
* `S`、`S'` — 関数の意味ごとの、スクリプトの前のテーブルの内容。置き換えた名前の下で同じ
* `E`、`E'` — スクリプトの前にテーブルがあるかどうか。置き換えた名前の下で同じ
* `st`、`st'` — 始まりの状態
* `cs` — 文の並び
* `res` — 結果。後の状態と、エラーで終わったときはそのエラー -/
theorem Script.Ev.called {S S' : Meaning → Tables} (hT : ∀ M, SameTables p σ (S M) (S' M)) (hE : ∀ n, p n = true → E' (σ n) = E n) {st : State} {cs : List (Meaning × Command)} {res} (h : Script.Ev E S st cs res) :
    ∀ {st'}, State.Called p σ st st' → (∀ c ∈ cs, c.2.only p = true ∧ ∀ n ∈ c.2.names, p n = true) →
      ∃ t', Script.Ev E' S' st' (cs.map fun c => (c.1, c.2.called σ)) (t', res.2) ∧ State.Called p σ res.1 t' := by
  induction h with
  | done => exact fun hs _ => ⟨_, .done, hs⟩
  | next h1 _ ih =>
    intro st' hs hc
    obtain ⟨r, h2, h3⟩ := h1.called hb hs (hT _) hE (hc _ (.head _)).1 (hc _ (.head _)).2
    cases r with
    | error => exact h3.elim
    | ok t =>
      obtain ⟨t', h4, h5⟩ := ih h3 fun c h => hc c (.tail _ h)
      exact ⟨t', .next h2 h4, h5⟩
  | stop h1 =>
    intro st' hs hc
    obtain ⟨r, h2, h3⟩ := h1.called hb hs (hT _) hE (hc _ (.head _)).1 (hc _ (.head _)).2
    cases r with
    | ok => exact h3.elim
    | error e => cases h3; exact ⟨_, .stop h2, hs⟩

end

/-- 意味: 名前 `a` を `b` に置き換えること。ほかの名前は変えない。 -/
def instead (a b n : String) : String := if n = a then b else n

theorem instead_back {a b : String} (n : String) (h : (n != b) = true) : instead b a (instead a b n) = n := by
  have h : n ≠ b := by simpa using h
  unfold instead
  by_cases e : n = a
  · simp [e]
  · simp [e, h]

/-- 題名: 途中のテーブルの名前を、スクリプトの使わない別の名前にしても、そのほかの名前のテーブルは、同じ内容になり、エラーで終わるかどうかも同じである

どちらの名前も、スクリプトの前には、同じように読める（一時テーブルの名前なら、どちらも無い）ことを、仮定する。`a` をツールの作る名前、`b` を Flowtract の書く名前とすれば、ツールのスクリプトのどの結果も、Flowtract の
書くスクリプトの結果である。逆の向きは、2 つの名前を入れ替えて使う。

変数:
* `a`、`b` — 途中のテーブルの、2 つの名前。例: ツールが実行ごとに作る名前と、`flowtract_staging`
* `E` — スクリプトの前に、テーブルがあるかどうか
* `S` — 関数の意味ごとの、スクリプトの前のテーブルの内容
* `st` — 始まりの状態。どちらの名前も書かれていなければよい
* `cs` — 文の並び。名前 `b` を使わない
* `res` — 結果 -/
theorem staging_name {a b : String} (hab : a ≠ b) (ha : a ≠ Core.workName) (hb : b ≠ Core.workName) {E : String → Option Bool} {S : Meaning → Tables} (hS : ∀ M r, S M a r ↔ S M b r) (hE : E a = E b)
    {st : State} (hs : st.lookup a = st.lookup b) {cs : List (Meaning × Command)} (hc : ∀ c ∈ cs, c.2.only (· != b) = true ∧ b ∉ c.2.names) {res} (h : Script.Ev E S st cs res) :
    ∃ t', Script.Ev E S st (cs.map fun c => (c.1, c.2.called (instead a b))) (t', res.2) ∧ (∀ n, n ≠ a → n ≠ b → t'.lookup n = res.1.lookup n) ∧ t'.lookup b = res.1.lookup a := by
  have hw : instead a b Core.workName = Core.workName := by simp [instead, ha.symm]
  obtain ⟨t', h1, h2⟩ := Script.Ev.called (p := (· != b)) (σ := instead a b) (τ := instead b a) instead_back (S' := S) (E' := E)
    (fun M => ⟨fun n _ r => by by_cases e : n = a <;> simp [instead, e, hS], by simpa using hb.symm, hw⟩)
    (fun n _ => by by_cases e : n = a <;> simp [instead, e, hE]) h (st' := st)
    (fun n _ => by by_cases e : n = a <;> simp [instead, e, hs])
    (fun c h => ⟨(hc c h).1, fun n hn => by simpa using fun e : n = b => (hc c h).2 (by rw [← e]; exact hn)⟩)
  refine ⟨t', h1, fun n hn hn' => ?_, ?_⟩
  · have := h2 n (by simpa using hn'); simpa [instead, hn] using this
  · have := h2 a (by simpa using hab); simpa [instead] using this

theorem Command.called_id : ∀ c : Command, c.called (id : String → String) = c
  | .dml t d => Command.rename_id (.dml t d)
  | .create n m a q => Command.rename_id (.create n m a q)
  | .set ns q => Command.rename_id (.set ns q)
  | .assert q => Command.rename_id (.assert q)
  | .query b q => Command.rename_id (.query b q)
  | .empty .. | .drop .. => rfl
  | .gated f c => by simp only [Command.called, Command.called_id c]; rfl

/-- 題名: 名前 `e` のテーブルを作って消した後でも、`e` を使わないスクリプトの結果は、`e` のほかの名前では、それをしなかったときと同じである

列を比べるために、ツールが空のテーブルを作って消す（`onSchemaChange` が `IGNORE` でないとき）ことが、その後の文に、何も変えないことを述べる。

変数:
* `e` — 作って消すテーブルの名前
* `E` — スクリプトの前に、テーブルがあるかどうか
* `S` — 関数の意味ごとの、スクリプトの前のテーブルの内容
* `M`、`M'` — 作る文と、消す文の、関数の意味
* `mode`、`temp`、`q` — 作る文の書き方、一時テーブルかどうか、問い合わせ
* `quiet` — 無くてもエラーにならない消し方か
* `st` — 始まりの状態
* `cs` — 残りの文の並び。名前 `e` を使わない
* `res` — 結果 -/
theorem beside_name {e : String} (he : e ≠ Core.workName) {E : String → Option Bool} {S : Meaning → Tables} {M M' : Meaning} {mode : CreateMode} {temp quiet : Bool} {q : Stmt} {st : State} {cs : List (Meaning × Command)}
    (hc : ∀ c ∈ cs, c.2.only (· != e) = true ∧ e ∉ c.2.names) {res} (h : Script.Ev E S st ((M, .create e mode temp q) :: (M', .drop e quiet) :: cs) res) :
    (∃ t', Script.Ev E S st cs (t', res.2) ∧ ∀ n, n ≠ e → t'.lookup n = res.1.lookup n) ∨ ∃ x, res.2 = some x ∧ ∀ n, n ≠ e → res.1.lookup n = st.lookup n := by
  have over : ∀ {x : Option (List (List Value))} {st1 : State} {n}, n ≠ e → List.lookup n ((e, x) :: st1) = st1.lookup n := fun hn => by rw [List.lookup_cons, beq_false_of_ne hn]
  -- whatever the first statement leaves, it leaves the other names
  have first : ∀ {t}, Step.Ev M E (S M) st (.create e mode temp q) (.ok t) → ∀ n, n ≠ e → t.lookup n = st.lookup n := by
    intro t h n hn
    cases h with
    | run _ h => cases h; exact over hn
    | keep => rfl
  cases h with
  | stop => exact .inr ⟨_, rfl, fun _ _ => rfl⟩
  | next h1 h2 =>
    cases h2 with
    | stop => exact .inr ⟨_, rfl, first h1⟩
    | next h3 h4 =>
      cases h3 with
      | run h => cases h
      | keep h => cases h
      | drop =>
        obtain ⟨t', h5, h6⟩ := Script.Ev.called (p := (· != e)) (σ := id) (τ := id) (fun _ _ => rfl) (S' := S) (E' := E) (fun M => ⟨fun _ _ _ => Iff.rfl, by simpa using he.symm, rfl⟩) (fun _ _ => rfl) h4 (st' := st)
          (fun n hn => by have hn : n ≠ e := by simpa using hn
                          exact (first h1 n hn).symm.trans (over hn).symm)
          (fun c h => ⟨(hc c h).1, fun n hn => by simpa using fun x : n = e => (hc c h).2 (by rw [← x]; exact hn)⟩)
        have hcs : cs.map (fun c => (c.1, c.2.called (id : String → String))) = cs := by simp only [Command.called_id]; exact List.map_id _
        rw [hcs] at h5
        exact .inl ⟨t', h5, fun n hn => h6 n (by simpa using hn)⟩

end Flowtract.GoogleSql.Tree
