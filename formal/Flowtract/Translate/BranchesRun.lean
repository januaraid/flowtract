import Flowtract.GoogleSql.Tree.Script.Spelled
import Flowtract.Translate.Carrying
import Flowtract.GoogleSql.Tree.Script.SkipsReads
import Flowtract.Translate.Branches
import Flowtract.Translate.Sends
import Flowtract.GoogleSql.Tree.Script.VariableNames

/-!
# Flowtract.Translate.BranchesRun — the nodes of a translation permit what the scripts do along their branches

`turned_lines` compares a script with the nodes made of it under facts about the tables before the first statement. `node_scripts` and the theorems about `Starts` show them for the scripts of a delivered
translation: that no table is there with the name of a variable, that a table whose rows are changed is there with rows of its columns, that the table of a `CREATE TABLE IF NOT EXISTS` that
comes first is not there, and that no statement is without a result. What is left to the caller is that the nodes of the script permit no error.
-/

namespace Flowtract.Translate

open Flowtract.Adapter (RawNode)
open Flowtract.GoogleSql.Tree (Part Work Scope Original VarTypes Helpers ReadStmt ReadJob entries stmtsOf State Tables Item)
open Flowtract.GoogleSql.Tree.Control (Flow Op World)


abbrev Meaning := GoogleSql.Tree.Meaning

/-- **What is read about the tables before a script agrees with what the nodes know and with the content.**

意味: スクリプトを読むときに、最初の文の前に見えるもの `before` と、ノードに直すときに分かっているとするもの `start` と、テーブルの内容 `T` と、それまでのノードの内容 `its` が合うこと。
* `there` — 見えるテーブルは、在って、型が同じで、どの行も、列の数だけの値を持つ。
* `gone` — 対象のテーブルが見えなければ、`start` は、それが在るとはしていない。
* `own` — スクリプトの変数を指す名前のテーブルは、無い。 -/
structure Starts (T : Tables) (its : List (String × Item)) (before : Scope) (start : GoogleSql.Tree.Names) : Prop where
  there : ∀ m x, before.table? m = some x → start.has.lookup m = some true ∧ start.types.lookup m = some (x.cols.filterMap (·.2.sql?)) ∧
    its.lookup (start.now m) = none ∧ ∃ K : List (List GoogleSql.Core.Value), (∀ r, T (start.now m) r ↔ r = .ok (K.map GoogleSql.Tree.store)) ∧
      ∀ r ∈ K, r.length = (x.cols.filterMap (·.2.sql?)).length
  gone : before.table? before.target = none → start.has.lookup before.target ≠ some true
  own : ∀ n, isScriptVar n = true → its.lookup (start.now n) = none ∧ ∀ r, ¬ T (start.now n) r

theorem seen_old {T : Tables} {M : Meaning} {n : String} {its : List (String × Item)} (h : its.lookup n = none) {r} :
    GoogleSql.Tree.seen T M its n r ↔ T n r := ⟨GoogleSql.Tree.seen_none h, GoogleSql.Tree.seen_same h⟩

/-- 意味: 関数の意味の 1 つ。どれでもよい所で使う。 -/
def anyMeaning : Meaning :=
  GoogleSql.Tree.meaning { tables := fun _ => none } ((⟨fun _ => .sample, .plain, fun _ _ _ => .error .external, fun _ => .plain⟩ : GoogleSql.Core.RunWorld).at "") ""

/-- **What one statement finds outside may be another content than what the next one finds**, except in the tables the script itself starts from.

意味: 文ごとの、スクリプトの外のテーブルの内容 `Z` が、スクリプトの前に見えるテーブル（スクリプトが書くテーブル）では、どの文にも同じであること。ほかのテーブル、つまり読むだけの入力の内容は、文ごとに違ってよい。 -/
def Settles (Z : Meaning → Tables) (before : Scope) (start : GoogleSql.Tree.Names) : Prop :=
  ∀ m x, before.table? m = some x → ∀ N N' r, Z N (start.now m) r ↔ Z N' (start.now m) r

theorem types_length {t : GoogleSql.Tree.Target} (hs : t.Sound) : t.types.length = t.cols.length := by
  unfold GoogleSql.Tree.Target.types
  have := hs.types
  generalize t.cols = cs at this
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨ty, e⟩ := Option.isSome_iff_exists.1 (this c List.mem_cons_self)
    rw [List.filterMap_cons, e, List.length_cons, List.length_cons, ih fun c hc => this c (List.mem_cons_of_mem _ hc)]

/-- The rows of a table that is seen with the columns of a statement can be written again. -/
theorem Starts.ready {Z : Meaning → Tables} {its : List (String × Item)} {before : Scope} {start : GoogleSql.Tree.Names} (h : ∀ N, Starts (Z N) its before start) (hr : ∀ N, start.Right (Z N) its)
    (hz : Settles Z before start) {t : GoogleSql.Tree.Target} (ht : startsAs before t = true) : t.Ready (start.has.lookup ·) (fun N => GoogleSql.Tree.before (Z N) its start N) [] := by
  unfold startsAs at ht
  obtain ⟨hs, ht⟩ := Bool.and_eq_true_iff.1 ht
  have hs := GoogleSql.Tree.Target.sound_iff.1 hs
  cases hx : before.table? t.name with
  | none => rw [hx] at ht; cases ht
  | some x =>
    rw [hx, Option.any_some, decide_eq_true_eq] at ht
    obtain ⟨a1, a2, a3, K, a4, a5⟩ := (h anyMeaning).there _ _ hx
    rw [← ht] at a2 a5
    have hl := types_length hs
    refine ⟨hs, K, .inr ⟨rfl, a1, fun M r => (seen_old a3).trans ((hz _ _ hx M anyMeaning r).trans (a4 r))⟩, fun r hrow => ⟨(a5 r hrow).trans hl, ?_⟩⟩
    refine (hr anyMeaning _ _ a2).2 anyMeaning (K.map GoogleSql.Tree.store) ((seen_old a3).2 ((a4 _).2 rfl)) (GoogleSql.Tree.store r) (List.mem_map_of_mem hrow) r (a5 r hrow) fun i _ => rfl

/-- The tables that a script finds before its first statement hold the same rows at every moment, as they were written. -/
theorem Starts.heldBy {Z : Meaning → Tables} {its : List (String × Item)} {before : Scope} {start : GoogleSql.Tree.Names} (h : ∀ N, Starts (Z N) its before start) (hr : ∀ N, start.Right (Z N) its)
    (hz : Settles Z before start) {n : String} {x : GoogleSql.Tree.ScopeTable} (hx : before.table? n = some x) :
    ∃ rows, ∀ N, GoogleSql.Tree.HeldBy (x.cols.filterMap (·.2.sql?)) (GoogleSql.Tree.before (Z N) its start N n) rows := by
  obtain ⟨-, a2, a3, K, a4, a5⟩ := (h anyMeaning).there _ _ hx
  refine ⟨K, fun N => ⟨fun r => (seen_old a3).trans ((hz _ _ hx N anyMeaning r).trans (a4 r)), fun r hrow => ⟨a5 r hrow, ?_⟩⟩⟩
  exact (hr anyMeaning _ _ a2).2 anyMeaning (K.map GoogleSql.Tree.store) ((seen_old a3).2 ((a4 _).2 rfl)) (GoogleSql.Tree.store r) (List.mem_map_of_mem hrow) r (a5 r hrow) fun i _ => rfl

/-- What the comparison takes for known of the tables holds where the script starts. -/
theorem Starts.hold {Z : Meaning → Tables} {its : List (String × Item)} {before : Scope} {start : GoogleSql.Tree.Names} (h : ∀ N, Starts (Z N) its before start) (hr : ∀ N, start.Right (Z N) its)
    (hz : Settles Z before start)
    {js : List (ReadJob Part)} {ws : List (Meaning × VarTypes × Original)} (hw : (stmtsOf js).map (fun e => (e.vars, e.stmt)) = ws.map (·.2))
    {σ : VarTypes} {ds : List Meaning} {cs : List GoogleSql.Tree.Command} (hl : cs.length ≤ ds.length) (hc : GoogleSql.Tree.Script.Reads σ ws (ds.zip cs))
    (keeps : ∀ {n : String} {pre post : List GoogleSql.Tree.Command} {c : GoogleSql.Tree.Command}, cs = pre ++ c :: post → (∀ d ∈ pre, n ∉ d.writes ++ d.dropped) → c.creates = some (n, .keep, false) → start.has.lookup n ≠ none) :
    (startTables before js).Hold (start.has.lookup ·) (fun N => GoogleSql.Tree.before (Z N) its start N) [] := by
  refine ⟨fun t ht => Starts.ready h hr hz (List.mem_filter.1 ht).2, fun n hn => .inr ⟨rfl, ?_⟩⟩
  unfold startTables at hn
  dsimp only at hn
  split at hn
  case isFalse => cases hn
  rename_i hf
  obtain rfl := List.mem_singleton.1 hn
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hf
  have hg := (h anyMeaning).gone (Option.isNone_iff_eq_none.1 h1)
  cases he : (stmtsOf js).find? fun e => e.stmt.touches.contains before.target with
  | none => rw [he] at h2; cases h2
  | some e =>
    rw [he, Option.any_some] at h2
    have hfind : (ws.map (·.2.2)).find? (fun x => x.touches.contains before.target) = some e.stmt := by
      have : ws.map (·.2.2) = (stmtsOf js).map (·.stmt) := by
        have := congrArg (List.map Prod.snd) hw
        simpa [List.map_map, Function.comp_def] using this.symm
      rw [this, List.find?_map]
      simp only [Function.comp_def]
      rw [he]; rfl
    cases hst : e.stmt with
    | set | setIf => rw [hst] at h2; cases h2
    | other c0 =>
      rw [hst] at h2 hfind
      obtain ⟨pre, M, c, post, e1, e2, e3⟩ := hc.first hfind rfl
      cases hcr : c0.creates with
      | none => simp [hcr] at h2
      | some x =>
        obtain ⟨m, mode, p⟩ := x
        simp only [hcr, Option.any_some, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h2
        obtain ⟨rfl, rfl⟩ := h2
        have hm : before.target ∈ c0.writes ++ c0.dropped := by
          have := List.find?_some hfind
          simpa [Original.touches] using this
        obtain rfl : m = before.target := by
          cases c0 <;> simp_all [GoogleSql.Tree.Command.creates, GoogleSql.Tree.Command.writes, GoogleSql.Tree.Command.dropped]
        have hcs : cs = pre.map (·.2) ++ c :: post.map (·.2) := by
          have := congrArg (List.map Prod.snd) e1
          rw [List.map_snd_zip (by omega)] at this
          simpa using this
        have hne := keeps hcs (fun d hd => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hd; exact e2 y hy) (e3.trans hcr)
        show start.has.lookup before.target = some false
        cases hh : start.has.lookup before.target with
        | none => exact absurd hh hne
        | some b => cases b with
          | false => rfl
          | true => exact absurd hh hg

/-- **What the statements find outside, when rows of before are gone already.** Every meaning may find another content.

意味: 意味ごとの内容 `S'` が、`S` のとおりであるか、期限を過ぎた行のいくつかが欠けたものであること。欠けていてよいのは、`outs` のテーブルの行で、その行が期限を過ぎているのは、`At` の言う、その意味の時点である。`Own` に当たる、スクリプト自身のテーブルは、
`S` のとおりである。その行のうち消えるものは、始まりの状態（`Opened`）から消える。どの結果も無いテーブルに、結果ができることはない。 -/
def Elapsed (outs : GoogleSql.Tree.Fading → Prop) (Own : String → Prop) (At : Meaning → Int → Prop) (S S' : Meaning → Tables) : Prop :=
  ∀ n, (∀ N r, S' N n r ↔ S N n r) ∨ (¬ Own n ∧ (∀ N r, S' N n r → ∃ r', S N n r') ∧ ∃ f, outs f ∧ f.table = n ∧ ∀ N now, At N now → ∀ r, S' N n r →
    S N n r ∨ ∃ t t', r = .ok t' ∧ S N n (.ok t) ∧ GoogleSql.Tree.Lost (f.May now) t t')

theorem Elapsed.refl {outs : GoogleSql.Tree.Fading → Prop} {Own : String → Prop} {At : Meaning → Int → Prop} {S : Meaning → Tables} : Elapsed outs Own At S S := fun _ => .inl fun _ _ => .rfl

theorem Elapsed.some {outs : GoogleSql.Tree.Fading → Prop} {Own : String → Prop} {At : Meaning → Int → Prop} {S S' : Meaning → Tables} (h : Elapsed outs Own At S S') {N n r} (hr : S' N n r) : ∃ r', S N n r' :=
  (h n).elim (fun h => ⟨r, (h N r).1 hr⟩) fun h => h.2.1 N r hr

theorem Elapsed.mono {outs outs' : GoogleSql.Tree.Fading → Prop} {Own Own' : String → Prop} {At At' : Meaning → Int → Prop} {S S' : Meaning → Tables} (h : Elapsed outs Own At S S') (h1 : ∀ f, outs f → outs' f)
    (h2 : ∀ n, Own' n → Own n) (h3 : ∀ N now, At' N now → At N now) : Elapsed outs' Own' At' S S' :=
  fun n => (h n).imp_right fun ⟨a, b, f, hf, e, c⟩ => ⟨fun h => a (h2 n h), b, f, h1 f hf, e, fun N now hn => c N now (h3 N now hn)⟩

/-- 意味: 意味 `N` が、名前 `ms` のどれかのノードのもので、`now` が、その世界の現在の時刻であること。 -/
def AtNodes (ms : List String) (M : String → Meaning) (W : String → GoogleSql.Core.World) (N : Meaning) (now : Int) : Prop := ∃ m ∈ ms, N = M m ∧ now = (W m).env.now

/-- **The tables of the script itself whose rows can go, as the script starts**: they are in the state, with every row, and lose rows from there like what the script writes.

意味: 始まりの状態 `st` にあるテーブルが、どれも `Own` に当たり、最初の文の前に見え、`st` には、その行のすべてがあること。 -/
def Opened (before : Scope) (Own : String → Prop) (S : Meaning → Tables) (st : State) : Prop :=
  ∀ n c, st.lookup n = some c → Own n ∧ ∃ x K, before.table? n = some x ∧ c = some K ∧ ∀ N, GoogleSql.Tree.HeldBy (x.cols.filterMap (·.2.sql?)) (S N n) K

theorem Opened.mono {before : Scope} {Own Own' : String → Prop} {S : Meaning → Tables} {st : State} (h : Opened before Own S st) (ho : ∀ n, Own n → Own' n) : Opened before Own' S st := fun n c hc => ⟨ho n (h n c hc).1, (h n c hc).2⟩

theorem Opened.nil {before : Scope} {Own : String → Prop} {S : Meaning → Tables} : Opened before Own S [] := fun _ _ h => by cases h

/-- What is known of the tables holds also of a start with rows gone, where the script changes none of the tables it only reads. -/
theorem hold_elapsed {k : GoogleSql.Tree.KnownTables} {E : String → Option Bool} {S S' : Meaning → Tables} {st : State} {before : Scope} {Own : String → Prop} {outs : GoogleSql.Tree.Fading → Prop} {At : Meaning → Int → Prop}
    (h : k.Hold E S []) (hS : Elapsed outs Own At S S') (ho : Opened before Own S st) (hE : ∀ n x, before.table? n = some x → E n = some true)
    (hk : ∀ t ∈ k.fits, startsAs before t = true ∧ ∀ f, outs f → f.table ≠ t.name) : k.Hold E S' st := by
  refine ⟨fun t ht => ?_, fun n hn => ?_⟩
  · obtain ⟨h1, K, h2, h3⟩ := h.1 t ht
    obtain ⟨g1, g2⟩ := hk t ht
    cases hl : st.lookup t.name with
    | none =>
      refine ⟨h1, K, .inr ⟨hl, ?_⟩, h3⟩
      rcases h2 with h2 | ⟨-, h2, h4⟩
      · cases h2
      · refine ⟨h2, fun M r => ?_⟩
        rcases hS t.name with e | ⟨-, -, f, hf, e, -⟩
        · exact (e M r).trans (h4 M r)
        · exact absurd e (g2 f hf)
    | some c =>
      obtain ⟨-, x, K', e1, rfl, e2⟩ := ho _ _ hl
      refine ⟨h1, K', .inl hl, fun r hr => ?_⟩
      unfold startsAs at g1
      rw [e1, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at g1
      obtain ⟨g3, g4⟩ := (e2 anyMeaning).typed r hr
      rw [← g1.2] at g3 g4
      exact ⟨g3.trans (types_length h1), g4⟩
  · refine (h.2 n hn).elim (fun h => by cases h) fun ⟨_, h2⟩ => .inr ⟨?_, h2⟩
    cases hl : st.lookup n with
    | none => rfl
    | some c =>
      obtain ⟨-, x, _, e1, -⟩ := ho _ _ hl
      rw [hE _ _ e1] at h2; cases h2

/-- 意味: スクリプトの並び `rs` を、状態 `st0` から、内容 `S` の上で、読んだとおりに実行した結果 `o` が許されること。`E` は、テーブルが前からあるか。`G` は、文と条件の意味ごとの、その文や条件の始まる前に、期限で消えていてよい行。
`last` は、最後の文の後に消えていてよい行。 -/
def AlongBranches (E : String → Option Bool) (S : Meaning → Tables) (G : Meaning → GoogleSql.Tree.Perish) (last : GoogleSql.Tree.Perish) (st0 : State) (rs : List (Flow (GoogleSql.Tree.Reading Part))) (o : GoogleSql.Tree.Control.Out State) : Prop :=
  ∃ W : World (GoogleSql.Tree.Reading Part) State, (GoogleSql.Tree.readings Part).Does E S G W ∧
    ((∃ t st, o = .on st ∧ GoogleSql.Tree.endsAll W rs st0 (.on t) ∧ t.Worn last st) ∨ ∃ t, o = .fail t ∧ GoogleSql.Tree.endsAll W rs st0 (.fail t))

/-- What is written touches the tables that the command made of it touches. -/
theorem reads_from {σ : GoogleSql.Tree.VarTypes} {ws : List (Meaning × GoogleSql.Tree.VarTypes × Original)} {cs : List (Meaning × GoogleSql.Tree.Command)} (h : GoogleSql.Tree.Script.Reads σ ws cs) :
    ∀ w ∈ ws, ∃ c ∈ cs, c.2.touched = w.2.2.touches := by
  induction h with
  | nil => exact nofun
  | beside _ _ ih => exact fun w hw => (ih w hw).imp fun _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩
  | cons _ _ _ hr _ _ _ ih =>
    intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · exact ⟨_, List.mem_cons_self, GoogleSql.Tree.reads_touch hr⟩
    · exact (ih w hw).imp fun _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩

/-- The values of the variables are none of the rows that can be gone, where the names of the variables are not those of tables with such rows. -/
theorem steady_values {G : Meaning → GoogleSql.Tree.Perish} (hG : ∀ N n r, G N n r → GoogleSql.Tree.ofVariable n = false) {σ : VarTypes} {ws : List (Meaning × VarTypes × Original)} {cs : List (Meaning × GoogleSql.Tree.Command)}
    (h : GoogleSql.Tree.Script.Reads σ ws cs) : GoogleSql.Tree.SetsVariables (cs.map (·.2)) → GoogleSql.Tree.SteadyValues G ws := by
  induction h with
  | nil => exact fun _ => nofun
  | beside _ _ ih => exact fun hs => ih fun c hc => hs c (List.mem_cons_of_mem _ hc)
  | @cons _ _ M τ w c _ _ _ _ _ hr _ _ _ ih =>
    intro hs x hx n hn N r hg
    rcases List.mem_cons.1 hx with rfl | hx
    · have : GoogleSql.Tree.ofVariable n = true := by
        refine hs c List.mem_cons_self n ?_
        cases hr with
        | set e _ _ _ _ => exact e ▸ hn
        | setIf hr => cases hr with | set e _ _ _ _ => exact e ▸ hn
        | _ => cases hn
      rw [hG N n r hg] at this; cases this
    · exact ih (fun c hc => hs c (List.mem_cons_of_mem _ hc)) x hx n hn N r hg

/-- A table whose rows the statements that were read change is written by one of the commands. -/
theorem changed_touched {js : List (ReadJob Part)} {ws : List (Meaning × VarTypes × Original)} (hw : (stmtsOf js).map (fun e => (e.vars, e.stmt)) = ws.map (·.2)) {σ : VarTypes} {ds : List Meaning} {cs : List GoogleSql.Tree.Command}
    (hc : GoogleSql.Tree.Script.Reads σ ws (ds.zip cs)) {t : GoogleSql.Tree.Target} (ht : t ∈ changedTables js) : ∃ c ∈ cs, t.name ∈ c.touched := by
  obtain ⟨e, he, h⟩ := List.mem_filterMap.1 (List.mem_eraseDups.1 ht)
  have : (e.vars, e.stmt) ∈ ws.map (·.2) := hw ▸ List.mem_map_of_mem he
  obtain ⟨w, h1, h2⟩ := List.mem_map.1 this
  obtain ⟨c, h3, h4⟩ := reads_from hc w h1
  refine ⟨c.2, (List.of_mem_zip h3).2, ?_⟩
  rw [h4, h2]
  dsimp only
  split at h
  · rename_i e1; cases h; rw [e1]; simp [Original.touches, GoogleSql.Tree.Command.writes]
  · rename_i e1; cases h; rw [e1]; simp [Original.touches, GoogleSql.Tree.Command.writes]
  · cases h

/-- **The nodes made of a script permit what the script does along its branches**, whatever tables it leaves, also with checks before and after the statements that were read, for statements `ws` that are the written ones and carry the meanings of the nodes. Which node a statement has the
meaning of is what `ws` says. `Z N` is what the statement with the meaning `N` finds outside: every statement may find another content of the tables the script only reads. `G N` are the rows that can be gone when the statement with the meaning `N` starts, `last` those that can be gone behind the last one:
those that the list that is verified lets go there (`GoogleSql.Tree.MayGo`), and no value of a variable. -/
theorem turned_lines {t : Desk} {before : Scope} {texts : List String} {cs all : List GoogleSql.Tree.Command} (hv : before.vars = [])
    (hf : t.follows before texts = true) {M : String → Meaning} (hP : ∀ n, Helpers (M n)) (hT : ∀ n, GoogleSql.Tree.Truths (M n)) (M0 : Meaning) {Z : Meaning → Tables}
    {its : List (String × Item)} {start : GoogleSql.Tree.Names} {used : List String} {ns : List GoogleSql.Tree.Node} {outs : List (String × String)} {names : List String}
    (hn : ∀ N, GoogleSql.Tree.Turned (Z N) used ns (.script start outs all names)) (hi : ∀ n ∈ used, its.lookup n = none) (hs : ∀ N, Starts (Z N) its before start) (hz : Settles Z before start)
    (h4 : GoogleSql.Tree.OneMoment (fun n => Z (M n)) ns) (hq : GoogleSql.Tree.Unshared (fun n => Z (M n)) its start all)
    (hg : GoogleSql.Tree.GoesAt (fun n => Z (M n)) M its ns) (safe : ∀ e, ¬ GoogleSql.Tree.Nodes.EvAt (fun n => Z (M n)) M its ns (.error e))
    {ts : List Schema.Table} {fs : List GoogleSql.Tree.Fading} {there : String → Option GoogleSql.Tree.Target} {L : String → Prop} {is : List Nat} (hc : Carrier ts before start cs fs there L)
    (ha : GoogleSql.Tree.Conveys start cs all names L (GoogleSql.Tree.Presented fs there L names all cs is) is) (hQ : GoogleSql.Tree.Fullness fs fun n => GoogleSql.Tree.before (Z (M n)) its start (M n))
    {D : GoogleSql.Tree.Decls} (hD : GoogleSql.Tree.Aging.Free D) {W : String → GoogleSql.Core.World} (hM : ∀ n, ∃ i, M n = (GoogleSql.Tree.meaning D (W n) n).on i)
    {ws : List (Meaning × GoogleSql.Tree.VarTypes × GoogleSql.Tree.Original)} (h1 : Written t 0 before texts (ws.map (·.2))) (h2 : ∀ x ∈ ws, x.1 ∈ names.map M)
    (h3 : GoogleSql.Tree.Script.Reads (GoogleSql.Tree.typesOf before.types) ws (((GoogleSql.Tree.picksOf names is).map M).zip cs))
    {G : Meaning → GoogleSql.Tree.Perish} (hG : ∀ N n r, G N n r → GoogleSql.Tree.ofVariable n = false) (hset : GoogleSql.Tree.SetsVariables cs)
    {last : GoogleSql.Tree.Perish}
    (hgo : GoogleSql.Tree.MayGo L W names all is (GoogleSql.Tree.gapsOf G last (((GoogleSql.Tree.picksOf names is).map M).zip cs)))
    (hop : GoogleSql.Tree.MayOpen W names all is (GoogleSql.Tree.goneBefore G last (((GoogleSql.Tree.picksOf names is).map M).zip cs)))
    {S' : Meaning → Tables} {st0 : State} (hS : Elapsed (· ∈ fs) (fun n => there n ≠ none ∧ L n) (AtNodes (GoogleSql.Tree.picksOf names is) M W) (fun N => GoogleSql.Tree.before (Z N) its start N) S')
    (ho : Opened before (fun n => there n ≠ none ∧ L n) (fun N => GoogleSql.Tree.before (Z N) its start N) st0) :
    ∃ js ps rs, t.readJobs 0 before texts = some js ∧ FromTexts t 0 texts ps js ∧ (ws.map (·.1)).length = (stmtsOf js).length ∧ GoogleSql.Tree.JobsRead M0 (ws.map (·.1)) ps js rs ∧
      (∀ st new, AlongBranches (start.has.lookup ·) S' G last st0 rs (.on st) → GoogleSql.Tree.Left st outs new →
        ∃ its', GoogleSql.Tree.Nodes.EvAt (fun n => Z (M n)) M its ns (.ok its') ∧ GoogleSql.Tree.SameRows outs st its') ∧
      ∀ st, ¬ AlongBranches (start.has.lookup ·) S' G last st0 rs (.fail st) := by
  obtain ⟨may, others, target, final, s1, hsteps, -, hr⟩ := (hn anyMeaning).steps hi
  have hall : ∀ N ∈ names.map M, Helpers N := fun N hN => (by obtain ⟨n, -, rfl⟩ := List.mem_map.1 hN; exact hP n)
  obtain ⟨js, ps, a1, a2, a3⟩ := h1.readJobs
  rw [Desk.follows_of a1, Bool.and_eq_true] at hf
  have hf := hf.2
  obtain ⟨rs, b1, b2⟩ := followed_permit hf a2.flat M0 (Ms := ws.map (·.1)) (by simpa using (congrArg List.length a3).symm) fun M' hM => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hM
    obtain ⟨n, -, h5⟩ := List.mem_map.1 (h2 x hx)
    rw [← h5]; exact hT n
  have ents := entries_of a3
  rw [ents] at b2
  obtain ⟨same, fails⟩ := GoogleSql.Tree.Turned.at hP (fun k => hn (M k)) hi h4 hq
  have same := fun st => fun h => same st (GoogleSql.Tree.Script.evAt_const (S := fun N => GoogleSql.Tree.before (Z N) its start N).2 h)
  have fails := fun st e => fun h => fails st e (GoogleSql.Tree.Script.evAt_const (S := fun N => GoogleSql.Tree.before (Z N) its start N).2 h)
  let S := fun n => GoogleSql.Tree.before (Z (M n)) its start (M n)
  have shift : GoogleSql.Tree.SameButMoment (GoogleSql.Tree.withMoment S M names all) (GoogleSql.Tree.withMoment S (fun m => GoogleSql.Tree.meaning D (W m) m) names all) := .moments hM
  have whole : ∀ st e, ¬ GoogleSql.Tree.Script.EvAt (start.has.lookup ·) [] (GoogleSql.Tree.withMoment S M names all) (st, some e) := fun st e hev =>
    let ⟨e', h5⟩ := fails st e (GoogleSql.Tree.Script.evAt_const.1 hev); safe e' h5
  have lives : GoogleSql.Tree.Script.LivesAt (start.has.lookup ·) [] (GoogleSql.Tree.withMoment S M names all) := by
    have := (GoogleSql.Tree.Turned.lives_at hP (fun N => hn N) hi h4 hq hg).found
    rwa [GoogleSql.Tree.withMeaning, ← GoogleSql.Tree.moment_found] at this
  -- a run of what was read is one of the whole list, which leaves the same
  have each : ((GoogleSql.Tree.picksOf names is).map M).length = cs.length := by simp [GoogleSql.Tree.picksOf, ha.each]
  have steady := steady_values hG h3 (by rw [List.map_snd_zip (Nat.le_of_eq each.symm)]; exact hset)
  have right := fun N => ((hn N).steps hi).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2
  let ms := GoogleSql.Tree.picksOf names is
  -- the start and what is found outside, without the rows that are gone
  have passes : ∀ {st1}, st0.Worn (GoogleSql.Tree.goneBefore G last ((ms.map M).zip cs)) st1 → GoogleSql.Tree.Presented fs there L names all cs is W S st1 ((ms.map M).map S') := fun {st1} h0 => by
    refine ⟨hQ, by rw [List.length_map]; exact each, fun i T m c e1 e2 e3 n => ?_, fun n hn => ?_, fun n u hu hl => ?_⟩
    · rw [List.getElem?_map, List.getElem?_map, show ms[i]? = some m from e2] at e1
      cases e1
      rcases hS n with h | ⟨-, -, f, hf, rfl, h⟩
      · exact .inr (.inl (h (M m)))
      · exact .inr (.inr ⟨f, hc.one f hf, hc.calm f hf c (List.mem_of_getElem? e3), h (M m) _ ⟨m, List.mem_of_getElem? e2, rfl, rfl⟩⟩)
    · cases hl : st0.lookup n with
      | some c => exact (ho _ _ hl).1
      | none =>
        rcases h0 n with e | ⟨_, _, e, -⟩
        · exact absurd (e.trans hl) hn
        · rw [hl] at e; cases e
    · obtain ⟨x, hx, ht⟩ := hc.typed n u hu
      cases hl' : st0.lookup n with
      | some c =>
        obtain ⟨-, x', K, e1, rfl, e2⟩ := ho _ _ hl'
        cases hx.symm.trans e1
        refine ⟨K, fun j => ht ▸ e2 (M j), .inl ?_⟩
        rcases h0 n with e | ⟨A, B, e, e', -, h⟩
        · exact ⟨K, e.trans hl', .none _⟩
        · cases hl'.symm.trans e
          exact ⟨B, e', h.mono fun r _ hr j hj t f e3 e4 => hop n r hr j hj t f e3 e4⟩
      | none =>
        obtain ⟨K, hK⟩ := Starts.heldBy hs right hz hx
        refine ⟨K, fun j => ht ▸ hK (M j), .inr ⟨?_, fun T hT r => ?_⟩⟩
        · rcases h0 n with e | ⟨_, _, e, -⟩
          · exact e.trans hl'
          · rw [hl'] at e; cases e
        · obtain ⟨N, -, rfl⟩ := List.mem_map.1 hT
          rcases hS n with h | ⟨h, -⟩
          · exact (h N r).trans ((hK N).only r)
          · exact absurd ⟨by rw [hu]; exact nofun, hl⟩ h
  have carried := fun {st1 res} h0 h => ha.runs D W S hD (shift.lives lives) (fun s e h => whole s e (shift.symm.ev h)) (gs := GoogleSql.Tree.gapsOf G last (((GoogleSql.Tree.picksOf names is).map M).zip cs)) (res := res)
    (by rw [GoogleSql.Tree.gapsOf_length]; simp [GoogleSql.Tree.picksOf, ha.each]) hgo (passes (st1 := st1) h0) (GoogleSql.Tree.SameButMoment.skips (.tables hM) h)
  have key : ∀ res fin, Original.Wears (start.has.lookup ·) S' G st0 ws res → GoogleSql.Tree.Outlived last res fin →
      ∃ s, GoogleSql.Tree.Script.EvAt (start.has.lookup ·) [] (GoogleSql.Tree.withMoment S M names all) (s, fin.2) ∧ ∀ n c, fin.1.lookup n = some c → s.lookup n = some c := fun res fin hr hf => by
    obtain ⟨st1, h0, h⟩ := Original.Wears.skips h3 (fun n ty hn => by simp [Scope.types, GoogleSql.Tree.typesOf, hv] at hn) (fun x hx => (hall _ (h2 x hx)).whole) (fun n ty hn => by simp [Scope.types, GoogleSql.Tree.typesOf, hv] at hn) steady hr hf
    rcases h with h | ⟨st', e, h⟩ <;> rw [← GoogleSql.Tree.withTables_found] at h
    · obtain ⟨s, c1, c2⟩ := carried h0 h; exact ⟨s, shift.symm.ev c1, c2⟩
    · obtain ⟨s, c1, -⟩ := carried h0 h; exact absurd (shift.symm.ev c1) (whole s e)
  refine ⟨js, ps, rs, a1, a2, by simpa using (congrArg List.length a3).symm, b1, ?_⟩
  have short : cs.length ≤ ((GoogleSql.Tree.picksOf names is).map M).length := by simp [GoogleSql.Tree.picksOf, ha.each]
  have run := fun W hW => b2 (start.has.lookup ·) S' G W st0 hW steady
    (fun M n r ha hb => let ⟨r', hb⟩ := hS.some hb; let ⟨c1, c2⟩ := (hs M).own n (addedIn_own hf ha); c2 r' ((seen_old c1).1 hb))
    (fun n ha => Option.eq_none_iff_forall_ne_some.2 fun c hl => by
      obtain ⟨-, _, _, -, -, e⟩ := ho _ _ hl
      obtain ⟨c1, c2⟩ := (hs anyMeaning).own n (addedIn_own hf ha)
      exact c2 _ ((seen_old c1).1 (((e anyMeaning).only _).2 rfl)))
    (hold_elapsed (Starts.hold hs right hz a3 short h3 ha.keeps) hS ho (fun n x hx => ((hs anyMeaning).there n x hx).1) fun t ht =>
      ⟨(List.mem_filter.1 ht).2, fun f hf' e => by
        obtain ⟨c, hc', h⟩ := changed_touched a3 h3 (List.mem_filter.1 ht).1
        exact hc.apart f hf' c hc' (e ▸ h)⟩)
  refine ⟨fun st new ⟨W, hW, hst⟩ hleft => ?_, fun st ⟨W, hW, hst⟩ => ?_⟩
  · rcases hst with ⟨t, _, e, hst, hlost⟩ | ⟨_, e, _⟩ <;> cases e
    obtain ⟨st1, d1, d0⟩ := (run W hW).1 t hst
    obtain ⟨st', d3, d2, -⟩ := d0.worn hlost
    have old : ∀ n rows, st.lookup n = some (some rows) → st'.lookup n = some (some rows) := fun n rows ht => by
      rcases d2 n with e | e | e
      · rw [e]; exact ht
      · rw [ht] at e; cases e.1
      · rw [ht] at e; cases e.1
    obtain ⟨s, c1, c2⟩ := key _ (st', none) d1 (.inl ⟨rfl, rfl, d3⟩)
    obtain ⟨its', h5, h6⟩ := same s (GoogleSql.Tree.Script.evAt_const.1 c1)
    refine ⟨its', h5, fun o ho => ?_⟩
    obtain ⟨rows, e1, e2⟩ := h6 o ho
    obtain ⟨i, hi'⟩ := List.getElem?_of_mem ho
    obtain ⟨y, -, rows', -, e3⟩ := GoogleSql.Core.Each.get hleft hi'
    cases (c2 _ _ (old _ _ e3)).symm.trans e1
    exact ⟨rows, e3, e2⟩
  · rcases hst with ⟨_, _, e, _⟩ | ⟨_, e, hst⟩ <;> cases e
    obtain ⟨st', e, d1⟩ := (run W hW).2 st hst
    obtain ⟨s, c1, -⟩ := key _ _ d1 (.inr ⟨nofun, rfl⟩)
    exact whole s e c1

/-! ## The scripts of a node -/

/-- 意味: 名前 `m` のテーブルが、ちょうど 1 つの内容を持ち、どの行も `k` 個の値を持つこと。 -/
def Laid (T : Tables) (m : String) (k : Nat) : Prop :=
  ∃ K : List (List GoogleSql.Core.Value), (∀ r, T m r ↔ r = .ok (K.map GoogleSql.Tree.store)) ∧ ∀ r ∈ K, r.length = k

/-- 意味: スクリプトの前のテーブルについて、入力の内容 `T` と、それまでのノードの内容 `its` から分かること。`beside` は、ノード `raw` の文が書いてよい、前からあるほかのテーブル。`vars` は、スクリプトの
変数を指す名前のテーブルが無いこと。 -/
structure Around.Held (T : Tables) (its : List (String × Item)) (raw : RawNode) (tables : List Schema.Table) : Prop where
  beside : ∀ x ∈ besideTables raw tables, its.lookup x.name = none ∧ Laid T x.name (x.cols.filterMap (·.2.sql?)).length
  vars : ∀ n, isScriptVar n = true → its.lookup n = none ∧ ∀ r, ¬ T n r

theorem lookup_found {β : Type} {f : GoogleSql.Tree.ScopeTable → β} {m : String} {rest : List (String × β)} : ∀ {l : List GoogleSql.Tree.ScopeTable},
    (∀ x, l.find? (·.name == m) = some x → ((l.map fun t => (t.name, f t)) ++ rest).lookup m = some (f x)) ∧
      (l.find? (·.name == m) = none → ((l.map fun t => (t.name, f t)) ++ rest).lookup m = rest.lookup m)
  | [] => ⟨nofun, fun _ => rfl⟩
  | t :: l => by
    have ih := lookup_found (f := f) (m := m) (rest := rest) (l := l)
    simp only [List.map_cons, List.cons_append, List.lookup_cons, List.find?_cons]
    by_cases e : t.name = m
    · simp [e]
    · have e1 : (t.name == m) = false := by simpa using e
      have e2 : (m == t.name) = false := by simpa using fun h => e h.symm
      rw [e1, e2]; exact ih

theorem startNames_lookup {moved deps : List String} {m : String} (h : m ∉ deps) : (startNames moved deps).cur.lookup m = none := by
  unfold startNames
  dsimp only
  induction deps with
  | nil => rfl
  | cons d deps ih =>
    have hd : m ≠ d := fun e => h (e ▸ List.mem_cons_self)
    have ih := ih fun hm => h (List.mem_cons_of_mem _ hm)
    rw [List.filter_cons]
    split
    · rw [List.map_cons, List.lookup_cons, beq_eq_false_iff_ne.2 hd]; exact ih
    · exact ih

theorem beside_sub {raw : RawNode} {tables : List Schema.Table} {x : GoogleSql.Tree.ScopeTable} (hx : x ∈ besideTables raw tables) : x.name ∈ tables.map (·.table) := by
  obtain ⟨u, hu, h⟩ := List.mem_filterMap.1 hx
  unfold writable? at h
  split at h
  · cases h; exact List.mem_map_of_mem (List.mem_filter.1 hu).1
  · cases h

variable {T : Tables} {its : List (String × Item)} {raw : RawNode} {tables : List Schema.Table} {moved : List String}

theorem start_table (m : String) : (Scope.start raw.name none (aroundTables raw tables)).table? m = (besideTables raw tables).find? (·.name == m) := rfl

theorem apart_names {t : Desk} (ht : t.tables = tables) {existing : Option GoogleSql.Tree.ScopeTable}
    (h : t.apart (.start raw.name existing (aroundTables raw tables)) = true) {n : String} (hn : isScriptVar n = true) :
    raw.name ≠ n ∧ n ∉ tables.map (·.table) := by
  unfold Desk.apart at h
  rw [ht, List.all_eq_true] at h
  refine ⟨fun e => ?_, fun hm => ?_⟩
  · have := h raw.name List.mem_cons_self
    rw [e, hn] at this; cases this
  · have := h n (List.mem_cons_of_mem _ hm)
    rw [hn] at this; cases this

theorem start_now {n : String} (hn : n ∉ tables.map (·.table)) : (startOf raw moved tables).names.now n = n ∧ (startOf raw moved tables).names.cur.lookup n = none := by
  have h : (startOf raw moved tables).names.cur.lookup n = none := by
    show (((besideTables raw tables).map fun t => (t.name, t.name)) ++ _).lookup n = none
    rw [(lookup_found (f := fun t => t.name)).2]
    · exact startNames_lookup hn
    · refine List.find?_eq_none.2 fun x hx e => hn ?_
      rw [← beq_iff_eq.1 e]; exact beside_sub hx
  exact ⟨by rw [GoogleSql.Tree.Names.now, h]; rfl, h⟩

/-- A script that finds no table of its node starts from the tables beside it. `has`: what is known of the table of the node. -/
theorem starts_beside {t : Desk} (ht : t.tables = tables) (ha : t.apart (.start raw.name none (aroundTables raw tables)) = true) (h : Around.Held T its raw tables)
    {start : GoogleSql.Tree.Names} (hc : start.cur = (startOf raw moved tables).names.cur) (hy : start.types = (startOf raw moved tables).names.types)
    (hh : start.has = (startOf raw moved tables).names.has ∨ (raw.name ∉ raw.beside ∧ start.has = (raw.name, false) :: (startOf raw moved tables).names.has)) :
    Starts T its (.start raw.name none (aroundTables raw tables)) start := by
  have now : ∀ n, start.now n = (startOf raw moved tables).names.now n := fun n => by simp only [GoogleSql.Tree.Names.now, hc]
  refine ⟨fun m x hx => ?_, fun hn => ?_, fun n hn => ?_⟩
  · rw [start_table] at hx
    have hm := List.mem_of_find?_eq_some hx
    have he : x.name = m := by simpa using List.find?_some hx
    subst he
    have a1 : (startOf raw moved tables).names.has.lookup x.name = some true := (lookup_found (f := fun _ => true)).1 x hx
    have a2 : (startOf raw moved tables).names.types.lookup x.name = some (x.cols.filterMap (·.2.sql?)) :=
      by
      have := (lookup_found (f := fun t : GoogleSql.Tree.ScopeTable => t.cols.filterMap (·.2.sql?)) (rest := (startNames moved (tables.map (·.table))).types)).1 x hx
      exact this
    have a3 : (startOf raw moved tables).names.cur.lookup x.name = some x.name := (lookup_found (f := fun t => t.name)).1 x hx
    have a4 : start.now x.name = x.name := by rw [now, GoogleSql.Tree.Names.now, a3]; rfl
    refine ⟨?_, hy ▸ a2, by rw [a4]; exact (h.beside x hm).1, by rw [a4]; exact (h.beside x hm).2⟩
    rcases hh with hh | ⟨hne, hh⟩
    · rw [hh]; exact a1
    · have : x.name ≠ raw.name := fun e => hne (e ▸ (besideTables_form hm).1)
      rw [hh, List.lookup_cons, beq_eq_false_iff_ne.2 this]; exact a1
  · rw [start_table] at hn
    have a1 : (startOf raw moved tables).names.has.lookup raw.name = none := (lookup_found (f := fun _ => true)).2 hn
    show start.has.lookup raw.name ≠ some true
    rcases hh with hh | ⟨-, hh⟩
    · rw [hh, a1]; exact nofun
    · rw [hh, List.lookup_cons_self]; exact nofun
  · rw [now, (start_now (apart_names ht ha hn).2).1]; exact h.vars n hn

/-- A script that finds the table of its node starts from it, and from the tables beside it. -/
theorem starts_own {t : Desk} (ht : t.tables = tables) {own : GoogleSql.Tree.ScopeTable} (ha : t.apart (.start raw.name (some own) (aroundTables raw tables)) = true)
    (h : Around.Held T its raw tables) (ho : its.lookup raw.name = none ∧ Laid T raw.name (own.cols.filterMap (·.2.sql?)).length) {start : GoogleSql.Tree.Names}
    (hc : start.cur = (raw.name, raw.name) :: (startOf raw moved tables).names.cur)
    (hy : start.types = (raw.name, own.cols.filterMap (·.2.sql?)) :: (startOf raw moved tables).names.types)
    (hh : start.has = (raw.name, true) :: (startOf raw moved tables).names.has) :
    Starts T its (.start raw.name (some own) (aroundTables raw tables)) start := by
  have first : (Scope.start raw.name (some own) (aroundTables raw tables)).table? raw.name = some { own with name := raw.name, made := false, drawn := some own.limitTexts } := by
    simp [Scope.table?, Scope.start]
  refine ⟨fun m x hx => ?_, fun hn => ?_, fun n hn => ?_⟩
  · by_cases e : m = raw.name
    · subst e
      rw [first] at hx; cases hx
      have a : start.now raw.name = raw.name := by rw [GoogleSql.Tree.Names.now, hc, List.lookup_cons_self]; rfl
      exact ⟨by rw [hh, List.lookup_cons_self], by rw [hy, List.lookup_cons_self], by rw [a]; exact ho.1, by rw [a]; exact ho.2⟩
    · have hx : (besideTables raw tables).find? (·.name == m) = some x := by
        have e1 : (raw.name == m) = false := by simpa using fun h => e h.symm
        simpa [Scope.table?, Scope.start, e1, aroundTables] using hx
      have hm := List.mem_of_find?_eq_some hx
      have he : x.name = m := by simpa using List.find?_some hx
      subst he
      have e2 : (x.name == raw.name) = false := beq_eq_false_iff_ne.2 e
      have a3 : start.cur.lookup x.name = some x.name := by rw [hc, List.lookup_cons, e2]; exact (lookup_found (f := fun t => t.name)).1 x hx
      have a4 : start.now x.name = x.name := by rw [GoogleSql.Tree.Names.now, a3]; rfl
      refine ⟨?_, ?_, by rw [a4]; exact (h.beside x hm).1, by rw [a4]; exact (h.beside x hm).2⟩
      · rw [hh, List.lookup_cons, e2]; exact (lookup_found (f := fun _ => true)).1 x hx
      · rw [hy, List.lookup_cons, e2]; exact (lookup_found (f := fun t : GoogleSql.Tree.ScopeTable => t.cols.filterMap (·.2.sql?))).1 x hx
  · rw [show (Scope.start raw.name (some own) (aroundTables raw tables)).target = raw.name from rfl, first] at hn; cases hn
  · obtain ⟨h1, h2⟩ := apart_names ht ha hn
    have : start.now n = n := by
      rw [GoogleSql.Tree.Names.now, hc, List.lookup_cons, beq_eq_false_iff_ne.2 h1.symm, (start_now h2).2]; rfl
    rw [this]; exact h.vars n hn

/-- 意味: 場合 `b` にノード `n` が実行するスクリプト `w` が、ジョブの文字列 `texts` から来ること。`t` は、読み取りに渡すもの、`before` は、最初の文の前に見えるもの、`cs` は、読んだ文の並び。`w` の文の並びは、期限で消える行、
ほかの者も書くテーブルの写し、キーの確認を `cs` に書き加えたもの（`Script.commands`、`operationCommands`）で、それらが要らなければ `cs` のままである。 -/
inductive OfJobs (desk : String → Desk) (ages tables : List Schema.Table) (moved : List String) (n : RawNode) (b : GoogleSql.Core.Branch) :
    Desk → Scope → List String → List GoogleSql.Tree.Command → Work → Prop
  | script {w cs ms s} : Chosen desk tables moved n b w → Jobs (desk w.path) 0 w.before w.texts cs s →
      OfJobs desk ages tables moved n b (desk w.path) w.before w.texts cs (.script w.start [(w.before.target, w.final)] (w.commands (desk w.path) s cs) ms)
  | operation {texts cs s ws outs ms} : n.kind = .operation → n.incremental = none → jobsOf n [] .create = .ok texts →
      Jobs (desk "create") 0 (.start n.name none (aroundTables n tables)) texts cs s → ¬ MeetsOld n cs →
      OfJobs desk ages tables moved n b (desk "create") (.start n.name none (aroundTables n tables)) texts cs
        (.script (startOf n moved tables).names outs (operationCommands ages n tables s.fading (operationAll n (startOf n moved tables) ws s cs)) ms)

theorem OfJobs.jobs {desk : String → Desk} {ages : List Schema.Table} {n : RawNode} {b : GoogleSql.Core.Branch} {t before texts cs w}
    (h : OfJobs desk ages tables moved n b t before texts cs w) : ∃ s, Jobs t 0 before texts cs s := by
  cases h with
  | script _ hj => exact ⟨_, hj⟩
  | operation _ _ _ hj => exact ⟨_, hj⟩

/-- What an update knows of the tables before it: its own table, and those that every script of the node knows. -/
theorem own_names {n0 : RawNode} {own : GoogleSql.Tree.ScopeTable} (texts : List String) :
    (updateScript n0 (startOf raw moved tables) own texts).start.cur = (n0.name, n0.name) :: (startOf raw moved tables).names.cur ∧
    (updateScript n0 (startOf raw moved tables) own texts).start.types = (n0.name, own.cols.filterMap (·.2.sql?)) :: (startOf raw moved tables).names.types ∧
    (updateScript n0 (startOf raw moved tables) own texts).start.has = (n0.name, true) :: (startOf raw moved tables).names.has := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [updateScript, Scope.names, Scope.start, Scope.table?]

/-- 意味: スクリプトを直したノード `ns` について、`turned_lines` の仮定のうち、ノードごとに分かること。`Turned` は、`ns` がスクリプト `w` から来ること、`Starts` は、スクリプトの前の内容が、読んだときに見えるものと合うこと。 -/
structure Standing (T : Tables) (its : List (String × Item)) (used : List String) (ns : List GoogleSql.Tree.Node) (before : Scope) (start : GoogleSql.Tree.Names)
    (outs : List (String × String)) (cs : List GoogleSql.Tree.Command) (names : List String) : Prop where
  turned : GoogleSql.Tree.Turned T used ns (.script start outs cs names)
  starts : Starts T its before start

section
variable {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered}

/-- **A node that is one query, by what it sends.**

意味: 検証の対象にした `source` が、ノード `n` の 1 つの問い合わせだけから来ていること。更新する宣言は無い。次のどちらかである。

* ノードの送るものが、コンパイル済みのクエリだけで（`queryOnly`）、`source` は、そのクエリについての解析器の答えを読んだものである。
* ビューで、送るジョブの文字列のうち、行と列にかかわる文は、ビューを作る問い合わせ 1 つだけであり（`OnlyQuery`）、`source` は、それを読んだものである。 -/
def OneQuery (snap : Bool) (desk : String → Desk) (tables : List Schema.Table) (moved : List String) (n : RawNode) (sql : String) (source : GoogleSql.Tree.Stage) : Prop :=
  n.incremental = none ∧
    ((queryOnly n = true ∧ ∃ stmt q, Answers (desk "").ds (desk "").responses (desk "").contracts (desk "").env tables n.name (n.wholeText sql) stmt ∧
        source = stageOf snap n.kind (reading moved q (losing n tables stmt))) ∨
      (n.kind.computed = true ∧ ∃ stmt, OnlyQuery desk tables moved n stmt ∧ source = stageOf snap n.kind stmt))

theorem queryOnly_steady {n : RawNode} (h : queryOnly n = true) : n.incremental = none := by
  simp only [queryOnly, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  exact h.1.1.1.1

/-- What a node sends in a case is its query, or a script whose jobs were read and whose branches were checked. -/
theorem node_scripts (h : step sha i = .done format toFile d) {desk : String → Desk} (hdesk : ∀ path, (desk path).tables = tables) {ages : List Schema.Table} {sql : String}
    {snap : Bool} {n : CoreNode} (hn : n ∈ d.nodes) (hname : raw.name = n.name) {fades : List String} (ho : OriginWith snap desk ages tables moved raw sql fades n.source)
    (hbe : ∀ w ∈ raw.beside, w ∉ d.trees.names) (b : GoogleSql.Core.Branch) :
    ((∃ ns, n.source.nodes n.name b = ns ∧ ∀ y ∈ ns, y.gate = none) ∧ OneQuery snap desk tables moved raw sql n.source) ∨
    ∃ t before texts cs start outs cs' names, OfJobs desk ages tables moved raw b t before texts cs (.script start outs cs' names) ∧ (queryOnly raw = false ∧ (raw.incremental = none → raw.kind.computed = false)) ∧ before.vars = [] ∧ t.follows before texts = true ∧
      outs.map (·.2) = n.source.left n.name ∧
      GoogleSql.Tree.Spelled n.name (n.source.nodes n.name b) names ∧
      (GoogleSql.Tree.Extended (dueOf ages raw tables fades) cs cs' ∧ (mayAdd ages raw tables fades = false → ∃ k, GoogleSql.Tree.Asserted k cs cs')) ∧
      (raw.shared = [] → (∀ x ∈ tables, x.expires.loses = true → ∀ c ∈ cs, x.table ∉ c.touched) → Carrying tables before start cs cs' names (Lapses ages raw fades n.source.isUpdate cs)) ∧
      (∀ k, GoogleSql.Tree.Asserted k cs cs' → Carrying [] before start cs cs' names fun _ => False) ∧
      ∀ T its, Around.Held T its raw tables → (∀ m ∈ n.source.names n.name, its.lookup m = none) →
        (n.source.isUpdate = true → b.present = true → GoogleSql.Tree.Fits (n.columns.map (·.2)) (T n.name) ∧ Laid T n.name (n.columns.map (·.2)).length) →
        Standing T its (n.source.names n.name ++ besideOf raw tables) (n.source.nodes n.name b) before start outs cs' names := by
  have made := fun hne => step_made h n hn hne fun _ => ⟨false, false⟩
  rw [← hname] at made ⊢
  have apart : ∀ {t : Desk} {before : Scope} {texts : List String}, t.follows before texts = true → t.apart before = true := fun h => (Bool.and_eq_true_iff.1 h).1
  -- the name of a node that updates its table is one of its own
  have mine : n.source.isUpdate = true → raw.name ∉ raw.beside := fun hu hb => by
    refine hbe _ hb ?_
    rw [hname]
    refine List.mem_flatMap.2 ⟨(n.name, n.source), List.mem_map_of_mem hn, ?_⟩
    cases hs : n.source with
    | single | cached | script => rw [hs] at hu; cases hu
    | update => exact List.mem_cons_self
  cases hs : n.source with
  | single v s =>
    rw [hs] at ho
    generalize hS : GoogleSql.Tree.Stage.single v s = S at ho
    cases ho with
    | only hq hk hi hj hg hne hm =>
      obtain ⟨rfl, rfl⟩ := GoogleSql.Tree.Stage.single.inj hS
      obtain ⟨s, cs, ms, h1, h2, -, -, -, -, -, -, hf, -, ca, pl, -⟩ := hg
      exact .inr ⟨_, _, _, _, _, _, _, ms, .script (.table hi hne hj hm) h1, ⟨hq, fun _ => hk⟩, rfl, hf, rfl, GoogleSql.Tree.nodes_spelled h2 (.inl rfl), script_added (moved := moved) hq (hdesk _) (own := _) rfl (fun _ h => by cases h <;> rfl) (.inl rfl) rfl rfl rfl _ _, fun e1 e2 => (Chosen.carrying (b := b) (.table hi hne hj hm) (hdesk _) h2 ca pl e1 e2).of (script_lapses rfl rfl (fun _ => hne)), asserted_script h2, fun T its hh hits _ =>
        ⟨.script h2 fun its hits => right_beside rfl rfl fun m hm => hits m (List.mem_append_right _ hm), starts_beside (hdesk _) (apart hf) hh rfl rfl (.inl rfl)⟩⟩
    | query hq ha => exact .inl ⟨⟨_, rfl, fun y hy => (by rw [← hS] at hy; cases List.mem_singleton.1 hy; rfl)⟩, queryOnly_steady hq, .inl ⟨hq, _, _, ha, rfl⟩⟩
    | view _ hk hi ho => exact .inl ⟨⟨_, rfl, fun y hy => (by rw [← hS] at hy; cases List.mem_singleton.1 hy; rfl)⟩, hi, .inr ⟨hk, _, ho, rfl⟩⟩
    | script | update | operation | keeps => cases hS
  | cached s =>
    rw [hs] at ho
    refine .inl ⟨⟨_, rfl, fun y hy => ?_⟩, ?_⟩
    · simp only [GoogleSql.Tree.Stage.nodes, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;> rfl
    · generalize hS : GoogleSql.Tree.Stage.cached s = S at ho
      cases ho with
      | query hq ha => exact ⟨queryOnly_steady hq, .inl ⟨hq, _, _, ha, rfl⟩⟩
      | view _ hk hi ho => exact ⟨hi, .inr ⟨hk, _, ho, rfl⟩⟩
      | only | script | update | operation | keeps => cases hS
  | script ns outs =>
    rw [hs] at ho
    generalize hS : GoogleSql.Tree.Stage.script ns outs = S at ho
    cases ho with
    | query | view => rcases stageOf_forms snap raw.kind _ with e | e | e | e <;> cases hS.trans e
    | only | update | keeps => cases hS
    | script hq hk hi hj hg hne hm =>
      obtain ⟨rfl, rfl⟩ := GoogleSql.Tree.Stage.script.inj hS.symm
      obtain ⟨s, cs, ms, h1, h2, -, -, -, -, -, -, hf, -, ca, pl, -⟩ := hg
      exact .inr ⟨_, _, _, _, _, _, _, ms, .script (.table hi hne hj hm) h1, ⟨hq, fun _ => hk⟩, rfl, hf, rfl, GoogleSql.Tree.nodes_spelled h2 (.inl rfl), script_added (moved := moved) hq (hdesk _) (own := _) rfl (fun _ h => by cases h <;> rfl) (.inl rfl) rfl rfl rfl _ _, fun e1 e2 => (Chosen.carrying (b := b) (.table hi hne hj hm) (hdesk _) h2 ca pl e1 e2).of (script_lapses rfl rfl (fun _ => hne)), asserted_script h2, fun T its hh hits _ =>
        ⟨.script h2 fun its hits => right_beside rfl rfl fun m hm => hits m (List.mem_append_right _ hm), starts_beside (hdesk _) (apart hf) hh rfl rfl (.inl rfl)⟩⟩
    | @operation texts cs s ws ns ms t hq hk hi hj hjobs ht hpl hown hf _ hmo =>
      obtain ⟨rfl, rfl⟩ := GoogleSql.Tree.Stage.script.inj hS.symm
      refine .inr ⟨_, _, _, _, _, _, _, ms, .operation (ws := ws) hk hi hj hjobs hmo, ⟨hq, fun _ => by rw [hk]; rfl⟩, rfl, hf, rfl, GoogleSql.Tree.tables_spelled ht, operation_added hq hk _ _ _, fun _ e2 => (operation_carrying ht hpl fun f hf c hc => let ⟨x, hx, e, hx2⟩ := expiring_table hf; e ▸ e2 x hx (by simpa [Schema.Expiry.loses] using hx2) c hc).of operation_lapses, asserted_operation ht, fun T its hh _ _ => ⟨?_, starts_beside (hdesk _) (apart hf) hh rfl rfl (.inl rfl)⟩⟩
      refine .tables ht (fun o ho => ?_) fun its hits => right_beside rfl rfl fun m hm => hits m (List.mem_append_right _ hm)
      obtain ⟨h1, h2⟩ := List.mem_filter.1 ho
      refine List.mem_filter.2 ⟨?_, h2⟩
      rcases List.mem_append.1 h1 with h1 | h1
      · unfold ownName? at h1
        split at h1
        · cases h1
        · exact List.mem_cons.2 (.inl (List.mem_singleton.1 h1))
      · exact List.mem_cons_of_mem _ h1
  | update c u rf rw' =>
    rw [hs] at ho made
    have mine := mine (by rw [hs]; rfl)
    generalize hS : GoogleSql.Tree.Stage.update c u rf rw' = S at ho
    -- the columns that the update reads its table with are those of the node
    have typed : ∀ {c : List GoogleSql.Tree.Node} {u rf rw'} {own : GoogleSql.Tree.ScopeTable}, n.source = .update c u rf rw' → madeAs raw.name own c = true →
        own.cols.filterMap (·.2.sql?) = n.columns.map (·.2) := by
      intro c u rf rw' own hs' hm
      have made := fun hne => step_made h n hn hne fun _ => ⟨false, false⟩
      rw [← hname, hs'] at made
      obtain ⟨y, hy, h1, h2, -, h3⟩ := made nofun
      have h2 : d.trees.final raw.name = GoogleSql.Core.after raw.name := h2
      have := List.all_eq_true.1 hm y hy
      rw [h1, h2] at this
      simp only [bne_self_eq_false, Bool.false_or, beq_iff_eq] at this
      rw [← this]; exact types_of h3
    cases ho with
    | query | view => rcases stageOf_forms snap raw.kind _ with e | e | e | e <;> cases hS.trans e
    | script | only | operation => cases hS
    | @update inc creation c s own columns texts u rf rw' hi hj hcr ho hm ht hu hcols hr hall _ =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := GoogleSql.Tree.Stage.update.inj hS.symm
      subst hcols
      have htypes := typed hs hm
      by_cases hrf : b.refresh = true ∧ inc.fullRefresh = .allowed
      · obtain ⟨r, rfl⟩ := Option.isSome_iff_exists.1 (hall hrf.2)
        obtain ⟨-, ts, h1, hg⟩ := hr r rfl
        cases rw' with
        | none =>
          have hnodes : (GoogleSql.Tree.Stage.update c u (some r) none).nodes raw.name b = r := by simp [GoogleSql.Tree.Stage.nodes, hrf.1]
          obtain ⟨hg, hm'⟩ := hg
          obtain ⟨s3, cs, ms, h2, h3, -, -, -, -, -, -, hf, -, ca, pl, -⟩ := hg
          refine .inr ⟨_, _, _, _, _, _, _, ms, .script (.refresh hi hrf.1 hrf.2 hj hcr ho h1 hm') h2, ⟨by simp [queryOnly, hi], fun e => absurd (hi.symm.trans e) nofun⟩, rfl, hf, rfl, (by rw [hnodes]; exact GoogleSql.Tree.nodes_spelled h3 (.inr rfl)), script_added (moved := moved) (updates_scripted hi) (hdesk _) (own := _) rfl (fun _ h => by cases h <;> rfl) (.inl rfl) rfl rfl rfl _ _, fun e1 e2 => (Chosen.carrying (b := b) (.refresh hi hrf.1 hrf.2 hj hcr ho h1 hm') (hdesk _) h3 ca pl e1 e2).of (script_lapses rfl rfl (nofun)), asserted_script h3, fun T its hh hits _ => ⟨?_, starts_beside (hdesk _) (apart hf) hh rfl rfl (.inl rfl)⟩⟩
          rw [hnodes]
          exact .script h3 fun its hits => right_beside rfl rfl fun m hm => hits m (List.mem_append_right _ hm)
        | some w =>
          obtain ⟨hg, hg', hm'⟩ := hg
          cases hb : b.present with
          | false =>
            have hnodes : (GoogleSql.Tree.Stage.update c u (some r) (some w)).nodes raw.name b = r := by simp [GoogleSql.Tree.Stage.nodes, hrf.1, hb]
            obtain ⟨s3, cs, ms, h2, h3, -, -, -, -, -, -, hf, -, ca, pl, -⟩ := hg
            refine .inr ⟨_, _, _, _, _, _, _, ms, .script (.fresh hi hrf.1 hb hrf.2 hj hcr ho h1 hm') h2, ⟨by simp [queryOnly, hi], fun e => absurd (hi.symm.trans e) nofun⟩, rfl, hf, rfl, (by rw [hnodes]; exact GoogleSql.Tree.nodes_spelled h3 (.inr rfl)), script_added (moved := moved) (updates_scripted hi) (hdesk _) (own := _) rfl (fun _ h => by cases h <;> rfl) (.inl rfl) rfl rfl rfl _ _, fun e1 e2 => (Chosen.carrying (b := b) (.fresh hi hrf.1 hb hrf.2 hj hcr ho h1 hm') (hdesk _) h3 ca pl e1 e2).of (script_lapses rfl rfl (nofun)), asserted_script h3, fun T its hh hits _ => ⟨?_, starts_beside (hdesk _) (apart hf) hh rfl rfl (.inr ⟨mine, rfl⟩)⟩⟩
            rw [hnodes]
            exact .script h3 fun its hits => right_beside rfl rfl fun m hm => hits m (List.mem_append_right _ hm)
          | true =>
            have hnodes : (GoogleSql.Tree.Stage.update c u (some r) (some w)).nodes raw.name b = w := by simp [GoogleSql.Tree.Stage.nodes, hrf.1, hb]
            obtain ⟨s3, cs, ms, h2, h3, -, -, -, -, -, -, hf, -, ca, pl, -⟩ := hg'
            refine .inr ⟨_, _, _, _, _, _, _, ms, .script (.rebuild hi hrf.1 hb hrf.2 hj hcr ho h1 hm') h2, ⟨by simp [queryOnly, hi], fun e => absurd (hi.symm.trans e) nofun⟩, rfl, hf, rfl, (by rw [hnodes]; exact GoogleSql.Tree.nodes_spelled h3 (.inr rfl)), script_added (moved := moved) (updates_scripted hi) (hdesk _) (own := _) rfl (fun _ h => by cases h <;> rfl) (.inl rfl) rfl rfl rfl _ _, fun e1 e2 => (Chosen.carrying (b := b) (.rebuild hi hrf.1 hb hrf.2 hj hcr ho h1 hm') (hdesk _) h3 ca pl e1 e2).of (script_lapses rfl rfl (nofun)), asserted_script h3, fun T its hh hits hT => ?_⟩
            obtain ⟨hT1, hT2⟩ := hT rfl rfl
            rw [← htypes] at hT1 hT2
            rw [hnodes]
            exact ⟨.script h3 fun its hits => right_update (texts := ts) rfl hT1 (hits _ List.mem_cons_self) fun m hm => hits m (List.mem_append_right _ hm),
              starts_own (hdesk _) (apart hf) hh ⟨hits _ List.mem_cons_self, hT2⟩ (own_names ts).1 (own_names ts).2.1 (own_names ts).2.2⟩
      · have hnodes : (GoogleSql.Tree.Stage.update c u rf rw').nodes raw.name b = if b.present then u else c := by
          simp only [GoogleSql.Tree.Stage.nodes]
          split
          · rename_i hb
            cases rf with
            | none => rfl
            | some r => exact absurd ⟨hb, (hr r rfl).1⟩ hrf
          · rfl
        rw [hnodes]
        cases hb : b.present with
        | true =>
          obtain ⟨s2, cs, ms, h2, h3, -, -, -, -, -, -, hf, -, ca, pl, -⟩ := hu
          refine .inr ⟨_, _, _, _, _, _, _, ms, .script (.update hi hrf hb hj hcr ho ht) h2, ⟨by simp [queryOnly, hi], fun e => absurd (hi.symm.trans e) nofun⟩, rfl, hf, rfl, (by simp only [↓reduceIte]; exact GoogleSql.Tree.nodes_spelled h3 (.inr rfl)), script_added (moved := moved) (updates_scripted hi) (hdesk _) (own := _) rfl (fun _ h => by cases h <;> rfl) (.inl rfl) rfl rfl rfl _ _, fun e1 e2 => (Chosen.carrying (b := b) (.update hi hrf hb hj hcr ho ht) (hdesk _) h3 ca pl e1 e2).of (script_lapses rfl rfl (nofun)), asserted_script h3, fun T its hh hits hT => ?_⟩
          obtain ⟨hT1, hT2⟩ := hT rfl rfl
          rw [← htypes] at hT1 hT2
          simp only [↓reduceIte]
          exact ⟨.script h3 fun its hits => right_update rfl hT1 (hits _ List.mem_cons_self) fun m hm => hits m (List.mem_append_right _ hm),
            starts_own (hdesk _) (apart hf) hh ⟨hits _ List.mem_cons_self, hT2⟩ (own_names _).1 (own_names _).2.1 (own_names _).2.2⟩
        | false =>
          obtain ⟨cs, ms, h2, h3, -, -, -, -, -, -, hf, -, ca, pl, -⟩ := hcr
          refine .inr ⟨_, _, _, _, _, _, _, ms, .script (.create hi hrf hb hj) h2, ⟨by simp [queryOnly, hi], fun e => absurd (hi.symm.trans e) nofun⟩, rfl, hf, rfl, (by simp only [Bool.false_eq_true, ↓reduceIte]; exact GoogleSql.Tree.nodes_spelled h3 (.inr rfl)), script_added (moved := moved) (updates_scripted hi) (hdesk _) (own := _) rfl (fun _ h => by cases h <;> rfl) (.inl rfl) rfl rfl rfl _ _, fun e1 e2 => (Chosen.carrying (b := b) (.create hi hrf hb hj) (hdesk _) h3 ca pl e1 e2).of (script_lapses rfl rfl (nofun)), asserted_script h3, fun T its hh hits _ => ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨.script h3 fun its hits => right_beside rfl rfl fun m hm => hits m (List.mem_append_right _ hm), starts_beside (hdesk _) (apart hf) hh rfl rfl (.inr ⟨mine, rfl⟩)⟩
    | @keeps texts fading c s own u s2 hq hk _ hi hj hcr ho hm hu hfa hw =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := GoogleSql.Tree.Stage.update.inj hS.symm
      have htypes := typed hs hm
      have hnodes : (GoogleSql.Tree.Stage.update c u none none).nodes raw.name b = if b.present then u else c := by
        simp only [GoogleSql.Tree.Stage.nodes]
        split <;> rfl
      rw [hnodes]
      cases hb : b.present with
      | true =>
        have hu' := hu
        obtain ⟨cs, ms, h2, h3, -, -, -, -, -, -, hf, -, ca, pl, -⟩ := hu
        refine .inr ⟨_, _, _, _, _, _, _, ms, .script (.again hk hi hb hj hw hcr ho hu' fun t ht => hfa t (List.mem_append_right _ ht)) h2, ⟨hq, fun _ => hk⟩, rfl, hf, rfl, (by simp only [↓reduceIte]; exact GoogleSql.Tree.nodes_spelled h3 (.inr rfl)), script_added (moved := moved) hq (hdesk _) (own := _) rfl (fun _ h => by cases h <;> rfl) (.inr rfl) rfl rfl rfl _ _, fun e1 e2 => (Chosen.carrying (b := b) (.again hk hi hb hj hw hcr ho hu' fun t ht => hfa t (List.mem_append_right _ ht)) (hdesk _) h3 ca pl e1 e2).of (script_lapses rfl rfl (nofun)), asserted_script h3, fun T its hh hits hT => ?_⟩
        obtain ⟨hT1, hT2⟩ := hT rfl rfl
        rw [← htypes] at hT1 hT2
        simp only [↓reduceIte]
        exact ⟨.script h3 fun its hits => right_update rfl hT1 (hits _ List.mem_cons_self) fun m hm => hits m (List.mem_append_right _ hm),
          starts_own (hdesk _) (apart hf) ⟨hh.beside, hh.vars⟩ ⟨hits _ List.mem_cons_self, hT2⟩ (own_names _).1 (own_names _).2.1 (own_names _).2.2⟩
      | false =>
        have hc' := hcr
        obtain ⟨cs, ms, h2, h3, -, -, -, -, -, -, hf, -, ca, pl, -⟩ := hcr
        refine .inr ⟨_, _, _, _, _, _, _, ms, .script (.first hk hi hb hj hc' (fun t ht => hfa t (List.mem_append_left _ ht)) hw) h2, ⟨hq, fun _ => hk⟩, rfl, hf, rfl, (by simp only [Bool.false_eq_true, ↓reduceIte]; exact GoogleSql.Tree.nodes_spelled h3 (.inr rfl)), script_added (moved := moved) hq (hdesk _) (own := _) rfl (fun _ h => by cases h <;> rfl) (.inr rfl) rfl rfl rfl _ _, fun e1 e2 => (Chosen.carrying (b := b) (.first hk hi hb hj hc' (fun t ht => hfa t (List.mem_append_left _ ht)) hw) (hdesk _) h3 ca pl e1 e2).of (script_lapses rfl rfl (nofun)), asserted_script h3, fun T its hh hits _ => ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨.script h3 fun its hits => right_beside rfl rfl fun m hm => hits m (List.mem_append_right _ hm), starts_beside (hdesk _) (apart hf) ⟨hh.beside, hh.vars⟩ rfl rfl (.inr ⟨mine, rfl⟩)⟩

end

end Flowtract.Translate
