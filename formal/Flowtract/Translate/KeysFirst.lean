import Flowtract.Translate.Sends
import Flowtract.Translate.KeysHold
import Flowtract.Translate.Losses

/-!
# Flowtract.Translate.KeysFirst — which keys are asked before the first statement, and why no other one has to be

Every statement of a script is followed by a check of the keys its rows can break (`KeysHold`). Between two runs no statement of the node runs, and yet a key can stop to hold:
rows go away by age or by hand, and other nodes, other entries and others outside write the tables a foreign key refers to. **The rule**: a key is asked before the first statement of a node that can read its table, unless
a listed premise covers it that the declarations of the project do not contradict. That premise is one: nobody but the statements of this project adds rows to a table that the node keeps (`GoogleSql.earlierText`). It covers a primary key,
which no loss of rows breaks, and no foreign key, whose parent anybody may change. `step_keys_first` says, for every script of a delivered translation, that whatever has happened to all other tables, every key
that is known of a table which is there holds once the first checks have passed, and that the first checks stand in the delivered statements before any other one.

* `first_kept` is the semantic part.
* `commands_lead` is the place of the checks, and `assert_lossy` that the check which is written there, with the scans that may miss rows (`Script.commands`), permits every outcome that the check has on the rows left.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree (Scope ScopeTable Command Stored Fewer KeyKept CheckMeant Tables Meaning)
open Flowtract.GoogleSql (TableKey)
open Flowtract.Adapter (RawNode)

/-- **What can happen to the tables between the last check of a key and the first statement of the next run.** Of every other table nothing is said: it may change in any way.

意味: テーブルの行が `a` から `b` に変わる間に、起こってよいこと。ノード `n` が書くテーブルのうち、キーが在りえて、プロジェクトのほかの要素が書かないもの（`RawNode.rewritten` に無いもの。`RawNode.Watched` が、その意味を述べる）では、
行が消えるだけである。外部で確認する前提として挙げる（`GoogleSql.earlierText`）。ほかのどのテーブルも、どう変わってもよい。 -/
def Between (n : RawNode) (a b : String → List Stored) : Prop :=
  ∀ w k, (w, k) ∈ n.known → (w = n.name ∨ w ∈ n.beside) → w ∉ n.rewritten → ∃ left : List Stored, left.Sublist (a w) ∧ left.Perm (b w)

/-- 意味: `s` に見えるテーブル `t` の行が、`c` のとき、キー `k` を守ること。指すテーブルの行も、`c` のときのもの。 -/
def KeptIn (s : Scope) (c : String → List Stored) (t : ScopeTable) (k : TableKey) : Prop :=
  KeyKept k (t.cols.map fun x => (x.1, some x.2)) (c t.name) fun p pcols prows => s.columns? p = some pcols ∧ prows = c p

/-- 意味: 確認 `ask` を、行が `c` のテーブルについて行って、通ること。使う等号、NOT、IS NULL は、GoogleSQL の意味を持つ。 -/
def PassesOn (c : String → List Stored) (ask : Command) : Prop :=
  ∃ M T rs, CheckMeant M ∧ (∀ n rows, T n (.ok rows) → rows = c n) ∧ Command.Ev M T ask (.ok rs)

/-- 意味: 最初の文の前に `s` が見えるスクリプトで、確認 `asks` がすべて通れば、行が `b` のとき、次のどのキーも守られていること。

* 在るテーブルの、在るかもしれない外部キー。確認が作れるもの（指すテーブルの列が見えるもの。見えなければ、変換が断る。`hiddenKey?`）
* 在るテーブルの、在るかもしれない主キー。ほかの要素（`others`）が書かないテーブルでは、行が `a` のときに守られていたもの
* 読むだけのテーブルの外部キー `read` で、両方のテーブルが `tables` に在るもの -/
def Restores (tables : List Schema.Table) (others : List String) (read : List (String × TableKey)) (s : Scope) (asks : List Command) (a b : String → List Stored) : Prop :=
  (∀ ask ∈ asks, PassesOn b ask) →
    (∀ t ∈ s.tables, ∀ k ∈ s.mayHave t, (s.keyCheck t k).isSome = true → (k.refers = none → t.name ∉ others → KeptIn s a t k) → KeptIn s b t k) ∧
    ∀ x ∈ read, (∃ v ∈ tables, v.table = x.1) → (∀ r, x.2.refers = some r → ∃ v ∈ tables, v.table = r.1) →
      ∃ cols, s.columns? x.1 = some cols ∧ KeyKept x.2 cols (b x.1) fun p pcols prows => s.columns? p = some pcols ∧ prows = b p

theorem known_key {known : List (String × TableKey)} {t : String} {k : TableKey} (h : k ∈ GoogleSql.Tree.keysOf known true t [] [] []) : (t, k) ∈ known := by
  obtain ⟨x, hx, h⟩ := List.mem_filterMap.1 h
  split at h
  · rename_i hc
    cases h
    simp only [List.contains_nil, Bool.not_false, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨n, k⟩ := x
    cases hc.1; exact hx
  · cases h

/-- What can stand before the first statement is declared by some entry of the project. -/
theorem mayHave_start {n : RawNode} {tables : List Schema.Table} {existing : Option ScopeTable} {t : ScopeTable} {k : TableKey} (h : k ∈ (Scope.start n.name existing (aroundTables n tables)).mayHave t) :
    (t.name, k) ∈ n.known ∨ (t.name, k) ∈ n.anytime := by
  refine (List.mem_append.1 h).imp (fun h => (List.mem_filter.1 (known_key h)).1) fun h => ?_
  obtain ⟨x, hx, h⟩ := List.mem_filterMap.1 h
  split at h
  · rename_i e
    simp only [Bool.and_eq_true, beq_iff_eq] at e
    cases h; exact e.1 ▸ hx
  · cases h

theorem lookup_mem' {β : Type} {k : String} {v : β} : ∀ {l : List (String × β)}, l.lookup k = some v → (k, v) ∈ l
  | (m, u) :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; cases beq_iff_eq.1 e; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem' h)

theorem lost_fewer {lose : Bool} {is : List Nat} {x y : List Stored} (h : ∃ left : List Stored, left.Sublist x ∧ left.Perm y) (hl : lose = true) : Fewer lose is x y := by
  obtain ⟨left, h1, h2⟩ := h
  exact .trans (.sub hl h1) (.perm h2)

theorem columns_seen {n : RawNode} {tables : List Schema.Table} {existing : Option ScopeTable} {t : String} (h : ∃ v ∈ tables, v.table = t) :
    ∃ cols, (Scope.start n.name existing (aroundTables n tables)).columns? t = some cols := by
  obtain ⟨v, hv, rfl⟩ := h
  refine Option.isSome_iff_exists.1 ?_
  unfold Scope.columns?
  rw [Option.isSome_or, Bool.or_eq_true]
  refine .inr ?_
  show (List.lookup v.table (tables.map aroundTables.seenColumns)).isSome = true
  induction tables with
  | nil => cases hv
  | cons u us ih =>
    rw [List.map_cons, show aroundTables.seenColumns u = (u.table, (aroundTables.seenColumns u).2) from rfl, List.lookup_cons]
    split
    · rfl
    · rename_i hne
      rcases List.mem_cons.1 hv with rfl | hv
      · simp at hne
      · exact ih hv

/-- **A key that is not asked was not broken.**

題名: 最初の文の前の確認が通れば、ほかのテーブルがどう変わった後でも、在りうるどのキーも守られている

変数:
* `n` — ノード
* `m` — 期限と、最初に確かめる、読むだけのテーブルのキーのほかは `n` と同じノード。操作の文が期限を設定するとき、それを入れたものと、操作の書くテーブルのキーを除いたもの
* `tables` — 宣言された依存先のテーブル
* `moved` — 更新した後の内容を読むノード
* `existing` — 最初の文の前に在ると分かっている、`n` のテーブル
* `a` — 最後に確かめたときの、テーブルの行
* `b` — 最初の文の前の、テーブルの行 -/
theorem first_kept {n m : RawNode} {tables : List Schema.Table} {moved : List String} {existing : Option ScopeTable} {a b : String → List Stored}
    (h1 : m.name = n.name) (h2 : m.rewritten = n.rewritten) (hknown : ∀ x ∈ n.anytime, x ∈ n.known) (h : Between n a b) :
    Restores tables n.rewritten m.readKeys (.start n.name existing (aroundTables n tables)) ((startOf n moved tables).first m existing) a b := by
  intro hp
  unfold Start.first at hp
  rw [h1, h2] at hp
  refine ⟨fun t ht k hk hq ha => ?_, fun x hx hv hr => ?_⟩
  · by_cases hc : (k.refers.isSome || n.rewritten.contains t.name) = true
    · obtain ⟨ask, hask⟩ := Option.isSome_iff_exists.1 hq
      obtain ⟨M, T, rs, hM, hT, hev⟩ := hp ask (List.mem_append_left _ (List.mem_flatMap.2 ⟨t, ht, List.mem_filterMap.2 ⟨k, List.mem_eraseDups.2 hk, by rw [hc]; exact hask⟩⟩))
      exact GoogleSql.Tree.declared_key_asked hM hask (fun n _ rows hr => hT n rows hr) hev
    · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, List.contains_eq_mem, decide_eq_false_iff_not] at hc
      have e3 : t.name = n.name ∨ t.name ∈ n.beside := by
        rcases List.mem_append.1 ht with hu | hu
        · obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hu)
          exact .inl rfl
        · exact .inr (besideTables_form hu).1
      refine KeyKept.fewer (lose := true) (ha hc.1 hc.2) (lost_fewer (h t.name k ((mayHave_start hk).elim id (hknown _)) e3 hc.2) rfl) fun r hr => ?_
      rw [hc.1] at hr; cases hr
  · obtain ⟨cols, hcols⟩ := columns_seen (n := n) (existing := existing) hv
    refine ⟨cols, hcols, ?_⟩
    have hq : ∃ ask, (Scope.start n.name existing (aroundTables n tables)).checkOf x.1 cols x.2 = some ask := by
      unfold Scope.checkOf
      cases e : x.2.refers with
      | none => exact ⟨_, rfl⟩
      | some r =>
        obtain ⟨pcols, hpc⟩ := columns_seen (n := n) (existing := existing) (hr r e)
        exact ⟨_, by dsimp only; rw [hpc]; rfl⟩
    obtain ⟨ask, hask⟩ := hq
    obtain ⟨M, T, rs, hM, hT, hev⟩ := hp ask (List.mem_append_right _ (List.mem_filterMap.2 ⟨x, List.mem_eraseDups.2 hx, by
      show ((Scope.start n.name existing (aroundTables n tables)).columns? x.1).bind _ = _
      rw [hcols]; exact hask⟩))
    exact GoogleSql.Tree.check_asked hM hask (fun n _ rows hr => hT n rows hr) hev

/-! ## The delivered statements -/

/-- 意味: 期限で行が消えうるテーブルを読む確認として、最初の文の前に置くもの。確認のそれぞれに、消えうる行を書き加え、それぞれの後でも行が消えうるとする（`GoogleSql.Tree.planOf`）。`ws` は、ほかの者も書くテーブル、
`names` は、スクリプトの作るか変えるテーブルのうち、期限 `age` のあるかもしれないもの、`outs` は、文が読むだけのテーブルの消えうる行、`k` は、最初の文の前に分かっていること。 -/
def leading (ws names : List String) (age : String → Schema.Expiry) (outs : List GoogleSql.Tree.Fading) (k : GoogleSql.Tree.Known) (asks : List Command) : List Command :=
  (GoogleSql.Tree.planOf (GoogleSql.Tree.aside ws) names age outs k asks).flatMap GoogleSql.Tree.Frame.written

theorem planOf_asks {ws names : List String} {age : String → Schema.Expiry} {outs : List GoogleSql.Tree.Fading} {cs : List Command} :
    ∀ (asks : List Command) (k : GoogleSql.Tree.Known), ∃ k', GoogleSql.Tree.planOf ws names age outs k (asks ++ cs) = GoogleSql.Tree.planOf ws names age outs k asks ++ GoogleSql.Tree.planOf ws names age outs k' cs
  | [], k => ⟨k, rfl⟩
  | c :: asks, k => by
    obtain ⟨k', h⟩ := planOf_asks asks (k.after ws c)
    exact ⟨k', by rw [List.cons_append, GoogleSql.Tree.planOf, h, GoogleSql.Tree.planOf, List.cons_append]⟩

theorem onCopies_asks {ws : List String} {cs : List Command} : ∀ asks : List Command, (∀ c ∈ asks, ∃ q, c = .assert q) → GoogleSql.Tree.onCopies ws [] (asks ++ cs) = asks ++ GoogleSql.Tree.onCopies ws [] cs
  | [], _ => rfl
  | c :: asks, h => by
    obtain ⟨q, rfl⟩ := h _ List.mem_cons_self
    rw [List.cons_append, GoogleSql.Tree.onCopies, onCopies_asks asks fun c hc => h c (List.mem_cons_of_mem _ hc)]
    simp [Command.isBeside, Command.target?]

theorem first_asserts {s : Start} {n : RawNode} {existing : Option ScopeTable} : ∀ c ∈ s.first n existing, ∃ q, c = .assert q := GoogleSql.Tree.firstChecks_assert

/-- 題名: 期限で行が消えたテーブルについての確認の結果は、どれも、スクリプトに置く、行が欠けていてもよい確認に許される

変数:
* `D` — 解析木の宣言
* `w` — 実行の間に決まる値
* `node` — ノードの名前
* `es` — 行が期限で消えるテーブル
* `T` — 期限で行が消える前の、テーブルの内容
* `T'` — 確認が見つける内容
* `p` — 確認の読むテーブルの名前
* `q` — 確認の問い合わせ
* `res` — 結果 -/
theorem assert_lossy {p : String → Bool} {D : GoogleSql.Tree.Decls} {w : GoogleSql.Core.World} {node : String} {es : List GoogleSql.Tree.Fading} {T T' : Tables} (hD : GoogleSql.Tree.Aging.Free D)
    (hT : GoogleSql.Tree.Found p id es w.env.now T T') {q : GoogleSql.Tree.Stmt} (hq : q.scan.only p = true) {res} (h : Command.Ev (GoogleSql.Tree.meaning D w node) T' (.assert q) res) :
    Command.Ev (GoogleSql.Tree.meaning D w node) T ((Command.assert q).lossy es) res := by
  have key : ∀ {r}, GoogleSql.Tree.Stmt.Ev (GoogleSql.Tree.meaning D w node) T' q r → GoogleSql.Tree.Stmt.Ev (GoogleSql.Tree.meaning D w node) T (q.lossy es) r := fun h => by
    have := GoogleSql.Tree.Stmt.losses_ev hD hT hq h
    rw [GoogleSql.Tree.Readers.stmt_rename_id] at this
    cases es with
    | nil => rwa [show GoogleSql.Tree.losses [] = GoogleSql.Tree.Swap.names id from rfl, GoogleSql.Tree.Readers.stmt_rename_id] at this
    | cons f es => exact this
  cases h with
  | assert h => exact .assert (key h)
  | assertFails h hv => exact .assertFails (key h) hv
  | assertErr h => exact .assertErr (key h)

/-! ## Every script of a delivered translation -/

/-- 意味: 並び `all` の初めに、確認 `asks` のどれもが在り、それより前には、ほかの確認と、期限で行が消えることを書いた DELETE しか無いこと。確認は、行が欠けていてもよい形で置いてある（`GoogleSql.Tree.Command.lossyAll`）。 -/
def Begins (asks all : List Command) : Prop :=
  ∃ pre rest, all = pre ++ rest ∧ (∀ c ∈ pre, (∃ ask ∈ asks, ∃ ess, c = ask.lossyAll ess) ∨ ∃ (t : GoogleSql.Tree.Target) (f : GoogleSql.Tree.Fading), c = t.loseRows f) ∧ ∀ ask ∈ asks, ∃ ess, ask.lossyAll ess ∈ pre

/-- 意味: スクリプト `w` について送る並び `all` が、期限で行が消えることを書いた DELETE のほかには、確認 `w.first` で始まること。どの行が欠けていてもよいかは、`leading` に渡すものが述べる。操作では `operationCommands`、ほかでは `Script.commands` の並びである。その期限は、`w` の文字列を読んだ文が設定するもの（`Scope.fading`）と、宣言されたものである。 -/
def Leads (desk : String → Desk) (ages tables : List Schema.Table) (raw : RawNode) (w : Script) (all : List Command) : Prop :=
  ∃ (s : Scope) (cs : List Command), Jobs (desk w.path) 0 w.before w.texts cs s ∧
    ((let t := desk w.path
      all = w.commands t s cs ∧ ∃ rest, all = (GoogleSql.Tree.addedFirst (w.names t (w.all s cs)) (w.age t) (w.table t (w.all s cs))).map (fun x => x.1.loseRows x.2) ++
        (leading (w.loose t (w.all s cs)) (w.names t (w.all s cs)) (w.age t) (expiringCopies (w.loose t (w.all s cs)) t.tables) (.first (w.table t (w.all s cs)) (w.start.has.lookup ·)) w.first ++ rest)) ∨
    raw.kind = .operation ∧ all = operationCommands ages raw tables s.fading (w.all s cs) ∧
      ∃ rest, all = leading [] (operationNames ages raw s.fading (w.all s cs)) (operationAge ages raw s.fading) (expiring tables) ⟨fun _ => none, fun _ => false, fun _ => none⟩ w.first ++ rest)

/-- 意味: スクリプト `w` について送る並び `all` は、確認の並び `w.first` で始まり（`Begins`、`Leads`）、テーブルの行が
`Between` のとおりに変わる限り、確認が通れば、最初の文の前に在りうるどのキーも守られていること（`Restores`）。操作では、その文が書くか消すテーブルにかかわる、読むだけのテーブルのキーを除く（`untouched`）。自分のテーブルの期限を、宣言より弱く見ることはない。 -/
def AskedFirst (desk : String → Desk) (ages tables : List Schema.Table) (raw : RawNode) (w : Script) (all : List Command) : Prop :=
  (∀ c ∈ w.first, ∃ q, c = .assert q) ∧ (w.expires.loses = false → raw.expires.loses = false) ∧
  Begins w.first all ∧ Leads desk ages tables raw w all ∧
  ∀ cs s, Jobs (desk w.path) 0 w.before w.texts cs s →
    ∀ a b, Between raw a b → Restores tables raw.rewritten (if raw.kind = .operation then untouched cs raw.readKeys else raw.readKeys) w.before w.first a b

theorem commands_lead {w : Script} (h : ∀ c ∈ w.first, ∃ q, c = .assert q) (t : Desk) (s : Scope) (cs : List Command) :
    ∃ rest, w.commands t s cs = (GoogleSql.Tree.addedFirst (w.names t (w.all s cs)) (w.age t) (w.table t (w.all s cs))).map (fun x => x.1.loseRows x.2) ++
    (leading (w.loose t (w.all s cs)) (w.names t (w.all s cs)) (w.age t) (expiringCopies (w.loose t (w.all s cs)) t.tables) (.first (w.table t (w.all s cs)) (w.start.has.lookup ·)) w.first ++ rest) :=
  by
    obtain ⟨k, e⟩ := planOf_asks (ws := GoogleSql.Tree.aside (w.loose t (w.all s cs))) (names := w.names t (w.all s cs)) (age := w.age t) (outs := expiringCopies (w.loose t (w.all s cs)) t.tables)
      (cs := GoogleSql.Tree.onCopies (w.loose t (w.all s cs)) [] (cs ++ s.lastChecks w.late)) w.first (.first (w.table t (w.all s cs)) (w.start.has.lookup ·))
    have e1 : GoogleSql.Tree.onCopies (w.loose t (w.all s cs)) [] (w.all s cs) = w.first ++ GoogleSql.Tree.onCopies (w.loose t (w.all s cs)) [] (cs ++ s.lastChecks w.late) := onCopies_asks _ h
    exact ⟨_, by rw [Script.commands]; rw [GoogleSql.Tree.plannedOf, e1, e, List.flatMap_append]; rfl⟩

theorem operation_lead {ages : List Schema.Table} {raw : RawNode} {tables : List Schema.Table} {fading : List String} {w : Script} (s : Scope) (cs : List Command) :
    ∃ rest, operationCommands ages raw tables fading (w.all s cs) =
      leading [] (operationNames ages raw fading (w.all s cs)) (operationAge ages raw fading) (expiring tables) ⟨fun _ => none, fun _ => false, fun _ => none⟩ w.first ++ rest := by
  obtain ⟨k, e⟩ := planOf_asks (ws := []) (names := operationNames ages raw fading (w.all s cs)) (age := operationAge ages raw fading) (outs := expiring tables) (cs := cs ++ s.lastChecks w.late) w.first
    ⟨fun _ => none, fun _ => false, fun _ => none⟩
  exact ⟨_, by rw [operationCommands, operationFrames, show GoogleSql.Tree.planOf [] _ _ _ _ (w.all s cs) = _ from e, List.flatMap_append]; rfl⟩

/-- Nothing but the checks and the rows that can go stands in the part that `leading` writes. -/
theorem leading_only {ws names : List String} {age : String → Schema.Expiry} {outs : List GoogleSql.Tree.Fading} : ∀ {asks : List Command} {k : GoogleSql.Tree.Known},
    (∀ c ∈ leading ws names age outs k asks, (∃ ask ∈ asks, ∃ ess, c = ask.lossyAll ess) ∨ ∃ (t : GoogleSql.Tree.Target) (f : GoogleSql.Tree.Fading), c = t.loseRows f) ∧
      ∀ ask ∈ asks, ∃ ess, ask.lossyAll ess ∈ leading ws names age outs k asks
  | [], _ => ⟨nofun, nofun⟩
  | a :: asks, k => by
    obtain ⟨h1, h2⟩ := leading_only (ws := ws) (names := names) (age := age) (outs := outs) (asks := asks) (k := k.after (GoogleSql.Tree.aside ws) a)
    refine ⟨fun c hc => ?_, fun ask ha => ?_⟩
    · rcases List.mem_append.1 hc with hc | hc
      · rcases List.mem_cons.1 hc with rfl | hc
        · exact .inl ⟨a, .head _, _, rfl⟩
        · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hc
          exact .inr ⟨_, _, rfl⟩
      · exact (h1 c hc).imp (fun ⟨b, hb, h⟩ => ⟨b, .tail _ hb, h⟩) id
    · rcases List.mem_cons.1 ha with rfl | ha
      · exact ⟨_, List.mem_append_left _ (.head _)⟩
      · exact (h2 ask ha).imp fun _ h => List.mem_append_right _ h

theorem Leads.begins {desk : String → Desk} {ages tables : List Schema.Table} {raw : RawNode} {w : Script} {all : List Command} (h : Leads desk ages tables raw w all) : Begins w.first all := by
  obtain ⟨s, cs, -, ⟨-, rest, e⟩ | ⟨-, -, rest, e⟩⟩ := h
  · refine ⟨_, rest, e.trans (List.append_assoc ..).symm, fun c hc => ?_, fun ask ha => (leading_only.2 ask ha).imp fun _ h => List.mem_append_right _ h⟩
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hc
      exact .inr ⟨_, _, rfl⟩
    · exact leading_only.1 c hc
  · exact ⟨_, rest, e, leading_only.1, leading_only.2⟩

theorem faded_loses {fading : List String} {n : RawNode} (h : (fadingNode fading n).expires.loses = false) : n.expires.loses = false := by
  unfold fadingNode fadingExpiry at h
  dsimp only at h
  split at h
  · cases h
  · exact h

/-- 題名: ノードのどのスクリプトも、確認が通れば、最初の文の前に在りうるどのキーも行が守るように、ほかの文より先に確認を置く

変数:
* `raw` — ノード
* `tables` — 宣言された依存先のテーブル
* `moved` — 更新した後の内容を読むノード
* `ages` — 期限つきで宣言されたテーブル
* `b` — 場合。テーブルが在るかどうかと、全件更新かどうか
* `w` — その場合のスクリプト
* `all` — それについて送る文の並び -/
theorem ran_first {desk : String → Desk} {raw : RawNode} (hk : ∀ x ∈ raw.anytime, x ∈ raw.known) {ages tables : List Schema.Table} {moved : List String} {b : GoogleSql.Core.Branch} {w : Script} {all : List Command}
    (h : Ran desk ages tables moved raw b w all) : AskedFirst desk ages tables raw w all := by
  have fewer : ∀ {l l' : List (String × TableKey)} {v : Scope} {asks a b}, (∀ x ∈ l', x ∈ l) → Restores tables raw.rewritten l v asks a b → Restores tables raw.rewritten l' v asks a b :=
    fun hs h hp => ⟨(h hp).1, fun x hx => (h hp).2 x (hs x hx)⟩
  have some : ∀ {cs : List Command} {v : Scope} {asks a b}, Restores tables raw.rewritten raw.readKeys v asks a b →
      Restores tables raw.rewritten (if raw.kind = .operation then untouched cs raw.readKeys else raw.readKeys) v asks a b := fun h => by
    split
    · exact fewer (fun _ hx => (List.mem_filter.1 hx).1) h
    · exact h
  cases h with
  | @operation texts cs s ws h1 _ _ hj =>
    have hl : Leads desk ages tables raw (operationScript raw (startOf raw moved tables) ws texts cs) (operationCommands ages raw tables s.fading ((operationScript raw (startOf raw moved tables) ws texts cs).all s cs)) :=
      ⟨s, cs, hj, .inr ⟨h1, rfl, operation_lead s cs⟩⟩
    refine ⟨first_asserts, id, hl.begins, hl, fun cs' s' hj' _ _ hab => ?_⟩
    obtain ⟨rfl, -⟩ := hj.unique hj'
    rw [ite_eq_left h1]
    exact first_kept (m := operationReads raw cs) rfl rfl hk hab
  | @script _ cs s h hj =>
    have hl : (∀ c ∈ w.first, ∃ q, c = .assert q) → Leads desk ages tables raw w (w.commands (desk w.path) s cs) := fun h => ⟨s, cs, hj, .inl ⟨rfl, commands_lead h _ s cs⟩⟩
    cases h with
    | table | create | update | refresh | fresh | rebuild => exact ⟨first_asserts, id, (hl first_asserts).begins, hl first_asserts, fun _ _ _ _ _ hab => some (first_kept rfl rfl hk hab)⟩
    | first | again => exact ⟨first_asserts, faded_loses, (hl first_asserts).begins, hl first_asserts, fun _ _ _ _ _ hab => some (first_kept rfl rfl hk hab)⟩

/-- **Every key that can be there is asked before the first statement, unless a listed premise covers it.**

題名: 渡された変換のどのスクリプトも、どの操作も、ほかの文より先に、在りうるどの外部キーと、ほかの要素が書くテーブルの主キーも確かめる

前の実行の後に、ほかのどのテーブルがどう変わっても（期限で行が消える、ほかのノード、プロジェクトのほかの要素や外の誰かが書く）、確認が通れば、最初の文の前にそのキーは守られている。
ほかの要素が書かないテーブルの主キーは、確かめない。前の実行の最後に守られていて（`step_keys`）、その後に行が消えるだけなら、守られている。

前提とするもの（`Between`）: ノードが書くテーブルで、プロジェクトの文字列から見てほかの要素が書かないもの（`RawNode.Watched`）には、実行と実行の間に、ほかの誰も行を加えず、変えないこと。外部で確認する前提として挙げる（`GoogleSql.earlierText`）。

除くもの: 操作が自分で書くか消すテーブルにかかわる、読むだけのテーブルのキー（`untouched`）。そのテーブルの前の内容を読む操作は、変換が断る（`operated`）。書いた後のキーは、文の後で確かめる。

述べていないこと: 知っているキー（`RawNode.known`）が、宣言されたキーのすべてであること（`Adapter.declaredKeys`）。指すテーブルの列が見えない外部キー（変換が断る。`hiddenKey?`）。確認に結果が必ずあること。
確認の後で、次の文が読む前に期限で消える行。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_keys_first {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ rep ds cs, i.reading.report = some rep ∧ Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ contractsOf sha i = .ok cs ∧
      ∀ raw ∈ rep.reading.extraction.content.nodes, raw.Watched rep.reading.writers ∧ ∀ ages tables moved b w all,
        Ran (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) ages tables moved raw b w all → AskedFirst (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) ages tables raw w all := by
  obtain ⟨hd, rep, hr, -, -, -⟩ := step_closure h
  obtain ⟨inv, rep', -, -, hr', hrec, -⟩ := Adapter.read_delivered _ ((Adapter.read_exit_zero_iff _).2 hd)
  cases hr.symm.trans hr'
  obtain ⟨rep', ds, cs, h1, h2, h3, -⟩ := step_passes h
  cases hr.symm.trans h1
  exact ⟨rep, ds, cs, hr, h2, h3, fun raw hraw => ⟨Adapter.watched_entries hrec hraw, fun _ _ _ _ _ _ hc => ran_first (Adapter.known_entries hrec hraw) hc⟩⟩

end Flowtract.Translate
