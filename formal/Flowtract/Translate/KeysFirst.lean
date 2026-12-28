import Flowtract.Translate.Sends
import Flowtract.Translate.KeysHold
import Flowtract.Translate.Losses

/-!
# Flowtract.Translate.KeysFirst — which keys are asked before the first statement, and why no other one has to be

Every statement of a script is followed by a check of the keys its rows can break (`KeysHold`). Between two runs no statement of the node runs, and yet a key can stop to hold:
rows go away by age, and other nodes and other entries write the tables a foreign key refers to. `Between` says what can happen to the tables in that time, from the declarations alone.
`step_keys_first` says, for every script of a delivered translation, that whatever has happened, every key that is known of a table which is there holds again once the first checks have passed,
and that the first checks stand in the delivered statements before any other one.

* `first_kept` is the semantic part: a key that is not asked was not broken.
* `checks_lead` is the place of the checks, and `assert_lossy` that the check which is written there, with the scans that may miss rows (`Script.commands`), permits every outcome that the check has on the rows left.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree (Scope ScopeTable Command Stored Fewer KeyKept CheckMeant Tables Meaning)
open Flowtract.GoogleSql (TableKey)
open Flowtract.Adapter (RawNode)

/-- **What can happen to the tables between the last check of a key and the first statement of the next run.**

意味: テーブルの行が `a` から `b` に変わる間に、起こってよいこと。`n` は、ノード、`tables` は、宣言された依存先、`nodes` は、プロジェクトのノード、`e` は、`n` のテーブルの期限。

* `own`、`ownStays` — `n` のテーブルでは、行が消えるだけである。期限が無ければ、行は変わらない
* `beside`、`besideStays` — `n` の文が書くほかのテーブルで、ほかの要素が書かないもの（`RawNode.shared` に無いもの。`RawNode.Looked` が、その意味を述べる）では、行が消えるだけである。宣言に期限が無ければ、行は変わらない
* `outside` — `n` の書かないテーブルで、プロジェクトのどのノードも作らないものでは、行は変わらない。外部で確認する前提である（`GoogleSql.earlierText`）

ほかのノードが作るテーブルと、ほかの要素も書くテーブルについては、何も言わない。どう変わってもよい。 -/
structure Between (nodes : List RawNode) (tables : List Schema.Table) (n : RawNode) (e : Schema.Expiry) (a b : String → List Stored) : Prop where
  own : ∃ left : List Stored, left.Sublist (a n.name) ∧ left.Perm (b n.name)
  ownStays : e.loses = false → (a n.name).Perm (b n.name)
  beside : ∀ w ∈ n.beside, w ∉ n.shared → ∃ left : List Stored, left.Sublist (a w) ∧ left.Perm (b w)
  besideStays : ∀ t ∈ tables, t.table ∈ n.beside → t.table ∉ n.shared → t.expires.loses = false → (a t.table).Perm (b t.table)
  outside : ∀ p, p ≠ n.name → p ∉ n.beside → (∀ m ∈ nodes, m.sentFor = none → m.name ≠ p) → (a p).Perm (b p)

/-- 意味: `s` に見えるテーブル `t` の行が、`c` のとき、キー `k` を守ること。指すテーブルの行も、`c` のときのもの。 -/
def KeptIn (s : Scope) (c : String → List Stored) (t : ScopeTable) (k : TableKey) : Prop :=
  KeyKept k (t.cols.map fun x => (x.1, some x.2)) (c t.name) fun p pcols prows => s.columns? p = some pcols ∧ prows = c p

/-- 意味: 確認 `ask` を、行が `c` のテーブルについて行って、通ること。使う等号、NOT、IS NULL は、GoogleSQL の意味を持つ。 -/
def PassesOn (c : String → List Stored) (ask : Command) : Prop :=
  ∃ M T rs, CheckMeant M ∧ (∀ n rows, T n (.ok rows) → rows = c n) ∧ Command.Ev M T ask (.ok rs)

/-- 意味: 最初の文の前に `s` が見えるスクリプトで、行が `a` のときに守られていたキーは、`b` のときも、確認 `asks` がすべて通れば、守られていること。除くのは、ほかの要素も書くテーブルのキー
（書いた要素が、その後に確かめる）と、指すテーブルの列が見えず、確認が作れない外部キーである。 -/
def Restores (shared : List String) (s : Scope) (asks : List Command) (a b : String → List Stored) : Prop :=
  ∀ t ∈ s.tables, t.name ∉ shared → ∀ k ∈ GoogleSql.Tree.keysOf s.known true t.name [] [] s.keys, (s.keyCheck t k).isSome = true → KeptIn s a t k →
    (∀ ask ∈ asks, PassesOn b ask) → KeptIn s b t k

theorem known_key {known : List (String × TableKey)} {t : String} {k : TableKey} (h : k ∈ GoogleSql.Tree.keysOf known true t [] [] []) : (t, k) ∈ known := by
  obtain ⟨x, hx, h⟩ := List.mem_filterMap.1 h
  split at h
  · rename_i hc
    cases h
    simp only [List.contains_nil, Bool.not_false, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨n, k⟩ := x
    cases hc.1; exact hx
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

/-- **A key that is not asked was not broken.**

題名: 最初の文の前の確認が通れば、前に守られていたどのキーも、期限で行が消え、ほかのノードがテーブルを変えた後でも、守られている

変数:
* `nodes` — プロジェクトのノード
* `n` — ノード
* `m` — 期限のほかは `n` と同じノード。操作の文が期限を設定するとき、それを入れたもの
* `tables` — 宣言された依存先のテーブル
* `moved` — 更新した後の内容を読むノード
* `existing` — 最初の文の前に在ると分かっている、`n` のテーブル
* `a` — 最後に確かめたときの、テーブルの行
* `b` — 最初の文の前の、テーブルの行 -/
theorem first_kept {nodes : List RawNode} {n m : RawNode} {tables : List Schema.Table} {moved : List String} {existing : Option ScopeTable} {a b : String → List Stored}
    (hn : n.Refills nodes) (hm : m.name = n.name) (hd : ∀ t ∈ tables, t.table ∈ n.declaredDeps) (h : Between nodes tables n m.expires a b) :
    Restores n.shared (.start n.name existing (aroundTables n tables)) ((startOf n moved tables).first m existing) a b := by
  intro t ht hs k hk hq ha hp
  -- the tables that are seen before the first statement
  have e3 : ∀ u ∈ (Scope.start n.name existing (aroundTables n tables)).tables, u.name = n.name ∨ (u.name ∈ n.beside ∧ ∃ v ∈ tables, v.table = u.name) := by
    intro u hu
    rcases List.mem_append.1 hu with hu | hu
    · obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hu)
      exact .inl rfl
    · refine .inr ⟨(besideTables_form hu).1, ?_⟩
      obtain ⟨v, hv, hw⟩ := List.mem_filterMap.1 hu
      refine ⟨v, (List.mem_filter.1 hv).1, ?_⟩
      unfold writable? at hw
      split at hw <;> cases hw
      rfl
  by_cases hc : k.refers.any (((startOf n moved tables).changed ++ if m.expires.loses then [m.name] else []).contains ·.1) = true
  · -- the key is asked
    obtain ⟨ask, hask⟩ := Option.isSome_iff_exists.1 hq
    obtain ⟨M, T, rs, hM, hT, hev⟩ := hp ask (by
      unfold Start.first
      rw [hm] at hc ⊢
      exact List.mem_flatMap.2 ⟨t, ht, List.mem_filterMap.2 ⟨k, List.mem_eraseDups.2 hk, by rw [hc]; exact hask⟩⟩)
    exact GoogleSql.Tree.declared_key_asked hM hask (fun n _ rows hr => hT n rows hr) hev
  · -- it is not, and the rows of the table it refers to are what they were
    refine KeyKept.fewer (lose := true) ha ?_ fun r hr pcols hcols => ?_
    · rcases e3 t ht with e | ⟨e, -⟩
      · rw [e]; exact lost_fewer h.own rfl
      · exact lost_fewer (h.beside _ e hs) rfl
    · have hc : ¬ r.1 ∈ (startOf n moved tables).changed ++ if m.expires.loses then [m.name] else [] := by simpa [hr] using hc
      simp only [startOf, List.mem_append, not_or] at hc
      obtain ⟨⟨⟨c1, c2⟩, -⟩, c3⟩ := hc
      refine .perm ?_
      by_cases hown : r.1 = n.name
      · rw [hown]
        refine h.ownStays (Bool.eq_false_iff.2 fun he => c3 ?_)
        rw [he, hm, hown]; exact List.mem_singleton.2 rfl
      -- a table that is seen and is not its own is a declared dependency
      have hv : ∃ v ∈ tables, v.table = r.1 := by
        unfold Scope.columns? at hcols
        rcases Option.or_eq_some_iff.1 hcols with h1 | ⟨-, h1⟩
        · obtain ⟨u, hu, -⟩ := Option.map_eq_some_iff.1 h1
          have hn : u.name = r.1 := by simpa using List.find?_some hu
          rcases e3 u (List.mem_of_find?_eq_some hu) with e | ⟨-, v, h2, h3⟩
          · exact absurd (hn.symm.trans e) hown
          · exact ⟨v, h2, h3.trans hn⟩
        · obtain ⟨v, h2, h3⟩ := List.mem_map.1 (lookup_mem' h1)
          exact ⟨v, h2, congrArg Prod.fst h3⟩
      obtain ⟨v, hv, e⟩ := hv
      by_cases hb : r.1 ∈ n.beside
      · have hx : ¬ (v.expires.loses = true ∨ r.1 ∈ n.shared) := fun hx => c2 (List.mem_map.2 ⟨v, List.mem_filter.2 ⟨hv, by simp [e, hb, hx]⟩, e⟩)
        have := h.besideStays v hv (e ▸ hb) (e ▸ fun h => hx (.inr h)) (Bool.eq_false_iff.2 fun h => hx (.inl h))
        rwa [e] at this
      · refine h.outside _ hown hb fun u hu hsent he => c1 ?_
        have hkn : (t.name, k) ∈ n.known := (List.mem_filter.1 (known_key hk)).1
        exact hn _ hkn r.1 r.2 hr (e ▸ hd v hv) ⟨u, hu, hsent, he⟩

/-! ## The delivered statements -/

/-- 意味: 期限で行が消えうるテーブルを読む確認として、最初の文の前に置くもの。`es` は、行が消えうるテーブル。確認のそれぞれの後でも、`n` の行は消えうる。 -/
def leading (es : List GoogleSql.Tree.Fading) (e : Schema.Expiry) (now : Option GoogleSql.Tree.Target) (asks : List Command) : List Command :=
  asks.flatMap fun c => c.lossy ((now.bind (GoogleSql.Tree.Target.fading e)).toList ++ es) :: GoogleSql.Tree.lossNow e now

theorem withLoss_asks {es : List GoogleSql.Tree.Fading} {e : Schema.Expiry} {n : String} {now : Option GoogleSql.Tree.Target} {cs : List Command} :
    ∀ asks : List Command, (∀ c ∈ asks, ∃ q, c = .assert q) → GoogleSql.Tree.withLoss es e n now (asks ++ cs) = leading es e now asks ++ GoogleSql.Tree.withLoss es e n now cs
  | [], _ => rfl
  | c :: asks, h => by
    obtain ⟨q, rfl⟩ := h _ List.mem_cons_self
    rw [List.cons_append, GoogleSql.Tree.withLoss, show Command.leaves n now (.assert q) = now from rfl, withLoss_asks asks fun c hc => h c (List.mem_cons_of_mem _ hc)]
    simp [leading, Command.isBeside]

theorem onCopies_asks {ws : List String} {cs : List Command} : ∀ asks : List Command, (∀ c ∈ asks, ∃ q, c = .assert q) → GoogleSql.Tree.onCopies ws [] (asks ++ cs) = asks ++ GoogleSql.Tree.onCopies ws [] cs
  | [], _ => rfl
  | c :: asks, h => by
    obtain ⟨q, rfl⟩ := h _ List.mem_cons_self
    rw [List.cons_append, GoogleSql.Tree.onCopies, onCopies_asks asks fun c hc => h c (List.mem_cons_of_mem _ hc)]
    simp [Command.isBeside, Command.target?]

theorem first_asserts {s : Start} {n : RawNode} {existing : Option ScopeTable} : ∀ c ∈ s.first n existing, ∃ q, c = .assert q := by
  intro c hc
  obtain ⟨t, -, hc⟩ := List.mem_flatMap.1 hc
  obtain ⟨k, -, hc⟩ := List.mem_filterMap.1 hc
  exact GoogleSql.Tree.keyCheck_assert (Option.ite_none_right_eq_some.1 hc).2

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

/-- 意味: スクリプト `w` の、どの文の並び `cs` を読んでも、文の並び（`Script.commands`）は、期限で行が消えることを書いた DELETE のほかには、ASSERT の並び `asks` で始まり、行が `a` から `b` に
`Between` のとおりに変わる限り、最初の文の前に在るテーブルの、`a` のときに守られていたキーは、`asks` がすべて通れば、`b` のときも守られていること（`Restores`）。`asks` は、行が欠けていてもよい
形で置いてある（`leading`）。自分のテーブルの期限を、宣言より弱く見ることはない。 -/
def AskedFirst (nodes : List RawNode) (tables : List Schema.Table) (raw : RawNode) (w : Script) : Prop :=
  (∀ c ∈ w.first, ∃ q, c = .assert q) ∧ (w.expires.loses = false → raw.expires.loses = false) ∧
  (∀ (t : Desk) (s : Scope) (cs : List Command), ∃ rest, w.commands t s cs = GoogleSql.Tree.lossNow w.expires w.there ++ (leading (expiringCopies w.shared t.tables) w.expires w.there w.first ++ rest)) ∧
  ∀ a b, Between nodes tables raw w.expires a b → Restores raw.shared w.before w.first a b

theorem commands_lead {w : Script} (h : ∀ c ∈ w.first, ∃ q, c = .assert q) (t : Desk) (s : Scope) (cs : List Command) :
    ∃ rest, w.commands t s cs = GoogleSql.Tree.lossNow w.expires w.there ++ (leading (expiringCopies w.shared t.tables) w.expires w.there w.first ++ rest) :=
  ⟨_, by rw [Script.commands, onCopies_asks _ h, withLoss_asks _ h]⟩

theorem faded_loses {fading : List String} {n : RawNode} (h : (fadingNode fading n).expires.loses = false) : n.expires.loses = false := by
  unfold fadingNode fadingExpiry at h
  dsimp only at h
  split at h
  · cases h
  · exact h

/-- 題名: ノードのどのスクリプトも、最初の文の前に、実行と実行の間に破られうるどのキーも確かめる

変数:
* `nodes` — プロジェクトのノード
* `raw` — ノード
* `tables` — 宣言された依存先のテーブル
* `moved` — 更新した後の内容を読むノード
* `b` — 場合。テーブルが在るかどうかと、全件更新かどうか
* `w` — その場合のスクリプト -/
theorem chosen_first {desk : String → Desk} {nodes : List RawNode} {raw : RawNode} {tables : List Schema.Table} {moved : List String} {b : GoogleSql.Core.Branch} {w : Script}
    (hn : raw.Refills nodes) (hd : ∀ t ∈ tables, t.table ∈ raw.declaredDeps) (h : Chosen desk tables moved raw b w) : AskedFirst nodes tables raw w := by
  cases h with
  | table | create | update | refresh => exact ⟨first_asserts, id, commands_lead first_asserts, fun _ _ => first_kept hn rfl hd⟩
  | first | again => exact ⟨first_asserts, faded_loses, commands_lead first_asserts, fun _ _ => first_kept hn rfl hd⟩

/-- **Every key that can be broken between two runs is asked before the first statement.**

題名: 渡された変換のどのノードのどのスクリプトも、ほかの文より先に、前の実行の後に破られうるどのキーも確かめる

前の実行の最後に守られていたキー（`step_keys`）が、その後に期限で行が消え、ほかのノードやほかの要素がテーブルを変えても、確認が通れば、最初の文の前に守られている。

前提とするもの（`Between.outside`）: プロジェクトのどのノードも作らず、このノードも書かないテーブルでは、キーの指す行が変わらないこと。外部で確認する前提として挙げる（`GoogleSql.earlierText`）。

述べていないこと: 知っているキーが、宣言されたキーのすべてであること（`Adapter.declaredKeys`）。ほかの要素も書くテーブルのキー。指すテーブルの列が見えない外部キー。確認に結果が必ずあること。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_keys_first {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ rep ds cs, i.reading.report = some rep ∧ Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ contractsOf sha i = .ok cs ∧
      ∀ raw ∈ rep.reading.extraction.content.nodes, ∀ tables moved, (∀ t ∈ tables, t.table ∈ raw.declaredDeps) → ∀ b w,
        Chosen (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) tables moved raw b w → AskedFirst rep.reading.extraction.content.nodes tables raw w := by
  obtain ⟨hd, rep, hr, -, -, -⟩ := step_closure h
  obtain ⟨inv, rep', -, -, hr', hrec, -⟩ := Adapter.read_delivered _ ((Adapter.read_exit_zero_iff _).2 hd)
  cases hr.symm.trans hr'
  obtain ⟨rep', ds, cs, h1, h2, h3, -⟩ := step_passes h
  cases hr.symm.trans h1
  exact ⟨rep, ds, cs, hr, h2, h3, fun raw hraw _ _ ht _ _ hc => chosen_first (Adapter.refilled_entries hrec hraw) ht hc⟩

end Flowtract.Translate
