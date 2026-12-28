import Flowtract.GoogleSql.Tree.Say.Defaults
import Flowtract.GoogleSql.Tree.Script.KeysDeclared

/-!
# What a CREATE TABLE leaves for the later statements, beside columns and limits

`Makes` says the columns and the limits of the table that stands afterwards. `Leftover` says the rest from the copy of the statement: the default values, the default rounding mode for columns added later, whether queries need a partition filter, whether the
table has an expiration time, the partitioning and the clustering. A table made from another one with LIKE, COPY or CLONE takes over what the statement does not write. The expiration of partitions is a list of names in the reader (`Scope.fading`); what rows
that go do to a goal is said in `Script/Fading.lean` and `Script/Lossy.lean`. The declared keys are said in `Script/KeysDeclared.lean` (`commands_added`, `commands_taken`, `item_keysLeft`).

Shared with the reader, so that an error there is not noticed here: which text is a rounding mode (`roundingOf`), how a constant is written (`hoursFromNow.literal?`, `constantNull`), the form of a partitioning without the numbers of its columns (`unnumbered`), the
name of the source (`RawTable.source?`), and that a clause is the same at every run (`RawTable.steady`).
-/

namespace Flowtract.GoogleSql.Tree.Change
open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core Flowtract.Proto

/-- 意味: 値 `k` が、FALSE の定数であること。 -/
def IsFalse (k : Kept) : Prop := (hoursFromNow.literal? k.msg >>= (·.get? "bool_value")) = some [.bool false]

/-- 意味: 設定 `os` が、パーティションの列で絞らない問い合わせを断るかどうかについて言うこと。書かれていなければ「なし」。FALSE と書かれているときだけ、断らない。 -/
inductive FilterSaid (os : List RawOption) : Option Bool → Prop
  | unsaid : (∀ o ∈ os, o.2.1 ≠ "require_partition_filter") → FilterSaid os none
  | demands {o} : o ∈ os → o.2.1 = "require_partition_filter" → ¬ IsFalse o.2.2.1 → FilterSaid os (some true)
  | free {o} : o ∈ os → o.2.1 = "require_partition_filter" → (∀ o ∈ os, o.2.1 = "require_partition_filter" → IsFalse o.2.2.1) → FilterSaid os (some false)

/-- 意味: 設定 `os` に、NULL でない `name` があること。 -/
def OptionSet (os : List RawOption) (name : String) : Prop := ∃ o ∈ os, o.2.1 = name ∧ constantNull o.2.2.1.msg = false

/-- 意味: 分割の式かクラスタ化の列の、列の番号を除いた写し。 -/
def clauses (ks : List Kept) : List Kept := ks.map fun k => ⟨unnumbered k.msg⟩

/-- 意味: 文に書かれた句 `ks` があればそれを、無ければ、元のテーブルのもの `old` を使うこと。 -/
def orOld (ks old : List Kept) : List Kept := if ks = [] then old else clauses ks

/-- **What is left for the later statements.**

意味: CREATE TABLE の写し `c` の後に在るテーブル `t` の、既定の値、後から加える列の既定の丸め方、絞り込みの必須化、テーブルの期限、分割とクラスタ化が、文と、元のテーブルの言うとおりであること。`known` は、文の前に見えるテーブル。

* `own` — 元が無ければ、すべて文に書かれたもの。書かれていない既定の値、期限、分割は、無い。
* `taken` — LIKE、COPY、CLONE の元 `x` が見えるなら、文に書かれていないものは、元のものを引き継ぐ。既定の値は、いつも元のもの。
* `unseen` — 元が見えないなら、文に書かれていない設定は無いとし、既定の値も無いとする。元の名前とともに覚え、外で確かめる前提にする。 -/
inductive Leftover (known : String → Option ScopeTable) (c : RawTable) (t : ScopeTable) : Prop
  | own : c.source? = none → t.defaults = (written c).map RawColumn.initial → t.even = roundingOf "default_rounding_mode" c.1.2.1 → (∃ f, FilterSaid c.1.2.1 f ∧ t.filtered = some (f.getD false)) →
      (t.expires = true ↔ OptionSet c.1.2.1 "expiration_timestamp") → t.laid = ((clauses c.2.2.1, clauses c.2.2.2.1), none) → t.steady = c.steady → Leftover known c t
  | taken {source x} : c.source? = some source → known source = some x → t.defaults = x.defaults → t.even = (roundingOf "default_rounding_mode" c.1.2.1).or x.even → (∃ f, FilterSaid c.1.2.1 f ∧ t.filtered = f.or x.filtered) →
      (t.expires = true ↔ OptionSet c.1.2.1 "expiration_timestamp" ∨ x.expires = true) → t.laid.1 = (orOld c.2.2.1 x.laid.1.1, orOld c.2.2.2.1 x.laid.1.2) → (c.2.2.1 = [] ∨ c.2.2.2.1 = [] → t.laid.2 = x.laid.2 ∧ (t.steady = true → x.steady = true)) →
      (t.steady = true → c.steady = true) → Leftover known c t
  | unseen {source} : c.source? = some source → known source = none → (∀ d ∈ t.defaults, d = .none) → t.even = roundingOf "default_rounding_mode" c.1.2.1 → FilterSaid c.1.2.1 t.filtered →
      (t.expires = true ↔ OptionSet c.1.2.1 "expiration_timestamp") → t.laid.1 = (clauses c.2.2.1, clauses c.2.2.2.1) → (c.2.2.1 = [] ∨ c.2.2.2.1 = [] → t.laid.2 = some source) → (t.steady = true → c.steady = true) → Leftover known c t

theorem filter_said (os : List RawOption) : FilterSaid os (filterWritten os) := by
  unfold filterWritten demandsFilter
  split
  · rename_i h
    obtain ⟨o, ho, hn⟩ := List.any_eq_true.1 h
    have hn : o.2.1 = "require_partition_filter" := by simpa using hn
    cases hd : os.any fun x => x.2.1 == "require_partition_filter" && (hoursFromNow.literal? x.2.2.1.msg >>= (·.get? "bool_value")) != some [.bool false] with
    | true =>
      obtain ⟨p, hp, h1⟩ := List.any_eq_true.1 hd
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h1
      exact .demands hp h1.1 h1.2
    | false =>
      refine .free ho hn fun p hp h1 => ?_
      have := List.any_eq_false.1 hd p hp
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, not_and, ne_eq, Classical.not_not] at this
      exact this h1
  · rename_i h
    refine .unsaid fun o ho e => h (List.any_eq_true.2 ⟨o, ho, by simpa using e⟩)

theorem expiry_said (os : List RawOption) : setsExpiry os = true ↔ OptionSet os "expiration_timestamp" := by simp [setsExpiry, OptionSet]

theorem clauses_nil {ks : List Kept} : (clauses ks).isEmpty = true ↔ ks = [] := by simp [clauses]

/-- What the statement writes and what its source had give the partitioning and the clustering. -/
theorem laid_taken {c : RawTable} {t : ScopeTable} (h : c.copies = true) : (c.laidAfter t).1.1 = (orOld c.2.2.1 t.laid.1.1, orOld c.2.2.2.1 t.laid.1.2) ∧
    (c.2.2.1 = [] ∨ c.2.2.2.1 = [] → (c.laidAfter t).1.2 = t.laid.2 ∧ ((c.laidAfter t).2 = true → t.steady = true)) ∧ ((c.laidAfter t).2 = true → c.steady = true) := by
  have e : splitOf c = (clauses c.2.2.1, clauses c.2.2.2.1) := rfl
  unfold RawTable.laidAfter orOld
  simp only [h, e, Bool.true_and]
  split
  · simp only [clauses_nil, Bool.and_eq_true]; exact ⟨trivial, fun _ => ⟨trivial, (·.2)⟩, (·.1)⟩
  · rename_i hn
    simp only [Bool.or_eq_true, clauses_nil, not_or] at hn
    exact ⟨by rw [ite_eq_right hn.1, ite_eq_right hn.2], fun h => absurd h (not_or.2 hn), id⟩

theorem inherited_left {s : Scope} {what name source : String} {cols : List (String × Ty)} {os : List RawOption} {r : ScopeTable × Scope} (h : s.inherited what name source cols os = .ok r) :
    (∀ n ∈ s.fading, n ∈ r.2.fading) ∧ (source ∈ s.fading → (s.table? source).isSome = true → name ∈ r.2.fading) ∧ (match s.table? source with
      | some x => r.1 = { x with name := name, made := true, handed := x.hands }
      | none => r.1 = ⟨name, cols, cols.map fun _ => {}, true, cols.map fun _ => .none, none, none, false, (([], []), some source), true, none, none⟩) := by
  unfold Scope.inherited Scope.relies at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · rename_i t ht
    split at h
    · rw [ht]
      cases h
      dsimp only
      split
      all_goals exact ⟨fun n hn => List.mem_append_left _ hn, fun hs _ => List.mem_append_right _ (by rw [ite_eq_left (List.contains_iff_mem.2 hs)]; exact List.mem_singleton.2 rfl), rfl⟩
    · cases h
  · rename_i ht
    rw [ht]
    split at h
    · cases h
    split at h
    · cases h
    · cases h; exact ⟨fun n hn => hn, fun _ h => (by cases h), rfl⟩

theorem inherited_leftover {s : Scope} {what name source : String} {cols : List (String × Ty)} {c : RawTable} {r : ScopeTable × Scope} (h : s.inherited what name source cols c.1.2.1 = .ok r) (hs : c.source? = some source)
    (hc : c.copies = true) : Leftover s.table? c (r.1.optioned c.1.2.1 (c.laidAfter r.1)) := by
  have h1 := (inherited_left h).2.2
  obtain ⟨e1, e2, e3⟩ := laid_taken (t := r.1) hc
  cases hk : s.table? source with
  | some x =>
    rw [hk] at h1
    dsimp only at h1
    generalize r.1 = t at *
    subst h1
    refine .taken hs hk rfl rfl ⟨_, filter_said _, rfl⟩ ?_ e1 e2 e3
    simp only [ScopeTable.optioned, Bool.or_eq_true, expiry_said]
    exact Or.comm
  | none =>
    rw [hk] at h1
    dsimp only at h1
    generalize r.1 = t at *
    subst h1
    refine .unseen hs hk (fun d hd => ?_) ?_ ?_ ?_ ?_ (fun h => (e2 h).1) e3
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hd; rfl
    · simp [ScopeTable.optioned]
    · simpa [ScopeTable.optioned] using filter_said c.1.2.1
    · simp only [ScopeTable.optioned, Bool.false_or, expiry_said]
    · refine e1.trans ?_
      have : ∀ ks : List Kept, orOld ks [] = clauses ks := fun ks => by unfold orOld; split <;> simp_all [clauses]
      rw [this, this]

/-- 意味: CREATE TABLE の写し `c` の後に見えるもの `s'` が、文の言うとおりであること。`s` は、文の前に見えるもの。

* `kept` — IF NOT EXISTS の文で、前からあるテーブルは、変わらない。
* `new` — そうでなければ、作ったテーブルが、`Leftover` のとおりにある。
* `fades` — 分割の期限を書いたか、分割の期限のある見えるテーブルを元にしたなら、作ったテーブルの行は、いつでも消えうるものとして扱う。 -/
structure Behind (s : Scope) (c : RawTable) (s' : Scope) : Prop where
  kept : ∀ t, c.mode = "CREATE_IF_NOT_EXISTS" → s.table? c.name = some t → s'.table? c.name = some t
  new : ¬ (c.mode = "CREATE_IF_NOT_EXISTS" ∧ (s.table? c.name).isSome = true) → ∃ t, s'.table? c.name = some t ∧ t.made = true ∧ Leftover s.table? c t
  fades : (∃ o ∈ c.1.2.1, o.2.1 = "partition_expiration_days") ∨ (∃ n, c.source? = some n ∧ (s.table? n).isSome = true ∧ n ∈ s.fading) → c.name ∈ s'.fading

theorem began_fades (s : Scope) (n : String) (os : List RawOption) : (∀ x ∈ s.fading, x ∈ (s.began n os).fading) ∧ ((∃ o ∈ os, o.2.1 = "partition_expiration_days") → n ∈ (s.began n os).fading) := by
  have e : (s.began n os).fading = (s.fades n os).fading := by unfold Scope.began; dsimp only; split <;> rfl
  rw [e]
  unfold Scope.fades
  split
  · exact ⟨fun _ h => List.mem_append_left _ h, fun _ => List.mem_append_right _ (List.mem_singleton.2 rfl)⟩
  · rename_i h
    exact ⟨fun _ h => h, fun ⟨o, ho, hn⟩ => absurd (List.any_eq_true.2 ⟨o, ho, by simpa [expiresPartitions] using hn⟩) h⟩

/-- The common end of every way through `Scope.createOf`: `y` is what is seen of the new table and beside it, `w` what is remembered besides. -/
theorem behind_of {s s1 : Scope} {c : RawTable} {m : CreateMode} {y : ScopeTable × Scope} {w : Scope} (hm : createMode c.mode = .ok m) (h1 : s1 = s.began c.name c.1.2.1) (ht : y.2.tables = s1.tables) (hn : y.1.name = c.name) (hmade : y.1.made = true)
    (hf : ∀ n ∈ s1.fading, n ∈ y.2.fading) (hsrc : ∀ n, c.source? = some n → (s.table? n).isSome = true → n ∈ s1.fading → c.name ∈ y.2.fading) (hw : w.fading = y.2.fading)
    (hl : Leftover s.table? c (y.1.optioned c.1.2.1 (c.laidAfter y.1))) :
    Behind s c (if (decide (m = .keep) && (y.2.table? c.name).isSome) = true then y.2 else w.withTable (y.1.optioned c.1.2.1 (c.laidAfter y.1))) := by
  have e : y.2.table? c.name = s.table? c.name := congrArg (List.find? _) (ht.trans (h1 ▸ (Scope.began_scope s c.name c.1.2.1).1))
  have hk : m = .keep ↔ c.mode = "CREATE_IF_NOT_EXISTS" := by
    unfold createMode at hm
    split at hm <;> cases hm <;> simp_all
  have hb := began_fades s c.name c.1.2.1
  rw [← h1] at hb
  have fades : (∃ o ∈ c.1.2.1, o.2.1 = "partition_expiration_days") ∨ (∃ n, c.source? = some n ∧ (s.table? n).isSome = true ∧ n ∈ s.fading) → c.name ∈ y.2.fading := fun h => by
    rcases h with h | ⟨n, h2, h3, h4⟩
    · exact hf _ (hb.2 h)
    · exact hsrc n h2 h3 (hb.1 _ h4)
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq, e] at h
    exact ⟨fun t _ h2 => e.trans h2, fun hno => absurd ⟨hk.1 h.1, h.2⟩ hno, fades⟩
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq, e] at h
    refine ⟨fun t h2 h3 => absurd ⟨hk.2 h2, by rw [h3]; rfl⟩ h, fun _ => ⟨y.1.optioned c.1.2.1 (c.laidAfter y.1), ?_, hmade, hl⟩, fun h => ?_⟩
    · have := table_with w (y.1.optioned c.1.2.1 (c.laidAfter y.1))
      rwa [ScopeTable.optioned_name, hn] at this
    · exact hw.symm ▸ fades h

theorem left_behind {s : Scope} {c : RawTable} : Yields (fun r => Behind s c r.2) (s.createOf c) := by
  obtain ⟨⟨⟨x0, path, scope, mode⟩, options, defs, x3, x1, like, x2⟩, ⟨clone, copy⟩, part, clus, query⟩ := c
  obtain ⟨c, hc⟩ : ∃ c : RawTable, c = (((x0, path, scope, mode), options, defs, x3, x1, like, x2), (clone, copy), part, clus, query) := ⟨_, rfl⟩
  rw [← hc]
  unfold Scope.createOf
  have hname : c.name = pathName path := by rw [hc]; rfl
  have hos : c.1.2.1 = options := by rw [hc]
  have hmo : c.mode = mode := by rw [hc]; rfl
  rw [show c.1 = ((x0, path, scope, mode), options, defs, x3, x1, like, x2) by rw [hc]]
  dsimp only
  rw [← hname, ← hos]
  refine yields_bind fun src hsrc => ?_
  have hl := likeName_written hsrc
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = s.began c.name c.1.2.1 := ⟨_, rfl⟩
  rw [← hs1]
  have htab : ∀ n, s1.table? n = s.table? n := fun n => congrArg (List.find? _) (hs1 ▸ (Scope.began_scope s c.name c.1.2.1).1)
  have hfun : s1.table? = s.table? := funext htab
  refine yields_bind fun temp ht => yields_bind fun mode' hmode => ?_
  rw [← hmo] at hmode
  refine yields_ite (fun _ => yields_bind nofun) fun _ => ?_
  refine yields_ite (fun _ => yields_bind nofun) fun _ => ?_
  refine yields_bind fun _ _ => ?_
  refine yields_bind fun _ _ => ?_
  refine yields_bind fun lims hlims => ?_
  refine yields_ite (fun _ => yields_bind nofun) fun hshape => ?_
  have hw : written c = if src.isSome = true then defs.filter fun d => !Schema.reservedName d.1 else defs := by
    rw [hc]; unfold written; dsimp only; rw [hl]
  have hlike : c.1.2.2.2.2.2.1 = like := by rw [hc]
  split
  · exact yields_bind nofun
  split
  · rename_i source hcl
    refine yields_ite (fun _ => nofun) fun _ => yields_ite (fun _ => nofun) fun _ => ?_
    split
    · rename_i h n a is
      refine yields_ite (fun _ => nofun) fun _ => yields_bind fun y hy => yields_bind fun u _ => yields_ok ?_
      have hso : c.source? = some n := by unfold RawTable.source?; rw [hcl]
      have hco : c.copies = true := by unfold RawTable.copies; cases h1 : c.2.1.1 <;> cases h2 : c.2.1.2 <;> simp_all
      obtain ⟨f1, f2, f3⟩ := inherited_left hy
      refine behind_of hmode hs1 (Scope.inherited_scope hy).1 (inherited_held hy).1 ?_ f1 (fun k hk h4 h5 => ?_) rfl (hfun ▸ inherited_leftover hy hso hco)
      · split at f3 <;> rw [f3]
      · cases hso.symm.trans hk; exact f2 h5 (by rw [htab]; exact h4)
    · nofun
  · rename_i hcl
    refine yields_bind fun y hy => yields_bind fun u _ => ?_
    have after : ∀ w : Scope, w.fading = y.2.fading →
        Behind s c (if (decide (mode' = .keep) && (y.2.table? c.name).isSome) = true then y.2 else w.withTable (y.1.optioned c.1.2.1 (c.laidAfter y.1))) := fun w hwf => by
      split at hy
      · rename_i source _ _
        have hi := refused_else (refused_else hy)
        have hso : c.source? = some source := by unfold RawTable.source?; rw [hcl, hlike]; exact hl
        have hco : c.copies = true := by
          unfold RawTable.copies; rw [hlike]; unfold likeWritten at hl; split at hl
          · rfl
          · cases hl
        obtain ⟨f1, f2, f3⟩ := inherited_left hi
        refine behind_of hmode hs1 (Scope.inherited_scope hi).1 (inherited_held hi).1 ?_ f1 (fun k hk h4 h5 => ?_) hwf (hfun ▸ inherited_leftover hi hso hco)
        · split at f3 <;> rw [f3]
        · cases hso.symm.trans hk; exact f2 h5 (by rw [htab]; exact h4)
      · cases hy
        have hso : c.source? = none := by unfold RawTable.source?; rw [hcl, hlike]; exact hl
        have hco : c.copies = false := by
          have h1 : c.2.1.1 = none ∧ c.2.1.2 = none := by simpa using hcl
          unfold RawTable.copies; rw [hlike, h1.1, h1.2]
          rcases like with _ | ⟨_ | _, _⟩ <;> first | rfl | cases hl
        have hla : ∀ t, c.laidAfter t = ((splitOf c, none), c.steady) := fun t => by unfold RawTable.laidAfter; rw [hco]; rfl
        refine behind_of hmode hs1 rfl rfl rfl (fun _ h => h) (fun n hn => by rw [hso] at hn; cases hn) hwf ?_
        rw [hla]
        refine .own hso (by rw [hw]; rfl) ?_ ⟨_, filter_said _, ?_⟩ ?_ rfl rfl
        · simp [ScopeTable.optioned]
        · simp only [ScopeTable.optioned]; cases filterWritten c.1.2.1 <;> rfl
        · simp only [ScopeTable.optioned, Bool.false_or, expiry_said]
    split
    · exact yields_ok (after _ rfl)
    · refine yields_ite (fun _ => nofun) fun _ => ?_
      refine yields_ite (fun _ => yields_ok (after _ rfl)) fun _ => ?_
      exact yields_ite (fun _ => nofun) fun _ => yields_ite (fun _ => nofun) fun _ => yields_ok (after _ rfl)

/-- 意味: スクリプトが `SET @@time_zone` を使うとき、既定の値のうち、既定のタイムゾーンによりうるものを、分からないものにしたテーブル。使わなければ、もとのまま。 -/
def LaterSeen (t x : ScopeTable) : Prop := x = t ∨ x = { t with defaults := t.defaults.map Default.unzoned }

/-- 題名: CREATE TABLE の後の文に見えるテーブルの、既定の値、分割、クラスタ化、絞り込みの必須化、期限は、文と、元のテーブルの言うとおりである

**例えば、`CREATE TABLE t LIKE u` の後の文は、`t` の列の既定の値と、クラスタ化の列が `u` のものだと知っている。`partition_expiration_days` を書いた文の後では、作ったテーブルの行は、いつでも消えうるものとして扱う。**

列と制限は `item_makes`、宣言したキーは `commands_added` と `item_keysLeft` が述べる。

述べていないこと: 必ず何もしないと分かっている `CREATE TABLE IF NOT EXISTS`（`Scope.idle`）と、前までの実行が残した内容を読むテーブルを最初の実行のために作るもの（`Scope.opens`。`begun_script` が述べる）。後の文が、見えるものを正しく使うこと。

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it`、`ddl` — 文と、その種類
* `m` — 解析器の答え
* `y` — 文のコマンドの並びと、次の文の前に見えるもの
* `c` — 読んだ文の写し
* `vars` — 文が読むスクリプトの変数 -/
theorem item_leaves {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {y : List Command × Scope} {c : RawTable} {vars : List (Col × String)} {ddl}
    (h : it.read env s m = .ok y) (hk : it.kind = .statement ddl) (hraw : it.raw env s m = .ok (.create c, vars)) (hi : s.idle c = false) (ho : s.opens c = false) :
    ∃ s', Behind s c s' ∧ y.2.fading = s'.fading ∧ (∀ t, s'.table? c.name = some t → ∃ x, y.2.table? c.name = some x ∧ LaterSeen t x) := by
  obtain ⟨os, ds, raw, ws, z, p, _, _, _, _, _, -, -, rfl⟩ := read_passed h
  have h1 := p.steps
  unfold Script.Item.steps at h1
  rw [hk] at h1
  dsimp only at h1
  obtain ⟨⟨r', vars'⟩, e, h1⟩ := bind_ok.1 h1
  cases hraw.symm.trans e
  obtain ⟨⟨cs, s'⟩, h3, h1⟩ := bind_ok.1 h1
  obtain ⟨ks, h4, h1⟩ := bind_ok.1 h1
  obtain ⟨hz1, hz2⟩ := Prod.ext_iff.1 (Except.ok.inj h1)
  dsimp only at hz1 hz2
  dsimp only [RawStmt.coded, RawStmt.told, RawStmt.commands] at h3
  rw [hi, ho, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true] at h3
  obtain ⟨x, h5, h6⟩ := map_ok.1 h3
  refine ⟨x.2, left_behind x h5, ?_⟩
  obtain ⟨-, h6⟩ := Prod.ext_iff.1 h6
  dsimp only at h6
  have e1 : z.2.tables = x.2.tables := by rw [← hz2, ← h6]
  have e2 : z.2.fading = x.2.fading := by rw [← hz2, ← h6]
  refine ⟨(show z.2.unzoned.fading = _ by unfold Scope.unzoned; split <;> exact e2), fun t ht => ?_⟩
  have h7 : z.2.table? c.name = some t := (congrArg (List.find? _) e1).trans ht
  show ∃ x, z.2.unzoned.table? c.name = some x ∧ _
  unfold Scope.unzoned
  split
  · exact ⟨t, h7, .inl rfl⟩
  · refine ⟨{ t with defaults := t.defaults.map Default.unzoned }, ?_, .inr rfl⟩
    unfold Scope.table? at h7 ⊢
    rw [List.find?_map]
    exact congrArg (Option.map _) h7

end Flowtract.GoogleSql.Tree.Change
