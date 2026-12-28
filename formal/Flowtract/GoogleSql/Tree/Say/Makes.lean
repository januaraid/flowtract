import Flowtract.GoogleSql.Tree.Say.ItemDoes
import Flowtract.GoogleSql.Tree.Script.Replace

/-!
# What CREATE TABLE, DROP TABLE and ASSERT do

`Makes` says it from the copy of the statement (`RawStmt`), beside `Does` for the statements that change rows: which name the table has, which columns, from which column of the query each of them gets its values, that a statement without a
query makes an empty table, and that `COPY` and `CLONE` read every column of their source. It is written from the comments of `ResolvedCreateStatement`, `ResolvedCreateTableStmtBase`, `ResolvedCreateTableAsSelectStmtBase` ("The
`<output_column_list>` matches 1:1 with the `<column_definition_list>`"), `ResolvedDropStmt` and `ResolvedAssertStmt` in the source of the analyzer.

* `created`: the commands the reader makes of a CREATE TABLE are those, after the removal of a temporary table of the same name that ended with an earlier job.
* `makes_unique`: there are no other ones.
* `item_makes`: so it is for an item of a script; beside them the item only computes default values and checks declared keys.

Shared with the reader, and not stated a second time: the reading of the lengths, precisions and rounding modes a column declares (`columnLimit`, `roundingOf`) and how a value is fitted to them (`Limit.rounded`). What the statement leaves
behind for the next one (default values, partitions, keys, expiry: the `Scope`) is not stated here.
-/

namespace Flowtract.GoogleSql.Tree.Change
open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core Flowtract.Proto

/-- 意味: CREATE TABLE の書き方。`CREATE TABLE`、`CREATE OR REPLACE TABLE`、`CREATE TABLE IF NOT EXISTS` のどれか。 -/
inductive ModeSaid (w : String) : CreateMode → Prop
  | new : w = "CREATE_DEFAULT" → ModeSaid w .new
  | replace : w = "CREATE_OR_REPLACE" → ModeSaid w .replace
  | keep : w = "CREATE_IF_NOT_EXISTS" → ModeSaid w .keep

/-- 意味: 作るのが一時テーブルかどうか。 -/
inductive TempSaid (w : String) : Bool → Prop
  | temp : w = "CREATE_TEMP" → TempSaid w true
  | stays : w = "CREATE_DEFAULT_SCOPE" → TempSaid w false

/-- 意味: 文が宣言する列。LIKE の文では、元のテーブルの擬似列を除く。 -/
def written (c : RawTable) : List RawColumn := if (likeWritten c.1.2.2.2.2.2.1).isSome then c.1.2.2.1.filter fun d => !Schema.reservedName d.1 else c.1.2.2.1

/-- 意味: 新しいテーブルの列 `cs` が、文の宣言する列と、名前も型も順序も同じであること。 -/
def Columns (c : RawTable) (cs : List Col) : Prop := Each (fun (d : RawColumn) (x : Col) => x = d.2.2.2.2.1 ∧ x.name = d.1 ∧ x.type = d.2.1) (written c) cs

/-- 意味: 新しいテーブルの列の、NOT NULL、長さ、桁数。LIKE の文では、元のテーブルについて分かっているもの（`known`）で、分かっていなければ無いものとする。 -/
def LimitsSaid (known : String → Option (List Limit)) (c : RawTable) (ls : List Limit) : Prop :=
  match likeWritten c.1.2.2.2.2.2.1 with
  | some source => ls = (known source).getD ((written c).map fun _ => {})
  | none => Each (fun d l => columnLimit (roundingOf "default_rounding_mode" c.1.2.1) d = .ok l) (written c) ls

/-- **What the statement does.** `label`: the name of the column of the question an ASSERT asks; no result shows it.

意味: CREATE TABLE、DROP TABLE、ASSERT の写しが、コマンドの並びのとおりのことをすること。`known` は、LIKE の元のテーブルの、列の制限。`label` は、ASSERT の確かめる値に付ける名前で、結果には現れない。 -/
inductive Makes (known : String → Option (List Limit)) (label : String) : RawStmt → List Command → Prop
  | empty {c m p cs} : ModeSaid c.mode m → TempSaid c.1.1.2.2.1 p → Columns c cs → c.2.1.1.or c.2.1.2 = none → c.2.2.2.2 = none → Makes known label (.create c) [.empty c.name m p cs]
  | rows {c m p cs ls out u q} : ModeSaid c.mode m → TempSaid c.1.1.2.2.1 p → Columns c cs → c.2.1.1.or c.2.1.2 = none → c.2.2.2.2 = some (out, u, q) →
      out.map (·.2.type) = cs.map (·.type) → LimitsSaid known c ls → (∀ l ∈ ls, l = {}) → Makes known label (.create c) [.create c.name m p ⟨(cs.map (·.name)).zip (out.map (·.2)), q, false⟩]
  | fitted {c m p cs ls out u q} : ModeSaid c.mode m → TempSaid c.1.1.2.2.1 p → Columns c cs → c.2.1.1.or c.2.1.2 = none → c.2.2.2.2 = some (out, u, q) →
      out.map (·.2.type) = cs.map (·.type) → LimitsSaid known c ls → ¬ (∀ l ∈ ls, l = {}) → m ≠ .keep →
      Makes known label (.create c) [.empty c.name m p cs, .dml ⟨c.name, cs, ls⟩ (.insert [(q, (out.zip ls).map fun o => o.2.rounded o.1.2.type (.col o.1.2 false))])]
  | copy {c m h n a is} : ModeSaid c.mode m → c.2.1.1.or c.2.1.2 = some (.table h n a is) → is = List.range h.all.length →
      Makes known label (.create c) [.create c.name m false ⟨(h.all.filter fun x => !Schema.reservedName x.name).map fun x => (x.name, x), .table h n copyAlias is, false⟩]
  | drop {quiet path u} : Makes known label (.drop "TABLE" quiet path u) [.drop (pathName path) (quiet = some true)]
  | assert {e d} : Makes known label (.assert e d) [.assert ⟨[(label, ⟨0, "$query", label, e.type⟩)], .project ⟨[⟨0, "$query", label, e.type⟩], false, []⟩ [(⟨0, "$query", label, e.type⟩, e)] (.singleRow ⟨[], false, []⟩), false⟩]

/-- 意味: スコープの知る、テーブルの列の制限。 -/
def limitsKnown (s : Scope) (n : String) : Option (List Limit) := (s.table? n).map (·.limits)

theorem modeSaid {w : String} {m : CreateMode} (h : createMode w = .ok m) : ModeSaid w m := by
  unfold createMode at h; split at h <;> first | (cases h; done) | (cases h; constructor; rfl)

theorem tempSaid {w : String} {p : Bool} (h : createTemp w = .ok p) : TempSaid w p := by
  unfold createTemp at h; split at h <;> first | (cases h; done) | (cases h; constructor; rfl)

theorem modeSaid_only {w : String} {m m' : CreateMode} (h : ModeSaid w m) (h' : ModeSaid w m') : m = m' := by
  cases h <;> cases h' <;> first | rfl | (subst_vars; simp_all)

theorem tempSaid_only {w : String} {p p' : Bool} (h : TempSaid w p) (h' : TempSaid w p') : p = p' := by
  cases h <;> cases h' <;> first | rfl | (subst_vars; simp_all)

theorem columns_only {c : RawTable} {a b : List Col} (h : Columns c a) (h' : Columns c b) : a = b := each_only (fun _ _ _ _ x y => x.1.trans y.1.symm) h h'

theorem limitsSaid_only {k : String → Option (List Limit)} {c : RawTable} {a b : List Limit} (h : LimitsSaid k c a) (h' : LimitsSaid k c b) : a = b := by
  unfold LimitsSaid at h h'
  split at h
  · rename_i e; rw [e] at h'; exact h.trans h'.symm
  · rename_i e; rw [e] at h'; exact each_only (fun _ _ _ _ x y => Except.ok.inj (x.symm.trans y)) h h'

/-- 題名: 文 1 つのすることは、1 つだけである

変数:
* `known` — LIKE の元のテーブルの、列の制限
* `label` — ASSERT の確かめる値に付ける名前
* `r` — 文の写し
* `a`、`b` — 文のすること -/
theorem makes_unique {known : String → Option (List Limit)} {label : String} {r : RawStmt} {a b : List Command} (h : Makes known label r a) (h' : Makes known label r b) : a = b := by
  cases h with
  | empty h1 h2 h3 h4 h5 =>
    cases h' with
    | empty g1 g2 g3 => rw [modeSaid_only h1 g1, tempSaid_only h2 g2, columns_only h3 g3]
    | rows _ _ _ _ g5 | fitted _ _ _ _ g5 => cases h5.symm.trans g5
    | copy _ g2 => cases h4.symm.trans g2
  | rows h1 h2 h3 h4 h5 _ h7 h8 =>
    cases h' with
    | empty _ _ _ _ g5 => cases h5.symm.trans g5
    | rows g1 g2 g3 _ g5 => cases h5.symm.trans g5; rw [modeSaid_only h1 g1, tempSaid_only h2 g2, columns_only h3 g3]
    | fitted _ _ _ _ _ _ g7 g8 => exact absurd (limitsSaid_only h7 g7 ▸ h8) g8
    | copy _ g2 => cases h4.symm.trans g2
  | fitted h1 h2 h3 h4 h5 _ h7 h8 =>
    cases h' with
    | empty _ _ _ _ g5 => cases h5.symm.trans g5
    | rows _ _ _ _ _ _ g7 g8 => exact absurd (limitsSaid_only h7 g7 ▸ g8) h8
    | fitted g1 g2 g3 _ g5 _ g7 => cases h5.symm.trans g5; rw [modeSaid_only h1 g1, tempSaid_only h2 g2, columns_only h3 g3, limitsSaid_only h7 g7]
    | copy _ g2 => cases h4.symm.trans g2
  | copy h1 h2 =>
    cases h' with
    | empty _ _ _ g4 | rows _ _ _ g4 | fitted _ _ _ g4 => cases g4.symm.trans h2
    | copy g1 g2 => cases h2.symm.trans g2; rw [modeSaid_only h1 g1]
  | drop => cases h'; rfl
  | assert => cases h'; rfl

/-- 意味: 前のジョブとともに終わった、同じ名前の一時テーブルを除くコマンド。無ければ、空。 -/
def cleared (s : Scope) (name : String) : List Command := if s.ended.contains name then [.drop name true] else []

theorem inherited_limits {s : Scope} {what name source : String} {cols : List (String × Ty)} {os : List RawOption} {r : ScopeTable × Scope}
    (h : s.inherited what name source cols os = .ok r) : r.1.limits = (limitsKnown s source).getD (cols.map fun _ => {}) := by
  unfold Scope.inherited at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · rename_i t ht
    split at h
    · cases h; unfold limitsKnown; rw [ht]; rfl
    · cases h
  · rename_i ht
    split at h
    · cases h
    split at h
    · cases h
    · cases h; unfold limitsKnown; rw [ht]; rfl

theorem created {s : Scope} {c : RawTable} {label : String} : Yields (fun r => ∃ cs, r.1 = cleared s c.name ++ cs ∧ Makes (limitsKnown s) label (.create c) cs) (s.createOf c) := by
  obtain ⟨⟨⟨x0, path, scope, mode⟩, options, defs, x3, x1, like, x2⟩, ⟨clone, copy⟩, part, clus, query⟩ := c
  unfold Scope.createOf
  dsimp only
  generalize RawTable.laidAfter _ = laid
  generalize RawTable.splitAfter _ = split
  refine yields_bind fun src hsrc => ?_
  have hl := likeName_written hsrc
  have h1 := (Scope.began_scope s (pathName path) options).1
  generalize s.began (pathName path) options = s1 at *
  refine yields_bind fun temp ht => yields_bind fun mode' hmode => ?_
  refine yields_ite (fun _ => yields_bind nofun) fun hn => ?_
  refine yields_ite (fun _ => yields_bind nofun) fun _ => ?_
  refine yields_bind fun _ hr => ?_
  clear hr
  refine yields_bind fun lims hlims => ?_
  refine yields_ite (fun _ => yields_bind nofun) fun hshape => ?_
  have hw : written (((x0, path, scope, mode), options, defs, x3, x1, like, x2), (clone, copy), part, clus, query) = if src.isSome = true then defs.filter fun d => !Schema.reservedName d.1 else defs := by
    unfold written; dsimp only; rw [hl]
  generalize (if src.isSome = true then defs.filter fun d => !Schema.reservedName d.1 else defs) = ds at *
  have hc : Columns (((x0, path, scope, mode), options, defs, x3, x1, like, x2), (clone, copy), part, clus, query) (ds.map fun d => d.2.2.2.2.1) := by
    unfold Columns; rw [hw]
    have := Classical.not_not.1 hshape
    clear hw hlims hshape
    induction ds with
    | nil => trivial
    | cons d ds ih =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at this
      exact ⟨⟨rfl, this.1.1.symm, this.1.2.symm⟩, ih this.2⟩
  split
  · exact yields_bind nofun
  split
  · rename_i source hcl
    refine yields_ite (fun _ => nofun) fun htemp => yields_ite (fun _ => nofun) fun _ => ?_
    split
    · refine yields_ite (fun _ => nofun) fun his => yields_bind fun y _ => yields_bind fun u _ => yields_ok ⟨_, rfl, ?_⟩
      have : temp = false := by simpa using htemp
      subst this
      exact .copy (modeSaid hmode) hcl (Classical.not_not.1 his)
    · nofun
  · rename_i hcl
    refine yields_bind fun y hy => yields_bind fun u _ => ?_
    have hlim : LimitsSaid (limitsKnown s) (((x0, path, scope, mode), options, defs, x3, x1, like, x2), (clone, copy), part, clus, query) y.1.limits := by
      unfold LimitsSaid; rw [hw]; dsimp only; rw [hl]
      split at hy
      · rename_i source
        have := inherited_limits (refused_else (refused_else hy))
        dsimp only
        rw [this, List.map_map]
        unfold limitsKnown
        rw [show s1.table? source = s.table? source from congrArg (List.find? _) h1]
        rfl
      · cases hy; exact mapV_each hlims
    split
    · exact yields_ok ⟨_, rfl, .empty (modeSaid hmode) (tempSaid ht) hc hcl rfl⟩
    · rename_i out u q
      refine yields_ite (fun _ => nofun) fun ho => ?_
      refine yields_ite (fun hl => yields_ok ⟨_, rfl, ?_⟩) fun hl => ?_
      · exact .rows (modeSaid hmode) (tempSaid ht) hc hcl rfl (Classical.not_not.1 ho) hlim (by simpa using hl)
      · refine yields_ite (fun _ => nofun) fun hk => yields_ite (fun _ => nofun) fun _ => yields_ok ⟨_, rfl, ?_⟩
        exact .fitted (modeSaid hmode) (tempSaid ht) hc hcl rfl (Classical.not_not.1 ho) hlim (by simpa using hl) hk

/-- 意味: 何も書かず、作らず、消さないコマンド。確かめるもの（ASSERT）と、結果を誰も読まない問い合わせ。 -/
def Asks : Command → Prop
  | .assert _ | .query .. => True
  | _ => False

/-- 意味: CREATE TABLE、DROP TABLE、ASSERT の写しであること。前から在るテーブルを作る `CREATE TABLE IF NOT EXISTS` で、必ず何もしないと分かっているものは除く。 -/
def Making (s : Scope) : RawStmt → Prop
  | .create c => s.idle c = false
  | .drop .. | .assert .. => True
  | _ => False

theorem checks_asks {s : Scope} {r : RawStmt} {cs : List Command} (h : r.checks s = .ok cs) : ∀ c ∈ cs, Asks c := by
  unfold RawStmt.checks at h
  obtain ⟨ds, _, h⟩ := bind_ok.1 h
  obtain ⟨css, h1, h⟩ := bind_ok.1 h
  cases h
  intro c hc
  obtain ⟨l, hl, hc⟩ := List.mem_flatten.1 hc
  obtain ⟨d, _, hd⟩ := mapV_from h1 l hl
  unfold checkDefault at hd
  split at hd
  · cases hd; cases hc
  · cases hd
  · dsimp only at hd
    split at hd
    · cases hd
    split at hd
    · cases hd
    split at hd
    · cases hd; cases hc
    split at hd
    · cases hd; cases List.mem_singleton.1 hc; trivial
    · cases hd

theorem commands_make {s s' : Scope} {place : Option String} {vars : List (Col × String)} {own : Bool} {r : RawStmt} {cs : List Command} (hr : Making s r)
    (h : (r.told own).commands s place vars = .ok (cs, s')) : ∃ label before made, cs = before ++ made ∧ (∀ c ∈ before, ∃ n, c = .drop n true ∧ n ∈ s.ended) ∧ Makes (limitsKnown s) label r made := by
  have clear : ∀ n, ∀ c ∈ cleared s n, ∃ n, c = .drop n true ∧ n ∈ s.ended := by
    intro n c hc
    unfold cleared at hc
    split at hc
    · rename_i he; exact ⟨n, List.mem_singleton.1 hc, by simpa using he⟩
    · cases hc
  cases r with
  | create c =>
    dsimp only [RawStmt.told, RawStmt.commands] at h
    rw [show s.idle c = false from hr] at h
    obtain ⟨x, h1, h2⟩ := map_ok.1 h
    obtain ⟨made, h3, h4⟩ := created (label := "") x h1
    exact ⟨"", _, made, (Prod.ext_iff.1 h2).1.symm.trans h3, clear _, h4⟩
  | drop object quiet path u =>
    dsimp only [RawStmt.told, RawStmt.commands] at h
    split at h
    · cases h
    rename_i ho
    cases Classical.not_not.1 ho
    split at h
    · cases h
    cases h
    refine ⟨"", _, _, rfl, clear _, ?_⟩
    have : quiet.getD false = decide (quiet = some true) := by rcases quiet with _ | _ | _ <;> rfl
    rw [this]
    exact .drop
  | assert e d => cases h; exact ⟨_, [], _, rfl, fun _ h => by (cases h), .assert⟩
  | _ => cases hr

/-- 題名: CREATE TABLE、DROP TABLE、ASSERT の文は、解析器の答えの言うとおりのことを、ちょうど 1 度する

**例えば、`CREATE TABLE t (a INT64, b STRING) AS SELECT x, y FROM u` は、問い合わせの 1 番目の列の値を `a` に、2 番目の列の値を `b` に入れる。**

Beside it the item only removes a temporary table of the same name that ended with an earlier job, computes default values (which can fail) and checks declared keys.

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it`、`ddl` — 文と、その種類
* `m` — 解析器の答え
* `y` — 文のコマンドの並びと、次の文の前に見えるもの
* `r` — 読んだ文の写し
* `vars` — 文が読むスクリプトの変数 -/
theorem item_makes {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {y : List Command × Scope} {r : RawStmt} {vars : List (Col × String)} {ddl}
    (h : it.read env s m = .ok y) (hk : it.kind = .statement ddl) (hraw : it.raw env s m = .ok (r, vars)) (hr : Making s r) :
    ∃ tried before made asked label, y.1 = (tried ++ before ++ made ++ asked).map (fun c => (gates s it).foldr .gated c) ∧
      (∀ c ∈ tried, Asks c) ∧ (∀ c ∈ before, ∃ n, c = .drop n true ∧ n ∈ s.ended) ∧ (∀ c ∈ asked, Asks c) ∧
      Makes (limitsKnown s) label r made ∧ ∀ other, Makes (limitsKnown s) label r other → other = made := by
  obtain ⟨os, ds, raw, ws, z, p, _, _, _, _, _, -, -, rfl⟩ := read_passed h
  have h1 := p.steps
  have h2 := p.behind
  unfold Script.Item.steps at h1
  rw [hk] at h1
  dsimp only at h1
  obtain ⟨⟨r', vars'⟩, e, h1⟩ := bind_ok.1 h1
  cases hraw.symm.trans e
  obtain ⟨⟨cs, s'⟩, h3, h1⟩ := bind_ok.1 h1
  obtain ⟨ks, h4, h1⟩ := bind_ok.1 h1
  have hz1 := (Prod.ext_iff.1 (Except.ok.inj h1)).1
  dsimp only at hz1
  have same : r.coded env s.target = r := by cases r <;> first | rfl | cases hr
  rw [same] at h3 h4
  obtain ⟨label, before, made, rfl, hb, hm⟩ := commands_make hr h3
  refine ⟨ks, before, made, s.keyChecks s' (before ++ made), label, ?_, checks_asks h4, hb, fun c hc => by obtain ⟨q, rfl⟩ := keyChecks_asks hc; trivial, hm, fun _ ho => makes_unique ho hm⟩
  unfold Script.Item.behind at h2
  rw [← hz1] at h2
  cases hg : it.gate with
  | none =>
    rw [hg] at h2
    rw [show gates s it = [] by unfold gates; rw [hg]; rfl]
    rw [← Except.ok.inj h2]
    simp [Function.comp_def, Original.command]
  | some n =>
    rw [hg] at h2
    dsimp only at h2
    split at h2
    · cases h2
    · rename_i v hv
      split at h2
      · cases h2
      · split at h2
        · cases h2
        · rw [hk] at h2
          rw [show gates s it = [v.table] by unfold gates; rw [hg, Option.bind_some, hv]; rfl]
          rw [← Except.ok.inj h2]
          simp [Function.comp_def, Original.command, Original.under]

end Flowtract.GoogleSql.Tree.Change
