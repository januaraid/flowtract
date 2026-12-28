import Flowtract.GoogleSql.Tree.Say.ItemDoes
import Flowtract.GoogleSql.Tree.Script.Replace
import Flowtract.GoogleSql.Tree.Script.Rename

/-!
# What CREATE TABLE, DROP TABLE and ASSERT do

`Makes` says it from the copy of the statement (`RawStmt`), beside `Does` for the statements that change rows: which name the table has, which columns, from which column of the query each of them gets its values, that a statement without a
query makes an empty table, and that `COPY` and `CLONE` read every column of their source. It is written from the comments of `ResolvedCreateStatement`, `ResolvedCreateTableStmtBase`, `ResolvedCreateTableAsSelectStmtBase` ("The
`<output_column_list>` matches 1:1 with the `<column_definition_list>`"), `ResolvedDropStmt` and `ResolvedAssertStmt` in the source of the analyzer.

It says too what the table is that stands afterwards: its columns, and which of them has which limit (NOT NULL, length, digits). The later statements of the script see this table (`created`), so a limit that is lost on the way from the
declaration to an INSERT is noticed: `Does` takes the limits from what is seen (`OfTable.limits`).

* `created`: the commands the reader makes of a CREATE TABLE are those, and what the next statement sees is that table.
* `makes_unique`: there are no other ones.
* `item_makes`: so it is for an item of a script; beside them the item only computes default values and checks declared keys.

Shared with the reader, so that an error there is not noticed here: the reading of one written length, precision or rounding mode (`columnLimit`, `roundingOf`), how a value is fitted to it (`Limit.rounded`), how the parts of a name become one
name (`pathName`), the name of the source of LIKE in the copy (`likeWritten`), which names are pseudo columns (`Schema.reservedName`), which tables a query reads (`Scan.only`). What else the statement leaves behind for the next one (default
values, partitions, clustering, expiry) is said in `Say/Stands.lean`, keys in `Script/KeysDeclared.lean`; that `columnLimit` reads the marks of a column as they are written, in `Say/Limits.lean`.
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

/-- 意味: テーブルの列の名前と型、列ごとの制限（NOT NULL、長さ、桁数と丸め方）。どちらも宣言の順。 -/
structure Held where
  cols : List (String × Ty)
  limits : List Limit

/-- 意味: LIKE、COPY、CLONE の元のテーブル `source` の、`n` 個の列の制限。元について分かっているもの（`known`）で、分かっていなければ無いものとする。無いことは、外で確かめる前提である。 -/
def takenLimits (known : String → Option Held) (source : String) (n : Nat) : List Limit := ((known source).map (·.limits)).getD (List.replicate n {})

/-- 意味: 新しいテーブルの列の、NOT NULL、長さ、桁数。列に書かれたもの。LIKE の文では、元のテーブルのもの（`takenLimits`）。 -/
def LimitsSaid (known : String → Option Held) (c : RawTable) (ls : List Limit) : Prop :=
  match likeWritten c.1.2.2.2.2.2.1 with
  | some source => ls = takenLimits known source (written c).length
  | none => Each (fun d l => columnLimit (roundingOf "default_rounding_mode" c.1.2.1) d = .ok l) (written c) ls

/-- "IF NOT EXISTS: If any table exists with the same name, the CREATE statement has no effect."

意味: 書き方が `m` の、`name` を作る文の後に在るテーブル。新しい列と制限 `new` を持つ。ただし、IF NOT EXISTS の文で、もう在ると分かっているなら、それまでのもの（`known`）のままである。 -/
def standing (known : String → Option Held) (m : CreateMode) (name : String) (new : Held) : Held := match m, known name with
  | .keep, some old => old
  | _, _ => new

/-- **What the statement does.** `label`: the name of the column of the question an ASSERT asks; no result shows it. A query that reads the table it replaces is not split into an empty table and its rows: it would find the table empty.

意味: CREATE TABLE、DROP TABLE、ASSERT の写しが、コマンドの並びのとおりのことをし、作るなら、その後に在るテーブルの列と制限が、最後のもののとおりであること。`known` は、文の前に見えるテーブルの、列と制限。`label` は、ASSERT の確かめる値に付ける名前で、結果には現れない。 -/
inductive Makes (known : String → Option Held) (label : String) : RawStmt → List Command → Option Held → Prop
  | empty {c m p cs ls} : ModeSaid c.mode m → TempSaid c.1.1.2.2.1 p → Columns c cs → c.2.1.1.or c.2.1.2 = none → c.2.2.2.2 = none → LimitsSaid known c ls →
      Makes known label (.create c) [.empty c.name m p cs] (some (standing known m c.name ⟨cs.map fun x => (x.name, x.type), ls⟩))
  | rows {c m p cs ls out u q} : ModeSaid c.mode m → TempSaid c.1.1.2.2.1 p → Columns c cs → c.2.1.1.or c.2.1.2 = none → c.2.2.2.2 = some (out, u, q) →
      out.map (·.2.type) = cs.map (·.type) → LimitsSaid known c ls → (∀ l ∈ ls, l = {}) →
      Makes known label (.create c) [.create c.name m p ⟨(cs.map (·.name)).zip (out.map (·.2)), q, false⟩] (some (standing known m c.name ⟨cs.map fun x => (x.name, x.type), ls⟩))
  | fitted {c m p cs ls out u q} : ModeSaid c.mode m → TempSaid c.1.1.2.2.1 p → Columns c cs → c.2.1.1.or c.2.1.2 = none → c.2.2.2.2 = some (out, u, q) →
      out.map (·.2.type) = cs.map (·.type) → LimitsSaid known c ls → ¬ (∀ l ∈ ls, l = {}) → m ≠ .keep → q.only (· != c.name) = true →
      Makes known label (.create c) [.empty c.name m p cs, .dml ⟨c.name, cs, ls⟩ (.insert [(q, (out.zip ls).map fun o => o.2.rounded o.1.2.type (.col o.1.2 false))])]
        (some (standing known m c.name ⟨cs.map fun x => (x.name, x.type), ls⟩))
  | copy {c m h n a is cs} : ModeSaid c.mode m → TempSaid c.1.1.2.2.1 false → c.2.1.1.or c.2.1.2 = some (.table h n a is) → is = List.range h.all.length → cs = h.all.filter (fun x => !Schema.reservedName x.name) →
      Makes known label (.create c) [.create c.name m false ⟨cs.map fun x => (x.name, x), .table h n copyAlias is, false⟩]
        (some (standing known m c.name ⟨cs.map fun x => (x.name, x.type), takenLimits known n cs.length⟩))
  | drop {quiet path u} : Makes known label (.drop "TABLE" quiet path u) [.drop (pathName path) (quiet = some true)] none
  | assert {e d} : Makes known label (.assert e d) [.assert ⟨[(label, ⟨0, "$query", label, e.type⟩)], .project ⟨[⟨0, "$query", label, e.type⟩], false, []⟩ [(⟨0, "$query", label, e.type⟩, e)] (.singleRow ⟨[], false, []⟩), false⟩] none

/-- 意味: 文の前に見えるテーブルの、列と制限。 -/
def heldBy (s : Scope) (n : String) : Option Held := (s.table? n).map fun t => ⟨t.cols, t.limits⟩

theorem modeSaid {w : String} {m : CreateMode} (h : createMode w = .ok m) : ModeSaid w m := by
  unfold createMode at h; split at h <;> first | (cases h; done) | (cases h; constructor; rfl)

theorem tempSaid {w : String} {p : Bool} (h : createTemp w = .ok p) : TempSaid w p := by
  unfold createTemp at h; split at h <;> first | (cases h; done) | (cases h; constructor; rfl)

theorem modeSaid_only {w : String} {m m' : CreateMode} (h : ModeSaid w m) (h' : ModeSaid w m') : m = m' := by
  cases h <;> cases h' <;> first | rfl | (subst_vars; simp_all)

theorem tempSaid_only {w : String} {p p' : Bool} (h : TempSaid w p) (h' : TempSaid w p') : p = p' := by
  cases h <;> cases h' <;> first | rfl | (subst_vars; simp_all)

theorem columns_only {c : RawTable} {a b : List Col} (h : Columns c a) (h' : Columns c b) : a = b := each_only (fun _ _ _ _ x y => x.1.trans y.1.symm) h h'

theorem limitsSaid_only {k : String → Option Held} {c : RawTable} {a b : List Limit} (h : LimitsSaid k c a) (h' : LimitsSaid k c b) : a = b := by
  unfold LimitsSaid at h h'
  split at h
  · rename_i e; rw [e] at h'; exact h.trans h'.symm
  · rename_i e; rw [e] at h'; exact each_only (fun _ _ _ _ x y => Except.ok.inj (x.symm.trans y)) h h'

/-- 題名: 文 1 つのすることは、1 つだけである

変数:
* `known` — 文の前に見えるテーブルの、列と制限
* `label` — ASSERT の確かめる値に付ける名前
* `r` — 文の写し
* `a`、`b` — 文のすること
* `x`、`y` — 文の後に在るテーブルの、列と制限 -/
theorem makes_unique {known : String → Option Held} {label : String} {r : RawStmt} {a b : List Command} {x y : Option Held} (h : Makes known label r a x) (h' : Makes known label r b y) : a = b ∧ x = y := by
  cases h with
  | empty h1 h2 h3 h4 h5 h6 =>
    cases h' with
    | empty g1 g2 g3 _ _ g6 => rw [modeSaid_only h1 g1, tempSaid_only h2 g2, columns_only h3 g3, limitsSaid_only h6 g6]; exact ⟨rfl, rfl⟩
    | rows _ _ _ _ g5 | fitted _ _ _ _ g5 => cases h5.symm.trans g5
    | copy _ _ g2 => cases h4.symm.trans g2
  | rows h1 h2 h3 h4 h5 _ h7 h8 =>
    cases h' with
    | empty _ _ _ _ g5 => cases h5.symm.trans g5
    | rows g1 g2 g3 _ g5 _ g7 => cases h5.symm.trans g5; rw [modeSaid_only h1 g1, tempSaid_only h2 g2, columns_only h3 g3, limitsSaid_only h7 g7]; exact ⟨rfl, rfl⟩
    | fitted _ _ _ _ _ _ g7 g8 => exact absurd (limitsSaid_only h7 g7 ▸ h8) g8
    | copy _ _ g2 => cases h4.symm.trans g2
  | fitted h1 h2 h3 h4 h5 _ h7 h8 =>
    cases h' with
    | empty _ _ _ _ g5 => cases h5.symm.trans g5
    | rows _ _ _ _ _ _ g7 g8 => exact absurd (limitsSaid_only h7 g7 ▸ g8) h8
    | fitted g1 g2 g3 _ g5 _ g7 => cases h5.symm.trans g5; rw [modeSaid_only h1 g1, tempSaid_only h2 g2, columns_only h3 g3, limitsSaid_only h7 g7]; exact ⟨rfl, rfl⟩
    | copy _ _ g2 => cases h4.symm.trans g2
  | copy h1 _ h2 _ h3 =>
    cases h' with
    | empty _ _ _ g4 | rows _ _ _ g4 | fitted _ _ _ g4 => cases g4.symm.trans h2
    | copy g1 _ g2 _ g3 => cases h2.symm.trans g2; subst h3 g3; rw [modeSaid_only h1 g1]; exact ⟨rfl, rfl⟩
  | drop => cases h'; exact ⟨rfl, rfl⟩
  | assert => cases h'; exact ⟨rfl, rfl⟩

/-- What a statement that takes over the columns of `source` finds: the columns it was asked for, and the limits of the source. -/
theorem inherited_held {s : Scope} {what name source : String} {cols : List (String × Ty)} {os : List RawOption} {r : ScopeTable × Scope}
    (h : s.inherited what name source cols os = .ok r) : r.1.name = name ∧ r.1.cols = cols ∧ r.1.limits = takenLimits (heldBy s) source cols.length := by
  unfold Scope.inherited at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · rename_i t ht
    split at h
    · rename_i hc
      cases h; unfold takenLimits heldBy; rw [ht]; exact ⟨rfl, hc, rfl⟩
    · cases h
  · rename_i ht
    split at h
    · cases h
    split at h
    · cases h
    · cases h; unfold takenLimits heldBy; rw [ht]; exact ⟨rfl, rfl, List.map_const' ..⟩

theorem table_with (s : Scope) (t : ScopeTable) : (s.withTable t).table? t.name = some t := by simp [Scope.withTable, Scope.table?]

theorem ScopeTable.optioned_name (t : ScopeTable) (os : List RawOption) (f : SplitForm × Bool) : (t.optioned os f).name = t.name := rfl
theorem ScopeTable.optioned_cols (t : ScopeTable) (os : List RawOption) (f : SplitForm × Bool) : (t.optioned os f).cols = t.cols := rfl
theorem ScopeTable.optioned_limits (t : ScopeTable) (os : List RawOption) (f : SplitForm × Bool) : (t.optioned os f).limits = t.limits := rfl

/-- What the next statement sees under the name is the new table, or the one that was there where IF NOT EXISTS keeps it. -/
theorem heldBy_made {s s' w : Scope} {m : CreateMode} {n : String} {t : ScopeTable} (hs : s'.tables = s.tables) (hn : t.name = n) :
    heldBy (if (decide (m = .keep) && (s'.table? n).isSome) = true then s' else w.withTable t) n = some (standing (heldBy s) m n ⟨t.cols, t.limits⟩) := by
  have e : s'.table? n = s.table? n := congrArg (List.find? _) hs
  have new : heldBy (w.withTable t) n = some ⟨t.cols, t.limits⟩ := by subst hn; unfold heldBy; rw [table_with]; rfl
  unfold standing
  cases h : s.table? n with
  | none => rw [e, h, show heldBy s n = none by unfold heldBy; rw [h]; rfl]; simpa using new
  | some old =>
    rw [e, h, show heldBy s n = some ⟨old.cols, old.limits⟩ by unfold heldBy; rw [h]; rfl]
    cases m with
    | keep => simp only [decide_true, Option.isSome_some, Bool.and_self, ite_true]; unfold heldBy; rw [e, h]; rfl
    | new | replace => simpa using new

theorem created {s : Scope} {c : RawTable} {label : String} : Yields (fun r => Makes (heldBy s) label (.create c) r.1 (heldBy r.2 c.name)) (s.createOf c) := by
  obtain ⟨⟨⟨x0, path, scope, mode⟩, options, defs, x3, x1, like, x2⟩, ⟨clone, copy⟩, part, clus, query⟩ := c
  unfold Scope.createOf
  dsimp only
  generalize RawTable.laidAfter _ = laid
  generalize RawTable.splitAfter _ = split
  refine yields_bind fun src hsrc => ?_
  have hl := likeName_written hsrc
  have h1 := (Scope.began_scope s (pathName path) options).1
  generalize s.began (pathName path) options = s1 at *
  have h2 : heldBy s1 = heldBy s := by funext n; unfold heldBy Scope.table?; rw [h1]
  refine yields_bind fun temp ht => yields_bind fun mode' hmode => ?_
  refine yields_ite (fun _ => yields_bind nofun) fun hn => ?_
  refine yields_ite (fun _ => yields_bind nofun) fun _ => ?_
  refine yields_bind fun _ hr => ?_
  clear hr
  refine yields_bind fun _ _ => ?_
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
    · refine yields_ite (fun _ => nofun) fun his => yields_bind fun y hy => yields_bind fun u _ => yields_ok ?_
      have : temp = false := by simpa using htemp
      subst this
      obtain ⟨e1, e2, e3⟩ := inherited_held hy
      rw [h2, List.length_map] at e3
      have made := Makes.copy (c := (((x0, path, scope, mode), options, defs, x3, x1, like, x2), (clone, copy), part, clus, query)) (known := heldBy s) (label := label) (modeSaid hmode) (tempSaid ht) hcl (Classical.not_not.1 his) rfl
      dsimp only
      rw [show heldBy _ (RawTable.name _) = _ from heldBy_made (n := pathName path) ((Scope.inherited_scope hy).1.trans h1) (by rw [ScopeTable.optioned_name, e1]), ScopeTable.optioned_cols, ScopeTable.optioned_limits, e2, e3]
      exact made
    · nofun
  · rename_i hcl
    refine yields_bind fun y hy => yields_bind fun u _ => ?_
    have hy' : y.2.tables = s.tables ∧ y.1.name = pathName path ∧ y.1.cols = ds.map (fun d => (d.1, d.2.1)) ∧
        LimitsSaid (heldBy s) (((x0, path, scope, mode), options, defs, x3, x1, like, x2), (clone, copy), part, clus, query) y.1.limits := by
      unfold LimitsSaid; rw [hw]; dsimp only; rw [hl]
      split at hy
      · rename_i source
        have hi := refused_else (refused_else hy)
        obtain ⟨e1, e2, e3⟩ := inherited_held hi
        rw [h2, List.length_map] at e3
        exact ⟨(Scope.inherited_scope hi).1.trans h1, e1, e2, e3⟩
      · cases hy; exact ⟨h1, rfl, rfl, mapV_each hlims⟩
    obtain ⟨e0, e1, e2, hlim⟩ := hy'
    have after : ∀ w : Scope, heldBy (if (decide (mode' = .keep) && (y.2.table? (pathName path)).isSome) = true then y.2 else w.withTable (y.1.optioned options (laid y.1))) (pathName path) =
        some (standing (heldBy s) mode' (pathName path) ⟨(ds.map fun d => d.2.2.2.2.1).map fun x => (x.name, x.type), y.1.limits⟩) := fun w => by
      rw [heldBy_made e0 (by rw [ScopeTable.optioned_name, e1]), ScopeTable.optioned_cols, ScopeTable.optioned_limits, e2, Classical.not_not.1 hshape]
    split
    · refine yields_ok ?_
      have := Makes.empty (c := (((x0, path, scope, mode), options, defs, x3, x1, like, x2), (clone, copy), part, clus, none)) (known := heldBy s) (label := label) (modeSaid hmode) (tempSaid ht) hc hcl rfl hlim
      dsimp only
      rw [show heldBy _ (RawTable.name _) = _ from after _]
      exact this
    · rename_i out u q
      refine yields_ite (fun _ => nofun) fun ho => ?_
      refine yields_ite (fun hl => yields_ok ?_) fun hl => ?_
      · have := Makes.rows (c := (((x0, path, scope, mode), options, defs, x3, x1, like, x2), (clone, copy), part, clus, some (out, u, q))) (known := heldBy s) (label := label) (modeSaid hmode) (tempSaid ht) hc hcl rfl (Classical.not_not.1 ho) hlim (by simpa using hl)
        dsimp only
        rw [show heldBy _ (RawTable.name _) = _ from after _]
        exact this
      · refine yields_ite (fun _ => nofun) fun hk => yields_ite (fun _ => nofun) fun hq => yields_ok ?_
        have := Makes.fitted (c := (((x0, path, scope, mode), options, defs, x3, x1, like, x2), (clone, copy), part, clus, some (out, u, q))) (known := heldBy s) (label := label) (modeSaid hmode) (tempSaid ht) hc hcl rfl (Classical.not_not.1 ho) hlim (by simpa using hl) hk (by dsimp only [RawTable.name]; simpa using hq)
        dsimp only
        rw [show heldBy _ (RawTable.name _) = _ from after _]
        exact this

/-- 意味: CREATE TABLE、DROP TABLE、ASSERT の写しであること。前から在るテーブルを作る `CREATE TABLE IF NOT EXISTS` で、必ず何もしないと分かっているものと、前までの実行が残した内容を読むテーブルを最初の実行のために作るもの（`Scope.opens`。`begun_script` が述べる）は除く。 -/
def Making (s : Scope) : RawStmt → Prop
  | .create c => s.idle c = false ∧ s.opens c = false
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

/-- 意味: 文 `it` の答え `m` を読むとき、既定の値の写しに、読み取りの定義が与える意味。 -/
def ownMeaning (env : Env) (s : Scope) (it : Script.Item) (m : Msg) : Kept → Default → Prop := DefaultRead ((rules (it.readAs env s m) Proto.maxDepth).1.comp (againExprRule (it.readAs env s m).varies))

/-- What a statement that makes a table leaves for the next one: under its name the table `x`. The other statements say nothing of it (`none`). -/
def Leaves (s : Scope) (r : RawStmt) (x : Option Held) : Prop := match r with
  | .create c => heldBy s c.name = x
  | _ => x = none

theorem commands_make {s s' : Scope} {place : Option String} {vars : List (Col × String)} {own : Bool} {r : RawStmt} {cs : List Command} (hr : Making s r)
    (h : (r.told own).commands s place vars = .ok (cs, s')) : ∃ label x, Makes (heldBy s) label r cs x ∧ Leaves s' r x := by
  cases r with
  | create c =>
    dsimp only [RawStmt.told, RawStmt.commands] at h
    rw [hr.1, hr.2, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true] at h
    obtain ⟨x, h1, h2⟩ := map_ok.1 h
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h2
    cases h2; cases h3
    exact ⟨"", _, created x h1, rfl⟩
  | drop object quiet path u =>
    dsimp only [RawStmt.told, RawStmt.commands] at h
    split at h
    · cases h
    rename_i ho
    cases Classical.not_not.1 ho
    split at h
    · cases h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    cases h
    refine ⟨"", none, ?_, rfl⟩
    have : quiet.getD false = decide (quiet = some true) := by rcases quiet with _ | _ | _ <;> rfl
    rw [this]
    exact .drop
  | assert e d => cases h; exact ⟨_, none, .assert, rfl⟩
  | _ => cases hr

theorem unzoned_held (s : Scope) (n : String) : heldBy s.unzoned n = heldBy s n := by
  unfold heldBy Scope.table? Scope.unzoned
  split
  · rfl
  · rw [List.find?_map, Option.map_map]; rfl

/-- 題名: CREATE TABLE、DROP TABLE、ASSERT の文は、解析器の答えの言うとおりのことを、ちょうど 1 度し、後の文には、宣言のとおりの列と制限を持つテーブルが見える

**例えば、`CREATE TABLE t (a INT64 NOT NULL, b STRING) AS SELECT x, y FROM u` は、問い合わせの 1 番目の列の値を `a` に、2 番目の列の値を `b` に入れ、後の文は、`a` が NULL を受け付けない列だと知っている。**

Beside it the item only computes default values (which can fail) and checks declared keys. That the copy is the one the answer says is relative to the meaning `D` of default values, which this answer says by their copies only; the reader takes `DefaultRead`.
The theorem names the variable under which the commands stand (`gates`); that it holds the condition written in the IF is not said here. It does not notice an error in the definitions that `Makes` shares with the reader: `columnLimit`, `roundingOf`,
`Limit.rounded`, `pathName`, `likeWritten`, `Schema.reservedName`, `Scan.only`.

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
    (∀ D : Kept → Default → Prop, (∀ k d d', D k d → D k d' → d = d') → SaysCopy env s it m D r → ∀ q, SaysCopy env s it m D q → q = r) ∧
    SaysCopy env s it m (ownMeaning env s it m) r ∧
    ∃ tried made asked label x, y.1 = (tried ++ made ++ asked).map (fun c => (gates s it).foldr .gated c) ∧
      (∀ c ∈ tried, Asks c) ∧ (∀ c ∈ asked, Asks c) ∧
      Makes (heldBy s) label r made x ∧ Leaves y.2 r x ∧ ∀ other x', Makes (heldBy s) label r other x' → other = made ∧ x' = x := by
  refine ⟨fun D hD w q hq => raw_only hraw hD w.2 hq.1 hq.2, ⟨raw_says hraw, raw_as_written hraw⟩, ?_⟩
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
  have same : r.coded env s.target = r := by cases r <;> first | rfl | cases hr
  rw [same] at h3 h4
  obtain ⟨label, x, hm, hx⟩ := commands_make hr h3
  refine ⟨ks, cs, s.keyChecks s' cs, label, x, behind_gated hk (hz1 ▸ p.behind), checks_asks h4, fun c hc => by obtain ⟨q, rfl⟩ := keyChecks_asks hc; trivial, hm, ?_, fun _ _ ho => makes_unique ho hm⟩
  rw [hz2] at hx
  cases r <;> first | exact hx | exact (unzoned_held _ _).trans hx

end Flowtract.GoogleSql.Tree.Change
