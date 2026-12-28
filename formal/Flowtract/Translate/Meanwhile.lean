import Flowtract.GoogleSql.Tree.Script.Opens
import Flowtract.GoogleSql.Tree.Script.OneQuery
import Flowtract.Translate.Losses

/-!
# Flowtract.Translate.Meanwhile — the statements as they were read, while rows expire and others write

`step_statements` speaks of the statements after Flowtract has added what an expiration can take away, and has replaced a table that others write too by copies
(`Script.commands`, `operationCommands`). Here nothing is added: `Meanwhile` says what a node does when its statements are run **as they were read**, in a world where

* rows that may have expired can be missing in every scan by itself, and go from the table of the script before its first statement (if the table is known to be there), and after
  every statement, from every table that is there (`Tree.Script.Free`); the same for the scans and the result of a node of one query (`Tree.Stmt.Asked`);
* a statement that changes a table others write too finds it as it is outside at this moment, and what it does to it does not stay for the next one;
* every statement finds the external inputs as they are at its own moment (`Delivered.History`).

`step_meanwhile`: whatever such a run of the whole closure can leave in the target, or that it can fail, the proof goals speak about. Nothing is asked of the statements beyond what the
conversion checked itself.

Nothing in these runs names a place where Flowtract writes a loss or a copy; that it writes enough is what the theorem shows. Rows go in every scan and between any two statements, but not between the
parts of one statement (`Command.isBeside`), and the target of a statement that changes rows loses none while the statement runs: an inference, no page of the documents says it. What goes can be any rows whose partition starts early enough (`Tree.Aging`); that some row must be gone at some moment is never used.
-/

namespace Flowtract.Translate

open Flowtract.Adapter (RawNode)
open Flowtract.GoogleSql.Core (RunWorld Table)
open Flowtract.GoogleSql.Tree (Work Doing NodeWork Wear Timed NamesOf Grouped Spare Opens)

/-! ## The copies have the expiration of their tables -/

theorem copyName_inj {a b : String} (h : GoogleSql.Tree.copyName a = GoogleSql.Tree.copyName b) : a = b := by
  have := congrArg String.toList h
  simp only [GoogleSql.Tree.copyName, String.toList_append] at this
  exact String.toList_injective (List.append_cancel_right this)

theorem fading_named {n : String} {cols e} {f : GoogleSql.Tree.Fading} (h : GoogleSql.Tree.Fading.of n cols e = some f) (m : String) :
    f.table = n ∧ GoogleSql.Tree.Fading.of m cols e = some { f with table := m } := by
  unfold GoogleSql.Tree.Fading.of at h ⊢
  split at h <;> cases h <;> exact ⟨rfl, rfl⟩

/-- 題名: ほかの要素も書くテーブルの写しは、もとのテーブルと同じ期限を持つ

変数:
* `ws` — ほかの要素も書くテーブル。`h2`: 写しの名前を持つものは無い
* `tables` — 依存先のテーブル。`h`: 写しの名前を持つものは無い
* `w` — `ws` の 1 つ -/
theorem expiringCopies_mirrors {ws : List String} {tables : List Schema.Table} (h : ∀ t ∈ tables, GoogleSql.Tree.noCopy ws t.table = true) (h2 : ∀ w ∈ ws, GoogleSql.Tree.noCopy ws w = true) {w : String} (hw : w ∈ ws) :
    GoogleSql.Tree.Mirrors [expiringCopies ws tables] w := by
  have away : ∀ t ∈ tables, ∀ v ∈ ws, t.table ≠ GoogleSql.Tree.copyName v := fun t ht v hv => by simpa using List.all_eq_true.1 (h t ht) v hv
  have named : ∀ {t : Schema.Table} {f}, fadingOf t = some f → f.table = t.table := fun h => (fading_named h "").1
  have e1 : expiringCopies ws tables = tables.filterMap fadingOf ++ (tables.filter fun t => ws.contains t.table).filterMap fun t => fadingOf { t with table := GoogleSql.Tree.copyName t.table } := by
    unfold expiringCopies expiring
    rw [List.filterMap_append, List.filterMap_map]; rfl
  simp only [GoogleSql.Tree.Mirrors, List.flatten_cons, List.flatten_nil, List.append_nil, e1, List.filter_append, List.map_append]
  have a1 : (tables.filterMap fadingOf).filter (·.table = GoogleSql.Tree.copyName w) = [] := List.filter_eq_nil_iff.2 fun f hf => by
    obtain ⟨t, ht, e⟩ := List.mem_filterMap.1 hf
    simpa [named e] using away t ht w hw
  have a2 : ((tables.filter fun t => ws.contains t.table).filterMap fun t => fadingOf { t with table := GoogleSql.Tree.copyName t.table }).filter (·.table = w) = [] := List.filter_eq_nil_iff.2 fun f hf => by
    obtain ⟨t, ht, e⟩ := List.mem_filterMap.1 hf
    have h1 : f.table = GoogleSql.Tree.copyName t.table := named e
    have h3 : w ≠ GoogleSql.Tree.copyName t.table := by simpa using List.all_eq_true.1 (h2 w hw) t.table (by simpa using (List.mem_filter.1 ht).2)
    simpa [h1] using h3.symm
  rw [a1, a2, List.nil_append, List.map_nil, List.append_nil]
  clear a1 a2 e1 h h2 away
  induction tables with
  | nil => rfl
  | cons t ts ih =>
    have copy : ∀ {f}, fadingOf t = some f → fadingOf { t with table := GoogleSql.Tree.copyName t.table } = some { f with table := GoogleSql.Tree.copyName t.table } := fun h => (fading_named h _).2
    have none_ : fadingOf t = none → fadingOf { t with table := GoogleSql.Tree.copyName t.table } = none := fun h => by
      cases h1 : fadingOf { t with table := GoogleSql.Tree.copyName t.table } with
      | none => rfl
      | some f => have := (fading_named h1 t.table).2; exact absurd (h.symm.trans this) nofun
    by_cases hc : t.table ∈ ws
    · rw [List.filter_cons_of_pos (by simpa using hc), List.filterMap_cons, List.filterMap_cons]
      cases h1 : fadingOf t with
      | none => simp only [none_ h1]; exact ih
      | some f =>
        simp only [copy h1]
        by_cases h2 : t.table = w
        · rw [List.filter_cons_of_pos (by simp [h2]), List.filter_cons_of_pos (by simp [named h1, h2]), List.map_cons, ih, h2]
        · rw [List.filter_cons_of_neg (by simpa using fun e => h2 (copyName_inj e)), List.filter_cons_of_neg (by simpa [named h1] using h2), ih]
    · rw [List.filter_cons_of_neg (by simpa using hc), List.filterMap_cons]
      cases h1 : fadingOf t with
      | none => exact ih
      | some f =>
        have h2 : f.table ≠ w := fun e => hc (named h1 ▸ e ▸ hw)
        simp only [List.filter_cons_of_neg (p := fun f : GoogleSql.Tree.Fading => decide (f.table = w)) (by simpa using h2)]
        exact ih

/-! ## Which tables lose rows -/

/-- 意味: テーブルの内容 `C` が、宣言 `t` のとおりの行であること。行は、宣言された列のとおりに並び、値の意味を持つ列の値は、その型のものである。 -/
def Conforms (t : Schema.Table) (C : Except GoogleSql.Core.Err (List GoogleSql.Tree.Stored) → Prop) : Prop :=
  ∀ l, C (.ok l) → ∃ (U : Type) (rows : List (FullRow U)), l = rows.map FullRow.stored ∧ (∀ r ∈ rows, r.Fits t.columns) ∧
    ∀ r ∈ rows, ∀ (i : Nat) c T v, t.columns[i]? = some c → columnType? c = some T → r.stored i = some v → v.HasType T

/-- 意味: テーブル `m` が、期限つきで宣言されていて、外に在る内容 `S` が、どの時点でも、その宣言のとおりであること（`Conforms`）。 -/
def Declared (tables : List Schema.Table) (S : String → GoogleSql.Tree.Tables) (m : String) : Prop :=
  ∃ t ∈ tables, t.table = m ∧ t.expires.loses = true ∧ ∀ k, Conforms t (S k m)

/-- **Which tables lose rows while a script of a node runs**: its own by the setting of the node, those it is given by their declarations.

意味: スクリプト `w` の間に、行が期限で消えうるテーブル。スクリプトのテーブルは、設定の期限で、宣言された依存先は、宣言の期限で行を失う。ほかの要素も書くものと、期限つきで宣言された、文が書くものは、
ほかの者が、文と文の間でどう変えてもよい。`S` は、文ごとの、外に在る内容。 -/
def Script.wear (w : Script) (t : Desk) (S : String → GoogleSql.Tree.Tables) : Wear where
  age m := if m = w.before.target then w.expires else .never
  out := fadingIn t.tables
  shared := w.loose t
  given := Declared t.tables S

/-- **What is known of the table of a script before its first statement.**

意味: スクリプトのテーブルについて、最初の文の前に分かっていること。在るとして読むなら、在ると分かっている。そうでなくて、行が期限で消えうるなら、無いと分かっているか、読んだ文 `cs` のどれも、作るより前には、
それを読まない。 -/
def Script.tells (w : Script) (cs : List GoogleSql.Tree.Command) : Prop :=
  (w.there.isSome = true → w.start.has.lookup w.before.target = some true) ∧
    (w.there = none → w.expires ≠ .never → w.start.has.lookup w.before.target = some false ∨ GoogleSql.Tree.unseen w.before.target cs = true)

/-- 意味: 操作 `n` の文 `cs` の間に、行が期限で消えうるテーブル。文が書くか期限を設定するテーブルは、`operationAge` の期限で、宣言された依存先は、宣言の期限で行を失う。 -/
def operationWear (ages : List Schema.Table) (n : RawNode) (tables : List Schema.Table) (fading : List String) (cs : List GoogleSql.Tree.Command) (S : String → GoogleSql.Tree.Tables) : Wear where
  age x := if x ∈ cs.flatMap (·.writes) ++ fading then operationAge ages n fading x else .never
  out := fadingIn tables
  shared := []
  given := Declared tables S

theorem fadingIn_some {tables : List Schema.Table} {n : String} {f : GoogleSql.Tree.Fading} (h : fadingIn tables n = some f) : f.table = n ∧ f ∈ expiring tables :=
  ⟨by simpa using List.find?_some h, List.mem_of_find?_eq_some h⟩

/-- What a declared table holds has the form that the rule of its expiration needs. -/
theorem Declared.full {tables : List Schema.Table} {S : String → GoogleSql.Tree.Tables} {k m : String} {f : GoogleSql.Tree.Fading} {l : List GoogleSql.Tree.Stored} (h : Declared tables S m) (hf : fadingIn tables m = some f)
    (h1 : ∀ g ∈ expiring tables, g.table = m → fadingIn tables m = some g) (hl : S k m (.ok l)) : f.Full l := by
  obtain ⟨t, ht, rfl, he, hc⟩ := h
  obtain ⟨U, rows, rfl, a, b⟩ := hc k l hl
  cases hg : fadingOf t with
  | none => rw [GoogleSql.Tree.Fading.of_some hg] at he; cases he
  | some g =>
    have := h1 g (List.mem_filterMap.2 ⟨t, ht, hg⟩) (fading_named hg "").1
    cases hf.symm.trans this
    exact expiring_full (t := t) (by simp [expiring, hg]) a b

/-! ## A node of one query -/

/-- **What a query, as it was read, leaves in the table of its node.**

意味: ノード `n` の問い合わせ `s` を、環境 `w` で、読んだとおりに実行して、ノードのテーブルに残る行か、エラーとして、`r` が許されること。走査のそれぞれと、書き込んだ行は、消えうる行のいくつかを欠いてよい（`GoogleSql.Tree.Stmt.Asked`）。どのテーブルの
行がいつ消えうるかは、依存先の宣言 `tables` と、ノードの設定だけで決まる。`T` は、見つけるテーブルの内容で、実行の前の状態を持つノード `moved` は、その後の内容を読む。期限つきのテーブルの内容は、宣言のとおりか（`Conforms`）、
分割の列に日付か時刻を持つ行であるとする。 -/
def Queried (D : GoogleSql.Tree.Decls) (w : GoogleSql.Core.World) (tables : List Schema.Table) (moved : List String) (n : RawNode) (s : GoogleSql.Tree.Stmt) (T : GoogleSql.Tree.Tables)
    (r : Except GoogleSql.Core.Err (List (List GoogleSql.Core.Value))) : Prop :=
  (∀ t ∈ tables, ∀ f, fadingOf t = some f → Conforms t (T (now moved t.table)) ∨ ∀ l, T (now moved t.table) (.ok l) → f.Full l) ∧
    s.Asked (GoogleSql.Tree.meaning D w n.name) w.env.now (fadingIn tables) n.expires (fun m => T (now moved m)) r

theorem after_working (n : String) : GoogleSql.Core.after n ≠ GoogleSql.Core.workName := fun e => by
  have h := congrArg (fun s : String => s.toList.reverse.head?) e
  simp [GoogleSql.Core.after, GoogleSql.Core.workName] at h

/-- What Flowtract adds to a query does not depend on how its result is handed on. -/
theorem reading_read {moved : List String} {q : GoogleSql.Core.Rel} {n : RawNode} {tables : List Schema.Table} {s : GoogleSql.Tree.Stmt} :
    reading moved q (losing n tables s.read) = (reading moved q (losing n tables s)).read := by
  have h : losing n tables s.read = (losing n tables s).read := by
    simp only [losing, GoogleSql.Tree.Stmt.lossy_eq]
    unfold GoogleSql.Tree.Stmt.loseRows
    dsimp only [GoogleSql.Tree.Stmt.rename, GoogleSql.Tree.Stmt.read]
    split <;> rfl
  have hr : (losing n tables s).read.scan = (losing n tables s).scan := rfl
  rw [h]
  cases hc : q.tables.any moved.contains || !(losing n tables s).scan.only (fun n => now moved n == n) with
  | true => rw [reading, reading, hr, ite_eq_left hc, ite_eq_left hc]; rfl
  | false => rw [reading, reading, hr, ite_eq_right (by rw [hc]; decide), ite_eq_right (by rw [hc]; decide)]

theorem now_working (moved : List String) : now moved GoogleSql.Core.workName = GoogleSql.Core.workName := by simp [now]

/-- 題名: 読んだとおりの問い合わせがノードのテーブルに残すものは、書き加えた問い合わせに許される

変数:
* `D` — 解析木の宣言。`w`: 環境
* `tables` — 依存先のテーブル。`hw`: どれも、再帰の作業テーブルの名前を持たない
* `s` — 読んだ問い合わせ文。`out`: 出力の列は、どれも走査の結果の列である
* `q` — 書き加えた文の実行計画
* `r` — テーブルに残る行か、エラー -/
theorem Queried.permitted {D : GoogleSql.Tree.Decls} (hD : GoogleSql.Tree.Aging.Free D) {w : GoogleSql.Core.World} {tables : List Schema.Table} {moved : List String} {n : RawNode}
    {s : GoogleSql.Tree.Stmt} (hw : ∀ t ∈ tables, t.table ≠ GoogleSql.Core.workName) (out : ∀ c ∈ s.output, c.2.id ∈ s.scan.head.ids) (q : GoogleSql.Core.Rel) {T : GoogleSql.Tree.Tables} {r}
    (h : Queried D w tables moved n s T r) : GoogleSql.Tree.Written T (GoogleSql.Tree.meaning D w n.name) [] (reading moved q (losing n tables s)) r := by
  obtain ⟨h1, h2⟩ := h
  have none_ : (expiring tables).find? (·.table = GoogleSql.Core.workName) = none := by
    cases hf : (expiring tables).find? (·.table = GoogleSql.Core.workName) with
    | none => rfl
    | some f =>
      obtain ⟨t, ht, e⟩ := List.mem_filterMap.1 (List.mem_of_find?_eq_some hf)
      exact absurd ((fading_named e "").1.symm.trans (by simpa using List.find?_some hf)) (hw t ht)
  obtain ⟨res, h3, h4⟩ := GoogleSql.Tree.Stmt.asked_ev hD (es := expiring tables) (fun _ => rfl) none_ (fun m f l hf hl => by
    obtain ⟨e, hm⟩ := fadingIn_some hf
    obtain ⟨t, ht, e1⟩ := List.mem_filterMap.1 hm
    have e2 : t.table = m := (fading_named e1 "").1.symm.trans e
    subst e2
    rcases h1 t ht f e1 with h | h
    · obtain ⟨U, rows, rfl, a, b⟩ := h l hl
      exact expiring_full (t := t) (by simp [expiring, e1]) a b
    · exact h l hl) out h2
  change GoogleSql.Tree.Stmt.Ev _ _ (losing n tables s) res at h3
  change r = res >>= (losing n tables s).written at h4
  generalize losing n tables s = s at h3 h4
  unfold reading
  split
  · refine ⟨res, h3.joined (T' := T) (σ := now moved) (p := fun _ => true) ⟨fun _ _ _ => .rfl, rfl, now_working moved⟩ (fun m _ e => by
      unfold now at e
      split at e
      · exact absurd e (after_working m)
      · exact e) (GoogleSql.Tree.Scan.only_true _), h4⟩
  · rename_i h
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at h
    refine ⟨res, ?_, h4⟩
    have := h3.joined (σ := id) (T' := T) ⟨fun m hm r => by rw [show now moved m = m by simpa using hm]; rfl, by simp [now_working], rfl⟩ (fun _ _ e => e) h.2
    rw [show s.rename (GoogleSql.Tree.Swap.names id) = s by rw [GoogleSql.Tree.Stmt.rename, GoogleSql.Tree.Scan.rename_id]] at this
    exact this

/-! ## What a node does -/

/-- **What a node does when its statements are run as they were read.** Nothing Flowtract added is in it, and nothing in it says where Flowtract expects rows to go.

意味: 場合 `b` に、ノード `n` が送る文を直した並びが `w` のとき（`Sends`）、`q` が、書き加える前の、読んだとおりの文の実行であること。走査のそれぞれが、消えうる行のいくつかを欠いてよく、最初の文の前と、文のそれぞれの後に、在るテーブルのどれからも、
消えうる行が消えてよく、ほかの者も書くテーブルは、文と文の間でどう変わってもよい（`GoogleSql.Tree.Script.Free`）。どのテーブルの行がいつ消えうるかは、宣言と設定だけで決まる（`Script.wear`、`operationWear`）。`D` は解析木の宣言、`q` に渡すのは、文の名前ごとの、行う時点と、外部の処理の答えである。
* `asks` — 1 つの問い合わせのノード。問い合わせ `s` は、コンパイル済み SQL から作った要求への答えを読んだものである。テーブルか、読んだ時点の結果を写し取った論理ビューのとき。
* `query`、`cached` — ほかの文が読むビューと、マテリアライズドビュー。渡された木のとおり。論理ビューの、読んだとおりの問い合わせの結果は、どれもその木に許される（`Origin.view_permitted`）。
* `script` — スクリプト。読んだ文は `w.all s cs`、`xs` は、そのそれぞれに時点の名前を付けたもの、`k` は、最初の文の前に行が消える時点の名前である。渡された木 `source` は、同じ文から来て、名前 `ms` を付けたものである。
* `operation` — 操作。読んだ文と、宣言されたキーの確認についてのもの。 -/
inductive Meanwhile (desk : String → Desk) (ages tables : List Schema.Table) (moved : List String) (n : RawNode) (source : GoogleSql.Tree.Stage) (b : GoogleSql.Core.Branch)
    (D : GoogleSql.Tree.Decls) : Work → (RunWorld → Doing) → Prop
  | asks {sql stmt s r} : queryOnly n = true → Answers (desk "").ds (desk "").responses (desk "").contracts (desk "").env tables n.name (n.wholeText sql) stmt →
      (n.kind.computed = false ∧ s = stmt ∨ n.kind = .view ∧ s = stmt.read) → source = .single false r →
      Meanwhile desk ages tables moved n source b D (.query [⟨n.name, false, r, none⟩]) fun E => .asks n.name (Queried D (E.at n.name) tables moved n s)
  | query {v s} : n.kind.computed = true → (queryOnly n = true → n.kind = .view → v = true) → source = .single v s → Meanwhile desk ages tables moved n source b D (.query [⟨n.name, v, s, none⟩]) fun _ => .query [⟨n.name, v, s, none⟩]
  | cached {s} : source = .cached s → Meanwhile desk ages tables moved n source b D
      (.query [⟨GoogleSql.Core.refreshOf n.name, false, s.saved, none⟩, ⟨n.name, true, s, none⟩]) fun _ => .query [⟨GoogleSql.Core.refreshOf n.name, false, s.saved, none⟩, ⟨n.name, true, s, none⟩]
  | script {w cs ms s xs k} : Chosen desk tables moved n b w → Jobs (desk w.path) 0 w.before w.texts cs s →
      GoogleSql.Tree.Script.nodes w.helpers w.start w.before.target w.final (w.commands (desk w.path) s cs) = .ok (source.nodes n.name b, ms) →
      NamesOf ms (w.all s cs) xs → Grouped xs → (w.there.bind (·.fading w.expires) ≠ none → Spare ms xs k) → w.tells (w.all s cs) →
      Meanwhile desk ages tables moved n source b D (.script w.start [(w.before.target, w.final)] (w.commands (desk w.path) s cs) ms)
        fun E => .script w.start [(w.before.target, w.final)] fun S r => ∃ st C, Opens E.at S w.expires w.before.target w.there k st C ∧
          GoogleSql.Tree.Script.Free D E.at (w.start.has.lookup ·) S (w.wear (desk w.path) S) st C xs r
  | operation {texts cs s ws ns ms t xs} : n.kind = .operation → n.incremental = none → jobsOf n [] .create = .ok texts →
      Jobs (desk "create") 0 (.start n.name none (aroundTables n tables)) texts cs s →
      GoogleSql.Tree.Script.tables (ws.map fun w => (w, GoogleSql.Core.after w)) (startOf n moved tables).names n.name (operationCommands ages n tables s.fading (cs ++ s.lastChecks (n.lateOn ws))) = .ok (ns, ms, t) →
      source = .script ns (t.kept (operationOuts n ws)) → NamesOf ms (cs ++ s.lastChecks (n.lateOn ws)) xs → (∀ x ∈ xs, x.changes = none ∧ x.also = []) →
      (∀ x, (∃ S, (operationWear ages n tables s.fading (cs ++ s.lastChecks (n.lateOn ws)) S).age x ≠ .never) → (startOf n moved tables).names.has.lookup x ≠ some true ∧
        ((startOf n moved tables).names.has.lookup x = some false ∨ (fadingIn tables x).isSome = true ∨ GoogleSql.Tree.unseen x (cs ++ s.lastChecks (n.lateOn ws)) = true)) →
      Meanwhile desk ages tables moved n source b D (.script (startOf n moved tables).names (t.kept (operationOuts n ws)) (operationCommands ages n tables s.fading (cs ++ s.lastChecks (n.lateOn ws))) ms)
        fun E => .script (startOf n moved tables).names (t.kept (operationOuts n ws)) fun S r =>
          GoogleSql.Tree.Script.Free D E.at ((startOf n moved tables).names.has.lookup ·) S (operationWear ages n tables s.fading (cs ++ s.lastChecks (n.lateOn ws)) S) [] (fun _ => none) xs r

/-- 意味: どの時点でもよい、1 つの環境。外部の処理は、どれもエラーを返す。 -/
def someWorld : GoogleSql.Core.World := ⟨⟨⟨0, by decide⟩, .plain⟩, fun _ _ _ => .error .argument⟩

section
variable {desk : String → Desk} {ages tables : List Schema.Table} {moved : List String} {n : RawNode} {source : GoogleSql.Tree.Stage} {b : GoogleSql.Core.Branch}
  {D : GoogleSql.Tree.Decls}

/-- The target of a script, and the table that is there before its first statement, are the table of the node. -/
theorem Chosen.calls {w : Script} (h : Chosen desk tables moved n b w) : GoogleSql.Tree.Calls w.before.target w.there := by
  cases h <;> intro t e <;> cases e <;> rfl

/-- 意味: `Script.copiesApart` が確かめること。 -/
theorem copiesApart_iff {w : Script} {t : Desk} {cs : List GoogleSql.Tree.Command} : w.copiesApart t cs = true ↔
    ((∀ n ∈ w.before.target :: t.tables.map (·.table), n ≠ GoogleSql.Core.workName ∧ GoogleSql.Tree.noCopy (w.loose t) n = true) ∧ w.before.target ∉ w.loose t) ∧
      (GoogleSql.Tree.noCopy (w.loose t) GoogleSql.Core.workName = true ∧ GoogleSql.Core.workName ∉ w.loose t) ∧ (∀ v ∈ w.loose t, GoogleSql.Tree.noCopy (w.loose t) v = true) ∧
      ∀ c ∈ cs, c.leavesCopies (w.loose t) = true := by
  simp only [Script.copiesApart, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, and_assoc]

theorem expiringCopies_mem {shared : List String} {tables : List Schema.Table} {f : GoogleSql.Tree.Fading} (h : f ∈ expiring tables) : f ∈ expiringCopies shared tables := by
  unfold expiringCopies expiring
  rw [List.filterMap_append]
  exact List.mem_append_left _ h

theorem together_nodup {cs : List GoogleSql.Tree.Command} {ms : List String} (h : GoogleSql.Tree.Script.together cs ms = true) : ms.Nodup := by
  simp only [GoogleSql.Tree.Script.together, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- **A script, as it was read, does nothing that the delivered list does not permit.** -/
theorem script_meanwhile (hD : GoogleSql.Tree.Aging.Free D) {w : Script} {cs ms s} (h1 : Chosen desk tables moved n b w) (h2 : Jobs (desk w.path) 0 w.before w.texts cs s)
    (h3 : GoogleSql.Tree.Script.nodes w.helpers w.start w.before.target w.final (w.commands (desk w.path) s cs) = .ok (source.nodes n.name b, ms))
    (h4 : GoogleSql.Tree.Script.together (w.commands (desk w.path) s cs) ms = true) (h5 : w.copiesApart (desk w.path) (w.all s cs) = true) (h6 : w.placed (desk w.path) (w.all s cs) = true) :
    ∃ q, Meanwhile desk ages tables moved n source b D (.script w.start [(w.before.target, w.final)] (w.commands (desk w.path) s cs) ms) q ∧
      ∀ E, (q E).Within (fun m => GoogleSql.Tree.meaning D (E.at m) m) (.script w.start [(w.before.target, w.final)] (w.commands (desk w.path) s cs) ms) := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := copiesApart_iff.1 h5
  simp only [Script.placed, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, List.all_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h6
  obtain ⟨⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩, p7⟩ := h6
  have hwork : ∀ f ∈ expiringCopies (w.loose (desk w.path)) (desk w.path).tables, f.table ≠ GoogleSql.Core.workName := fun f hf => by
    obtain ⟨t, ht, e⟩ := List.mem_filterMap.1 hf
    rw [(fading_named e "").1]
    rcases List.mem_append.1 ht with ht | ht
    · exact (a1 _ (.tail _ (List.mem_map_of_mem ht))).1
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
      have := List.all_eq_true.1 a3 u.table (by simpa using (List.mem_filter.1 hu).2)
      exact fun e => by simp only [bne_iff_ne] at this; exact this e.symm
  have hnames : ∀ m, fadingIn (desk w.path).tables m ≠ none → m ∈ (desk w.path).tables.map (·.table) := fun m hm => by
    obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.1 hm
    obtain ⟨e, h⟩ := fadingIn_some hf
    obtain ⟨t, ht, e1⟩ := List.mem_filterMap.1 h
    exact List.mem_map.2 ⟨t, ht, (fading_named e1 "").1.symm.trans e⟩
  have one : ∀ f ∈ expiringCopies (w.loose (desk w.path)) (desk w.path).tables, GoogleSql.Tree.noCopy (w.loose (desk w.path)) f.table = true → fadingIn (desk w.path).tables f.table = some f := fun f hf hc => by
    rcases p5 f hf with h | h
    · rw [hc] at h; cases h
    · exact h
  obtain ⟨xs, k, x1, x2, x3, x4⟩ := GoogleSql.Tree.script_free (fun _ => someWorld) (scriptNodes_length h3) (together_nodup h4) h1.calls
    (fun v hv => expiringCopies_mirrors (fun t ht => (a1 _ (.tail _ (List.mem_map_of_mem ht))).2) a5 hv) hwork (a1 _ (.head _)).1 a2 (a1 _ (.head _)).2
    (fun c hc => GoogleSql.Tree.Command.plain_of (a6 c hc) (GoogleSql.Tree.nodes_targets h3 c hc)) a3 (fun v hv e => a4 (e ▸ hv)) a5 p1 (List.all_eq_true.2 p2)
    (fun t ht => by simpa [ht] using p3) (fun h he => by simpa [h, he] using p4)
  refine ⟨_, .script h1 h2 h3 x1 x2 x3 ⟨fun h => ?_, fun h he => by simpa [h, he] using p7⟩, fun E => ⟨rfl, rfl, fun S r ⟨st, C, o1, o2⟩ => ?_⟩⟩
  · rcases p3 with p | p
    · rw [p] at h; cases h
    · exact p
  · obtain ⟨st1, c1, c2⟩ := x4 D E.at S (w.wear (desk w.path) S) hD rfl
      { own := ite_eq_left rfl
        other := fun m hm => ite_eq_right hm
        out := fun m f hf => let ⟨e, h⟩ := fadingIn_some hf; ⟨e, expiringCopies_mem h⟩
        only := one
        name := (a1 _ (.head _)).2
        names := fun m hm => (a1 _ (.tail _ (hnames m hm))).2
        work := ⟨(a1 _ (.head _)).1, hwork⟩ } p6
      { named := fun m f hf => (fadingIn_some hf).1
        shared := fun m hm => ite_eq_right (fun e : m = w.before.target => a2 (e ▸ hm))
        given := fun k m f l hg hf hl => hg.full hf (fun g hg e => e ▸ one g (expiringCopies_mem hg) (e ▸ (a1 _ (.tail _ (hnames m (by rw [show fadingIn _ m = some f from hf]; nofun)))).2)) hl } o1 o2
    exact ⟨st1, c1, fun o ho => by cases List.mem_singleton.1 ho; exact c2 _ (a1 _ (.head _)).2⟩

theorem tables_length {others : List (String × String)} {start : GoogleSql.Tree.Names} {target : String} {cs : List GoogleSql.Tree.Command} {ns ms s}
    (h : GoogleSql.Tree.Script.tables others start target cs = .ok (ns, ms, s)) : ms.length = cs.length := by
  unfold GoogleSql.Tree.Script.tables at h
  simp only [bind, Except.bind, GoogleSql.Tree.noScript, GoogleSql.Tree.refuse] at h
  repeat' split at h
  all_goals first | (cases h; done) | skip
  cases h
  exact GoogleSql.Tree.steps_names ‹_›

/-- **An operation, as it was read, does nothing that the delivered list does not permit.** -/
theorem operation_meanwhile (hD : GoogleSql.Tree.Aging.Free D) {texts cs s ws ns ms t} (h1 : n.kind = .operation) (h2 : n.incremental = none) (h3 : jobsOf n [] .create = .ok texts)
    (h4 : Jobs (desk "create") 0 (.start n.name none (aroundTables n tables)) texts cs s)
    (h5 : GoogleSql.Tree.Script.tables (ws.map fun w => (w, GoogleSql.Core.after w)) (startOf n moved tables).names n.name (operationCommands ages n tables s.fading (cs ++ s.lastChecks (n.lateOn ws))) = .ok (ns, ms, t))
    (h6 : operationPlaced ages n tables s.fading ((startOf n moved tables).names.has.lookup ·) (cs ++ s.lastChecks (n.lateOn ws)) = true) (h7 : source = .script ns (t.kept (operationOuts n ws))) :
    ∃ q, Meanwhile desk ages tables moved n source b D (.script (startOf n moved tables).names (t.kept (operationOuts n ws)) (operationCommands ages n tables s.fading (cs ++ s.lastChecks (n.lateOn ws))) ms) q ∧
      ∀ E, (q E).Within (fun m => GoogleSql.Tree.meaning D (E.at m) m) (.script (startOf n moved tables).names (t.kept (operationOuts n ws)) (operationCommands ages n tables s.fading (cs ++ s.lastChecks (n.lateOn ws))) ms) := by
  simp only [operationPlaced, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, List.all_eq_true] at h6
  obtain ⟨⟨p1, p2⟩, p3⟩ := h6
  have mem : ∀ x, x ∈ operationNames ages n s.fading (cs ++ s.lastChecks (n.lateOn ws)) ↔ x ∈ (cs ++ s.lastChecks (n.lateOn ws)).flatMap (·.writes) ++ s.fading ∧ (operationAge ages n s.fading x).loses = true := fun x => by
    rw [operationNames, List.mem_filter, List.mem_eraseDups]
  have aged : ∀ S x, (operationWear ages n tables s.fading (cs ++ s.lastChecks (n.lateOn ws)) S).age x ≠ .never → x ∈ operationNames ages n s.fading (cs ++ s.lastChecks (n.lateOn ws)) := fun S x hx => by
    simp only [operationWear] at hx
    split at hx
    · rename_i h; exact (mem x).2 ⟨h, by simpa [Schema.Expiry.loses] using hx⟩
    · exact absurd rfl hx
  obtain ⟨xs, x1, x2, x3⟩ := GoogleSql.Tree.plan_free (fun _ => someWorld) (tables_length h5) (together_nodup (GoogleSql.Tree.tables_together h5)) p1 ⟨fun x hx => (p2 x hx).1.1, fun f hf => (p3 f hf).1⟩ fun x hx => (p2 x hx).1.2
  refine ⟨_, .operation h1 h2 h3 h4 h5 h7 x1 x2 fun x ⟨S, hx⟩ => ?_, fun E => ⟨rfl, rfl, fun S r hr => ?_⟩⟩
  · obtain ⟨⟨-, a⟩, b⟩ := p2 x (aged S x hx); exact ⟨a, or_assoc.1 b⟩
  · obtain ⟨st, c1, c2⟩ := x3 D E.at S _ hD rfl
      { age := aged S
        out := fun m f hf => fadingIn_some hf
        only := fun f hf _ => (p3 f hf).2 }
      (fun x hx => ite_eq_left ((mem x).1 hx).1)
      { named := fun m f hf => (fadingIn_some hf).1
        shared := fun m hm => by cases hm
        given := fun k m f l hg hf hl => hg.full hf (fun g hg e => e ▸ (p3 g hg).2) hl } hr
    exact ⟨st, c1, fun o _ => c2 _⟩

theorem answered_named {ds : Proto.Descriptors} {rs : List Response} {cs : List ContractDecl} {env : GoogleSql.Tree.Env} {node sql : String} {stmt : GoogleSql.Tree.Stmt}
    (h : Answers ds rs cs env tables node sql stmt) : ∀ t ∈ tables, t.table ≠ GoogleSql.Core.workName :=
  let ⟨_, _, _, _, _, h, _⟩ := h; request_named h

/-- The tree of a node of one query permits what the query, as it was read, may leave. -/
theorem Origin.asked (hD : GoogleSql.Tree.Aging.Free D) {snap : Bool} {sql : String} (ho : Origin snap desk ages tables moved n sql source) {v s} (hq : queryOnly n = true ∨ n.kind.computed = true) (h : source = .single v s) :
    ∃ q, Meanwhile desk ages tables moved n source b D (.query [⟨n.name, v, s, none⟩]) q ∧ ∀ E, (q E).Within (fun m => GoogleSql.Tree.meaning D (E.at m) m) (.query [⟨n.name, v, s, none⟩]) := by
  have ask : ∀ {stmt : GoogleSql.Tree.Stmt} {q}, Answers (desk "").ds (desk "").responses (desk "").contracts (desk "").env tables n.name (n.wholeText sql) stmt →
      (∀ c ∈ stmt.output, c.2.id ∈ stmt.scan.head.ids) → ∀ E : RunWorld, (Doing.asks n.name (Queried D (E.at n.name) tables moved n stmt)).Within (fun m => GoogleSql.Tree.meaning D (E.at m) m)
        (.query [⟨n.name, false, reading moved q (losing n tables stmt), none⟩]) := fun ha hc E =>
    ⟨_, rfl, fun T r hr => hr.permitted hD (answered_named ha) hc _⟩
  cases ho with
  | @query stmt q hq ha hc =>
    cases hk : n.kind.computed with
    | false =>
      have e : stageOf snap n.kind (reading moved q (losing n tables stmt)) = .single false (reading moved q (losing n tables stmt)) := by
        cases snap <;> (cases h1 : n.kind <;> first | rfl | (rw [h1] at hk; cases hk))
      rw [e] at h; cases h
      exact ⟨_, .asks hq ha (.inl ⟨hk, rfl⟩) e, ask ha hc⟩
    | true =>
      by_cases hs : snap = true ∧ n.kind = .view
      · obtain ⟨rfl, hv⟩ := hs
        have e : stageOf true n.kind (reading moved q (losing n tables stmt)) = .single false (reading moved q (losing n tables stmt.read)) := by
          rw [hv, reading_read]; rfl
        rw [e] at h; cases h
        exact ⟨_, .asks hq ha (.inr ⟨hv, rfl⟩) e, fun E => ⟨_, rfl, fun T r hr => hr.permitted (s := stmt.read) hD (answered_named ha) hc _⟩⟩
      · refine ⟨_, .query hk (fun _ hv => ?_) h, fun _ => rfl⟩
        cases snap with
        | true => exact absurd ⟨rfl, hv⟩ hs
        | false => rw [hv] at h; cases h; rfl
  | view h1 h2 => exact ⟨_, .query h2 (fun h => absurd (h1.symm.trans h) nofun) h, fun _ => rfl⟩
  | only h1 h2 => exact hq.elim (fun hq => absurd (h1.symm.trans hq) nofun) fun hq => absurd (h2.symm.trans hq) nofun
  | script | update | operation | keeps => cases h

/-- **What a reader of a logical view sees while rows go anywhere, the delivered tree of the view permits.** A reader evaluates the query of the view, so the rows are missing in its scans.

題名: 論理ビューの、読んだとおりの問い合わせの結果は、どの走査が消えうる行を欠いても、変換が渡した木に許される

変数:
* `ho` — 渡された木の出どころ
* `w` — 環境
* `T` — 見つけるテーブルの内容
* `r` — 読む文が受け取る行か、エラー -/
theorem Origin.view_permitted (hD : GoogleSql.Tree.Aging.Free D) {sql : String} (ho : Origin false desk ages tables moved n sql source) (hq : queryOnly n = true) (hk : n.kind = .view) :
    ∃ stmt s, source = .single true s ∧ Answers (desk "").ds (desk "").responses (desk "").contracts (desk "").env tables n.name (n.wholeText sql) stmt ∧
      ∀ w T r, Queried D w tables moved n stmt.read T r → GoogleSql.Tree.Written T (GoogleSql.Tree.meaning D w n.name) [] s.read r := by
  cases ho with
  | @query stmt q _ ha hc =>
    refine ⟨stmt, _, by rw [hk]; rfl, ha, fun w T r hr => ?_⟩
    rw [← reading_read]
    exact hr.permitted (s := stmt.read) hD (answered_named ha) hc _
  | view h1 => exact absurd (h1.symm.trans hq) nofun
  | script h1 | only h1 | operation h1 | keeps h1 => exact absurd (h1.symm.trans hq) nofun
  | update h1 => simp [queryOnly, h1] at hq

/-- **Whatever a node sends, it has a run as it was read, and each of these is one of what was delivered.**

題名: ノードの送るどの文の並びにも、読んだとおりの実行の述べ方があり、そのどの実行も、書き加えた並びに許される

変数:
* `D` — 解析木の宣言。`hD`: 比較や時刻の計算の名前で、外部の処理を宣言していない
* `w` — 書き加えた並び
* `q` — 読んだとおりの文の実行。時点の名前は、`q` が、どの時点についても同じものを使う -/
theorem Sends.meanwhile (hD : GoogleSql.Tree.Aging.Free D) {w : Work} {snap : Bool} {sql : String} (ho : Origin snap desk ages tables moved n sql source) (h : Sends desk ages tables moved n source b w) :
    ∃ q, Meanwhile desk ages tables moved n source b D w q ∧ ∀ E, (q E).Within (fun m => GoogleSql.Tree.meaning D (E.at m) m) w := by
  cases h with
  | query hq h => exact ho.asked hD hq h
  | cached h => exact ⟨_, .cached h, fun _ => rfl⟩
  | script a b _ c d e f => exact script_meanwhile hD a b c d e f
  | operation a b c d e f g => exact operation_meanwhile hD a b c d e f g
end

/-! ## The whole closure -/

/-- 意味: 渡された変換のノード `n` が、場合 `p` に、成果物にある SQL と、枠組みが送るジョブの文を、読んだとおりに行うときにすることが `q` であること（`Meanwhile`）。`tables` は、宣言された依存先で、どのテーブルがどの期限を持つかは、
宣言のとおりである（`Given`）。渡された木 `n.source` も、同じ SQL と同じ `tables` から来る（`Origin`）。`q` に渡すのは、文の名前ごとの、行う時点と、外部の処理の答えである。 -/
def AsRead (i : StepInput) (d : Delivered) (rep : Adapter.ReadReport) (ds : Proto.Descriptors) (cs : List ContractDecl) (p : String → GoogleSql.Core.Branch) (n : CoreNode) (q : RunWorld → Doing) : Prop :=
  ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ ∃ sql tables moved snap w, queryOf cs raw = .ok sql ∧ Given i d raw n tables ∧
    Origin snap (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables moved raw sql n.source ∧
    Meanwhile (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables moved raw n.source (p n.name) (d.caseDecls cs p) w q

section
variable {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered}

theorem each_pick {α β γ : Type} {P : α → β → Prop} {Q : α → β → γ → Prop} (h : ∀ {a b}, P a b → ∃ c, Q a b c) : ∀ {l : List α} {l' : List β}, GoogleSql.Core.Each P l l' →
    ∃ cs : List γ, GoogleSql.Core.Each (fun a c => ∃ b, Q a b c) l cs ∧ GoogleSql.Core.Each (fun c b => ∃ a, Q a b c) cs l'
  | [], [], _ => ⟨[], trivial, trivial⟩
  | _ :: _, _ :: _, ⟨h1, h2⟩ => let ⟨c, h3⟩ := h h1; let ⟨cs, h4, h5⟩ := each_pick h h2; ⟨c :: cs, ⟨⟨_, h3⟩, h4⟩, ⟨_, h3⟩, h5⟩

theorem each_map {α β γ : Type} {P : α → γ → Prop} {f : β → γ} : ∀ {l : List α} {l' : List β}, GoogleSql.Core.Each P l (l'.map f) → GoogleSql.Core.Each (fun a b => P a (f b)) l l'
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨h1, each_map h2⟩

theorem each_run {β : Type} {P : Doing → β → Prop} (E : RunWorld) : ∀ {l : List (RunWorld → Doing)} {l' : List β}, GoogleSql.Core.Each (fun q b => P (q E) b) l l' → GoogleSql.Core.Each P (l.map (· E)) l'
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨h1, each_run E h2⟩

/-- **What the delivered translation permits covers every run of the statements as they were read.** Nothing is assumed about what Flowtract added.

題名: 変換が渡した木は、読んだとおりの文の、行がどこで期限で消え、ほかの者が文と文の間にテーブルを変えても、その実行の結果を許す

`Meanwhile` の実行のどれについても、対象に残る行は、変換が渡した木に許され、エラーで終われば、渡した木もエラーで終わりうる。実行は、Flowtract がどこに書き加えたかを使わずに述べてある。だから、書き加えは足りている。条件の付いた文、`ROLLBACK` を書き直した文、契約が答える処理を含む文も、
変換が受け入れるかぎり含む。

述べていないこと: 逆の向き（渡した木の許す結果が、どれも起こりうること）。どのエラーが起きるか。行を変える文の対象が、その文の間に行を失うこと。期限つきのテーブルの分割の列が日付か時刻を持つことは、実行の側に求める（宣言のとおりの内容の入力には求めない）。ほかの文が読む論理ビューとマテリアライズドビューでは、`Meanwhile` は、
渡した木をそのまま使う。論理ビューの問い合わせがどの走査で行を欠いても、その木が許すことは `Origin.view_permitted` が述べる。マテリアライズドビューと、ほかの文も実行するビューについては、1 つの文についての `Tree.Stmt.losses_ev` だけがある。文を読むときの書き直し（分岐、繰り返し、`ROLLBACK`、手続きの呼び出しなど）は、`Meanwhile` の文より前のもので、ここには含まれない。

変数:
* `sha`、`i`、`format`、`toFile` — 変換の段の引数と、出力の指定
* `d` — 渡された変換
* `cs` — 渡された契約の全体
* `p` — 場合
* `all` — 契約の定数。`hf` は、テーブルの行の型だけを述べる
* `E` — 文ごとの時点と、外部の処理の答え
* `U` — 値の意味を持たない列の値
* `H` — 文ごとに、その見つけるテーブルの内容。`hH`: 1 回の実行で起こりうるもの -/
theorem step_meanwhile (h : step sha i = .done format toFile d) {cs : List ContractDecl} (hc : contractsOf sha i = .ok cs) (p : String → GoogleSql.Core.Branch) :
    ∃ rep ds ps, i.reading.report = some rep ∧ Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ GoogleSql.Core.Each (AsRead i d rep ds cs p) d.nodes ps ∧
      ∀ (E : RunWorld) (all : List GoogleSql.Core.Contract) (U : Type) (H : String → FullTables U), d.History p H → (∀ k, (d.declsAt all p).Fits (H k).kept) →
        let Leaves := GoogleSql.Tree.Doings.LeavesAt (fun n => (H n).stored) (fun n => GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at n) n) (ps.map (· E)) (d.trees.final d.target)
        (∀ rows, Leaves (.ok rows) → d.EvAt cs p E H (.ok rows)) ∧ ∀ e, Leaves (.error e) → ∃ e, d.EvAt cs p E H (.error e) := by
  obtain ⟨rep, ds, ws, xs, hrep, hds, hws, e1, hnodes, e3, e5, e6, e4⟩ := step_pieces h hc p
  obtain ⟨ps, h1, h2⟩ := each_pick (Q := fun n w q => AsRead i d rep ds cs p n q ∧ ∀ E, (q E).Within (fun m => GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at m) m) w)
    (fun ⟨raw, a, b, sql, tables, moved, snap, e, f, g, hs⟩ => let ⟨q, hq, hw⟩ := hs.meanwhile (ages_free (cs := cs) rfl) g; ⟨q, ⟨raw, a, b, sql, tables, moved, snap, _, e, f, g, hq⟩, hw⟩) hws
  refine ⟨rep, ds, ps, hrep, hds, each_imp (fun ⟨_, h, _⟩ => h) h1, fun E all U H hH hf => ?_⟩
  have hx := fun x hx k => e4 all U (H k) (hH.fits k) (hf k) x hx
  have named : ∀ n, GoogleSql.Tree.ofVariable n = true → n ∉ d.trees.names ∧ n ∉ d.inputs.map (·.table) := by
    intro n hn
    have := List.all_eq_true.1 (step_checked h).named n
    simp only [hn, Bool.not_true, Bool.false_eq_true, imp_false, List.mem_append, not_or] at this
    exact this
  have := GoogleSql.Tree.doings_nodes (H := fun n => (H n).stored) (M := fun n => GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at n) n) (hidden := d.trees.hides) (fun n => case_helpers d cs p E n)
    (each_run E (each_map (P := fun (q : RunWorld → Doing) w => (q E).Within _ w) (by rw [e1]; exact each_imp (fun ⟨_, _, h⟩ => h E) h2))) hx
    (fun x hm ho a ha b hb e => by
      obtain ⟨n, hn, en⟩ := e6 x hm
      have hv := (hx x hm "").turned.no_view ho
      refine congrArg FullTables.stored (hH.one a.name b.name ⟨(n.name, n.source), List.mem_map_of_mem hn, ⟨a, en ▸ ha, hv a ha, rfl⟩, ⟨b, en ▸ hb, hv b hb, rfl⟩, e⟩))
    (fun x hm n hn => by
      obtain ⟨a, b⟩ := named n ((hx x hm "").turned.variables n hn)
      refine ⟨e3 ▸ a, fun k k' r => ?_⟩
      have := hH.same k k' n (by simp [varies, b])
      simp only [FullTables.stored, GoogleSql.Tree.Tables.stored, this])
    (e3 ▸ step_owns h) (fun x hm n hn => by rw [e3]; exact e5 x hm n hn) (step_target_shown h) (by simpa using (Bool.and_eq_true_iff.1 (step_checked h).apart).1)
  rw [hnodes] at this
  exact this
end

/-! ## The inputs that are declared -/

theorem typed_place {U : Type} : ∀ {cs : List Schema.Column} {r : FullRow U}, r.Fits cs → GoogleSql.Core.Row.Typed r.kept ((cs.filterMap fun c => (columnType? c).map (c, ·)).map (·.2)) →
    ∀ {i : Nat} {c T v}, cs[i]? = some c → columnType? c = some T → r.stored i = some v → v.HasType T
  | [], _, _, _, _, _, _, _, h, _, _ => by cases h
  | _ :: _, [], hf, _, _, _, _, _, _, _, _ => hf.elim
  | c0 :: cs, x :: r, hf, ht, i, c, T, v, h1, h2, h3 => by
    obtain ⟨a, b⟩ := hf
    cases x with
    | inl w =>
      cases hc : columnType? c0 with
      | none => rw [hc] at a; cases a
      | some T0 =>
        rw [List.filterMap_cons_some (b := (c0, T0)) (by simp only [hc]; rfl)] at ht
        have t0 : GoogleSql.Core.Row.Typed (w :: FullRow.kept r) (T0 :: (cs.filterMap fun c => (columnType? c).map (c, ·)).map (·.2)) := by simpa only [FullRow.kept, List.filterMap_cons, Sum.getLeft?, List.map_cons] using ht
        obtain ⟨t1, t2⟩ := t0
        cases i with
        | zero => cases h1; cases h3; cases hc.symm.trans h2; exact GoogleSql.Core.Datum.optHasType_iff.1 t1
        | succ i => exact typed_place b t2 (i := i) h1 h2 h3
    | inr u =>
      cases hc : columnType? c0 with
      | some T0 => rw [hc] at a; cases a
      | none =>
        rw [List.filterMap_cons_none (by simp only [hc]; rfl)] at ht
        cases i with
        | zero => cases h3
        | succ i => exact typed_place b (r := r) ht (i := i) h1 h2 h3

/-- **The inputs of a delivered translation are as they are declared**, so nothing has to be asked of their partition columns (`Declared`, `Queried`).

題名: 渡された変換の入力のテーブルは、どの文が見つける内容も宣言のとおりなので、分割の列が日付か時刻を持つことを、別に求めることはない

変数:
* `d` — 渡された変換
* `p` — 場合
* `all` — 契約の定数
* `U` — 値の意味を持たない列の値
* `H` — 文ごとに、その見つけるテーブルの内容。`hH`: 1 回の実行で起こりうるもの
* `t` — 入力のテーブルの宣言
* `k` — 文の名前 -/
theorem declared_conforms {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) (p : String → GoogleSql.Core.Branch)
    (all : List GoogleSql.Core.Contract) (U : Type) (H : String → FullTables U) (hH : d.History p H) (hf : ∀ k, (d.declsAt all p).Fits (H k).kept) (t : Schema.Table) (ht : t ∈ d.inputs) (k : String) :
    Conforms t ((H k).stored t.table) := by
  intro l hl
  obtain ⟨_, a, e⟩ := hl
  cases e
  obtain ⟨rows, b, c⟩ := hH.fits k t (List.mem_append_left _ ht)
  dsimp only at a
  rw [b] at a; cases a
  refine ⟨U, rows, rfl, c, fun r hr => ?_⟩
  have hd : (d.declsAt all p).tables t.table = some ((modelColumns t).map (·.2)) := by
    have hm : t ∈ d.inputs ++ d.present p := List.mem_append_left _ ht
    have hn := step_tables h
    show Option.map _ _ = _
    cases hx : (d.inputs ++ d.present p).find? (fun u => @decide (u.table = t.table) (GoogleSql.Core.nameEq _ _)) with
    | none => exact absurd (List.find?_eq_none.1 hx t hm) (by simp)
    | some u =>
      have hu : u ∈ d.inputs ++ d.states := by
        rcases List.mem_append.1 (List.mem_of_find?_eq_some hx) with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_filter.1 h).1
      have e : u.table = t.table := by simpa using List.find?_some hx
      rw [GoogleSql.Tree.nodup_inj hn hu (List.mem_append_left _ ht) e]; rfl
  obtain ⟨_, x, y⟩ := hf k _ _ hd
  have : _ = _ := (show ((H k) t.table).map (·.map FullRow.kept) = some _ from x)
  rw [b] at this; cases this
  exact fun _ _ _ _ => typed_place (c r hr) (y _ (List.mem_map_of_mem hr)).typed

end Flowtract.Translate
