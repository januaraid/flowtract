import Flowtract.GoogleSql.Tree.Script.DmlWhole
import Flowtract.GoogleSql.Tree.Script.Equiv
import Flowtract.GoogleSql.Tree.Script.PipelineWhole
import Flowtract.GoogleSql.Tree.Script.Runs
import Flowtract.GoogleSql.Tree.Script.Instants

/-!
# Flowtract.GoogleSql.Tree.Script.CommandWhole — every statement of a converted script has a meaning in every part, wherever a run gets to it

`Stmt.whole` and `Pipeline.whole` speak of queries. A script is turned into queries before the conversion; here the same is said of its statements as they were before that: the queries of SET, CREATE TABLE AS, ASSERT and of a condition, the sources and
expressions of INSERT, UPDATE, DELETE and MERGE, the flag of a branch and the tables it leaves as they are.

What it does not say: that every outcome BigQuery has is among those of a part (as for queries); that a statement written into the script stands for what the author wrote (`Script.Read`).
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each World Closure SqlType RunWorld)

/-! ## The parts of a statement -/

/-- 意味: スクリプトの文のどの部分にも、`T` の上で、結果かエラーが少なくとも 1 つあること。使うどの関数にも、どの引数の値でも結果があり、どの書き方にも意味がある。条件の付いた文では、条件のテーブルと、行わないときに残すテーブルも読める。
書くだけで行を読まない TRUNCATE では、対象のテーブルについて何も言わない。 -/
def Command.Answers (M : Meaning) (T : Tables) : Command → Prop
  | .dml t d => (d ≠ .truncate → t.Readable M T ∧ t.scan.Meets (.answered M T)) ∧ d.Fits M T t ∧ d.Meets (.answered M T)
  | .create _ _ _ q | .set _ q | .assert q | .query _ q => q.Fits M T ∧ q.scan.Meets (.answered M T)
  | .empty .. | .drop .. => True
  | .gated f c => (∃ r, T f r) ∧ (∃ ts, c.kept = some ts ∧ ∀ t ∈ ts, t.Readable M T ∧ t.scan.Meets (.answered M T)) ∧ c.Answers M T

/-- **No part of a statement is without an outcome.** `E` are the functions of outside, which the way of writing a query anew depends on (`Command.plain`). The names of tables may be others than the author's, one for each: the pipeline has a name of its own for every
state of a table.

意味: スクリプトの文 `c` に結果かエラーが少なくとも 1 つあり、`c` を、読むテーブルの名前だけを替えて（どの名前も、替えた先で同じ内容を持つ）、変換が読む形に書き直したものが、`c` とちょうど同じ結果を許し、そのどの部分にも、結果かエラーが少なくとも 1 つあること。 -/
structure Command.Whole (E : List Extern) (M : Meaning) (T : Tables) (c : Command) : Prop where
  runs : ∃ res, Command.Ev M T c res
  parts : ∃ (p : String → Bool) (σ : String → String) (T' : Tables), c.only p = true ∧ SameTables p σ T T' ∧ (∀ res, Command.Ev M T c res ↔ Command.Ev M T' ((c.rename σ).plain E) res) ∧
    ((c.rename σ).plain E).Answers M T'

section
variable {M : Meaning} {T : Tables}

theorem put_run {ts : List SqlType} {E : Except Err (List (List Value)) → Prop} (h : ∃ res, E res) : ∃ r, Put ts E r := let ⟨res, h⟩ := h; ⟨_, res, h, rfl⟩

theorem Target.all_run {t : Target} (h : t.Readable M T) (hm : t.scan.Meets (.answered M T)) : ∃ r, Put t.types (Stmt.Ev M T t.all) r :=
  put_run (Stmt.outcome (q := t.all) hm ⟨h.1, fun c hc => by
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
    exact h.2 (List.mem_map_of_mem (f := (·.id)) hc')⟩)

theorem unmoved_run : ∀ {ts : List Target}, (∀ t ∈ ts, t.Readable M T ∧ t.scan.Meets (.answered M T)) → ∃ r, Unmoved M T ts r
  | [], _ => ⟨_, .nil⟩
  | t :: ts, h => by
    obtain ⟨r, h1⟩ := Target.all_run (h t (.head _)).1 (h t (.head _)).2
    obtain ⟨r', h2⟩ := unmoved_run fun t ht => h t (.tail _ ht)
    cases r with
    | error e => exact ⟨_, .err h1⟩
    | ok rows => cases r' with
      | error e => exact ⟨_, .later h1 h2⟩
      | ok rs => exact ⟨_, .cons h1 h2⟩

end

section
variable {D : Decls} {w : World} {node : String} {T : Tables}

/-- **A statement all of whose parts have an outcome has one.**

題名: どの部分にも結果があると言える文には、結果かエラーがある

変数:
* `D` — テーブルと外部の処理の宣言
* `w` — 契約に従う世界
* `node` — 文を実行するノード
* `T` — 読めるテーブルの内容
* `c` — スクリプトの文 -/
theorem Command.outcome : ∀ {c : Command}, c.sound = true → (∀ n q, c ≠ .drop n q) → (c.plain D.externs).Answers (meaning D w node) T → ∃ res, Command.Ev (meaning D w node) T c res := by
  have query : ∀ {q : Stmt}, (q.plain D.externs).Fits (meaning D w node) T ∧ (q.plain D.externs).scan.Meets (.answered (meaning D w node) T) → ∃ res, Stmt.Ev (meaning D w node) T q res := fun h =>
    let ⟨res, h1⟩ := Stmt.outcome h.2 h.1; ⟨res, Stmt.plain_ev.2 h1⟩
  intro c
  induction c with
  | dml t d =>
    intro hs _ ⟨h1, h2, h3⟩
    have : ∃ res, Dml.Ev (meaning D w node) (.mk T []) t (d.plain D.externs) res := by
      by_cases e : d.plain D.externs = .truncate
      · rw [e]; exact ⟨_, .truncate⟩
      · exact Dml.outcome (h1 e).2 h3 (h1 e).1 h2
    obtain ⟨res, h4⟩ := this
    obtain ⟨r, h5⟩ := put_run (ts := t.types) ⟨res, Dml.plain_ev.2 h4⟩
    cases r with
    | ok => exact ⟨_, .dml h5⟩
    | error => exact ⟨_, .dmlErr h5⟩
  | create n m p q =>
    intro _ _ h
    obtain ⟨r, h5⟩ := put_run (ts := q.types) (query h)
    cases r with
    | ok => exact ⟨_, .create h5⟩
    | error => exact ⟨_, .createErr h5⟩
  | query b q =>
    intro _ _ h
    obtain ⟨r, h5⟩ := put_run (ts := q.types) (query h)
    cases r with
    | ok => exact ⟨_, .query h5⟩
    | error => exact ⟨_, .queryErr h5⟩
  | set ns q =>
    intro hs _ h
    simp only [Command.sound, Bool.and_eq_true] at hs
    obtain ⟨r, h5⟩ := put_run (ts := q.types) (query h)
    cases r with
    | ok =>
      obtain ⟨v, rfl, _⟩ := put_single hs.1.2 h5
      exact ⟨_, .set h5⟩
    | error => exact ⟨_, .setErr h5⟩
  | assert q =>
    intro hs _ h
    simp only [Command.sound, Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨r, h5⟩ := query h
    cases r with
    | ok =>
      obtain ⟨v, rfl, hl⟩ := stmt_single hs.1.2 h5
      rw [hs.2] at hl
      obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hl
      by_cases hv : v = some (.bool true)
      · subst hv; exact ⟨_, .assert h5⟩
      · exact ⟨_, .assertFails h5 hv⟩
    | error => exact ⟨_, .assertErr h5⟩
  | empty => exact fun _ _ _ => ⟨_, .empty⟩
  | drop n q => exact fun _ h _ => absurd rfl (h n q)
  | gated f c ih =>
    intro hs _ ⟨⟨r, h1⟩, ⟨ts, h2, h3⟩, h4⟩
    simp only [Command.sound, Bool.and_eq_true] at hs
    cases r with
    | error => exact ⟨_, .flagErr h1⟩
    | ok l =>
      by_cases ho : Opened l
      · obtain ⟨res, h5⟩ := ih hs.1 (fun n q e => by subst e; cases hs.2) h4
        exact ⟨_, .taken h1 ho h5⟩
      · obtain ⟨res, h5⟩ := unmoved_run h3
        exact ⟨_, .shut h1 ho (Command.plain_kept.symm.trans h2) h5⟩

/-! ## From the queries of a statement to the statement -/

theorem Stmt.Whole.good {q : Stmt} (h : q.Whole D.externs (meaning D w node) T) : q.scan.Good D w node T := ⟨h.parts.1, h.calls⟩

theorem Dml.Good.answers {t : Target} {d : Dml} (ht : t.Sound) (h : d.Good D w node T t) : (Command.plain D.externs (.dml t d)).Answers (meaning D w node) T := by
  refine ⟨fun hd => ?_, h.1, h.2.1⟩
  have h1 := h.2.2 fun e => hd (by rw [e]; rfl)
  exact ⟨⟨h1.1, fun i hi => (Target.head_ids ht).symm ▸ hi⟩, h1.2⟩

/-- 題名: 条件の付いていない文を直した問い合わせのどの部分にも意味があるなら、文のどの部分にも意味がある -/
theorem Command.answers_plain {c : Command} (hs : c.sound = true) (hc : ∀ f c', c ≠ .gated f c') {vers : List String} {h : String}
    (hx : ∀ x ∈ (c.nodes vers h).1, x.stmt.Whole D.externs (meaning D w node) T) : (c.plain D.externs).Answers (meaning D w node) T := by
  have query : ∀ {q : Stmt}, q.Whole D.externs (meaning D w node) T → (q.plain D.externs).Fits (meaning D w node) T ∧ (q.plain D.externs).scan.Meets (.answered (meaning D w node) T) := fun h => ⟨h.parts, h.calls⟩
  cases c with
  | gated f c => exact absurd rfl (hc f c)
  | empty | drop => trivial
  | create | query | assert => exact query (hx _ (.head _))
  | set ns q => cases ns with
    | nil => exact query (hx _ (.head _))
    | cons n ns => cases ns with
      | nil => exact query (hx _ (.head _))
      | cons => exact query (hx _ (.head _))
  | dml t d =>
    simp only [Command.sound, Bool.and_eq_true] at hs
    have ht := Target.sound_iff.1 hs.1
    refine Dml.Good.answers ht ?_
    cases d with
    | insert src => exact insert_good hs.2 (hx _ (.head _)).good
    | update c sets => exact update_good ht hs.2 (hx _ (.head _)).good
    | delete c => exact delete_good (hx _ (.head _)).good
    | truncate => exact ⟨trivial, trivial, fun h => absurd rfl h⟩
    | merge s on cs => exact merge_good ht hs.2 (hx _ (.tail _ (.head _))).good (hx _ (.head _)).good.analytic

end

/-! ## The tables a branch leaves -/

theorem lookup_version {β : Type} : ∀ {vs : List String} {ns : List β} {i : Nat} {v : String} {n : β}, vs.Nodup → vs[i]? = some v → ns[i]? = some n → (vs.zip ns).lookup v = some n
  | [], _, _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, _, h => by simp at h
  | a :: vs, b :: ns, 0, v, n, _, h1, h2 => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
    subst h1 h2; simp
  | a :: vs, b :: ns, i + 1, v, n, hn, h1, h2 => by
    simp only [List.getElem?_cons_succ] at h1 h2
    have hv : v ≠ a := fun e => (List.nodup_cons.1 hn).1 (e ▸ List.mem_of_getElem? h1)
    rw [List.zip_cons_cons, List.lookup_cons, beq_eq_false_iff_ne.2 hv]
    exact lookup_version (List.nodup_cons.1 hn).2 h1 h2

/-- Every table a statement leaves as it is has a node that reads it then. -/
theorem kept_node {c : Command} (hs : c.sound = true) {vers : List String} {h : String} (hl : vers.length = c.writes.length) (hn : vers.Nodup) {ts : List Target} (hk : c.kept = some ts) :
    ∀ t ∈ ts, AllKept t.cols ∧ ∃ x ∈ (c.nodes vers h).1, (vers.zip (ts.map (·.name))).lookup x.name = some t.name ∧
      x.stmt.output.length = t.cols.length ∧ ∀ c ∈ x.stmt.output, c.2.type.sql?.isSome = true := by
  cases c with
  | create | empty | drop | gated => cases hk
  | assert | query => cases hk; nofun
  | dml t d =>
    cases hk
    intro t ht
    obtain rfl := List.mem_singleton.1 ht
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 (hl.trans rfl)
    simp only [Command.sound, Bool.and_eq_true] at hs
    have hk := (Target.sound_iff.1 hs.1).types
    refine ⟨hk, ?_⟩
    have ho : ∀ s, ∀ c ∈ (stmtOf t.cols s).output, c.2.type.sql?.isSome = true := fun _ c hc => by
      obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
      exact hk c' hc'
    have hv : ([v].zip ([t].map (·.name))).lookup v = some t.name := by simp
    cases d with
    | insert | delete | truncate => exact ⟨_, .head _, hv, by simp [stmtOf], ho _⟩
    | update =>
      refine ⟨_, .head _, hv, by simp [fresh_length], fun c hc => ?_⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
      obtain ⟨-, d, hd, e⟩ := mem_fresh (List.of_mem_zip hp).2
      exact e ▸ hk d hd
    | merge => exact ⟨_, .tail _ (.tail _ (.head _)), hv, by simp [stmtOf], ho _⟩
  | set ns q =>
    cases hk
    simp only [Command.sound, Bool.and_eq_true, beq_iff_eq] at hs
    simp only [Command.writes] at hl
    intro t ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hp
    obtain ⟨n, o⟩ := p
    obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.1 hi
    have hq := hs.1.1
    simp only [Stmt.kept, Bool.and_eq_true, List.all_eq_true] at hq
    refine ⟨fun c hc => by obtain rfl := List.mem_singleton.1 hc; exact hq.2 _ (List.mem_of_getElem? h2), ?_⟩
    have hi1 : i < vers.length := by rw [hl]; exact (List.getElem?_eq_some_iff.1 h1).1
    have h3 : vers[i]? = some vers[i] := List.getElem?_eq_getElem hi1
    have hv : (vers.zip (((ns.zip q.output).map fun p => (⟨p.1, [p.2.2], []⟩ : Target)).map (·.name))).lookup vers[i] = some n :=
      lookup_version hn h3 (by rw [List.map_map, List.getElem?_map, hi]; rfl)
    rcases ns with _ | ⟨a, _ | ⟨b, ns⟩⟩
    · simp at h1
    · obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 (hl.trans rfl)
      obtain rfl : i = 0 := by simpa using hi1
      exact ⟨_, .head _, hv, hs.2, hq.2⟩
    · refine ⟨nth h ((vers[i], o), i), .tail _ (List.mem_map.2 ⟨((vers[i], o), i), ?_, rfl⟩), hv, rfl, fun c hc => ?_⟩
      · exact List.mem_zipIdx_iff_getElem?.2 (List.getElem?_zip_eq_some.2 ⟨h3, h2⟩)
      · obtain rfl := List.mem_singleton.1 hc
        exact hq.2 _ (List.mem_of_getElem? h2)

theorem at_range {cs : List Col} (h : AllKept cs) : ∀ {is : List Nat}, is.length = cs.length → (⟨cs, false, []⟩ : Head).at is = is := by
  intro is hl
  have : ∀ {cs : List Col}, AllKept cs → ∀ {is : List Nat}, is.length = cs.length → ((cs.zip is).filter (·.1.type.sql?.isSome)).map (·.2) = is := by
    intro cs
    induction cs with
    | nil => intro _ is hl; simp [List.length_eq_zero_iff.1 hl]
    | cons c cs ih => intro h is hl; cases is with
      | nil => simp at hl
      | cons i is => simp [h c (.head _), ih (fun c hc => h c (.tail _ hc)) (is := is) (by simpa using hl)]
  simpa [Head.at, Head.all] using this h hl

/-- What the reading of the version before says of the table. -/
theorem keeps_readable {D : Decls} {w : World} {node : String} {T : Tables} {s : Stmt} {t : Target} (h : (s.keeps t.name).Whole D.externs (meaning D w node) T) (ht : AllKept t.cols) (hl : s.output.length = t.cols.length)
    (hs : ∀ c ∈ s.output, c.2.type.sql?.isSome = true) : t.Readable (meaning D w node) T ∧ t.scan.Meets (.answered (meaning D w node) T) := by
  have hc : ∀ {cs : List Col}, AllKept cs → (⟨cs, false, []⟩ : Head).cols = cs := fun h => List.filter_eq_self.2 h
  have key : ∀ {cs : List Col}, AllKept cs → cs.length = t.cols.length → (Scan.table ⟨cs, false, []⟩ t.name "" (List.range cs.length)).Fits (meaning D w node) (.of T) [] → t.scan.Fits (meaning D w node) (.of T) [] := by
    intro cs h1 h2 h3
    have e := at_range h1 (is := List.range t.cols.length) (by rw [List.length_range, h2])
    simp only [Target.scan, Scan.Fits, at_range ht List.length_range, hc ht, hc h1, List.length_range, h2, e] at h3 ⊢
    exact h3
  refine ⟨⟨key (fun c hc => ?_) ?_ h.parts.1, fun i hi => ?_⟩, h.calls⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
    exact hs _ (List.fst_mem_of_mem_zipIdx hp)
  · simp [hl]
  · show i ∈ ((⟨t.cols, false, []⟩ : Head).cols).map (·.id)
    rw [hc ht]; exact hi

/-! ## The statements of a converted script -/

/-- 意味: `T` のうち、名前 `new` のテーブルを空にしたもの。 -/
def Tables.blank (T : Tables) (new : List String) : Tables := fun n r => if n ∈ new then r = .ok [] else T n r

section
variable {D D0 : Decls} {w : World} {node : String} {T : Tables}

theorem nodes_new : ∀ {ns after : List Node} {D : Decls} {C : Core.Decls} {vs : Core.Views} {cl : Closure}, (∀ x ∈ ns, x.isView = false) → nodesConv D C vs (ns ++ after) = .ok cl → ∀ x ∈ ns, D.tables x.name = none
  | [], _, _, _, _, _, _, _ => nofun
  | y :: ns, after, D, C, vs, cl, hv, h => by
    obtain ⟨h0, cols, q, cl', -, -, -, -, h⟩ := nodesConv_cons h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h0
    · rcases h with ⟨h1, _⟩ | ⟨_, h1, _⟩
      · rw [hv y (.head _)] at h1; cases h1
      · have h2 := nodes_new (fun x hx => hv x (.tail _ hx)) h1 x hx
        simp only [Decls.add] at h2
        split at h2
        · cases h2
        · exact h2

/-- 意味: ノードの文と、条件が閉じているときに読む文に、`Stmt.Whole` が成り立ち、条件のテーブルに内容かエラーがあること。 -/
def Node.Ready (E : List Extern) (M : Meaning) (T : Tables) (x : Node) : Prop := x.Whole E M T ∧ ∀ g, x.gate = some g → ∃ r, T g.flag r

/-- The nodes of one statement, on tables where those of the same statement are empty. -/
theorem nodes_ready (hw : Regular D0 w) (hN : Silent (meaning D0 w node)) : ∀ {ns after : List Node} {D : Decls} {C : Core.Decls} {vs : Core.Views} {cl : Closure}, (∀ x ∈ ns, x.isView = false) → nodesConv D C vs (ns ++ after) = .ok cl →
    (D.externs = D0.externs ∧ D.models = D0.models ∧ D.contracts = D0.contracts) → TablesFull D T → (∀ x ∈ ns, ∀ r, T x.name r ↔ r = .ok []) → ∀ x ∈ ns, x.Ready D0.externs (meaning D0 w node) T
  | [], _, _, _, _, _, _, _, _, _, _ => nofun
  | y :: ns, after, D, C, vs, cl, hv, h, hD, hT, he => by
    obtain ⟨-, cols, q, cl', h2, -, -, hg, h⟩ := nodesConv_cons h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · refine ⟨Node.whole_of hw hN hD hT h2 hg, fun g h3 => ?_⟩
      unfold Node.gated at hg
      rw [h3] at hg
      simp only [Option.all_some, Bool.and_eq_true, decide_eq_true_eq] at hg
      cases h4 : D.tables g.flag with
      | none => rw [h4] at hg; simp at hg
      | some l => exact (hT _ l h4).1
    · rcases h with ⟨h1, _⟩ | ⟨_, h1, _⟩
      · rw [hv y (.head _)] at h1; cases h1
      · refine nodes_ready hw hN (fun x hx => hv x (.tail _ hx)) h1 hD (tables_full hT (fun _ _ _ => .rfl) ⟨_, (he y (.head _) _).2 rfl⟩ fun t ht => ?_) (fun x hx => he x (.tail _ hx)) x hx
        cases (he y (.head _) _).1 ht
        exact ⟨[], rfl, nofun⟩

/-- **Every part of a statement whose nodes the conversion accepts has an outcome.**

題名: 文を直したノードを変換が受け付けたなら、文のどの部分にも、文が読む内容の上での意味がある -/
theorem Command.answers {c : Command} (hs : c.sound = true) {vers : List String} {h : String} (hl : vers.length = c.writes.length) (hn : vers.Nodup)
    (hx : ∀ x ∈ (c.nodes vers h).1, x.Ready D.externs (meaning D w node) T) : (c.plain D.externs).Answers (meaning D w node) T := by
  by_cases hc : ∀ f c', c ≠ .gated f c'
  · exact c.answers_plain hs hc fun x h => (hx x h).1.1
  · simp only [ne_eq, Classical.not_forall, Classical.not_not] at hc
    obtain ⟨f, c', rfl⟩ := hc
    simp only [Command.sound, Bool.and_eq_true, Option.isSome_iff_exists] at hs
    obtain ⟨hs, ts, hk⟩ := hs
    have under : ∀ x ∈ (c'.nodes vers h).1, (Node.under f (vers.zip (ts.map (·.name))) x).Ready D.externs (meaning D w node) T := fun x hm =>
      hx _ (List.mem_map.2 ⟨x, hm, by rw [hk]; rfl⟩)
    refine ⟨?_, ⟨ts, Command.plain_kept.trans hk, fun t ht => ?_⟩, c'.answers_plain hs (fun g d e => by subst e; cases hk) fun x hm => (under x hm).1.1⟩
    · obtain ⟨x, hm⟩ : ∃ x, x ∈ (c'.nodes vers h).1 := by
        cases c' with
        | create | empty | drop | gated => cases hk
        | assert | query => exact ⟨_, .head _⟩
        | dml t d => cases d <;> exact ⟨_, .head _⟩
        | set ns q => rcases ns with _ | ⟨a, _ | ⟨b, ns⟩⟩ <;> exact ⟨_, .head _⟩
      exact (under x hm).2 _ rfl
    · obtain ⟨h1, x, hm, h2, h3, h4⟩ := kept_node hs (h := h) hl hn hk t ht
      exact keeps_readable ((under x hm).1.2 _ t.name rfl h2) h1 h3 h4

/-- **One statement of a script**, where the run stands before it. -/
theorem write_whole {its0 its : List (String × Item)} {start s s' : Names} {st : State} {may : List String} {version : String → String} {h : String} {c : Command} {ns after : List Node} {m : String}
    {C : Core.Decls} {vs : Core.Views} {cl : Closure} (hw : Regular D0 w) (hN : Silent (meaning D0 w node)) (hwr : c.write may s version h = .ok (ns, m, s')) (hd : ∀ n q, c ≠ .drop n q)
    (hk : Keeps T its0 start s st its) (hc : nodesConv D C vs (ns ++ after) = .ok cl) (hD : D.externs = D0.externs ∧ D.models = D0.models ∧ D.contracts = D0.contracts)
    (hT : TablesFull D (seen T (meaning D0 w node) its)) : c.Whole D0.externs (meaning D0 w node) (st.tables (before T its0 start (meaning D0 w node))) := by
  obtain ⟨rfl, rfl, rfl, -, w2, ⟨w3, wr, wn⟩, -, w5, w6, -⟩ := write_spec hwr
  let new := ((c.rename s.now).nodes (c.writes.map version) h).1.map (·.name)
  have hr : ∀ {n}, s.reads new n = true → s.now n ∉ new ∧ s.reads [] n = true := by
    intro n hn
    simp only [Names.reads, Bool.and_eq_true, Bool.or_eq_true, List.nil_append] at hn ⊢
    have h1 : (s.cur.lookup n).isSome = true ∨ n ∉ new ++ s.used := by simpa using hn.2
    refine ⟨hk.now_new w6 (h1.imp id fun h2 h3 => h2 (List.mem_append_left _ h3)), hn.1, h1.imp id fun h2 => ?_⟩
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
    exact fun h3 => h2 (List.mem_append_right _ h3)
  let T' := (seen T (meaning D0 w node) its).blank new
  have same : SameTables (s.reads new) s.now (st.tables (before T its0 start (meaning D0 w node))) T' :=
    ⟨fun n hn r => by
      refine (hk.same n (hr hn).2 _ r).trans ?_
      show _ ↔ (if s.now n ∈ new then _ else _)
      rw [ite_eq_right (hr hn).1], wr, wn⟩
  have ev : ∀ res, Command.Ev (meaning D0 w node) (st.tables (before T its0 start (meaning D0 w node))) c res ↔ Command.Ev (meaning D0 w node) T' (c.rename s.now) res := fun _ =>
    Command.ev_rename (τ := s.back) same (fun n hn => hk.back hn) w3
  have tables := (c.rename s.now).nodes_tables (vers := c.writes.map version) (h := h)
  have full : TablesFull D T' := fun n l hl => by
    have h1 : n ∉ new := fun h2 => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h2
      rw [nodes_new tables hc x hx] at hl; cases hl
    have h2 : ∀ r, T' n r ↔ seen T (meaning D0 w node) its n r := fun r => by show (if n ∈ new then _ else _) ↔ _; rw [ite_eq_right h1]
    obtain ⟨⟨r, h3⟩, h4⟩ := hT n l hl
    exact ⟨⟨r, (h2 r).2 h3⟩, fun t ht => h4 t ((h2 _).1 ht)⟩
  have ans := Command.answers (D := D0) (T := T') (w := w) (node := node) w2 (by rw [Command.rename_writes, List.length_map]) w5
    (nodes_ready hw hN tables hc hD full fun x hx r => by show (if x.name ∈ new then _ else _) ↔ _; rw [ite_eq_left (List.mem_map_of_mem hx)])
  obtain ⟨res, h1⟩ := Command.outcome w2 (fun n q e => by cases c <;> first | exact hd _ _ rfl | cases e) ans
  exact ⟨⟨res, (ev res).2 h1⟩, _, _, _, w3, same, fun res => (ev res).trans Command.plain_ev, ans⟩

end

section
variable {D D0 : Decls} {E : RunWorld} {T : Tables} {its0 its : List (String × Item)} {start s s' : Names} {st st1 : State}

/-- A statement that runs is written, and is no DROP. -/
theorem step_write {may : List String} {version : String → String} {h : String} {c : Command} {ns : List Node} {m : String} (hs : c.step may s version h = .ok (ns, m, s')) (hk : Keeps T its0 start s st its)
    (hr : c.runs (start.has.lookup ·) st) : c.write may s version h = .ok (ns, m, s') ∧ ∀ n q, c ≠ .drop n q := by
  have hd : ∀ n q, c ≠ .drop n q := fun n q e => by subst e; exact hr
  refine ⟨?_, hd⟩
  have hs' : (match c.creates with
    | some (n, m, p) =>
      if m = CreateMode.replace || s.there n p == some false then c.write may s version h
      else if m = CreateMode.keep && s.there n p == some true then .ok ([], h, s)
      else noScript "CREATE TABLE" n "OR REPLACE, or a table that is known not to exist"
    | none => c.write may s version h) = .ok (ns, m, s') := by
    cases c <;> first | exact absurd rfl (hd _ _) | exact hs
  split at hs'
  · rename_i n md p h1
    split at hs'
    · exact hs'
    · split at hs'
      · rename_i h3
        have h3 : md = .keep ∧ s.there n p = some true := by simpa using h3
        rcases (runs_iff hd).1 hr _ _ _ h1 with h4 | h4
        · rw [h3.1] at h4; cases h4
        · exact absurd ((hk.there _ _).trans h3.2) h4
      · cases hs'
  · exact hs'

/-- **Every statement of a script that a run gets to**, from the states the statements before may leave. -/
theorem steps_whole (hE : ∀ n, Regular D0 (E.at n)) (hN : ∀ n, Silent (meaning D0 (E.at n) n)) (hP : ∀ n, Helpers (meaning D0 (E.at n) n)) {may : List String} {others : List (String × String)} {target final : String}
    {c : Command} {cs' : List Command} {after : List Node} : ∀ (cs : List Command) {i : Nat} {s : Names} {st : State} {its : List (String × Item)} {ns : List Node} {ms : List String} {D : Decls} {C : Core.Decls} {vs : Core.Views} {cl : Closure},
    Script.steps may others target final i s (cs ++ c :: cs') = .ok (ns, ms, s') → Keeps T its0 start s st its → nodesConv D C vs (ns ++ after) = .ok cl →
    (D.externs = D0.externs ∧ D.models = D0.models ∧ D.contracts = D0.contracts) → (∀ n, TablesFull D (seen T (meaning D0 (E.at n) n) its)) →
    Script.Ev (start.has.lookup ·) (before T its0 start) st (withMeaning (fun n => meaning D0 (E.at n) n) ms cs) (st1, none) → c.runs (start.has.lookup ·) st1 →
    ∃ m, ms[cs.length]? = some m ∧ c.Whole D0.externs (meaning D0 (E.at m) m) (st1.tables (before T its0 start (meaning D0 (E.at m) m)))
  | [], i, s, st, its, ns, ms, D, C, vs, cl, h, hk, hc, hD, hT, hr, hc1 => by
    unfold Script.steps at h
    obtain ⟨⟨n1, m1, s1⟩, h1, h⟩ := bind_ok.1 h
    obtain ⟨⟨n2, m2, s2⟩, h2, h⟩ := bind_ok.1 h
    cases h
    have e : withMeaning (fun n => meaning D0 (E.at n) n) (m1 :: m2) [] = [] := rfl
    rw [e] at hr
    cases hr
    obtain ⟨h3, h4⟩ := step_write h1 hk hc1
    rw [List.append_assoc] at hc
    exact ⟨m1, rfl, write_whole (hE m1) (hN m1) h3 h4 hk hc hD (hT m1)⟩
  | c0 :: cs, i, s, st, its, ns, ms, D, C, vs, cl, h, hk, hc, hD, hT, hr, hc1 => by
    rw [List.cons_append] at h
    unfold Script.steps at h
    obtain ⟨⟨n1, m1, s1⟩, h1, h⟩ := bind_ok.1 h
    obtain ⟨⟨n2, m2, s2⟩, h2, h⟩ := bind_ok.1 h
    cases h
    rw [List.append_assoc] at hc
    cases hr with
    | next h4 h5 =>
      obtain ⟨its1, h6, h7⟩ := (step_ok (M := fun n => meaning D0 (E.at n) n) hP h1 hk).forth _ h4
      obtain ⟨D', C', vs', cl', h8, hD', hT'⟩ := Nodes.full (H := fun _ => T) hE hN n1 hc hD hT (Nodes.evAt_const.2 h6)
      obtain ⟨m, h9, h10⟩ := steps_whole hE hN hP cs h2 (h7 T hk) h8 hD' hT' h5 hc1
      exact ⟨m, by simpa using h9, h10⟩

/-- **Every statement of the script of a node that a run gets to.** `its`: what the nodes before have left. -/
theorem Turned.whole (hE : ∀ n, Regular D0 (E.at n)) (hN : ∀ n, Silent (meaning D0 (E.at n) n)) (hP : ∀ n, Helpers (meaning D0 (E.at n) n)) {names : List String} {ns after : List Node} {outs : List (String × String)}
    {cs cs' : List Command} {c : Command} {ms : List String} (h : Turned T names ns (.script start outs (cs ++ c :: cs') ms)) (hi : ∀ n ∈ names, its.lookup n = none) {C : Core.Decls} {vs : Core.Views} {cl : Closure}
    (hc : nodesConv D C vs (ns ++ after) = .ok cl) (hD : D.externs = D0.externs ∧ D.models = D0.models ∧ D.contracts = D0.contracts) (hT : ∀ n, TablesFull D (seen T (meaning D0 (E.at n) n) its))
    (hr : Script.Ev (start.has.lookup ·) (before T its start) [] (withMeaning (fun n => meaning D0 (E.at n) n) ms cs) (st1, none)) (hc1 : c.runs (start.has.lookup ·) st1) :
    ∃ m, ms[cs.length]? = some m ∧ c.Whole D0.externs (meaning D0 (E.at m) m) (st1.tables (before T its start (meaning D0 (E.at m) m))) := by
  cases h with
  | script h1 h2 =>
    obtain ⟨_, h3, hk, _⟩ := nodes_spec h1
    exact steps_whole hE hN hP cs h3 (hk (h2 its hi)) hc hD hT hr hc1
  | tables h1 _ h2 =>
    obtain ⟨h3, hk, _⟩ := tables_spec h1
    exact steps_whole hE hN hP cs h3 (hk (h2 its hi)) hc hD hT hr hc1

end

end Flowtract.GoogleSql.Tree
