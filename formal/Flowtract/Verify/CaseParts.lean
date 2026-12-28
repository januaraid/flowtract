import Flowtract.Verify.Cases
import Flowtract.GoogleSql.Core.Exchange

/-!
# Flowtract.Verify.CaseParts — the goals of a pipeline with cases, case by case

`Program.postGoal` speaks of every case. Here is how it is put together from separate proofs, and what each of them is worth:

* `Program.postGoal_parts`, `Program.runGoal_parts` — creation, update and full refresh, each proved apart, are the goal;
* `Program.after_every_run_parts` — what holds after every sequence of runs, from a proof about the creation and one about the runs on
  a table that is there. The two may prove different statements;
* `Halves` — neither of the two is enough alone;
* `Program.goals_without_refresh` — a full refresh with the result of the creation needs no proof of its own, also if its queries are written
  in another way.
-/

namespace Flowtract.Verify

open Flowtract.GoogleSql.Core

section
variable {P : Program} {all : List GoogleSql.Core.Contract} {rd : ReqDef} {as : List AssumptionDef}

/-! ## The goal is the goals of its cases -/

/-- 題名: 事後条件の証明目標は、作成の場合、更新の場合、テーブルがあるときの全件更新の場合の証明目標がそろうことと同じである

**Proved apart, proved together.** `n` is any node with a state; the other nodes keep all their cases in each part.

変数:
* `n` — 場合を分けるノードの名前。例: `mart.daily_sales` -/
theorem Program.postGoal_parts (n : String) : P.postGoal all rd as ↔
    (∀ p : Case, (p n).present = false → Verify.postGoal (P.at p) all rd as) ∧
    (∀ p : Case, (p n).present = true → (p n).refresh = false → Verify.postGoal (P.at p) all rd as) ∧
    (∀ p : Case, (p n).present = true → (p n).refresh = true → Verify.postGoal (P.at p) all rd as) := by
  refine ⟨fun h => ⟨fun p _ => h p, fun p _ _ => h p, fun p _ _ => h p⟩, fun ⟨h1, h2, h3⟩ p => ?_⟩
  cases a : (p n).present with
  | false => exact h1 p a
  | true => cases b : (p n).refresh with
    | false => exact h2 p a b
    | true => exact h3 p a b

/-- 題名: 正常実行の証明目標は、作成の場合、更新の場合、テーブルがあるときの全件更新の場合の証明目標がそろうことと同じである

変数:
* `n` — 場合を分けるノードの名前。例: `mart.daily_sales` -/
theorem Program.runGoal_parts (n : String) : P.runGoal all as ↔
    (∀ p : Case, (p n).present = false → Verify.runGoal (P.at p) all as) ∧
    (∀ p : Case, (p n).present = true → (p n).refresh = false → Verify.runGoal (P.at p) all as) ∧
    (∀ p : Case, (p n).present = true → (p n).refresh = true → Verify.runGoal (P.at p) all as) := by
  refine ⟨fun h => ⟨fun p _ => h p, fun p _ _ => h p, fun p _ _ => h p⟩, fun ⟨h1, h2, h3⟩ p => ?_⟩
  cases a : (p n).present with
  | false => exact h1 p a
  | true => cases b : (p n).refresh with
    | false => exact h2 p a b
    | true => exact h3 p a b

/-- 題名: 作成についての証明と、性質を持つ内容からの実行についての証明が別々にあれば、性質は、何回実行した後にも成り立つ

**The two halves, proved apart.** The creation is proved without an assumption on the content before the run, and the two requirement statements may differ;
each has to contain the property.

述べていないこと: どの実行も、`as` の前提を満たすこと。テーブルが、パイプラインの外から書き換えられないこと。

変数:
* `inv` — テーブルの内容の性質。例: 「注文 ID は重複しない」
* `h₁` — テーブルがまだ無い場合の証明目標の証明
* `h₂` — テーブルがあり、その内容が `inv` を満たす場合の証明目標の証明。更新と全件更新を含む
* `start` — 最初の実行の前にある内容についての条件。例: 何も無いなら、常に偽 -/
theorem Program.after_every_run_parts {rd₁ rd₂ : ReqDef} {n : String} {inv start : Table → Prop} (hs : ∀ t, start t → inv t)
    (h₁ : ∀ p : Case, (p n).present = false → Verify.postGoal (P.at p) all rd₁ as)
    (h₂ : ∀ p : Case, (p n).present = true → Verify.postGoal (P.at p) all rd₂ (stateSatisfies n inv :: as))
    (i₁ : ∀ [RunMoment] db t, rd₁.post db t → inv t) (i₂ : ∀ [RunMoment] db t, rd₂.post db t → inv t) :
    ∀ {t}, P.Reached all as n start t → inv t :=
  Program.after_every_run (rd := { rd₁ with post := fun _ t => inv t }) hs
    (fun p E db st hr ok => by
      letI : RunMoment := P.moment E
      cases a : (p n).present with
      | false => exact i₁ db _ (h₁ p a E db st (hr.mono fun _ hx => List.mem_cons_of_mem _ hx) ok)
      | true => exact i₂ db _ (h₂ p a E db st hr ok))
    fun _ _ h => h

/-! ## A full refresh with the result of the creation -/

/-- 意味: データベース `db` から、名前 `n` のテーブルを除いたもの。 -/
def without (n : String) (db : Database) : Database := fun m => if m = n then none else db m

theorem without_other {n m : String} {db : Database} (h : m ≠ n) : without n db m = db m := by simp only [without, h, ↓reduceIte]

theorem without_self {n : String} {db : Database} : without n db n = none := by simp only [without, ↓reduceIte]

/-- A run that meets the premises still meets them as a creation, on the input without the content before the run. -/
theorem runs_creation (hw : P.WellTyped all) {n : String} {u : Update} (hm : (n, .kept u) ∈ P.nodes) {p q : Case}
    (hq : q n = ⟨false, false⟩) (hpq : ∀ m, m ≠ n → q m = p m) {E : RunWorld} {db : Database} {st st' : Nat → Step}
    (hr : Runs (P.at p) all as E db st) (hfree : ∀ x ∈ P.among, n ≠ x.1 ∧ n ∉ x.2) (hnam : ∀ db, NamedBy (P.amongAt p) db → NamedBy (P.amongAt q) db) (hs : NoSize (Closure.run E (P.at q).nodes (P.at q).target st' (without n db)).errs) :
    Runs (P.at q) all as E (without n db) st' := by
  refine ⟨hr.world, ⟨fun t ht => ?_, fun a ha => ?_⟩, fun m hx => ?_, Closure.sizes_enough.2 hs, hr.clock, fun x hx => ?_⟩
  · have key : t.table ≠ n ∧ t ∈ (P.at p).inputs := by
      rcases List.mem_append.1 ht with ht | ht
      · refine ⟨fun e => ?_, List.mem_append_left _ ht⟩
        have h1 := hw.nodes.inputs n (Stages.state_mem_names hm)
        simp only [Program.decls, Model.decls, Option.map_eq_none_iff, List.find?_eq_none] at h1
        exact h1 t ht (by simp [e])
      · obtain ⟨h1, h2⟩ := List.mem_filter.1 ht
        have h2 : (q t.table).present = true := h2
        have ne : t.table ≠ n := fun e => by rw [e, hq] at h2; cases h2
        rw [hpq _ ne] at h2
        exact ⟨ne, List.mem_append_right _ (List.mem_filter.2 ⟨h1, h2⟩)⟩
    obtain ⟨rows, h1, h2⟩ := hr.input.1 t key.2
    exact ⟨rows, (without_other key.1).trans h1, h2⟩
  · unfold AssumptionDef.holds
    intro there
    have hn : n ∉ a.tables := fun h => by have := there n h; rw [without_self] at this; cases this
    have e : restrictTo (without n db) a.tables = restrictTo db a.tables := by
      funext m
      unfold restrictTo
      split
      · rename_i hm'
        exact without_other fun e => hn (e ▸ hm')
      · rfl
    rw [e]
    exact hr.input.2 a ha fun m hm' => by
      have ne : m ≠ n := fun e => hn (e ▸ hm')
      have h := there m hm'
      rw [without_other ne] at h
      exact h
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    obtain ⟨h1, h2⟩ := List.mem_filter.1 ht
    have h2 : (!(q t.table).present) = true := h2
    by_cases e : t.table = n
    · rw [e]; exact without_self
    · rw [hpq _ e] at h2
      rw [without_other e]
      exact hr.absent _ (List.mem_map.2 ⟨t, List.mem_filter.2 ⟨h1, h2⟩, rfl⟩)
  · obtain ⟨r, h1, h2⟩ := hnam _ hr.named x hx
    obtain ⟨y, hy, e, h3, -⟩ := Program.mem_amongAt hx
    obtain ⟨k1, k2⟩ := hfree y hy
    exact ⟨r, h1, by rw [without_other fun h => k1 (h.symm.trans e.symm), without_other fun h : r = n => k2 (h ▸ h3 r h1), h2]⟩

/-- 題名: 全件更新の文が作成の文と同じ結果を与えるなら、作成の場合の証明目標から、全件更新の場合の証明目標が出る

**A proof about the creation is a proof about the full refresh.** Both goals are carried over, normal execution and postcondition.

事後条件の目標には、要件の文が、`n` の実行の前の内容を取り除いて成り立てば、取り除かなくても成り立つことが要る。その内容について述べない文なら自明。

変数:
* `n`、`u` — 実行の前の状態を持つノードの名前と、その処理。例: `mart.daily_sales`
* `s` — 全件更新の文の並び。作成の文と違ってよい
* `p` — 全件更新の場合。テーブルは、あっても無くてもよい
* `q` — 同じノードの作成の場合。ほかのノードの場合は `p` と同じ
* `hb` — テーブルが在るときの全件更新の処理を、別に持たないこと。その処理は、実行の前の内容を読みうるので、作成の場合からは言えない
* `hs'` — 全件更新のどの実行にも、結果の同じ、作成の実行があること。作成者が示す。同じ文なら `Segment.Refines.refl`
* `ht` — 対象が、このノードのテーブルか、このノードが途中で使う名前でないこと。具体的なパイプラインでは計算で決まる
* `hfree` — `n` の実行の前の内容を、ほかのノードが、前までの実行が残した内容として読まないこと。計算で決まる
* `hn` — 全件更新で起こる読み取りのどれかを指すテーブル名は、作成で起こる読み取りのどれかを指すこと。どちらの文も入力を 1 度だけ読むなら、名前が同じなので自明 -/
theorem Program.refresh_covered (hw : P.WellTyped all) {pre post : Stages} {n : String} {u : Update} {s : Segment}
    (he : P.nodes = pre ++ (n, .kept u) :: post) (hs : u.refresh = some s) {p q : Case} (hp : (p n).refresh = true)
    (hq : q n = ⟨false, false⟩) (hpq : ∀ m, m ≠ n → q m = p m)
    (hb : (p n).present = true → u.rebuild = none)
    (hs' : s.Refines (Closure.views [] (Stages.closure pre p)) (after n) u.create)
    (ht : P.nodes.final P.target = after n ∨ P.nodes.final P.target ∉ Stage.names n (.kept u))
    (hn : ∀ db, NamedBy (P.amongAt p) db → NamedBy (P.amongAt q) db) (hfree : ∀ x ∈ P.among, n ≠ x.1 ∧ n ∉ x.2) :
    ((∀ [RunMoment] db t, rd.post (without n db) t → rd.post db t) → Verify.postGoal (P.at q) all rd as → Verify.postGoal (P.at p) all rd as) ∧
    (Verify.runGoal (P.at q) all as → Verify.runGoal (P.at p) all as) := by
  have hm : (n, Stage.kept u) ∈ P.nodes := by rw [he]; exact List.mem_append_right _ List.mem_cons_self
  have key : ∀ {E db st}, Runs (P.at p) all as E db st → ∃ st', Runs (P.at q) all as E (without n db) st' ∧
      ((P.at p).run E db st).ok = ((P.at q).run E (without n db) st').ok ∧
      (∀ e, e ∈ ((P.at p).run E db st).errs ↔ e ∈ ((P.at q).run E (without n db) st').errs) ∧
      (((P.at p).run E db st).ok = true → ((P.at p).run E db st).rows = ((P.at q).run E (without n db) st').rows) := by
    intro E db st hr
    obtain ⟨st', h1, h2, h3⟩ := Stages.run_refresh (E := E) (db := db) (db' := without n db) hw.nodes he hs hp hb hq hpq hs' ht
      (fun _ hx => without_other hx) st
    exact ⟨st', runs_creation hw hm hq hpq hr hfree hn fun k hk => Closure.sizes_enough.1 hr.sizes k ((h2 _).2 hk), h1, h2, h3⟩
  refine ⟨fun hi hg E db st hr ok => ?_, fun hg E db st hr => ?_⟩
  · obtain ⟨st', h, h1, -, h3⟩ := key hr
    rw [h3 ok]
    letI : RunMoment := P.moment E
    exact hi db _ (hg E _ st' h (h1.symm.trans ok))
  · obtain ⟨st', h, -, h2, -⟩ := key hr
    exact List.eq_nil_iff_forall_not_mem.2 fun e hx => List.ne_nil_of_mem ((h2 e).1 hx) (hg E _ st' h)

/-- 題名: 全件更新の文が作成の文と同じ結果を与えるなら、パイプライン全体の証明目標には、全件更新でない場合の証明だけで足りる

**One proof for two queries with the same result.** With `hs' := fun _ => Segment.Refines.refl _` for equal statements; for different
ones the author shows it once, for example by `Segment.Refines.of_answer`.

事後条件の目標には、要件の文が、`n` の実行の前の内容によらないことが要る。

述べていないこと: 2 つのクエリの結果が同じかどうかを、Flowtract が判定すること。前提を満たす入力でだけ結果が同じになるクエリについて。

変数:
* `n`、`u` — 実行の前の状態を持つノードの名前と、その処理。例: `mart.daily_sales`
* `s` — 全件更新の文の並び。作成の文と違ってよい
* `hs'` — 全件更新のどの実行にも、結果の同じ、作成の実行があること
* `ht` — 対象が、このノードのテーブルか、このノードが途中で使う名前でないこと
* `hfree` — `n` の実行の前の内容を、ほかのノードが、前までの実行が残した内容として読まないこと。計算で決まる。読むなら、作成の場合とは入力が違うので、この定理は使えない
* `hn` — テーブル名だけの名前が、全件更新で起こる読み取りのどれかを指すなら、作成で起こる読み取りのどれかを指すこと。複数の文が読む入力が無いときと、全件更新の文が
  作成の文と同じときは、書かなくてよい。文が違っても、このノードの全件更新と作成が入力の同じ読み取りをするなら、`Program.refresh_named` で示せる
* `hb` — テーブルが在るときの全件更新の処理を、別に持たないこと。ふつうは書かなくてよい -/
theorem Program.goals_without_refresh (hw : P.WellTyped all) {pre post : Stages} {n : String} {u : Update} {s : Segment}
    (he : P.nodes = pre ++ (n, .kept u) :: post) (hs : u.refresh = some s)
    (hs' : ∀ p, s.Refines (Closure.views [] (Stages.closure pre p)) (after n) u.create)
    (ht : P.nodes.final P.target = after n ∨ P.nodes.final P.target ∉ Stage.names n (.kept u))
    (hn : P.among = [] ∨ s = u.create ∨ ∀ (p : Case) db, (p n).refresh = true → NamedBy (P.amongAt p) db →
      NamedBy (P.amongAt fun m => if m = n then ⟨false, false⟩ else p m) db := by first | exact .inl rfl | exact .inr (.inl rfl))
    (hb : u.rebuild = none := by rfl) (hfree : ∀ x ∈ P.among, n ≠ x.1 ∧ n ∉ x.2 := by decide +kernel) :
    ((∀ [RunMoment] db t, rd.post (without n db) t → rd.post db t) →
      (∀ p : Case, (p n).refresh = false → Verify.postGoal (P.at p) all rd as) → P.postGoal all rd as) ∧
    ((∀ p : Case, (p n).refresh = false → Verify.runGoal (P.at p) all as) → P.runGoal all as) := by
  have named : ∀ p : Case, (p n).refresh = true → ∀ db, NamedBy (P.amongAt p) db →
      NamedBy (P.amongAt fun m => if m = n then ⟨false, false⟩ else p m) db := fun p hp db h => by
    rcases hn with hn | hn | hn
    · intro x hx
      obtain ⟨y, hy, -⟩ := Program.mem_amongAt hx
      rw [hn] at hy; cases hy
    · have e : P.nodes.closure p = P.nodes.closure fun m => if m = n then ⟨false, false⟩ else p m :=
        he ▸ Stages.closure_refresh (he ▸ hw.nodes.names) (hn ▸ hs) hp (fun _ => hb) (by simp only [↓reduceIte]) fun m hm => by simp only [hm, ↓reduceIte]
      unfold Program.amongAt at h ⊢
      rwa [e] at h
    · exact hn p db hp h
  have other : ∀ p : Case, (p n).refresh = true → ∃ q : Case, (q n).refresh = false ∧
      ((∀ [RunMoment] db t, rd.post (without n db) t → rd.post db t) → Verify.postGoal (P.at q) all rd as → Verify.postGoal (P.at p) all rd as) ∧
      (Verify.runGoal (P.at q) all as → Verify.runGoal (P.at p) all as) := fun p hp => by
    have hq : (fun m => if m = n then (⟨false, false⟩ : Branch) else p m) n = ⟨false, false⟩ := by simp only [↓reduceIte]
    refine ⟨fun m => if m = n then ⟨false, false⟩ else p m, congrArg Branch.refresh hq, ?_⟩
    exact Program.refresh_covered hw he hs hp hq (fun m hm => by simp only [hm, ↓reduceIte]) (fun _ => hb) (hs' p) ht (named p hp) hfree
  constructor
  · intro hi hg p
    cases hp : (p n).refresh with
    | false => exact hg p hp
    | true => obtain ⟨q, h1, h2, -⟩ := other p hp; exact h2 hi (hg q h1)
  · intro hg p
    cases hp : (p n).refresh with
    | false => exact hg p hp
    | true => obtain ⟨q, h1, -, h3⟩ := other p hp; exact h3 (hg q h1)

end

/-! ## Neither half is enough alone -/

namespace Halves

/-- 意味: 例の、更新前の状態を持つテーブル `t` のスキーマ。INT64 の列を 1 つ持つ。 -/
def state : Schema.Table := { table := "t", columns := [{ name := "x", type := .int64 }] }

/-- 意味: 1 つのテーブル `t` からなる例のパイプライン。`create` で作成し、`update` で書き直す。 -/
def program (create update : Rel) : Program :=
  ⟨"t", [], [state], [], [("t", .update ⟨[.int64], [(after "t", ⟨create, [.int64], none⟩)], [(after "t", ⟨update, [.int64], none⟩)], none⟩)], []⟩

/-- 意味: 決まった 1 行を返す問い合わせ。 -/
def row (i : Int) : Rel := .values [.int64] [[Value.int i]]

/-- 意味: 例の性質。どの行の値も 1 である。 -/
def Ones (t : Table) : Prop := ∀ r ∈ t, r = [Value.int 1]

/-- 意味: 例の要件の文。結果のどの行の値も 1 である。 -/
def ones : ReqDef := ⟨"t", [⟨"x", .int64⟩], fun _ t => Ones t⟩

/-- 意味: 外部の処理の無い、例の世界。 -/
def world : RunWorld := ⟨fun _ => .sample, .plain, fun _ _ _ => .error .external, fun _ => .plain⟩

section
variable {c u : Rel} {p : Case} {E : RunWorld} {db : Database} {st : Nat → Step}

theorem run_at : ((program c u).at p).run E db st =
    Closure.run E [(after "t", .table (if (p "t").present then u else c) [.int64])] (after "t") st db := by
  have h1 : (program c u).nodes.final (program c u).target = after "t" := by
    simp [program, Stages.final, Stages.states, Stage.state?]
  have h2 : (program c u).nodes.closure p = [(after "t", .table (if (p "t").present then u else c) [.int64])] := by
    rcases e : p "t" with ⟨a, b⟩
    cases a <;> cases b <;> simp [program, Stages.closure, Stage.closure, Update.segment, Segment.closure, Made.node, Made.delivery, e]
  change Closure.run E ((program c u).nodes.closure p) ((program c u).nodes.final (program c u).target) st db = _
  rw [h1, h2]

/-- One table, whose query has the answer `t`. -/
theorem run_answer {q : Rel} {t : Table} {n : String}
    (h : (Views.plan [] q).answer ⟨[.int64], false, none⟩ (E.at n) db (st 0).choice n = ⟨t, true, []⟩) :
    (Closure.run E [(n, .table q [.int64])] n st db).errs = [] ∧ t.Perm (Closure.run E [(n, .table q [.int64])] n st db).rows := by
  have := (Closure.run_single (E := E) (n := n) (q := q) (ts := [.int64]) (b := false) (db := db) st).2
  rw [h] at this
  exact this rfl

theorem row_answer (i : Int) (n : String) (ch : Choice) :
    (Views.plan [] (row i)).answer ⟨[.int64], false, none⟩ (E.at n) db ch n = ⟨[[Value.int i]], true, []⟩ := by
  rw [Rel.answer_asIs (cols := ⟨[.int64], false, none⟩) (by decide)]
  rfl

theorem scan_answer {t : Table} (h : db "t" = some t) (n : String) (ch : Choice) :
    (Views.plan [] (.scan "t")).answer ⟨[.int64], false, none⟩ (E.at n) db ch n = ⟨(ch.here.order 0).run t, true, []⟩ := by
  rw [Rel.answer_asIs (cols := ⟨[.int64], false, none⟩) (by decide)]
  have : (Views.plan [] (.scan "t")).run (E.at n) db ch n = ⟨(ch.here.order 0).run t, true, [], [], []⟩ := by
    change (Rel.scan "t").den (E.at n) db ch (.top n) [] = _
    unfold Rel.den
    rw [h]
  rw [this]

/-- A run of the example that leaves the row `i`: a creation, or an update of a table with the row 1. -/
theorem leaves {i : Int} (b : Bool) (hdb : db "t" = if b then some [[Value.int 1]] else none) (hq : (if b then u else c) = row i) :
    (program c u).Leaves [] [] db [[Value.int i]] := by
  have hrun : ((program c u).at fun _ => ⟨b, false⟩).run world db (fun _ => {}) =
      Closure.run world [(after "t", .table (row i) [.int64])] (after "t") (fun _ => {}) db := by
    rw [run_at]
    change Closure.run world [(after "t", .table (if b then u else c) [.int64])] (after "t") (fun _ => {}) db = _
    rw [hq]
  obtain ⟨h1, h2⟩ := run_answer (E := world) (db := db) (st := fun _ => {}) (n := after "t") (row_answer i (after "t") _)
  refine ⟨fun _ => ⟨b, false⟩, world, fun _ => {}, ?_, ⟨fun _ _ h => ?_, ⟨?_, nofun⟩, ?_, Closure.sizes_enough.2 ?_, sample_day rfl, nofun⟩, ?_, ?_⟩
  · intro t ht
    obtain rfl := List.mem_singleton.1 ht
    change b = (db "t").isSome
    rw [hdb]
    cases b <;> rfl
  · simp [Program.at, program, Model.contractsOf] at h
  · intro t ht
    cases b with
    | false => simp [Program.at, program] at ht
    | true =>
      obtain rfl : t = state := by simpa [Program.at, program] using ht
      refine ⟨[[Value.int 1]], hdb, fun r hr => ?_⟩
      obtain rfl := List.mem_singleton.1 hr
      decide
  · intro m hm
    cases b with
    | true => simp [Program.at, program] at hm
    | false =>
      obtain rfl : m = "t" := by simpa [Program.at, program, state] using hm
      exact hdb
  · intro k hk
    have hk : Err.size k ∈ (((program c u).at fun _ => ⟨b, false⟩).run world db (fun _ => {})).errs := hk
    rw [hrun, h1] at hk
    cases hk
  · rw [hrun]; exact Closure.run_good _ h1
  · rw [hrun]; exact List.perm_singleton.1 h2.symm

theorem not_ones : ¬ Ones [[Value.int (-1)]] := fun h => by
  have e := h _ List.mem_cons_self
  simp [Value.int] at e

end

/-- 題名: 作成についての証明だけでは、何回か実行した後の性質は言えない（反例がある）

**The creation alone is not enough.** The table is created with the value 1; the update replaces it by -1. The goal of the creation holds, and after two
runs the property does not. -/
theorem creation_alone_insufficient : ∃ (P : Program) (n : String) (inv : Table → Prop) (rd : ReqDef), P.WellTyped [] ∧
    (∀ [RunMoment] db t, rd.post db t → inv t) ∧ (∀ p : Case, (p n).present = false → Verify.postGoal (P.at p) [] rd []) ∧
    ∃ t, P.Reached [] [] n (fun _ => False) t ∧ ¬ inv t := by
  refine ⟨program (row 1) (row (-1)), "t", Ones, ones, by decide, fun _ _ h => h, fun p hp E db st _ _ => ?_, _,
    .updated (s := [[Value.int 1]]) (db := fun _ => some [[Value.int 1]])
      (.created (db := fun _ => none) rfl (leaves false rfl rfl)) rfl (leaves true rfl rfl), not_ones⟩
  change Ones (((program (row 1) (row (-1))).at p).run E db st).rows
  rw [run_at, hp]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact fun r hr => List.mem_singleton.1 ((run_answer (row_answer 1 (after "t") _)).2.mem_iff.2 hr)

/-- 題名: 性質を持つ内容からの実行についての証明だけでは、何回か実行した後の性質は言えない（反例がある）

**Preservation alone is not enough.** The update copies the table, so it keeps every property; but the creation writes -1. -/
theorem preservation_alone_insufficient : ∃ (P : Program) (n : String) (inv : Table → Prop) (rd : ReqDef), P.WellTyped [] ∧
    (∀ [RunMoment] db t, rd.post db t → inv t) ∧
    (∀ p : Case, (p n).present = true → Verify.postGoal (P.at p) [] rd [stateSatisfies n inv]) ∧
    ∃ t, P.Reached [] [] n (fun _ => False) t ∧ ¬ inv t := by
  refine ⟨program (row (-1)) (.scan "t"), "t", Ones, ones, by decide, fun _ _ h => h, fun p hp E db st hr _ => ?_, _,
    .created (db := fun _ => none) rfl (leaves false rfl rfl), not_ones⟩
  have hin : state ∈ ((program (row (-1)) (.scan "t")).at p).inputs :=
    List.mem_append_right _ (List.mem_filter.2 ⟨List.mem_singleton.2 rfl, hp⟩)
  obtain ⟨t, ht, -⟩ := hr.input.1 _ hin
  letI : RunMoment := (program (row (-1)) (.scan "t")).moment E
  have keep : Ones t := stateSatisfies_holds.1 (hr.input.2 _ List.mem_cons_self) t ht
  change Ones (((program (row (-1)) (.scan "t")).at p).run E db st).rows
  rw [run_at, hp]
  simp only [↓reduceIte]
  exact fun r hr => keep r ((((st 0).choice.here.order 0).perm t).mem_iff.1 ((run_answer (scan_answer ht (after "t") _)).2.mem_iff.2 hr))

end Halves

/-! ## The theorem about the refresh, used

A table `log` whose creation and full refresh read `t` once, and whose update reads it twice: the readings of the cases have different names. -/

namespace SameRefresh

/-- 意味: 名前 `n` の入力を、INT64 の列 1 つで宣言したもの。 -/
def input (n : String) : Schema.Table := { table := n, columns := [{ name := "x", type := .int64 }] }

/-- 意味: 入力 `t` を、作成では 1 度、更新では 2 度読むテーブル `log` の例。全件更新の文は `refresh`。 -/
def program (refresh : Rel) : Program :=
  { target := "log", inputs := ["t", "t@log/log", "t@log/log(1/2)", "t@log/log(2/2)"].map input, states := [input "log"], contracts := []
    nodes := [("log", .update ⟨[.int64], [(after "log", ⟨.scan "t@log/log", [.int64], none⟩)],
      [("log@1", ⟨.union (.scan "log") (.scan "t@log/log(1/2)"), [.int64], none⟩), (after "log", ⟨.union (.scan "log@1") (.scan "t@log/log(2/2)"), [.int64], none⟩)],
      some [(after "log", ⟨refresh, [.int64], none⟩)]⟩)]
    among := [("t", ["t@log/log", "t@log/log(1/2)", "t@log/log(2/2)"])] }

/-- In the creation the plain name stands for the one reading of the creation. -/
example : (program (.scan "t@log/log")).amongAt (fun _ => ⟨false, false⟩) = [("t", ["t@log/log"])] := by decide +kernel
example : (program (.scan "t@log/log")).amongAt (fun _ => ⟨true, false⟩) = [("t", ["t@log/log(1/2)", "t@log/log(2/2)"])] := by decide +kernel

/-- The statements of the refresh are those of the creation: nothing is asked about the names. -/
example (hw : (program (.scan "t@log/log")).WellTyped []) (rd : ReqDef) (as : List AssumptionDef)
    (hg : ∀ p : Case, (p "log").refresh = false → Verify.runGoal ((program (.scan "t@log/log")).at p) [] as) : (program (.scan "t@log/log")).runGoal [] as :=
  (Program.goals_without_refresh (rd := rd) hw (pre := []) (post := []) rfl rfl (fun _ => Segment.Refines.refl _) (.inl rfl)).2 hg

/-- The refresh has another query that reads the same: the names are compared for a table that is there and for one that is not. -/
example (hw : (program (.filter (.conn false []) (.scan "t@log/log"))).WellTyped []) (rd : ReqDef) (as : List AssumptionDef)
    (hs : ∀ p : Case, Segment.Refines (s := [(after "log", ⟨.filter (.conn false []) (.scan "t@log/log"), [.int64], none⟩)])
      (Closure.views [] (Stages.closure [] p)) (after "log") [(after "log", ⟨.scan "t@log/log", [.int64], none⟩)])
    (hg : ∀ p : Case, (p "log").refresh = false → Verify.runGoal ((program (.filter (.conn false []) (.scan "t@log/log"))).at p) [] as) :
    (program (.filter (.conn false []) (.scan "t@log/log"))).runGoal [] as :=
  (Program.goals_without_refresh (rd := rd) hw (pre := []) (post := []) rfl rfl hs (.inl rfl) (.inr (.inr (Program.refresh_named "log")))).2 hg

/-- Two tables that keep their content, each read by its own names. The refresh of one is compared, whatever happens to the other. -/
def pair : Program :=
  let up (n r : String) (refresh : Rel) : String × Stage := (n, .update ⟨[.int64], [(after n, ⟨.scan r, [.int64], none⟩)],
    [(after n, ⟨.union (.scan n) (.scan r), [.int64], none⟩)], some [(after n, ⟨refresh, [.int64], none⟩)]⟩)
  { target := "b", inputs := ["t", "t@a", "t@b"].map input, states := [input "a", input "b"], contracts := []
    nodes := [up "a" "t@a" (.filter (.conn false []) (.scan "t@a")), up "b" "t@b" (.scan "t@a")], among := [("t", ["t@a", "t@b"])] }

example : ∀ (p : Case) db, (p "a").refresh = true → NamedBy (pair.amongAt p) db → NamedBy (pair.amongAt fun m => if m = "a" then ⟨false, false⟩ else p m) db :=
  Program.refresh_named "a"
/-- The refresh of `b` reads another reading than its creation. -/
example : pair.nodes.refreshReads (pair.among.flatMap (·.2)) "b" [] = false := by decide +kernel

end SameRefresh

end Flowtract.Verify
