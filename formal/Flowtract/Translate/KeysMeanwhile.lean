import Flowtract.GoogleSql.Tree.Script.KeysFree
import Flowtract.Translate.KeysAlong
import Flowtract.Translate.KeysTold
import Flowtract.Translate.ViewsApart

/-!
# Flowtract.Translate.KeysMeanwhile — the declared keys hold also while rows expire

`HoldsAlong` and `KeptAt` speak of the statements as they were read, in any run of `Tree.Script.Near`. Here is what they say of the runs `step_meanwhile` speaks about (`Tree.Script.Free`), in which rows go at
any moment and every scan may miss some: what the check found of the table a key refers to stays the measure, also after some of its rows have gone.

The one case left out is a table a key refers to that the same script writes: its rows go from the state, and `Tree.SteadyParent` excludes it. Where a node can rely on such a key, the translation is refused (`looseKey?`).
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree (Scope Command State Stored KeepsKey KeysStand SteadyParent Lasting CheckMeant CheckGiven Tables Timed Wear Shapes Decls keysOf)
open Flowtract.GoogleSql (TableKey)
open Flowtract.GoogleSql.Core (World)
open Flowtract.Adapter (RawNode)

/-- 意味: 読んだ文 `xs` を、状態 `st` から順に行い、エラーなく `st'` に終わった実行。行は、期限によってどこで消えてもよく、走査のそれぞれは、消えうる行のいくつかを欠いてよい（`Tree.Script.Free`）。次のことを仮定する。
* `safe` — この文の並びの、どの実行にもエラーが許されない。成立した検証から、まだ導いていない（docs/completion-plan.md 5.17）
* `shown` — 確認の読むテーブルのどの行にも、確認が知る列の値がある
* `ages` — 期限で行が消えうるテーブルは、`gone` か `still` に挙げてある
* `kept`、`out` — `still` のテーブルを、どの文も書かず、消さない。最初の文の前にも、書かれていない
* `own` — スクリプトの変数は、期限を持たない -/
structure Expiring (D : Decls) (W : String → World) (E : String → Option Bool) (S : String → Tables) (A : Wear) (T0 : String → List Stored) (gone still : List String) (st : State) (C : Shapes) (xs : List Timed)
    (st' : State) : Prop where
  run : GoogleSql.Tree.Script.Free D W E S A st C xs (st', none)
  safe : GoogleSql.Tree.Script.Safe D W E S A st C xs
  shown : GoogleSql.Tree.Script.Shown D W E S A st C xs
  ages : ∀ n, A.age n ≠ .never → n ∈ gone ∨ n ∈ still
  kept : ∀ x ∈ xs, ∀ n ∈ still, n ∉ x.read.writes ∧ n ∉ x.read.dropped
  out : ∀ n ∈ still, st.lookup n = none
  own : ∀ n, GoogleSql.Tree.ofVariable n = true → Lasting (GoogleSql.Tree.everSeen S (xs.map (·.node))) T0 n ∧ n ∉ gone

theorem checks_given {D : Decls} {cs : List ContractDecl} (h : D.externs = externs cs) {w : World} {n : String} : CheckGiven (GoogleSql.Tree.meaning D w n) := by
  refine GoogleSql.Tree.check_given fun e he hn => ?_
  rw [h] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with hn | hn | hn
  · have := (externs_not_builtin cs e he "$equal" hn).2; rw [hn] at this; exact absurd this (by decide +kernel)
  · have := (externs_not_builtin cs e he "$not" hn).2; rw [hn] at this; exact absurd this (by decide +kernel)
  · have := (externs_not_builtin cs e he "$is_null" hn).2; rw [hn] at this; exact absurd this (by decide +kernel)

section
variable {D : Decls} {W : String → World} {E : String → Option Bool} {S : String → Tables} {A : Wear} {T0 : String → List Stored} {gone still : List String} {st st' : State} {C : Shapes} {xs : List Timed}

theorem Expiring.near {cs : List ContractDecl} (hD : D.externs = externs cs) (h : Expiring D W E S A T0 gone still st C xs st') :
    GoogleSql.Tree.Script.Near (GoogleSql.Tree.everSeen S (xs.map (·.node))) gone still st (xs.map fun x => (GoogleSql.Tree.meaning D (W x.node) x.node, x.read)) st' :=
  GoogleSql.Tree.Script.Free.near (fun _ _ => checks_given hD) h.ages (fun _ hx => List.mem_map_of_mem hx) h.kept h.out h.safe h.shown h.run
end

/-- **`HoldsAlong`, for the runs in which rows expire.**

意味: `HoldsAlong` の述べることが、行が期限でどこで消える実行（`Expiring`）についても言えること。指すテーブルをスクリプトが書かないなら、行は、確認が見つけた、消える前の行 `T0` を含めて、キーを守る。 -/
def HoldsMeanwhile (D : Decls) (desk : String → Desk) (raw : RawNode) (w : Script) : Prop :=
  ∀ cs s, Jobs (desk w.path) 0 w.before w.texts cs s → ∃ zs, cs = zs.flatMap (·.does.1) ∧ (∀ z, JobIn (desk w.path) 0 w.before w.texts z ↔ z ∈ zs) ∧
    ∀ as bs c, zs = as ++ bs → (∀ z bs', bs = z :: bs' → c = z.before) → (bs = [] → c = s) →
      ∀ t ∈ c.tables, ∀ k, MayStand (desk w.path).env raw as.reverse t k → (∀ r, k.refers = some r → (c.columns? r.1).isSome = true) → c.pending t k = false →
        ∀ W E S A T0 gone still st C xs st', xs.map (·.read) = w.first ++ as.flatMap (·.does.1) → Expiring D W E S A T0 gone still st C xs st' →
          Lasting (GoogleSql.Tree.everSeen S (xs.map (·.node))) T0 t.name → SteadyParent (GoogleSql.Tree.everSeen S (xs.map (·.node))) T0 gone still k →
          (∀ u ∈ w.before.tables, ∀ k ∈ w.before.mayHave u, k.refers = none → u.name ∉ raw.rewritten → KeepsKey T0 w.before u k st) → KeepsKey T0 c t k st'

/-- 意味: `KeptAt` の述べることが、行が期限でどこで消える実行（`Expiring`）についても言えること。 -/
def EndsMeanwhile (D : Decls) (desk : String → Desk) (raw : RawNode) (path : String) (before : Scope) (texts : List String) (t : String) (k : TableKey) : Prop :=
  ∃ cs s, Jobs (desk path) 0 before texts cs s ∧
    ∀ others, (raw.kind = .operation → t = raw.name ∨ t ∈ others) →
      ∀ W E S A T0 gone still st C xs st', xs.map (·.read) = cs ++ s.lastChecks (if raw.kind = .operation then raw.lateOn others else raw.late) → Expiring D W E S A T0 gone still st C xs st' →
        KeysStand (GoogleSql.Tree.everSeen S (xs.map (·.node))) T0 gone still before st →
        ∀ u, s.table? t = some u → Lasting (GoogleSql.Tree.everSeen S (xs.map (·.node))) T0 u.name → SteadyParent (GoogleSql.Tree.everSeen S (xs.map (·.node))) T0 gone still k → KeepsKey T0 s u k st'

theorem HoldsAlong.meanwhile {D : Decls} {cs : List ContractDecl} (hD : D.externs = externs cs) {desk : String → Desk} {raw : RawNode} {w : Script} (h : HoldsAlong desk raw w) : HoldsMeanwhile D desk raw w := by
  intro cs s hj
  obtain ⟨zs, a, b, hz⟩ := h cs s hj
  refine ⟨zs, a, b, fun as bs c e1 e2 e3 t ht k h1 h2 h3 W E S A T0 gone still st C xs st' hx hr h4 h5 h6 => ?_⟩
  refine hz as bs c e1 e2 e3 t ht k h1 h2 h3 _ T0 gone still st st' (xs.map fun x => (GoogleSql.Tree.meaning D (W x.node) x.node, x.read)) (by rw [List.map_map]; exact hx) (fun x hx => ?_) hr.own h4 h5 h6 (hr.near hD)
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  exact checks_declared hD

theorem KeptAt.meanwhile {D : Decls} {cs : List ContractDecl} (hD : D.externs = externs cs) {desk : String → Desk} {raw : RawNode} {path : String} {before : Scope} {texts : List String} {t : String} {k : TableKey}
    (h : KeptAt desk raw path before texts t k) : EndsMeanwhile D desk raw path before texts t k := by
  obtain ⟨cs, s, hj, hz⟩ := h
  refine ⟨cs, s, hj, fun others ho W E S A T0 gone still st C xs st' hx hr hk u hu h1 h2 => ?_⟩
  refine hz others ho _ T0 gone still st st' (xs.map fun x => (GoogleSql.Tree.meaning D (W x.node) x.node, x.read)) (by rw [List.map_map]; exact hx) (fun x hx => ?_) hr.own hk (hr.near hD) u hu h1 h2
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  exact checks_declared hD

/-- **`step_keys_hold`, for the runs in which rows expire.**

題名: 渡された変換のどのスクリプトでも、行が期限でどこで消えても、宣言されたキーは、在ると数える間、確認が見つけた行について守られているか、実行がそこまで進まない

`step_keys_hold` と同じことを、`step_meanwhile` の述べる実行（`Tree.Script.Free`）について言う。走査は、消えうる行のいくつかを欠いてよく、文のあいだに行が消えてよい。だから、確認の走査が行を欠いたために通っただけ、ということは無い。正常な実行が証明されていれば、確認は、在るとおりの行でも通る。

述べていないこと: スクリプトが自分で書くテーブルを指す外部キー（`Tree.SteadyParent`）。仮定することは `HoldsAlong` と `Expiring` に挙げる。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_keys_meanwhile {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ rep ds cs, i.reading.report = some rep ∧ Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ contractsOf sha i = .ok cs ∧
      ∀ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ ∃ snap sql tables, Origin snap (deskOf i.ages ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables (movedBefore (d.trees.before n.name)) raw sql n.source ∧
        ∀ b start outs all ms, Sends (deskOf i.ages ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables (movedBefore (d.trees.before n.name)) raw n.source b (.script start outs all ms) →
          (∃ w, Ran (deskOf i.ages ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables (movedBefore (d.trees.before n.name)) raw b w all) ∧
          ∀ w, Ran (deskOf i.ages ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables (movedBefore (d.trees.before n.name)) raw b w all → ∀ p, HoldsMeanwhile (d.caseDecls cs p) (deskOf i.ages ds i.responses cs (d.treeDecls cs).env tables raw) raw w := by
  obtain ⟨rep, ds, cs, h1, h2, h3, h4⟩ := step_keys_hold h
  refine ⟨rep, ds, cs, h1, h2, h3, fun n hn => ?_⟩
  obtain ⟨raw, a1, a2, snap, sql, tables, ho, h5⟩ := h4 n hn
  exact ⟨raw, a1, a2, snap, sql, tables, ho, fun b start outs all ms hs => ⟨(h5 b start outs all ms hs).1, fun w hc _ => ((h5 b start outs all ms hs).2 w hc).meanwhile rfl⟩⟩

/-! ## The check before a reading -/

theorem Fades.absent {gone : List String} {st st' : State} (h : GoogleSql.Tree.Fades gone st st') {n : String} (h0 : st.lookup n = none) : st'.lookup n = none :=
  ((h n).resolve_right fun ⟨_, _, _, _, h, _⟩ => by rw [h0] at h; cases h).trans h0

/-- A check that a run passes tells of the rows of the tables that the script does not hold. -/
theorem near_asked {S : GoogleSql.Tree.Meaning → Tables} {T0 : String → List Stored} {gone still : List String} {s : Scope} {n : String} {cols : List (String × Option GoogleSql.Tree.Ty)} {k : TableKey} {ask : Command}
    (ha : s.checkOf n cols k = some ask) (h1 : Lasting S T0 n) (h2 : ∀ r, k.refers = some r → GoogleSql.Tree.Drawn S T0 r.1) {st st' : State} {xs : List (GoogleSql.Tree.Meaning × Command)}
    (hr : GoogleSql.Tree.Script.Near S gone still st xs st') (hM : ∀ x ∈ xs, CheckMeant x.1) (hq : ∀ x ∈ xs, ∃ q, x.2 = .assert q) (hx : ask ∈ xs.map (·.2)) (o1 : st.lookup n = none)
    (o2 : ∀ r, k.refers = some r → st.lookup r.1 = none) : GoogleSql.Tree.KeyKept k cols (T0 n) fun p pcols prows => s.columns? p = some pcols ∧ prows = T0 p := by
  induction hr with
  | done => cases hx
  | @next T M c xs st st1 st2 st' hT _ went h0 _ ih =>
    have quiet : c.writes = [] ∧ c.dropped = [] := by obtain ⟨q, rfl⟩ := hq _ List.mem_cons_self; exact ⟨rfl, rfl⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · obtain ⟨q, e⟩ := hq _ List.mem_cons_self
      cases e
      cases went with
      | same h => exact absurd rfl (h _)
      | dropped h => cases h
      | wrote _ _ _ h =>
        obtain ⟨rs, h⟩ := h ⟨_, _, _, _, ha⟩
        refine GoogleSql.Tree.check_within (hM _ List.mem_cons_self) ha (content := T0) (fun rows hr => ?_) (fun r e rows hr => ?_) h
        · unfold State.tables at hr; rw [o1] at hr; exact h1.found hT rows hr
        · unfold State.tables at hr; rw [o2 r e] at hr; exact (h2 r e).found hT rows hr
    · have out : ∀ n, st.lookup n = none → st2.lookup n = none := fun n h =>
        Fades.absent h0 ((went.untouched (by rw [quiet.1]; exact List.not_mem_nil) (by rw [quiet.2]; exact List.not_mem_nil)).trans h)
      exact ih (fun x h => hM x (List.mem_cons_of_mem _ h)) (fun x h => hq x (List.mem_cons_of_mem _ h)) hx (out _ o1) fun r e => out _ (o2 r e)

/-- 意味: スクリプト `w` の実行が、最初の確認 `w.first` を越えて進むなら、行が期限でどこで消えても（`Expiring`）、スクリプトの書かないテーブル `t` の消える前の行が、やはり書かないテーブルを指すキー `k` を、消える前の行について守ること。 -/
def ReadsMeanwhile (D : Decls) (w : Script) (t : String) (k : TableKey) : Prop :=
  ∀ W E S A T0 gone still st C xs ys st', xs.map (·.read) = w.first ++ ys → Expiring D W E S A T0 gone still st C xs st' →
    st.lookup t = none → (∀ r, k.refers = some r → st.lookup r.1 = none) →
    Lasting (GoogleSql.Tree.everSeen S (xs.map (·.node))) T0 t → (∀ r, k.refers = some r → GoogleSql.Tree.Drawn (GoogleSql.Tree.everSeen S (xs.map (·.node))) T0 r.1) →
      ∃ cols, w.before.columns? t = some cols ∧ GoogleSql.Tree.KeyKept k cols (T0 t) fun p pcols prows => w.before.columns? p = some pcols ∧ prows = T0 p

/-- 意味: スクリプト `w` の最初の確認 `w.first` に、テーブル `t` のキー `k` を確かめるものが在ること。 -/
def AsksKey (w : Script) (t : String) (k : TableKey) : Prop := ∃ cols ask, w.before.columns? t = some cols ∧ w.before.checkOf t cols k = some ask ∧ ask ∈ w.first

theorem reads_meanwhile {D : Decls} {cs : List ContractDecl} (hD : D.externs = externs cs) {raw n : RawNode} {tables : List Schema.Table} {moved : List String} {existing : Option GoogleSql.Tree.ScopeTable} {w : Script}
    (h1 : w.before = .start raw.name existing (aroundTables raw tables)) (h2 : w.first = (startOf raw moved tables).first n existing) (h3 : n.name = raw.name)
    {t : String} {k : TableKey} (hk : (t, k) ∈ n.readKeys) (ht : ∃ v ∈ tables, v.table = t) (hp : ∀ r, k.refers = some r → ∃ v ∈ tables, v.table = r.1) : AsksKey w t k ∧ ReadsMeanwhile D w t k := by
  obtain ⟨cols, hcols⟩ := columns_seen (n := raw) (existing := existing) ht
  rw [← h1] at hcols
  have hq : ∃ ask, w.before.checkOf t cols k = some ask := by
    unfold Scope.checkOf
    cases e : k.refers with
    | none => exact ⟨_, rfl⟩
    | some r =>
      obtain ⟨pcols, hpc⟩ := columns_seen (n := raw) (existing := existing) (hp r e)
      rw [← h1] at hpc
      exact ⟨_, by dsimp only; rw [hpc]; rfl⟩
  obtain ⟨ask, hask⟩ := hq
  have hin : ask ∈ w.first := by
    rw [h2]
    unfold Start.first
    rw [h3]
    refine List.mem_append_right _ (List.mem_filterMap.2 ⟨(t, k), List.mem_eraseDups.2 hk, ?_⟩)
    show ((Scope.start raw.name existing (aroundTables raw tables)).columns? t).bind (fun cols => (Scope.start raw.name existing (aroundTables raw tables)).checkOf t cols k) = _
    rw [← h1, hcols]; exact hask
  refine ⟨⟨cols, ask, hcols, hask, hin⟩, fun W E S A T0 gone still st C xs ys st' hx hr o1 o2 l1 l2 => ⟨cols, hcols, ?_⟩⟩
  obtain ⟨x1, x2, rfl, e1, -⟩ := List.map_eq_append_iff.1 hx
  have near := hr.near hD
  obtain ⟨st1, r1, -⟩ := GoogleSql.Tree.Script.Near.split (ws := x1.map fun x => (GoogleSql.Tree.meaning D (W x.node) x.node, x.read)) (us := x2.map fun x => (GoogleSql.Tree.meaning D (W x.node) x.node, x.read))
    (by rw [← List.map_append]; exact near)
  refine near_asked hask l1 l2 r1 (fun x hx => ?_) (fun x hx => ?_) ?_ o1 o2
  · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact checks_declared hD
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact first_asserts y.read (h2 ▸ e1 ▸ List.mem_map_of_mem hy)
  · rw [List.map_map, show ((·.2) ∘ fun x : Timed => (GoogleSql.Tree.meaning D (W x.node) x.node, x.read)) = (·.read) from rfl, e1]
    exact hin

/-- 意味: 操作 `raw` の読んだ文が、テーブル `t` も、キー `k` の指すテーブルも、書かず、消さず、`k` が最初の文の前に確かめるものに残ること（`untouched`）。操作でないノードについては、何も述べない。 -/
def LeftAlone (desk : String → Desk) (tables : List Schema.Table) (raw : RawNode) (t : String) (k : TableKey) : Prop :=
  ∀ texts cs s, raw.kind = .operation → raw.incremental = none → jobsOf raw [] .create = .ok texts → Jobs (desk "create") 0 (.start raw.name none (aroundTables raw tables)) texts cs s →
    (t, k) ∈ untouched cs raw.readKeys

/-- What a node is counted by names every table that its statements write. -/
theorem left_alone {desk : String → Desk} {d : Done} {tables : List Schema.Table} (hn : AllNoted desk (aroundTables d.raw tables) d.raw d) {t : String} {k : TableKey}
    (h : (t, k) ∈ untouched d.commands d.raw.readKeys) : LeftAlone desk tables d.raw t k := by
  intro texts cs s h1 h2 h3 hj
  obtain ⟨cs', s', hj', hk, -⟩ := hn.2 "create" _ texts (.create (by rw [creationOf, h1]; simpa [h2, Dependency.NodeKind.computed] using h3))
  obtain ⟨rfl, rfl⟩ := hj.unique hj'
  have sub : ∀ x ∈ cs.flatMap Command.touched, x ∈ d.commands.flatMap Command.touched := fun x hx => by
    obtain ⟨c, hc, hx⟩ := List.mem_flatMap.1 hx
    exact List.mem_flatMap.2 ⟨c, hk.commands (by rw [hj.commands]; exact List.mem_append_right _ hc), hx⟩
  obtain ⟨a, b⟩ := List.mem_filter.1 h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, Option.all_eq_true] at b
  refine List.mem_filter.2 ⟨a, ?_⟩
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, Option.all_eq_true]
  exact ⟨fun hx => b.1 (sub _ hx), fun r hr hx => b.2 r hr (sub _ hx)⟩

theorem ran_reads {D : Decls} {cs : List ContractDecl} (hD : D.externs = externs cs) {desk : String → Desk} {ages tables : List Schema.Table} {moved : List String} {raw : RawNode} {b : GoogleSql.Core.Branch} {w : Script} {all : List Command}
    (hc : Ran desk ages tables moved raw b w all) {t : String} {k : TableKey} (hk : (t, k) ∈ raw.readKeys)
    (hu : LeftAlone desk tables raw t k) (ht : ∃ v ∈ tables, v.table = t) (hp : ∀ r, k.refers = some r → ∃ v ∈ tables, v.table = r.1) :
    AsksKey w t k ∧ ReadsMeanwhile D w t k := by
  cases hc with
  | operation h1 h2 h3 hj => exact reads_meanwhile (n := operationReads raw _) hD rfl rfl rfl (hu _ _ _ h1 h2 h3 hj) ht hp
  | script hc =>
    cases hc with
    | table | create | update | refresh => exact reads_meanwhile hD rfl rfl rfl hk ht hp
    | first | again => exact reads_meanwhile hD rfl rfl rfl hk ht hp

/-! ## Every reading -/

theorem ran_holds {D : Decls} {cs : List ContractDecl} (hD : D.externs = externs cs) {desk : String → Desk} {ages tables : List Schema.Table} {moved : List String} {raw : RawNode} {b : GoogleSql.Core.Branch} {w : Script} {all : List Command}
    (hc : Ran desk ages tables moved raw b w all) : HoldsMeanwhile D desk raw w := (ran_along hc).meanwhile hD

/-- 意味: 証明したこと（`HoldsMeanwhile`、`EndsMeanwhile`）が、ノード `a` の書くテーブル `t` のキー `k` に及ぶこと。`t` が前後の文の書くテーブルなら、ほかの要素が書かない。`done` のどれかから見て行が期限で消えうる参照先のテーブルを、`a` は書かない。 -/
def InReach (ages : List Schema.Table) (done : List Done) (a : Done) (t : String) (k : TableKey) : Prop :=
  (t ∈ a.raw.beside → t ∉ a.raw.rewritten) ∧ ∀ r, k.refers = some r → agesIn ages done r.1 = true → a.writesTo r.1 = false

theorem reaches_ok {ages : List Schema.Table} {done : List Done} {a : Done} {t : String} {k : TableKey} (h : a.reaches (agesIn ages done) t k = true) : InReach ages done a t k := by
  simp only [Done.reaches, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, List.contains_eq_mem, decide_eq_false_iff_not, Option.all_eq_true] at h
  exact ⟨fun hb => h.1.resolve_left fun hn => hn hb, fun r hr ha => (h.2 r hr).resolve_left (by rw [ha]; decide)⟩

/-- 意味: ノード `raw` の、道筋 `path` で送るスクリプトの終わりに、テーブル `t` のキー `k` を、在りうるものに数えないこと。BigQuery にキーが無いことそのものではない（`step_keys_hold` の数えない 4 つの形は、在っても数えない）。スクリプトの始まりにも在りえないか（`StartsWith`）、文が無くし、スクリプトのどの文も、終わりまで残るようには宣言せず（`KeyStanding`）、プロジェクトのほかのどの要素も宣言しない。
始まりに、もう無いと扱った外部キー（`RawNode.gone`）について、指すテーブルが作り直されると無くなることは、証明したことではなく、観測した BigQuery の動作である（`GoogleSql.endedText`）。 -/
def KeyEnded (desk : String → Desk) (raw : RawNode) (path : String) (before : Scope) (texts : List String) (t : String) (k : TableKey) : Prop :=
  (∀ x ∈ raw.keyedBy, x.2 = (t, k) → x.1 = raw.origin) ∧
    ∃ cs s, ∃ zs : List ReadItem, Jobs (desk path) 0 before texts cs s ∧ cs = zs.flatMap (·.does.1) ∧ (∀ z, JobIn (desk path) 0 before texts z ↔ z ∈ zs) ∧ ¬ KeyStanding (desk path).env (StartsWith raw) zs.reverse t k

theorem Sent.tracks {desk : String → Desk} {n : RawNode} {tables : List Schema.Table} {path before texts} (h : Sent desk (aroundTables n tables) n path before texts) :
    Tracks (desk path).env (StartsWith n) [] before := by
  have h1 : before.known = n.knownFirst ∧ before.keys = [] := by cases h <;> exact ⟨rfl, rfl⟩
  refine ⟨fun t k h => ?_, fun _ _ _ h => by rw [h1.2] at h; cases h⟩
  rw [h1.1, h1.2]
  cases h with
  | first h => exact starts_known h

theorem ends_gone {desk : String → Desk} {e : Done} {tables : List Schema.Table} {path before texts cs s} (hs : Sent desk (aroundTables e.raw tables) e.raw path before texts) (hj : Jobs (desk path) 0 before texts cs s)
    {t : String} {k : TableKey} (h : e.endsIn t k s.keys = true) :
    KeyEnded desk e.raw path before texts t k ∧ (t = e.raw.name → k ∈ e.raw.gone → ∃ r, k.refers = some r ∧ (t, r.1) ∈ e.endedKeys) := by
  simp only [Done.endsIn, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨-, h1⟩, -⟩, h2⟩, h3⟩ := h
  refine ⟨⟨fun x hx e1 => ?_, ?_⟩, fun e1 hk => ?_⟩
  · have := List.all_eq_true.1 h2 x hx
    simpa [e1] using this
  · obtain ⟨zs, ht, hc, hz⟩ := hj.trail
    refine ⟨cs, s, zs, hj, hc, hz, fun hk => ?_⟩
    have := (ht.follows hs.tracks).found _ _ (by simpa using hk)
    rw [hj.known, hs.known] at this
    exact absurd (List.contains_iff_mem.2 this) (Bool.eq_false_iff.1 h1)
  · subst e1
    rcases Bool.or_eq_true_iff.1 h3 with h3 | h3
    · simp [hk] at h3
    · obtain ⟨r, hr, h4⟩ := Option.any_eq_true _ _ |>.1 h3
      exact ⟨r, hr, List.contains_iff_mem.1 h4⟩

theorem askedLast_ok {ages : List Schema.Table} {done : List Done} {t : String} {k : TableKey} : ∀ {ds : List Done}, askedLast (agesIn ages done) t k ds = true → ∃ later a earlier, ds = later ++ a :: earlier ∧ a.writesTo t = true ∧
    (a.barsKey t k = true ∨ (a.settles t k = true ∧ InReach ages done a t k)) ∧ ∀ x ∈ later, x.writesTo t = false ∧ ∀ r, k.refers = some r → x.writesTo r.1 = false
  | [], h => by cases h
  | a :: ds, h => by
    unfold askedLast at h
    split at h
    · rename_i hw
      refine ⟨[], a, ds, rfl, hw, (Bool.or_eq_true_iff.1 h).imp id fun h => ?_, fun _ hx => absurd hx List.not_mem_nil⟩
      exact ⟨(Bool.and_eq_true_iff.1 h).1, reaches_ok (Bool.and_eq_true_iff.1 h).2⟩
    · rename_i hw
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨later, b, earlier, rfl, h3, h4, h5⟩ := askedLast_ok h2
      refine ⟨a :: later, b, earlier, rfl, h3, h4, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨by simpa using hw, fun r hr => by simpa using (Option.all_eq_true _ _).1 h1 r hr⟩
      · exact h5 x hx

/-- **No key of what the pipeline writes is left to a premise: where a statement can rely on it, it was checked, or the translation is refused.**

題名: 在ると数えるキーのうち、パイプラインの書くテーブルに関わるものは、それに頼りうるどの読み取りの前でも、行が守っているか、在りえないか、実行がそこまで進まない

在りうるどのキー（`keysMet`）についても、また、それに頼りうるどのノード `e`（`leansOn`）についても、`e` は、キーのテーブルと指すテーブルの、この実行が書く前の内容を読まず（`leansOnOld`）、次のどれかである。キーを行が守ることを、前提に挙げるだけ、という場合は無い。
* `e` が、キーのテーブルを書く。このとき、次のことが言えるのは、文から在ると数えるキーについてである（`KeyStanding`。数えないキーは `step_keys_hold` に挙げてある）。契約の述べるプログラムが書くテーブルに残るキーと、1 つの問い合わせで作り直すテーブルのキーについては、何も述べない。後者は、作り直すとなくなる。`e` のどのスクリプトのどの文の前でも、行がどこで消えても、在るキーは守られている（`HoldsMeanwhile`）
* `e` は、キーのテーブルも、指すテーブルも書かず、最初の文の前にキーを確かめる（`ReadsMeanwhile`）
* `e` は、どちらも書かず、`e` より前に、キーのテーブルを最後に書いたノード `a` が、どの実行でも、行がどこで消えても、終わりに、キーを行が守ることを確かめてあるか、そのキーは無い（`KeyEnded`）。指すテーブルが先に作り直されたために、始まりにもう無いと扱った外部キー（`RawNode.gone`。`Adapter.ended_entries` が、順序から言えるものだけであることを述べる）なら、作り直すとキーが無くなるという前提（`GoogleSql.endedText`）が、答えに必ず挙がっている。`EndsMeanwhile` は、最初の確認を終えた状態から述べる。最初の確認から最後の文までは、`HoldsMeanwhile` が述べる。`a` と `e` の間のどのノードも、キーのテーブルも、指すテーブルも書かない
* そのノード `a` の残すテーブルには、そのキーが在りえない（`Done.barsKey`）

述べていないこと: BigQuery がキーに頼って返す結果が、キーが守られているときの、頼らない結果と同じであること。パイプラインの SQL が書かず、パイプラインの作るテーブルも指さないキー（外部の入力と、契約の述べる処理だけが書くテーブルのもの）。パイプラインの外の誰かが、実行の間に書くこと。前の実行から残る行が主キーを守ること（外で確認する前提）。どのノードがどのテーブルを読み書きするかは、変換の記録（`Done`）による。
仮定すること: どの実行にもエラーが許されないことと、確認の読むどの行にも列の値があること（`Expiring`。どちらも、成立した検証からはまだ導いていない。docs/completion-plan.md 5.17）。キーのテーブルの、スクリプトの前の、行が消える前の内容が、どの文にも同じであること（`Lasting`）。指すテーブルの、消える前の行が、どの文の見る行も含むこと（`SteadyParent`、`Drawn`）。
スクリプトの前から在る主キーを、その行が守っていること。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_keys_read {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ f ds done, i.reading.report = some f.static.report ∧ Finished ds i.responses f d done ∧
      ∀ t k, (t, k) ∈ keysMet done → pipelined done t k = true → ∀ before e after, done = before ++ e :: after → leansOn (e.nears done) t k = true →
        leansOnOld (e.olds done) t k = false ∧
        ((e.writesTo t = true ∧ InReach i.ages done e t k ∧
          ∀ p w, Runs (deskOf i.ages ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw) e.tables e.raw w →
            HoldsMeanwhile (d.caseDecls f.contracts p) (deskOf i.ages ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw) e.raw w) ∨
        (e.writesTo t = false ∧ (∀ r, k.refers = some r → e.writesTo r.1 = false) ∧
          ((∀ p w, Runs (deskOf i.ages ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw) e.tables e.raw w → ReadsMeanwhile (d.caseDecls f.contracts p) w t k) ∨
          ∃ earlier a later, before = earlier ++ a :: later ∧ a.writesTo t = true ∧ (∀ x ∈ later, x.writesTo t = false ∧ ∀ r, k.refers = some r → x.writesTo r.1 = false) ∧
            (a.barsKey t k = true ∨ (InReach i.ages done a t k ∧
              (∀ p w, Runs (deskOf i.ages ds i.responses f.contracts (d.treeDecls f.contracts).env a.tables a.raw) a.tables a.raw w →
                HoldsMeanwhile (d.caseDecls f.contracts p) (deskOf i.ages ds i.responses f.contracts (d.treeDecls f.contracts).env a.tables a.raw) a.raw w) ∧
              Sending (deskOf i.ages ds i.responses f.contracts (d.treeDecls f.contracts).env a.tables a.raw) (aroundTables a.raw a.tables) a.raw ∧
              ∀ path begins texts, Sent (deskOf i.ages ds i.responses f.contracts (d.treeDecls f.contracts).env a.tables a.raw) (aroundTables a.raw a.tables) a.raw path begins texts →
                (∀ p, EndsMeanwhile (d.caseDecls f.contracts p) (deskOf i.ages ds i.responses f.contracts (d.treeDecls f.contracts).env a.tables a.raw) a.raw path begins texts t k) ∨
                (KeyEnded (deskOf i.ages ds i.responses f.contracts (d.treeDecls f.contracts).env a.tables a.raw) a.raw path begins texts t k ∧
                  (t = a.raw.name → k ∈ a.raw.gone → ∃ r, k.refers = some r ∧ (a.raw.name, GoogleSql.endedText t r.1) ∈ d.statementPremises))))))) := by
  obtain ⟨f, ds, done, hf, -, h2⟩ := run_noted (step_done h)
  have h1 := hf.report
  have hages := hf.ages.1
  obtain ⟨_, hc, -⟩ := h2.fits
  rw [hages] at hc
  unfold crossFault? at hc
  have h4 := (outside_or (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 hc).2).2).1).2.2.2
  refine ⟨f, ds, done, h1, h2, fun t k hk hw before e after hd hn => ?_⟩
  have h5 := List.findSome?_eq_none_iff.1 (by simpa only [looseKey?] using h4) (t, k) hk
  dsimp only at h5
  rw [hw, ite_eq_right (by decide)] at h5
  have hx : ((e, e.nears done, e.olds done), before.length) ∈ (done.map fun d => (d, d.nears done, d.olds done)).zipIdx := List.mem_zipIdx_iff_getElem?.2 (by rw [List.getElem?_map, show done[before.length]? = some e by rw [hd]; simp]; rfl)
  have h6 := List.find?_eq_none.1 (Option.map_eq_none_iff.1 h5) _ hx
  dsimp only at h6
  rw [show done.take before.length = before by rw [hd]; exact List.take_left' rfl, hn] at h6
  simp only [Bool.and_true, Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_true, Bool.not_eq_false] at h6
  obtain ⟨h0, h6⟩ := h6
  refine ⟨h0, ?_⟩
  unfold keyAsked at h6
  split at h6
  · rename_i hq
    exact .inl ⟨hq, reaches_ok h6, fun p w ⟨_, _, _, _, hc⟩ => ran_holds rfl hc⟩
  · rename_i hq
    refine .inr ⟨by simpa using hq, ?_⟩
    rcases Bool.or_eq_true_iff.1 h6 with hf | hf
    · simp only [Done.asksFirst, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem, Option.all_eq_true, List.any_eq_true, beq_iff_eq] at hf
      have hk := (List.mem_filter.1 hf.1.1).1
      have hq : queryOnly e.raw = false := Bool.eq_false_iff.2 fun hq => by
        simp only [queryOnly, Bool.and_eq_true, List.isEmpty_iff] at hq
        rw [hq.2] at hk; cases hk
      have hu := left_alone (hages ▸ h2.free e (by rw [hd]; simp) hq).1 hf.1.1
      exact ⟨fun r hr => (hf.2 r hr).1, .inl fun p w ⟨_, _, _, _, hc⟩ => (ran_reads rfl hc hk hu hf.1.2 fun r hr => (hf.2 r hr).2).2⟩
    · obtain ⟨hf, hl⟩ := Bool.and_eq_true_iff.1 hf
      refine ⟨fun r hr => by simpa using (Option.all_eq_true _ _).1 hf r hr, .inr ?_⟩
      obtain ⟨later, a, earlier, e1, h7, h8, h9⟩ := askedLast_ok hl
      have e2 : before = earlier.reverse ++ a :: later.reverse := by
        rw [← List.reverse_reverse before, e1]; simp
      have hm : a ∈ done := by rw [hd, e2]; simp
      refine ⟨_, a, _, e2, h7, fun x hx => h9 x (by simpa using hx), h8.imp id fun h8 => ?_⟩
      have h10 := h8.1
      simp only [Done.settles, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h10
      have hq : queryOnly a.raw = false := by
        refine Bool.eq_false_iff.2 fun hq => ?_
        obtain ⟨_, _, hr, -⟩ := h2.read a hm
        obtain ⟨⟨_, _, _, _, _, _, hn, _⟩, _⟩ := hr.1 hq
        rw [hn] at h10
        exact absurd h10.1.2 (by decide)
      obtain ⟨n1, -, n2⟩ := h2.free a hm hq
      rw [hages] at n1 n2
      refine ⟨h8.2, fun p w ⟨_, _, _, _, hc⟩ => ran_holds rfl hc, n1.1, fun path begins texts hs => ?_⟩
      obtain ⟨cs, s, hj, k1, k2⟩ := kept_at n1 n2 hs t k
      refine (Bool.or_eq_true_iff.1 (h10.2 _ k1)).imp (fun h p => (k2 h).meanwhile rfl) fun h => ?_
      obtain ⟨g1, g⟩ := ends_gone hs hj h
      refine ⟨g1, fun e1 hk => ?_⟩
      obtain ⟨r, g2, g3⟩ := g e1 hk
      have told := ended_told (ages := f.ages) hm g3
      dsimp only at told
      exact ⟨r, g2, h2.keyed told⟩

end Flowtract.Translate
