import Flowtract.GoogleSql.Tree.Script.Touched
import Flowtract.Translate.StepSound

/-!
# Flowtract.Translate.Written — the tables that an operation of a delivered translation writes

What an operation writes is said by the runs of its statements (`Script.Ev`): the tables that are not, after the run, what they were before. The list the translation
makes for itself (`Script.outside`, `Names.kept`) does not occur in the statement.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree (Command Meaning State Tables Script.Ev Grown)

/-- 意味: 操作 `n` の文の並び `cs` のどの実行でも、その後に、前と内容か有無の違うものは、`cs` が値を入れる変数か、`cs` が作る一時テーブルか、操作の自分のテーブルか、操作が残す
`left` に入っているテーブルか、それを書くか消す最後の文が `DROP TABLE` か `CREATE TABLE IF NOT EXISTS` のテーブルであること。関数の意味 `Meaning` と、前のテーブルの内容と有無は、任意である。 -/
def AllListed (n : String) (cs : List Command) (left : List String) : Prop :=
  ∀ (E : String → Option Bool) (S : Meaning → Tables) (ws : List (Meaning × Command)) (st : State) (e : Option GoogleSql.Core.Err), ws.map (·.2) = cs → Script.Ev E S [] ws (st, e) →
    ∀ w, st.lookup w ≠ none → (∃ c ∈ cs, c.Assigns w) ∨ (∃ c ∈ cs, c.MakesTemp w) ∨ w = n ∨ w ∈ left ∨ GoogleSql.Tree.EndsOpen w cs

theorem lookup_after {w : String} : ∀ {ws : List String}, w ∈ ws → (ws.map fun w => (w, GoogleSql.Core.after w)).lookup w = some (GoogleSql.Core.after w)
  | a :: ws, h => by
    rw [List.map_cons, List.lookup_cons]
    by_cases ha : w = a
    · subst ha; rw [beq_self_eq_true]
    · rw [beq_eq_false_iff_ne.2 ha]; exact lookup_after ((List.mem_cons.1 h).resolve_left ha)

theorem checkOf_assert {s : GoogleSql.Tree.Scope} {t : String} {cols : List (String × Option GoogleSql.Tree.Ty)} {k : GoogleSql.TableKey} {c : Command} (h : s.checkOf t cols k = some c) : ∃ q, c = .assert q := by
  unfold GoogleSql.Tree.Scope.checkOf at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨_, rfl⟩

theorem firstChecks_assert {s : GoogleSql.Tree.Scope} {changed : List String} {read : List (String × GoogleSql.TableKey)} : ∀ c ∈ s.firstChecks changed read, ∃ q, c = .assert q := by
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  case inr =>
    obtain ⟨x, -, h⟩ := List.mem_filterMap.1 hc
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    exact checkOf_assert h
  obtain ⟨t, -, h⟩ := List.mem_flatMap.1 hc
  obtain ⟨k, -, h⟩ := List.mem_filterMap.1 h
  split at h
  · exact checkOf_assert h
  · cases h

theorem lastChecks_assert {s : GoogleSql.Tree.Scope} {late : List (String × GoogleSql.TableKey)} : ∀ c ∈ s.lastChecks late, ∃ q, c = .assert q := by
  intro c hc
  obtain ⟨x, -, h⟩ := List.mem_filterMap.1 hc
  obtain ⟨t, -, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · cases h
  · exact checkOf_assert h

/-- A check creates and drops nothing. -/
theorem assert_adds {cs : List Command} (h : ∀ c ∈ cs, ∃ q, c = .assert q) : ∀ d ∈ cs, d.dropped = [] ∧ d.creates = none := fun d hd => by obtain ⟨_, rfl⟩ := h d hd; exact ⟨rfl, rfl⟩

/-- What is written into the statements of an operation for expirations creates and drops nothing. -/
theorem operationCommands_grown {ages : List Schema.Table} {n : Adapter.RawNode} {tables : List Schema.Table} {fading : List String} {cs : List Command} :
    Grown cs (operationCommands ages n tables fading cs) := by
  have h := GoogleSql.Tree.frames_grown (operationFrames ages n tables fading cs)
  rwa [show (operationFrames ages n tables fading cs).map (·.read) = cs from GoogleSql.Tree.planOf_read cs _] at h

/-- **No table an operation changes is left out.**

題名: 渡された変換のどの操作でも、読んだ文の並びの、どの実行が変えるどのテーブルも、並びが作る一時テーブルと変数のほかは、操作の自分のテーブルか、操作が残すテーブルに数えたものか、それに触れる最後の文が `DROP TABLE` か `CREATE TABLE IF NOT EXISTS` のものである

変えるとは、実行の後の内容か有無が、前と違うことである。途中でエラーになって終わる実行についても言う。変換が書くテーブルを数える定義は、この命題に現れない。
最後の場合のテーブルは、残っていても、残すテーブルに数えないことがある。閉包のノードが依存先に宣言していれば、変換が断る（`leftFault?`）。残すテーブルについては `step_operations` が述べる。

述べていないこと: 自分のテーブルの前の内容を持ち越す操作。そこでは、一時テーブルでないほかのテーブルを書く文があれば、変換が断る。読んだ文の並びが、書かれた SQL のとおりであること（`Jobs.reads`）。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `ds`、`cs₀` — 記述子と、渡された契約の全体
* `n` — 操作のノード
* `raw` — 成果物から読み取った、同じ名前のノード
* `tables` — 解析のときに宣言した表
* `texts` — 操作として送る SQL
* `cs`、`s` — それを読んだ文の並びと、最後の文の後に見えるもの -/
theorem step_operation_writes {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered}
    (h : step sha i = .done format toFile d) : ∃ rep ds cs₀, i.reading.report = some rep ∧ Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ contractsOf sha i = .ok cs₀ ∧
    ∀ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧
      (queryOnly raw = false → raw.kind = .operation → n.source.isUpdate = false → ∃ tables texts cs s, (∀ t ∈ tables, t.table ∈ raw.declaredDeps) ∧ ShownTables i (d.trees.before n.name) tables ∧ jobsOf raw [] .create = .ok texts ∧
        Jobs (deskOf ds i.responses cs₀ (d.treeDecls cs₀).env tables raw "create") 0 (.start raw.name none (aroundTables raw tables)) texts cs s ∧
        AllListed n.name cs ((n.source.others n.name).map (·.1))) := by
  obtain ⟨rep, ds, cs₀, h1, h2, h3, hn⟩ := step_origin h
  refine ⟨rep, ds, cs₀, h1, h2, h3, fun n hm => ?_⟩
  obtain ⟨raw, hr, e, snap, -, -, sql, tables, -, hd, hw, ho⟩ := hn n hm
  refine ⟨raw, hr, e, fun hq hk hu => ?_⟩
  generalize n.source = src at ho hu ⊢
  obtain ⟨_, ho⟩ := ho
  cases ho with
  | query hc => rw [hq] at hc; cases hc
  | view _ hc => rw [hk] at hc; cases hc
  | script _ _ _ _ _ hc | only _ _ _ _ _ hc => exact absurd hk hc
  | update | keeps => cases hu
  | outer _ _ _ hj hjobs =>
    refine ⟨tables, _, [], _, hd, hw, hj, hjobs, fun E S xs st er hx hrun w hw => ?_⟩
    obtain ⟨c, hc, -⟩ := GoogleSql.Tree.run_touches hrun hw
    rw [hx] at hc
    cases hc
  | @shown texts cs s c ms t _ _ _ _ hj hjobs _ _ _ _ _ _ hall =>
    refine ⟨tables, texts, cs, s, hd, hw, hj, hjobs, fun E S xs st er hx hrun w hw => ?_⟩
    obtain ⟨c, hc, htc⟩ := GoogleSql.Tree.run_touches hrun hw
    rw [hx] at hc
    rcases GoogleSql.Tree.touches_outside htc (temps := []) hc with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · cases h
    · exact .inr (.inr (.inl ((hall w h).trans e)))
  | @operation texts cs s ws ns ms t _ _ hi hj hjobs ht _ hown _ hall =>
    refine ⟨tables, texts, cs, s, hd, hw, hj, hjobs, fun E S xs st er hx hrun w hw => ?_⟩
    obtain ⟨c, hc, htc⟩ := GoogleSql.Tree.run_touches hrun hw
    rw [hx] at hc
    rcases GoogleSql.Tree.touches_outside htc (temps := []) hc with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · cases h
    by_cases hne : w = n.name
    · exact .inr (.inr (.inl hne))
    have hws : w ∈ ws := (hall w h).resolve_left fun h => by
      unfold ownName? at h; split at h <;> cases h; exact hne e
    have hv := lookup_after hws
    have hg : Grown cs (operationCommands i.ages raw tables s.fading (operationAll raw (startOf raw (movedBefore (d.trees.before n.name)) tables) ws s cs)) :=
      ((Grown.post (assert_adds lastChecks_assert)).pre (assert_adds firstChecks_assert)).trans operationCommands_grown
    rcases GoogleSql.Tree.tables_last ht (fun h => hne (h.trans e)) hv (hg.touches ⟨c, hc, htc⟩) with ⟨h1, h2⟩ | h
    · refine .inr (.inr (.inr (.inl ?_)))
      refine List.mem_map.2 ⟨(w, GoogleSql.Core.after w), List.mem_filter.2 ⟨List.mem_filter.2 ⟨?_, ?_⟩, by simpa using hne⟩, rfl⟩
      · exact List.mem_append_right _ (List.mem_map_of_mem hws)
      · simp [h1, h2]
    · exact .inr (.inr (.inr (.inr (hg.endsOpen h))))

end Flowtract.Translate
