import Flowtract.Translate.KeysMeanwhile
import Flowtract.Translate.ViewsApart

/-!
# Wherever rows can go by age, it is told, and no key relies on them

The goals let rows of a table go at three kinds of places: a scan of a table given to a node, the statements of an operation, and the scripts of the other nodes. Each has a rule of its own for which expiration it takes. This file says that all of them stay within the one
definition `canLose`, from which the printed premise (`declaresExpiry`) and the keys that count as covered (`agesIn`, `InReach`) are derived.
-/

namespace Flowtract.Translate

open Flowtract.Adapter Flowtract.GoogleSql Flowtract.Proto

theorem ageIn_loses {tables : List Schema.Table} {x : String} (h : (ageIn tables x).loses = true) : ∃ t ∈ tables, t.table = x ∧ t.expires.loses = true := by
  unfold ageIn at h
  cases hf : tables.find? fun t => t.table == x && t.expires.loses with
  | none => rw [hf] at h; cases h
  | some t => exact ⟨t, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩

theorem ages_of_declared {ages : List Schema.Table} {x : String} (h : (declaredExpiry ages x).loses = true) : ages ≠ [] := by
  rintro rfl
  exact absurd h (by simp [declaredExpiry, Schema.Expiry.loses])

/-- 意味: ノード `n` の証明目標が、テーブル `x` の行を、期限で消えうるものとしていること。次のどれかである。
* `read` — ノードに渡したテーブルの期限による
* `own` — ノードのテーブル。設定の期限か、文が設定した期限（`fading`）による
* `operation` — 操作の文が書くか、期限を設定するテーブル（`operationNames`）
* `script` — ほかのノードの送るスクリプト（`Chosen`）が、対象のほかに作るか変えるテーブル（`Script.names`、`Script.age`） -/
inductive LetsGo (desk : String → Desk) (ages tables : List Schema.Table) (n : RawNode) (fading : List String) (x : String) : Prop
  | read {t} : t ∈ tables → t.table = x → t.expires.loses = true → LetsGo desk ages tables n fading x
  | own : x = n.name → (fadingNode fading n).expires.loses = true → LetsGo desk ages tables n fading x
  | operation {cs} : n.kind = .operation → x ∈ operationNames ages n fading cs → LetsGo desk ages tables n fading x
  | script {moved b w cs} : Chosen desk tables moved n b w → x ∈ w.names (desk w.path) cs → x ≠ n.name → (w.age (desk w.path) x).loses = true → LetsGo desk ages tables n fading x

theorem LetsGo.within {desk : String → Desk} {ages tables : List Schema.Table} {n : RawNode} {fading : List String} {x : String} (hd : ∀ p, (desk p).ages = ages ∧ (desk p).tables = tables)
    (h : LetsGo desk ages tables n fading x) : canLose ages n tables fading x = true ∧ losesSome ages n tables fading = true := by
  have some_ : canLose ages n tables fading x = true → (x = n.name ∨ x ∈ fading ∨ x ∈ tables.map (·.table) ∨ x ∈ n.helpers ++ n.beside) → canLose ages n tables fading x = true ∧ losesSome ages n tables fading = true := fun h1 h2 =>
    ⟨h1, Bool.or_eq_true_iff.2 (.inl (List.any_eq_true.2 ⟨x, by simpa only [List.mem_cons, List.mem_append] using h2, h1⟩))⟩
  have read_ : (∃ t ∈ tables, t.table = x ∧ t.expires.loses = true) → canLose ages n tables fading x = true ∧ losesSome ages n tables fading = true := fun ⟨t, ht, e, hl⟩ =>
    some_ (by simp only [canLose, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]; exact .inl (.inr ⟨t, ht, e, hl⟩)) (.inr (.inr (.inl (List.mem_map.2 ⟨t, ht, e⟩))))
  have set_ : x ∈ fading → canLose ages n tables fading x = true ∧ losesSome ages n tables fading = true := fun h1 => some_ (by simp [canLose, h1]) (.inr (.inl h1))
  have own_ : x = n.name → n.expires.loses = true → canLose ages n tables fading x = true ∧ losesSome ages n tables fading = true := fun e h1 => some_ (by simp [canLose, e, h1]) (.inl e)
  cases h with
  | read h1 h2 h3 => exact read_ ⟨_, h1, h2, h3⟩
  | own e h1 =>
    simp only [fadingNode, fadingExpiry, List.contains_eq_mem, decide_eq_true_eq] at h1
    split at h1
    · rename_i h2; exact set_ (e ▸ h2)
    · exact own_ e h1
  | operation hk h1 =>
    have h1 := (List.mem_filter.1 h1).2
    unfold operationAge at h1
    split at h1
    · rename_i h2; exact set_ (by simpa using h2)
    · split at h1
      · rename_i h2
        exact ⟨by simp [canLose, h2], by simp [losesSome, hk, ages_of_declared h2]⟩
      · split at h1
        · rename_i e; exact own_ e h1
        · cases h1
  | @script _ _ w _ hw _ hne h1 =>
    have h2 : w.before.target = n.name := by cases hw <;> rfl
    have h3 : w.helpers = n.helpers ++ n.beside := by cases hw <;> rfl
    rw [Script.age, h2, ite_eq_right hne] at h1
    split at h1
    · rename_i hb
      simp only [Script.brings, Bool.and_eq_true, List.contains_iff_mem, h3, (hd w.path).1] at hb
      exact some_ (by simp [canLose, hb.2]) (.inr (.inr (.inr hb.1.1.1.1)))
    · rw [(hd w.path).2] at h1
      exact read_ (ageIn_loses h1)

/-- **Whatever kind of statement makes the table.** What would have to be false: a table that only a hook makes, in no dependency, declared with an expiration.

題名: 渡された変換では、どれかのノードの証明目標が、あるテーブルの行を期限で消えうるものとしていれば、期限についての前提が挙がっており、そのテーブルを書くどのノードについても、それを指す外部キーを、確かめてあるものに数えない

消えうるものとするのは、ノードに渡したテーブル、ノードのテーブル、操作の書くテーブル、前後の文が作るか変えるテーブルである（`LetsGo`）。依存先でないテーブルも入る。`e.fading` は、木を読んだときの、文が期限を設定したテーブルである（`NodeFacts.began`）。

述べていないこと: 参照先を書かないノードが、書いたノードの確かめたキーに頼るとき、確かめた後に消えた行によって、BigQuery の結果がモデルの許す結果から外れないこと（REQ-08 の条件 25）。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `f` — どの回の答えにも同じに決まるもの。成果物のノードと契約を含む
* `ds` — 記述子
* `done` — 読み終えたノードの並び
* `e` — 行を失いうるノード。例: `CREATE OR REPLACE TABLE p.log.h …` を `post-hook` で送るモデル
* `x` — 行が期限で消えうるテーブル。例: `p.log.h`
* `a` — `x` を書くノード
* `t`、`k` — 外部キーの在るテーブルと、そのキー
* `r` — キーの指すテーブルと、その列 -/
theorem step_ages_told {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ f ds done, i.reading.report = some f.static.report ∧ Finished ds i.responses f d done ∧
      ∀ e ∈ done, ∀ x, LetsGo (deskOf i.ages ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw) i.ages e.tables e.raw e.fading x →
        Adapter.expirationPremise ∈ d.readingPremises ∧
          ∀ a ∈ done, a.writesTo x = true → ∀ t k r, k.refers = some r → r.1 = x → ¬ InReach i.ages done a t k := by
  obtain ⟨f, ds, done, hf, -, hd⟩ := run_noted (step_done h)
  refine ⟨f, ds, done, hf.report, hd, fun e he x hx => ?_⟩
  obtain ⟨h1, h2⟩ := LetsGo.within (ages := i.ages) (tables := e.tables) (fun _ => ⟨rfl, rfl⟩) hx
  refine ⟨hd.aged e he (hf.ages.1 ▸ h2), fun a _ ha t k r hr e1 h3 => ?_⟩
  subst e1
  exact absurd (h3.2 r hr (List.any_eq_true.2 ⟨e, he, h1⟩)) (by simp [ha])

end Flowtract.Translate
