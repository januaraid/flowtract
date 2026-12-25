import Flowtract.Verify.Run
import Flowtract.Translate.Graph

/-!
# Flowtract.Verify.Accepted — the checks of the closure refuse no translation the conversion delivers

`identityOk` is the condition of a verification on the identity of the implementation: the closure on the dependency graph, its recorded
identities, and what every node reads. A verification keeps it, because what it is given is a value that was handed over. For a translation that
`Translate.step` delivered, whose recorded identities resolve to the nodes of the model (`premisesOk`), it holds.
-/

namespace Flowtract.Verify

open Flowtract Flowtract.Dependency Flowtract.GoogleSql Flowtract.Pipeline Flowtract.Translate

private theorem mapM_map {α β γ : Type} (f : β → Option γ) (g : α → β) (k : α → γ) : ∀ (l : List α), (∀ a ∈ l, f (g a) = some (k a)) →
    (l.map g).mapM f = some (l.map k)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.map_cons, List.mapM_cons, h a List.mem_cons_self, mapM_map f g k l fun b hb => h b (List.mem_cons_of_mem _ hb)]; rfl

private theorem of_mapM {α γ : Type} (f : α → Option γ) (k : α → γ) : ∀ (l : List α), l.mapM f = some (l.map k) → ∀ a ∈ l, f a = some (k a)
  | a :: l, h, b, hb => by
    rw [List.mapM_cons] at h
    cases h1 : f a with
    | none => simp [h1] at h
    | some x =>
      cases h2 : l.mapM f with
      | none => simp [h1, h2] at h
      | some y =>
        simp only [h1, h2, List.map_cons, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, List.cons.injEq] at h
        rcases List.mem_cons.1 hb with rfl | hb
        · rw [h1, h.1]
        · exact of_mapM f k l (h2.trans (congrArg some h.2)) b hb

/-- 題名: 変換が渡した結果について、検証が行う依存閉包の検査は、必ず通る

検証は、渡された変換から依存グラフを作り、対象の依存閉包、記録された識別値、どのノードも宣言された依存先だけを読むことを、もう一度確かめる
（`identityOk`）。変換が渡した結果で、その識別値がモデルのノードに解決される（`premisesOk`）なら、この検査が断ることは無い。

述べていないこと: 検証が成立すること。変換が渡したのでない結果が、検査に通ること。

変数:
* `i` — 検証の入力
* `L` — プロジェクトの文と前提
* `sha`、`si`、`format`、`toFile` — 変換の段の入力と、その答えの形式 -/
theorem delivered_accepted (i : Input) (L : Project) {sha : ByteArray → String} {si : StepInput} {format : Cli.Format} {toFile : Bool}
    (h : step sha si = .done format toFile i.translation) (hp : premisesOk i = true) :
    identityOk (checkers i L) i.translation.target i.impl.version (request i).closureOrder = true := by
  have hck := step_checked h
  have hnd := (List.nodup_append.1 (step_names_apart h)).1
  have hg : (checkers i L).graph i.impl.version.compiledArtifact = some i.translation.graph := by simp only [checkers]; exact ite_eq_left rfl
  have hc : (checkers i L).config i.impl.version.configuration = some ⟨true, i.dialect, i.engine⟩ := by simp only [checkers]; exact ite_eq_left rfl
  have find := fun {n} (hn : n ∈ i.translation.nodes) => Delivered.graph_find hnd hn
  unfold identityOk
  rw [hg, hc]
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  refine ⟨⟨step_graph h, ?_⟩, ?_⟩
  · exact mapM_map _ _ _ _ fun n hn => by rw [find hn]; rfl
  · intro x hx
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx
    have hreads := hck.reads
    simp only [Delivered.readsAgree, List.all_eq_true] at hreads
    have hr := hreads n hn
    rw [find hn] at hr
    simp only [premisesOk, Bool.and_eq_true, decide_eq_true_eq] at hp
    have hall : (i.translation.nodes.map fun n => (n.name, n.definitionDigest)).mapM
        (fun nd => (resolveOf i.closure i.stages nd.2).map fun q => (nd.1, q)) = some (i.translation.nodes.map fun n => (n.name, n.stage)) := hp.2
    rw [List.mapM_map] at hall
    obtain ⟨y, he, hy⟩ := Option.map_eq_some_iff.1 (of_mapM _ (fun n : CoreNode => (n.name, n.stage)) _ hall n hn)
    have hs : resolveOf i.closure i.stages n.definitionDigest = some n.stage := he.trans (congrArg some (Prod.mk.inj hy).2)
    unfold readsDeclared
    rw [find hn]
    show (match resolveOf i.closure i.stages n.definitionDigest with | some x => _ | none => _) = true
    rw [hs]; exact hr

end Flowtract.Verify
