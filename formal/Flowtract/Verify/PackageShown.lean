import Flowtract.Verify.Render
import Flowtract.Translate.GoalNodes

/-!
# Flowtract.Verify.PackageShown — what the work package of a pipeline carries, for the context the product builds

`Assist.prove_package` says of any context that the package names every goal and every node with the text the context has. Here: the context of the product
(`contextOf`) has the text of every goal and of every node of a translation that `step` delivered.
-/

namespace Flowtract.Verify

open Flowtract.Pipeline Flowtract.Translate
open Flowtract.Adapter (Json)

/-- 題名: 製品の作業パッケージでは、どの証明目標にも Lean の文があり、依存閉包のどのノードにも、変換した計画の Lean の文がある

変数:
* `i` — 検証の入力。例: `mart.valid_orders` の検証の入力
* `sha`、`si`、`format`、`toFile` — 変換の段の引数と、出力の指定
* `c` — 検査器の一式
* `imports`、`library`、`text`、`deps`、`limit` — 検査のプログラムが渡すもの
* `g` — 証明目標
* `n` — ノード
* `t` — Lean の文 -/
theorem package_texts {sha : ByteArray → String} {si : StepInput} {format : Cli.Format} {toFile : Bool} (i : Input) (hstep : step sha si = .done format toFile i.translation) (c : Checkers) (imports : List String) (library : List Digest) (text : Digest → Option String)
    (deps : Digest → Option (List Digest)) (limit : Nat) :
    (∀ g ∈ (Assist.package c (contextOf i imports library text deps limit) (.prove (request i))).goals, ∃ t, g.lean = some t) ∧
      (∀ n ∈ (Assist.package c (contextOf i imports library text deps limit) (.prove (request i))).nodes, ∃ t, n.lean = some t) := by
  constructor
  · intro g hg
    simp only [Assist.package, Assist.withPipeline, Assist.goalsOf, List.mem_map] at hg
    obtain ⟨p, hp, rfl⟩ := hg
    refine Option.isSome_iff_exists.1 ?_
    simp only [contextOf]
    rw [List.findSome?_isSome_iff]
    have hs : (request i).spec.propositions = i.system.allPropositions.map fun p =>
        ⟨p.id, p.kind, (Spec.refOf i.consts p.statement).2, p.assumptions.map (Spec.refOf i.consts)⟩ := rfl
    rw [hs] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    refine ⟨(⟨q.id, q.kind, (Spec.refOf i.consts q.statement).2, q.assumptions.map (Spec.refOf i.consts)⟩, q), ?_, ?_⟩
    · show _ ∈ ((request i).spec.propositions).zip _
      rw [hs]
      obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.1 hq
      refine List.mem_iff_getElem.2 ⟨k, by simpa using hk, ?_⟩
      simp only [List.getElem_zip, List.getElem_map, e]
    · dsimp only
      rw [show (request i).spec = i.spec from rfl, show (request i).impl.version = i.impl.version from rfl]
      simp only [ite_true, Option.isSome_some]
  · intro n hn
    simp only [Assist.package, Assist.withPipeline, Assist.nodesOf, List.mem_map] at hn
    obtain ⟨x, hx, rfl⟩ := hn
    refine Option.isSome_iff_exists.1 ?_
    have hx : x ∈ i.closure := hx
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
    obtain ⟨g, hg, e⟩ := step_nodes_kept hstep m hm
    simp only [contextOf, Option.isSome_map]
    exact List.find?_isSome.2 ⟨g, hg, by simp [e]⟩

/-- 題名: 作業パッケージの文書には、仕様が述べる出力の列、どの証明目標もその Lean の文、文について外部で確認するどの前提も検証の報告が書くのと同じ形で、欠けているものがあるかどうかが、そのまま書かれる

欠けているものがあれば、文書は、使えないと示し、欠けているものの一覧を挙げる。

変数:
* `i` — 検証の入力
* `p` — 作業パッケージ
* `ns`、`file`、`source` — 生成するモジュールの名前空間、ファイル、内容
* `outside` — 含めていない定義
* `g` — 証明目標
* `l` — 文書の中の証明目標の一覧
* `m` — 文書の中の、文についての前提の一覧
* `x` — 前提の 1 つ。ノードの名前と文。例: 入力テーブルが絞り込みを要求しないこと -/
theorem package_printed (i : Input) (p : Assist.Package) (ns : Lean.Name) (file source : String) (outside : List OutsideDefinition) :
    ((workPackageJson i p ns file source outside).get? "outputColumns").bind (·.get? "stated") = some (columnListJson (i.system.outputColumns i.consts)) ∧
      (workPackageJson i p ns file source outside).get? "usable" = some (.bool p.usable) ∧
      (workPackageJson i p ns file source outside).get? "unavailable" = some (.arr (p.unavailable.map unavailableJson)) ∧
      ∃ l, (workPackageJson i p ns file source outside).get? "goals" = some (.arr l) ∧
        (∀ g ∈ p.goals, .obj [("id", .str g.key.1), ("kind", .str (kindName g.key.2)), ("lean", optStr g.lean)] ∈ l) ∧
      ∃ m, ((workPackageJson i p ns file source outside).get? "model").bind (·.get? "statementPremises") = some (.arr m) ∧
        ∀ x ∈ i.translation.statementPremises, (PrintedPremise.statementSuccess x.1 x.2).toJson ∈ m :=
  ⟨rfl, rfl, rfl, _, rfl, fun _ hg => List.mem_map.2 ⟨_, hg, rfl⟩, _, rfl, fun _ hx => List.mem_map.2 ⟨_, hx, rfl⟩⟩

end Flowtract.Verify
