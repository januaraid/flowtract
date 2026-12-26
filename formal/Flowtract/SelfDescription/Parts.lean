import Flowtract.SelfDescription

/-!
# Flowtract.SelfDescription.Parts — the listed parts of a query are those the reader has a rule for

`readNodes` takes the kinds of nodes from the tables of the reading rules for one environment and depth. The names do
not depend on either, and a query with a node of another kind is not read. So a kind shown as refused in every form is
refused.
-/

namespace Flowtract.SelfDescription

open Flowtract.GoogleSql.Tree
open Flowtract.Proto (Msg)

theorem arm_name {β γ : Type} [Erase β] [Plain β] [Erase γ] [Plain γ] (n : String) (r : Rule Msg γ) (mk : γ → β) (un) (h) : (arm n r mk un h).name = n := rfl

theorem armIf_name {β γ : Type} [Erase β] [Plain β] [Erase γ] [Plain γ] (n : String) (r : Rule Msg γ) (mk : γ → V β) (un) (h) : (armIf n r mk un h).name = n := rfl

theorem exprArms_names (env env' : Env) (e e' : Rule Msg Expr) (s s' : Rule Msg Scan) :
    (exprArms env e s).map (·.name) = (exprArms env' e' s').map (·.name) := by
  simp only [exprArms, List.map_cons, List.map_nil, arm_name]
  rfl

theorem scanArms_names (env env' : Env) (e e' : Rule Msg Expr) (s s' : Rule Msg Scan) :
    (scanArms env e s).map (·.name) = (scanArms env' e' s').map (·.name) := by
  simp only [scanArms, List.map_cons, List.map_nil, arm_name, armIf_name]

theorem choice_mem {β : Type} [Erase β] [Plain β] {t : String} {arms : List (Arm β)} {tag : β → String} {inner} {nd} {m : Msg} {b : β}
    (h : (choice t arms tag inner nd).parse m = .ok b) : ∃ x, armOf t m = .ok (tag b, x) ∧ tag b ∈ arms.map (·.name) := by
  obtain ⟨⟨n, x⟩, ha, h⟩ := bind_ok.mp h
  simp only at h
  split at h
  · cases h
  · rename_i arm hf
    obtain ⟨b', hp, h⟩ := bind_ok.mp h
    split at h
    · rename_i htag
      cases Except.ok.inj h
      refine ⟨x, htag ▸ ha, List.mem_map.2 ⟨arm, List.mem_of_find?_eq_some hf, ?_⟩⟩
      rw [htag]; simpa using List.find?_some hf
    · cases h

theorem mem_readNodes (env : Env) (e : Rule Msg Expr) (s : Rule Msg Scan) (x : String) :
    x ∈ readNodes ↔ x ∈ (exprArms env e s).map (·.name) ∨ x ∈ (scanArms env e s).map (·.name) := by
  unfold readNodes
  generalize rules _ 0 = r
  simp only [List.mem_append]
  rw [exprArms_names _ env _ e _ s, scanArms_names _ env _ e _ s]

theorem read_of {env : Env} {e : Rule Msg Expr} {s : Rule Msg Scan} {i j : Msg → List ReadRefusal} {h1 h2} :
    (∀ m b, (choice "AnyResolvedExprProto" (exprArms env e s) exprTag i h1).parse m = .ok b → exprTag b ∈ readNodes) ∧
      ∀ m b, (choice "AnyResolvedScanProto" (scanArms env e s) scanTag j h2).parse m = .ok b → scanTag b ∈ readNodes := by
  constructor
  · intro m b h; obtain ⟨-, -, h⟩ := choice_mem h; exact (mem_readNodes env e s _).2 (.inl h)
  · intro m b h; obtain ⟨-, -, h⟩ := choice_mem h; exact (mem_readNodes env e s _).2 (.inr h)

theorem tooDeep_parse {β : Type} [Erase β] {m : Msg} {b : β} : (tooDeep : Rule Msg β).parse m ≠ .ok b := by
  intro h; cases h

unseal rules in
theorem read_zero (env : Env) (m : Msg) : (∀ b, (rules env 0).1.parse m = .ok b → exprTag b ∈ readNodes) ∧
    ∀ c, (rules env 0).2.parse m = .ok c → scanTag c ∈ readNodes :=
  ⟨fun _ h => absurd h tooDeep_parse, fun _ h => absurd h tooDeep_parse⟩

unseal rules in
theorem read_succ (env : Env) (n : Nat) : (∀ m b, (rules env (n + 1)).1.parse m = .ok b → exprTag b ∈ readNodes) ∧
    ∀ m c, (rules env (n + 1)).2.parse m = .ok c → scanTag c ∈ readNodes := read_of (h1 := by decide) (h2 := by decide)

/-- 題名: 変換が読んだ式と走査のノードの種類は、どの深さでも、読む種類の一覧にある

**A kind that is not listed is not read.** `supportedSql` shows the kinds that are missing in `readNodes` as refused in every form.

述べていないこと: 一覧にある種類のノードなら、どの書き方でも変換できること。書き方によっては、変換が理由を挙げて断る。

変数:
* `env` — 読み取りの環境
* `n` — 入れ子の深さの残り。例: 512
* `m` — 解析器の答えの中のノード。例: WHERE を表すノード
* `b` — 読んだ式。例: `amount > 0`
* `c` — 読んだ走査。例: WHERE で絞り込んだ `raw.orders` -/
theorem read_listed (env : Env) (n : Nat) (m : Msg) :
    (∀ b, (rules env n).1.parse m = .ok b → exprTag b ∈ readNodes) ∧
      ∀ c, (rules env n).2.parse m = .ok c → scanTag c ∈ readNodes := by
  cases n with
  | zero => exact read_zero env m
  | succ n => exact ⟨(read_succ env n).1 m, (read_succ env n).2 m⟩

end Flowtract.SelfDescription
