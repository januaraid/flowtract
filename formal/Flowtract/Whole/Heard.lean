import Flowtract.Translate.Noted
import Flowtract.Translate.BranchesRun

/-!
# Flowtract.Whole.Heard — which answers of the analyzer a run of Flowtract holds about a script

A node of one query is asked about as one statement. Every other text is a script: the analyzer is asked once for its syntax tree, and once for each statement Flowtract cuts from it, with what the statements before it left. This module says which
answers these are, for a text at its place among the jobs of a node, and that there is one set of them (`ScriptHeard.unique`): what was handed over decides everything that is asked.

This is the side of Flowtract: its own questions are named here. What the answers say of the script that is written is `Whole.Tells`, and that BigQuery takes the text so is `Whole.Spoken` (`Whole/Sent.lean`).
-/

namespace Flowtract.Whole

open Adapter (RawNode)
open Proto (Msg)
open Translate (Desk Items Jobs Answered StepInput answered_unique)
open GoogleSql.Tree (Scope Command)

/-- 意味: 解析器の持つ答え。`tree` は、スクリプトなら、その構文木。`each` は、尋ねた文字列ごとの、文字列と答え。 -/
structure Answers where
  tree : Option Msg
  each : List (String × Msg)

/-- 意味: ノードが文字列を送る場合。

* `create` — テーブルが無いとき。前の状態に応じて変わらないノードと、送る文字列がテーブルの無いときと同じ全件更新も、ここに入る
* `incremental` — テーブルが在るとき
* `refresh` — 送る文字列が、テーブルの無いときと違う全件更新 -/
inductive Way where
  | create | incremental | refresh
  deriving DecidableEq, Repr

/-- 意味: 解析の要求の呼び名に入る、場合の名前。 -/
def Way.name : Way → String
  | .create => "create"
  | .incremental => "incremental"
  | .refresh => "refresh"

/-- **How a text of a node was asked about.** The same text can be sent at two places and find other tables there: a script for a table that is absent, and the same script for one that is there.

意味: ノードの送る文字列の、尋ね方。

* `query` — 1 つの問い合わせとして
* `job` — スクリプトとして。`way` は、送る場合、`j` は、何番目のジョブか（0 から） -/
inductive Ask where
  | query
  | job (way : Way) (j : Nat)
  deriving DecidableEq, Repr

/-- 意味: 文字列を送る所。`node` は、送るノードの名前。 -/
structure Place where
  node : String
  ask : Ask
  deriving DecidableEq, Repr

/-- 意味: 文 `its` を順に読んだときの答えが、`as` であること。文ごとに、解析器に渡した文字列と、その答え。 -/
inductive ItemsHeard (t : Desk) (j : Nat) : Nat → Scope → List GoogleSql.Tree.Script.Item → List (String × Msg) → Prop
  | nil {k s} : ItemsHeard t j k s [] []
  | cons {k s it its r m x as} : t.statement j k s it = .ok r → Answered t.ds t.responses r m → t.reads s it m = .ok x → ItemsHeard t j (k + 1) x.2 its as →
      ItemsHeard t j k s (it :: its) (((Translate.widened s it).sql, m) :: as)

/-- 意味: `j` 番から後のジョブ `texts` を順に読むとき、`i` 番のジョブが `text` で、その前に見えるものが `z` であること。 -/
inductive ReadUpTo (t : Desk) : Nat → Scope → List String → Nat → String → Scope → Prop
  | here {j s text texts} : ReadUpTo t j s (text :: texts) j text s
  | later {j s text texts r m its cs s' i u z} : t.parse j text = .ok r → Answered t.ds t.responses r m → GoogleSql.Tree.Script.items t.served (t.joined j) text m = .ok its →
      Items t j 0 s its cs s' → ReadUpTo t (j + 1) s'.nextJob texts i u z → ReadUpTo t j s (text :: texts) i u z

/-- 意味: ノード `n` の `way` の文字列が `texts` で、最初の文の前に見えるものが `s` であること。`desk` は、読み取りに渡すもの、`tables` は、宣言された依存先。`Translate.Chosen` の場合分けと同じ。

* `create` — テーブルが無いとき。前の状態に応じて変わらないノードも、ここに入る
* `incremental`、`again` — テーブルが在るとき。見えるテーブルは、作成の文が残すもの。`again` は、自分のテーブルの前の内容を持ち越す操作
* `refresh` — 全件更新で、作成と違う文字列を送るとき -/
inductive Opens (desk : String → Desk) (tables : List Schema.Table) (n : RawNode) : Way → List String → Scope → Prop
  | create {texts} : Translate.jobsOf n [] .create = .ok texts → Opens desk tables n .create texts (.start n.name none (Translate.aroundTables n tables))
  | incremental {created cs s own texts} : n.incremental ≠ none → Translate.jobsOf n [] .create = .ok created → Jobs (desk "create") 0 (.start n.name none (Translate.aroundTables n tables)) created cs s →
      s.table? n.name = some own → Translate.jobsOf n (own.cols.map (·.1)) .incremental = .ok texts → Opens desk tables n .incremental texts (.start n.name (some own) (Translate.aroundTables n tables))
  | again {texts cs s own} : n.incremental = none → Translate.jobsOf n [] .create = .ok texts → Jobs (desk "create") 0 (.start n.name none (Translate.aroundTables n tables)) texts cs s →
      s.table? n.name = some own → Opens desk tables n .incremental texts (.start n.name (some own) (Translate.aroundTables n tables))
  | refresh {created cs s own texts} : Translate.jobsOf n [] .create = .ok created → Jobs (desk "create") 0 (.start n.name none (Translate.aroundTables n tables)) created cs s →
      s.table? n.name = some own → Translate.jobsOf n (own.cols.map (·.1)) .refresh = .ok texts → texts ≠ created → Opens desk tables n .refresh texts (.start n.name none (Translate.aroundTables n tables))

/-- **The answers of this run about a script.**

意味: 渡された答えの中に、ノード `T` の `way` の `j` 番のジョブの文字列 `text` への答えがあり、それが構文木 `m` と、文ごとの答え `as` であること。`blind` は、読むときに値の意味を持たないものとする列。 -/
def ScriptHeard (sha : ByteArray → String) (i : StepInput) (cs : List Translate.ContractDecl) (T : String) (way : Way) (j : Nat) (text : String) (blind : String → List Nat) (m : Msg) (as : List (String × Msg)) : Prop :=
  ∃ rep n ds tables texts s z r its, i.reading.report = some rep ∧ rep.reading.extraction.content.nodes.find? (·.name == T) = some n ∧ Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ Translate.Asked sha i T tables blind ∧
    let desk := Translate.deskOf ds i.responses cs (Translate.treeDecls [] cs).env tables n
    Opens desk tables n way texts s ∧ ReadUpTo (desk way.name) 0 s texts j text z ∧ (desk way.name).parse j text = .ok r ∧ Answered ds i.responses r m ∧
      GoogleSql.Tree.Script.items (desk way.name).served ((desk way.name).joined j) text m = .ok its ∧ ItemsHeard (desk way.name) j 0 z its as

/-! ## There is one set of answers -/

theorem ItemsHeard.unique {t : Desk} {j k : Nat} {s : Scope} {its as} (h : ItemsHeard t j k s its as) : ∀ {as'}, ItemsHeard t j k s its as' → as = as' := by
  induction h with
  | nil => intro _ h; cases h; rfl
  | cons h1 h2 h3 _ ih =>
    intro _ h
    cases h with
    | cons g1 g2 g3 g4 =>
      cases h1.symm.trans g1
      cases answered_unique h2 g2
      cases h3.symm.trans g3
      rw [ih g4]

theorem ReadUpTo.after {t : Desk} {j : Nat} {s : Scope} {texts i u z} (h : ReadUpTo t j s texts i u z) : j ≤ i := by
  induction h with
  | here => exact Nat.le_refl _
  | later _ _ _ _ _ ih => omega

theorem ReadUpTo.unique {t : Desk} {j : Nat} {s : Scope} {texts i u z} (h : ReadUpTo t j s texts i u z) : ∀ {u' z'}, ReadUpTo t j s texts i u' z' → u = u' ∧ z = z' := by
  induction h with
  | here =>
    intro _ _ h
    cases h with
    | here => exact ⟨rfl, rfl⟩
    | later _ _ _ _ h => exact absurd h.after (by omega)
  | later h1 h2 h3 h4 h5 ih =>
    intro _ _ h
    cases h with
    | here => exact absurd h5.after (by omega)
    | later g1 g2 g3 g4 g5 =>
      cases h1.symm.trans g1
      cases answered_unique h2 g2
      cases h3.symm.trans g3
      cases h4.unique g4
      exact ih g5

theorem Opens.unique {desk : String → Desk} {tables : List Schema.Table} {n : RawNode} {way texts s} (h : Opens desk tables n way texts s) : ∀ {texts' s'}, Opens desk tables n way texts' s' → texts = texts' ∧ s = s' := by
  intro _ _ h'
  cases h with
  | create h1 => cases h' with | create g1 => cases h1.symm.trans g1; exact ⟨rfl, rfl⟩
  | incremental h0 h1 h2 h3 h4 =>
    cases h' with
    | incremental _ g1 g2 g3 g4 =>
      cases h1.symm.trans g1; cases (h2.unique g2).2; cases h3.symm.trans g3; cases h4.symm.trans g4; exact ⟨rfl, rfl⟩
    | again g0 => exact absurd g0 h0
  | again h0 h1 h2 h3 =>
    cases h' with
    | incremental g0 => exact absurd h0 g0
    | again _ g1 g2 g3 => cases h1.symm.trans g1; cases (h2.unique g2).2; cases h3.symm.trans g3; exact ⟨rfl, rfl⟩
  | refresh h1 h2 h3 h4 =>
    cases h' with
    | refresh g1 g2 g3 g4 => cases h1.symm.trans g1; cases (h2.unique g2).2; cases h3.symm.trans g3; cases h4.symm.trans g4; exact ⟨rfl, rfl⟩

/-- 題名: ノードのある所で送るスクリプトについて、渡された答えは 1 通りしか無い

変数:
* `T`、`way`、`j` — ノードと、テーブルが在るかどうかの別と、ジョブの番号
* `text` — ジョブの文字列 -/
theorem ScriptHeard.unique {sha : ByteArray → String} {i : StepInput} {cs} {T : String} {way : Way} {j : Nat} {text : String} {b b' : String → List Nat} {m m' as as'} (h : ScriptHeard sha i cs T way j text b m as)
    (h' : ScriptHeard sha i cs T way j text b' m' as') : b = b' ∧ m = m' ∧ as = as' := by
  obtain ⟨rep, n, ds, tables, texts, s, z, r, its, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  obtain ⟨rep', n', ds', tables', texts', s', z', r', its', g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := h'
  cases h1.symm.trans g1
  cases h2.symm.trans g2
  cases h3.symm.trans g3
  obtain ⟨rfl, rfl⟩ := h4.unique g4
  obtain ⟨rfl, rfl⟩ := h5.unique g5
  obtain ⟨-, rfl⟩ := h6.unique g6
  cases h7.symm.trans g7
  cases answered_unique h8 g8
  cases h9.symm.trans g9
  exact ⟨rfl, rfl, h10.unique g10⟩

/-! ## What was read has answers -/

theorem _root_.Flowtract.Translate.Items.heard {t : Desk} {j k : Nat} {s : Scope} {its cs s'} (h : Items t j k s its cs s') : ∃ as, ItemsHeard t j k s its as := by
  induction h with
  | nil => exact ⟨_, .nil⟩
  | cons h1 h2 h3 _ ih => obtain ⟨as, h⟩ := ih; exact ⟨_, .cons h1 h2 h3 h⟩

/-- Every job that was read is reached, with an answer for its tree and one for each of its statements. -/
theorem _root_.Flowtract.Translate.Jobs.heard {t : Desk} {j : Nat} {s : Scope} {texts cs s'} (h : Jobs t j s texts cs s') : ∀ k text, texts[k]? = some text →
    ∃ z r m its as, ReadUpTo t j s texts (j + k) text z ∧ t.parse (j + k) text = .ok r ∧ Answered t.ds t.responses r m ∧ GoogleSql.Tree.Script.items t.served (t.joined (j + k)) text m = .ok its ∧ ItemsHeard t (j + k) 0 z its as := by
  induction h with
  | nil => intro k _ h; simp at h
  | @cons j s text texts r m its cs s' cs' s'' h1 h2 h3 h4 _ ih =>
    intro k u h
    cases k with
    | zero => cases h; obtain ⟨as, h5⟩ := h4.heard; exact ⟨s, r, m, its, as, .here, h1, h2, h3, h5⟩
    | succ k =>
      obtain ⟨z, r', m', its', as, g1, g2, g3, g4, g5⟩ := ih k u (by simpa using h)
      rw [show j + 1 + k = j + (k + 1) by omega] at g1 g2 g4 g5
      exact ⟨z, r', m', its', as, .later h1 h2 h3 h4 g1, g2, g3, g4, g5⟩

end Flowtract.Whole
