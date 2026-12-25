import Flowtract.Verify.Bridge

/-!
# Flowtract.Verify.Unheld — a name that stands for nothing gives no proof

A statement can look up the database under any name. The goals fix the content under the names of the inputs, of their readings and of the tables
that are there before the run, and say nothing of any other name. So a condition on the content under another name — a name written wrongly, a
table the pipeline makes on the way — is never proved for the reason that nothing is there: it is proved only if it holds whatever is there.
-/

namespace Flowtract.Verify

open Flowtract.GoogleSql.Core

/-- 意味: データベース `db` の、名前 `x` の内容だけを `c` に替えたもの。`c` が「なし」なら、そのテーブルは無い。 -/
def holding (db : Database) (x : String) (c : Option Table) : Database := fun n => if n = x then c else db n

/-- 題名: 入力でも実行の前の状態でもない名前について、証明された要件の文は、その名前の内容が何であっても、無くても、成り立つ

**What is proved holds for every content under a name the pipeline does not have.** The second goal is normal execution under the same assumptions.

変数:
* `P` — パイプラインの形式モデル。例: `mart.sales` のもの
* `x` — 入力でも実行の前の状態でもない名前。例: 書き誤った `raw.order`
* `c` — その名前の内容。例: 行が 1 つあるテーブル
* `rd` — 要件の文
* `as` — 作成者の前提。どれも `x` を宣言しない -/
theorem Program.unheld_free {P : Program} {all : List GoogleSql.Core.Contract} {rd : ReqDef} {as : List AssumptionDef} {x : String} (hw : P.WellTyped all)
    (hx : x ∉ (P.inputs ++ P.states).map (·.table)) (ha : ∀ a ∈ as, x ∉ a.tables) (hp : P.postGoal all rd as) (hg : P.runGoal all as)
    {p : Case} {E : RunWorld} {db : Database} {st : Nat → Step} (h : Runs (P.at p) all as E db st) (c : Option Table) :
    @rd.post (P.moment E) (holding db x c) ((P.at p).run E db st).rows := by
  have off : ∀ n, n ≠ x → holding db x c n = db n := fun n hn => ite_eq_right hn
  have hin : ∀ t ∈ (P.at p).inputs, t.table ≠ x := fun t ht e => hx (e ▸ List.mem_map_of_mem (by
    simp only [Program.at, List.mem_append, List.mem_filter] at ht
    exact List.mem_append.2 (ht.imp_right (·.1))))
  have hd : ∀ n, (((P.at p).decls all).tables n).isSome → holding db x c n = db n := fun n hn => off n fun e => by
    simp only [Model.decls, Option.isSome_map, List.find?_isSome, decide_eq_true_eq] at hn
    obtain ⟨t, ht, e'⟩ := hn
    exact hin t ht (e'.trans e)
  have hr := (hw.at p).reads
  have he := Closure.run_congr (E := E) (target := (P.at p).target) (st := st) hr (fun n hn => (hd n hn).symm) (hg p E db st h)
  have hR : Runs (P.at p) all as E (holding db x c) st := by
    refine ⟨h.world, ⟨fun t ht => ?_, fun a hm => ?_⟩, fun n hn => ?_, fun k hk => Closure.sizeFits_congr hr hd (h.sizes k hk), h.clock, fun y hy => ?_⟩
    · obtain ⟨rows, h1, h2⟩ := h.input.1 t ht
      exact ⟨rows, (off _ (hin t ht)).trans h1, h2⟩
    · exact (@Premise.holds_congr ((P.at p).moment E) a.toPremise E (holding db x c) db fun n hn => off n fun e => ha a hm (e ▸ hn)).2 (h.input.2 a hm)
    · refine (off n fun e => hx (e ▸ ?_)).trans (h.absent n hn)
      obtain ⟨t, ht, e'⟩ := List.mem_map.1 hn
      exact e' ▸ List.mem_map_of_mem (List.mem_append_right _ (List.mem_filter.1 ht).1)
    · have input : ∀ n ∈ P.inputs.map (·.table), n ≠ x := fun n hn e => hx (e ▸ (List.map_append ▸ List.mem_append_left _ hn))
      obtain ⟨r, hr, e⟩ := h.named y hy
      obtain ⟨h1, -, h2⟩ := hw.amongAt p y hy
      exact ⟨r, hr, by rw [off _ (input _ h1), off _ (input _ (h2 r hr)), e]⟩
  have := hp p E _ st hR ((hg p).ok hR)
  unfold Model.run at this ⊢
  rwa [he] at this

/-- 題名: 入力でも実行の前の状態でもない名前のテーブルについての条件は、そのテーブルが無いことを理由に証明されることは無い

A statement "for every content `o` under `x`, `Φ o`" is proved only if `Φ` holds of every table in the place of `o`.

変数:
* `Φ` — テーブルの内容についての条件。例: 「出力の金額の合計は、その内容の金額の合計に等しい」
* `o` — 任意の内容のテーブル -/
theorem Program.unheld_not_vacuous {P : Program} {all : List GoogleSql.Core.Contract} {as : List AssumptionDef} {x : String} {Φ : Table → Database → Table → Prop}
    {target : String} {columns : List OutputColumn} (hw : P.WellTyped all) (hx : x ∉ (P.inputs ++ P.states).map (·.table)) (ha : ∀ a ∈ as, x ∉ a.tables)
    (hp : P.postGoal all ⟨target, columns, fun db out => ∀ o, db x = some o → Φ o db out⟩ as) (hg : P.runGoal all as)
    {p : Case} {E : RunWorld} {db : Database} {st : Nat → Step} (h : Runs (P.at p) all as E db st) (o : Table) :
    Φ o (holding db x (some o)) ((P.at p).run E db st).rows :=
  Program.unheld_free hw hx ha hp hg h (some o) o (ite_eq_left rfl)

end Flowtract.Verify
