import Flowtract.GoogleSql.Core.Bridge
import Flowtract.Translate

/-!
# Flowtract.GoogleSql.Core.Bridge.Product — the bridge on what `flowtract translate` delivers

`Bridge.verified_iff` has premises about the closure. Every translation the product delivers
satisfies them (`supported_of_established`), so the bridge holds of every model of which the
product can establish a verification today, without a premise an author has to show.
-/

namespace Flowtract.GoogleSql.Bridge

open Flowtract.Translate Flowtract.Pipeline

theorem orderFree_of_translated : ∀ {items : List Item} {S : List Schema.Table}, Translated S items →
    ∀ it ∈ items, it.query.OrderFree
  | [], _, _, _, h => by cases h
  | it :: rest, S, ⟨_, h, _, hr⟩, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (convert_source h).1
    · exact orderFree_of_translated hr x hx

theorem supported_of_established {i : StepInput} {T : Translation} (h : Established i T) :
    ∃ typed, Supported (catalogOf T.sources) T.model typed := by
  obtain ⟨typed, h1, h2⟩ := h.exact
  obtain ⟨-, hn, hd⟩ := List.nodup_append.1 h.nodup
  have hnames : T.model.map (·.1) = T.items.map (·.name) := by
    rw [← h.model]; simp [closureModel, List.map_map, Function.comp_def]
  refine ⟨typed, ⟨fun x hx => ?_, by rw [hnames]; exact hn, fun x hx => ?_, h1, h2⟩⟩
  · rw [← h.model] at hx
    obtain ⟨it, hm, rfl⟩ := List.mem_map.1 hx
    have := orderFree_of_translated h.translated it hm
    cases it.view <;> exact ⟨rfl, this⟩
  · have hx : x.1 ∈ T.items.map (·.name) := hnames ▸ List.mem_map_of_mem hx
    simp only [catalogOf, Option.map_eq_none_iff, List.find?_eq_none, beq_iff_eq]
    exact fun t ht he => hd _ (List.mem_map_of_mem ht) _ hx he

/-- 題名: 製品が渡すどの変換についても、検証が成立することは、2 つのモデルで同じことを言う

**`flowtract translate` が渡したどの形式モデルについても、1 表モデルで検証が成立することと、新しい中核で検証が成立する
ことは、同じである。** `verified_iff` の前提は、`Translate.step` が渡す前に検査した条件から導かれる。残る前提は、対象が
閉包のノードであることと、入力が宣言された列をもつことである。

変数:
* `h` — 変換 `T` が、入力 `i` から製品の経路で得られたものである
* `ht` — 対象が、変換したノードの 1 つである
* `hdb` — 入力のテーブルが、宣言された列をもつ
* `post` — 対象の行についての要求 -/
theorem established_iff {i : StepInput} {T : Translation} (h : Established i T) (ht : T.target ∈ T.model.map (·.1))
    {c : Ctx} {db : Database} (hdb : Conforms (catalogOf T.sources) db) (E : Core.RunWorld) (post : Table → Prop) :
    OldHolds c T.model T.target db post ↔
      Core.Closure.Holds E (toClosure T.model) T.target (toDb db) fun t' => ∃ t, t' = toTable t ∧ post t := by
  obtain ⟨typed, hs⟩ := supported_of_established h
  exact verified_iff hs ht h.supported hdb E post

end Flowtract.GoogleSql.Bridge
