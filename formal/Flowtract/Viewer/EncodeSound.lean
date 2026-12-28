import Flowtract.Viewer.Entry
import Flowtract.Adapter.JsonText

/-!
# Flowtract.Viewer.EncodeSound — every answer of the module is the JSON text of what it says

`Encode` writes an answer in one pass, into one growing text. Here the same content is stated as a JSON value, and the text
is proved to be the text of exactly that value (`Adapter.JsonText`).
-/

namespace Flowtract.Viewer

open Flowtract.Adapter (Json)
open Flowtract.Adapter.JsonText

def attrsJson (as : List Attr) : List Json := as.flatMap fun a => [.str a.pair.1, .str a.pair.2]

mutual
/-- 意味: 画面の部分を表す JSON の値。文字は文字列、待っている場所は 0、要素は名前・属性・中身の配列。 -/
def Node.json : Node → Json
  | .text s => .str s
  | .wait _ => num 0
  | .el t as _ ks => .arr [.str t.name, .arr (attrsJson as), .arr (Node.jsons ks)]
def Node.jsons : List Node → List Json
  | [] => []
  | k :: ks => k.json :: Node.jsons ks
end

mutual
/-- 意味: 画面の変更を表す JSON の値。変わらない部分は書かない。 -/
def Patch.json : Patch → Json
  | .keep => .null
  | .text s => .obj [("t", .str s)]
  | .replace n => .obj [("r", n.json)]
  | .el as ks stay more => .obj ((match as with | none => [] | some as => [("a", .arr (attrsJson as))]) ++
      [("k", .arr (Patch.jsons 0 ks)), ("n", num stay)] ++ if more.isEmpty then [] else [("m", .arr (Node.jsons more))])
def Patch.jsons (i : Nat) : List Patch → List Json
  | [] => []
  | p :: ps => if p.isKeep then Patch.jsons (i + 1) ps else num i :: p.json :: Patch.jsons (i + 1) ps
end

/-- 意味: 1 つの答えが伝える内容。画面の変更と、ブラウザへの指示、画面の外に出すもの（窓の題名など）。 -/
def Answer.json (a : App) (r : Answer) : Json :=
  .obj [("p", r.patch.json), ("q", r.rest a.frame.1 a.frame.2.1 a.frame.2.2)]

/-! ## The text is that of the value -/

theorem quoteChar_plain {c : Char} (h : (c = '"' || c = '\\' || c.toNat < 32) = false) : Json.quoteChar c = [c] := by
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  unfold Json.quoteChar
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by rintro rfl; exact h3 (by decide)), ite_eq_right (by rintro rfl; exact h3 (by decide)),
    ite_eq_right (by rintro rfl; exact h3 (by decide)), ite_eq_right h3]

theorem quoteTo_eq (acc s : String) : quoteTo acc s = acc ++ Json.quote s := by
  unfold quoteTo
  split
  · rfl
  · next h =>
    have h : ∀ c ∈ s.toList, (c = '"' || c = '\\' || c.toNat < 32) = false := by
      have e : s.toList.any (fun c => c = '"' || c = '\\' || c.toNat < 32) = false := by
        rw [← String.contains_bool_eq]; exact Bool.eq_false_iff.mpr h
      exact fun c hc => Bool.eq_false_iff.mpr (List.any_eq_false.mp e c hc)
    have : s.toList.flatMap Json.quoteChar = s.toList := by
      generalize s.toList = l at h
      induction l with
      | nil => rfl
      | cons c l ih => simp [quoteChar_plain (h c (by simp)), ih fun c hc => h c (by simp [hc])]
    apply String.toList_injective
    simp [Json.quote, this]

theorem int_text (n : Nat) : (n : Int).repr.toList = Nat.toDigits 10 n := by
  show (Nat.repr n).toList = _
  simp [Nat.repr]

theorem keys : Json.quote "a" = "\"a\"" ∧ Json.quote "k" = "\"k\"" ∧ Json.quote "n" = "\"n\"" ∧ Json.quote "m" = "\"m\"" ∧
    Json.quote "t" = "\"t\"" ∧ Json.quote "r" = "\"r\"" ∧ Json.quote "p" = "\"p\"" ∧ Json.quote "q" = "\"q\"" := by decide

theorem items_cons (x : Json) {xs : List Json} (h : xs ≠ []) : Json.renderItems (x :: xs) = x.render ++ "," ++ Json.renderItems xs := by
  cases xs with
  | nil => exact absurd rfl h
  | cons y ys => simp [Json.renderItems]

theorem attrsTo_eq : ∀ (as : List Attr) (acc : String), attrsTo acc as = acc ++ Json.renderItems (attrsJson as)
  | [], acc => by simp [attrsTo, attrsJson, Json.renderItems]
  | [a], acc => by
    apply String.toList_injective; simp [attrsTo, attrsJson, Json.renderItems, Json.render, quoteTo_eq]
  | a :: b :: as, acc => by
    have := attrsTo_eq (b :: as)
    rw [attrsTo]; simp only [this]
    apply String.toList_injective
    simp [attrsJson, Json.renderItems, Json.render, quoteTo_eq]

mutual
theorem node_encode : ∀ (n : Node) (acc : String), n.encode acc = acc ++ n.json.render
  | .text s, acc => by simp [Node.encode, Node.json, Json.render, quoteTo_eq]
  | .wait _, acc => by apply String.toList_injective; simp [Node.encode, Node.json, Json.render, num]; decide
  | .el t as _ ks, acc => by
    simp only [Node.encode, Node.json, attrsTo_eq, nodes_encode ks]
    apply String.toList_injective; simp [Json.render, Json.renderItems, quoteTo_eq]
theorem nodes_encode : ∀ (ks : List Node) (acc : String), Node.encodes acc ks = acc ++ Json.renderItems (Node.jsons ks)
  | [], acc => by simp [Node.encodes, Node.jsons, Json.renderItems]
  | [k], acc => by simp [Node.encodes, Node.jsons, Json.renderItems, node_encode k]
  | k :: k' :: ks, acc => by
    rw [Node.encodes]; simp only [nodes_encode (k' :: ks), node_encode k]
    apply String.toList_injective; simp [Node.jsons, Json.renderItems]
end

mutual
theorem patch_encode : ∀ (p : Patch) (acc : String), p.encode acc = acc ++ p.json.render
  | .keep, acc => by simp [Patch.encode, Patch.json, Json.render]
  | .text s, acc => by
    apply String.toList_injective; simp [Patch.encode, Patch.json, Json.render, Json.renderFields, quoteTo_eq, keys]
  | .replace n, acc => by
    apply String.toList_injective; simp [Patch.encode, Patch.json, Json.render, Json.renderFields, node_encode, keys]
  | .el as ks stay more, acc => by
    simp only [Patch.encode, Patch.json]
    apply String.toList_injective
    cases as <;> cases more <;>
      simp [patches_encode ks, nodes_encode, attrsTo_eq, Json.render, Json.renderFields, num, keys, int_text]
theorem patches_encode : ∀ (ps : List Patch) (acc : String) (i : Nat) (first : Bool),
    Patch.encodes acc i first ps = acc ++ (if first || (Patch.jsons i ps).isEmpty then "" else ",") ++ Json.renderItems (Patch.jsons i ps)
  | [], acc, i, first => by simp [Patch.encodes, Patch.jsons, Json.renderItems]
  | p :: ps, acc, i, first => by
    unfold Patch.encodes Patch.jsons
    split
    · exact patches_encode ps acc (i + 1) first
    · simp only [patches_encode ps, patch_encode p]
      apply String.toList_injective
      cases h : Patch.jsons (i + 1) ps <;> cases first <;> simp [Json.renderItems, Json.render, num, int_text]
end

theorem answer_encode (a : App) (r : Answer) : r.encode a = (r.json a).render := by
  apply String.toList_injective
  simp [Answer.encode, Answer.json, patch_encode, Json.render, Json.renderFields, keys]

/-! ## Its numbers are whole -/

theorem whole_items : ∀ {xs : List Json}, (∀ x ∈ xs, Whole x) → WholeItems xs
  | [], _ => trivial
  | x :: _, h => ⟨h x (by simp), whole_items fun y hy => h y (by simp [hy])⟩

theorem whole_attrs (as : List Attr) : WholeItems (attrsJson as) :=
  whole_items fun x h => by
    simp only [attrsJson, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨_, _, rfl | rfl⟩ := h <;> trivial

mutual
theorem whole_node : ∀ n : Node, Whole n.json
  | .text _ => trivial
  | .wait _ => ⟨0, rfl⟩
  | .el _ as _ ks => ⟨trivial, whole_attrs as, whole_nodes ks, trivial⟩
theorem whole_nodes : ∀ ks : List Node, WholeItems (Node.jsons ks)
  | [] => trivial
  | k :: ks => ⟨whole_node k, whole_nodes ks⟩
end

mutual
theorem whole_patch : ∀ p : Patch, Whole p.json
  | .keep => trivial
  | .text _ => ⟨trivial, trivial⟩
  | .replace n => ⟨whole_node n, trivial⟩
  | .el as ks stay more => by
    have h1 := whole_patches ks 0
    have h2 := whole_nodes more
    cases as with
    | none => cases more with
      | nil => exact ⟨h1, ⟨stay, rfl⟩, trivial⟩
      | cons => exact ⟨h1, ⟨stay, rfl⟩, h2, trivial⟩
    | some as => cases more with
      | nil => exact ⟨whole_attrs as, h1, ⟨stay, rfl⟩, trivial⟩
      | cons => exact ⟨whole_attrs as, h1, ⟨stay, rfl⟩, h2, trivial⟩
theorem whole_patches : ∀ (ps : List Patch) (i : Nat), WholeItems (Patch.jsons i ps)
  | [], _ => trivial
  | p :: ps, i => by
    unfold Patch.jsons
    split
    · exact whole_patches ps (i + 1)
    · exact ⟨⟨i, rfl⟩, whole_patch p, whole_patches ps (i + 1)⟩
end

theorem whole_path (p : Path) : Whole (pathJson p) :=
  whole_items fun x h => by simp only [List.mem_map] at h; obtain ⟨i, _, rfl⟩ := h; exact ⟨i, rfl⟩

theorem whole_cmd (c : Cmd) : Whole c.json := by
  cases c with
  | remember h o =>
    refine ⟨trivial, trivial, whole_items fun x hx => ?_, trivial⟩
    simp only [List.mem_map] at hx
    obtain ⟨_, _, rfl⟩ := hx
    exact ⟨trivial, trivial, trivial⟩
  | _ => first
    | exact ⟨trivial, trivial⟩ | exact ⟨trivial, trivial, trivial⟩ | exact ⟨trivial, ⟨_, rfl⟩, trivial⟩
    | exact ⟨trivial, whole_path _, trivial⟩ | exact ⟨trivial, whole_path _, trivial, trivial⟩ | exact ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem whole_place (p : Option Path) : Whole ((p.map pathJson).getD .null) := by
  cases p with
  | none => trivial
  | some p => exact whole_path p

theorem whole_answer (a : App) (r : Answer) : Whole (r.json a) := by
  refine ⟨whole_patch _, ⟨whole_items fun x h => ?_, trivial, whole_place _, trivial, whole_place _, trivial, ⟨_, rfl⟩, trivial, trivial⟩, trivial⟩
  simp only [List.mem_map] at h; obtain ⟨c, _, rfl⟩ := h; exact whole_cmd c

/-- 題名: 画面のプログラムの答えは、どんな文字を含むデータでも正しい JSON で、画面の変更と指示を 1 通りに表す

変数:
* `a` — 答えたあとの画面の状態。データの名前や説明には、制御文字があってもよい
* `r` — 答えの内容
* `j` — 同じ文字の並びが表すとされる値 -/
theorem answer_reads (a : App) (r : Answer) :
    Text (r.json a) (r.encode a).toList ∧ ∀ j, Text j (r.encode a).toList → j = r.json a := by
  rw [answer_encode]; exact render_reads _ (whole_answer a r)

end Flowtract.Viewer
