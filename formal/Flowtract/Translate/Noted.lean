import Flowtract.Translate.StepSound
import Flowtract.GoogleSql.Tree.Script.Notes
import Flowtract.GoogleSql.Tree.Script.Models
import Flowtract.GoogleSql.Tree.Script.Coded
import Flowtract.GoogleSql.Tree.Script.Moments

/-!
# Flowtract.Translate.Noted — what a statement asks to confirm outside is among the premises

A statement that is passed over leaves a note (`Tree.passOver_noted`). Reading the statements after it takes no note away (`Tree.item_noted`), nor does the next
job, and a finished node has the notes of every script it was read from. `step_passed` is the path from such a note to the premises that are delivered, and
`step_silent` starts from the statement: what it asks to confirm because it, or a part of it, is passed over is delivered, in words made from what it says.
That every statement of the text is among those it speaks about is `Tree.cutItems_cover`.
Not proved here: which statements may be passed over.
-/

namespace Flowtract.Translate

open Flowtract.Adapter (RawNode)
open Flowtract.Proto (Descriptors Msg)
open Flowtract.GoogleSql.Tree (Command Scope)

/-! ## The statements of a script -/

/-- 意味: スクリプトの中で読んだ文 1 つ。`before` は文の前に見えるもの、`written` はジョブの文字列から切り出した文、`answer` は、解析器の答えのうち文の意味として読むもの（`Desk.view`）、`does` は文がすることと、文の後に見えるもの。 -/
structure ReadItem where
  before : Scope
  written : GoogleSql.Tree.Script.Item
  answer : Msg
  does : List Command × Scope

/-- 意味: 解析器に渡した文。解析器が本体を展開する関数を呼びうる文では、書かれた文の後に、その本体の文字列を続けたもの（`widened`）。ほかの文では、書かれた文そのもの。 -/
def ReadItem.item (z : ReadItem) : GoogleSql.Tree.Script.Item := widened z.before z.written

/-- 意味: `z` が、ジョブの文を順に読むときに読む文の 1 つであること。引数は、ジョブの番号、最初の文の番号、最初の文の前に見えるもの、文の並び。 -/
inductive ItemIn (t : Desk) (j : Nat) : Nat → Scope → List GoogleSql.Tree.Script.Item → ReadItem → Prop
  | here {k s it its r m x} : t.statement j k s it = .ok r → Answered t.ds t.responses r m → t.reads s it m = .ok x → ItemIn t j k s (it :: its) ⟨s, it, t.view it m, x⟩
  | later {k s it its r m x z} : t.statement j k s it = .ok r → Answered t.ds t.responses r m → t.reads s it m = .ok x → ItemIn t j (k + 1) x.2 its z →
      ItemIn t j k s (it :: its) z

/-- 意味: `z` が、ジョブの文字列を順に読むときに読む文の 1 つであること。引数は、最初のジョブの番号、最初の文の前に見えるもの、ジョブの文字列の並び。 -/
inductive JobIn (t : Desk) : Nat → Scope → List String → ReadItem → Prop
  | here {j s text texts r m its z} : t.parse j text = .ok r → Answered t.ds t.responses r m → GoogleSql.Tree.Script.items t.served (t.joined j) text m = .ok its →
      ItemIn t j 0 s its z → JobIn t j s (text :: texts) z
  | later {j s text texts r m its cs s' z} : t.parse j text = .ok r → Answered t.ds t.responses r m → GoogleSql.Tree.Script.items t.served (t.joined j) text m = .ok its →
      Items t j 0 s its cs s' → JobIn t (j + 1) s'.nextJob texts z → JobIn t j s (text :: texts) z

theorem answered_unique {ds : Descriptors} {rs : List Response} {r : Request} {m m' : Msg} (h : Answered ds rs r m) (h' : Answered ds rs r m') : m = m' := by
  obtain ⟨a, b, h1, h2, h3⟩ := h
  obtain ⟨a', b', h1', h2', h3'⟩ := h'
  cases h1.symm.trans h1'
  cases h2.symm.trans h2'
  cases h3.symm.trans h3'
  rfl

theorem Items.unique {t : Desk} {j k : Nat} {s : Scope} {its cs s'} (h : Items t j k s its cs s') : ∀ {cs2 s2}, Items t j k s its cs2 s2 → s' = s2 := by
  induction h with
  | nil => intro _ _ h; cases h; rfl
  | cons h1 h2 h3 _ ih =>
    intro _ _ h
    cases h with
    | cons a1 a2 a3 a4 =>
      cases h1.symm.trans a1
      cases answered_unique h2 a2
      cases h3.symm.trans a3
      exact ih a4

/-- What reading a statement only adds to, stays to the end. `p` is a part of what a statement sees, such as the notes. -/
theorem Items.carry {γ : Type} {p : Scope → List γ} (hp : ∀ {env s it m r}, GoogleSql.Tree.Script.Item.read env s it m = .ok r → p s ⊆ p r.2)
    {t : Desk} {j k : Nat} {s : Scope} {its cs s'} (h : Items t j k s its cs s') : p s ⊆ p s' := by
  induction h with
  | nil => exact fun _ h => h
  | cons _ _ h3 _ ih => exact fun x hx => ih (hp (Desk.reads_ok h3) hx)

theorem ItemIn.carry {γ : Type} {p : Scope → List γ} (hp : ∀ {env s it m r}, GoogleSql.Tree.Script.Item.read env s it m = .ok r → p s ⊆ p r.2)
    {t : Desk} {j k : Nat} {s : Scope} {its z} (hz : ItemIn t j k s its z) : ∀ {cs s'}, Items t j k s its cs s' → p z.does.2 ⊆ p s' := by
  induction hz with
  | here h1 h2 h3 =>
    intro _ _ h
    cases h with
    | cons a1 a2 a3 a4 =>
      cases h1.symm.trans a1
      cases answered_unique h2 a2
      cases h3.symm.trans a3
      exact a4.carry hp
  | later h1 h2 h3 _ ih =>
    intro _ _ h
    cases h with
    | cons a1 a2 a3 a4 =>
      cases h1.symm.trans a1
      cases answered_unique h2 a2
      cases h3.symm.trans a3
      exact ih a4

theorem ItemIn.target {t : Desk} {j k : Nat} {s : Scope} {its z} (hz : ItemIn t j k s its z) : z.before.target = s.target := by
  induction hz with
  | here _ _ _ => rfl
  | later _ _ h3 _ ih => exact ih.trans (GoogleSql.Tree.item_target (Desk.reads_ok h3))

theorem Items.target {t : Desk} {j k : Nat} {s : Scope} {its cs s'} (h : Items t j k s its cs s') : s'.target = s.target := by
  induction h with
  | nil => rfl
  | cons _ _ h3 _ ih => exact ih.trans (GoogleSql.Tree.item_target (Desk.reads_ok h3))

theorem JobIn.target {t : Desk} {j : Nat} {s : Scope} {texts z} (hz : JobIn t j s texts z) : z.before.target = s.target := by
  induction hz with
  | here _ _ _ h => exact h.target
  | later _ _ _ h _ ih => exact ih.trans h.target

theorem Jobs.carry {γ : Type} {p : Scope → List γ} (hp : ∀ {env s it m r}, GoogleSql.Tree.Script.Item.read env s it m = .ok r → p s ⊆ p r.2)
    (hn : ∀ s, p (GoogleSql.Tree.Scope.nextJob s) = p s) {t : Desk} {j : Nat} {s : Scope} {texts cs s'} (h : Jobs t j s texts cs s') : p s ⊆ p s' := by
  induction h with
  | nil => exact fun _ h => h
  | cons _ _ _ h4 _ ih => exact fun x hx => ih ((hn _).symm ▸ h4.carry hp hx)

theorem Jobs.unique {t : Desk} {j : Nat} {s : Scope} {texts cs s'} (h : Jobs t j s texts cs s') : ∀ {cs2 s2}, Jobs t j s texts cs2 s2 → cs = cs2 ∧ s' = s2 := by
  have items : ∀ {j k s its cs s'}, Items t j k s its cs s' → ∀ {cs2 s2}, Items t j k s its cs2 s2 → cs = cs2 := by
    intro j k s its cs s' h
    induction h with
    | nil => intro _ _ h; cases h; rfl
    | cons h1 h2 h3 _ ih =>
      intro _ _ h
      cases h with
      | cons a1 a2 a3 a4 =>
        cases h1.symm.trans a1
        cases answered_unique h2 a2
        cases h3.symm.trans a3
        rw [ih a4]
  induction h with
  | nil => intro _ _ h; cases h; exact ⟨rfl, rfl⟩
  | cons h1 h2 h3 h4 _ ih =>
    intro _ _ h
    cases h with
    | cons a1 a2 a3 a4 a5 =>
      cases h1.symm.trans a1
      cases answered_unique h2 a2
      cases h3.symm.trans a3
      cases h4.unique a4
      obtain ⟨e1, e2⟩ := ih a5
      exact ⟨by rw [items h4 a4, e1], e2⟩

theorem JobIn.carry {γ : Type} {p : Scope → List γ} (hp : ∀ {env s it m r}, GoogleSql.Tree.Script.Item.read env s it m = .ok r → p s ⊆ p r.2)
    (hn : ∀ s, p (GoogleSql.Tree.Scope.nextJob s) = p s) {t : Desk} {j : Nat} {s : Scope} {texts : List String} {z : ReadItem} (hz : JobIn t j s texts z) :
    ∀ {cs s'}, Jobs t j s texts cs s' → p z.does.2 ⊆ p s' := by
  induction hz with
  | here h1 h2 h3 hz =>
    intro _ _ h
    cases h with
    | cons a1 a2 a3 a4 a5 =>
      cases h1.symm.trans a1
      cases answered_unique h2 a2
      cases h3.symm.trans a3
      exact fun x hx => a5.carry hp hn ((hn _).symm ▸ hz.carry hp a4 hx)
  | later h1 h2 h3 h4 _ ih =>
    intro _ _ h
    cases h with
    | cons a1 a2 a3 a4 a5 =>
      cases h1.symm.trans a1
      cases answered_unique h2 a2
      cases h3.symm.trans a3
      cases h4.unique a4
      exact ih a5

/-- 題名: 読み終えたスクリプトの最後には、どの文が記録した、外部で確認することも、読み飛ばした文の対象の種類も、すべて残っている

変数:
* `t` — スクリプトの読み取りに渡すもの
* `j` — 最初のジョブの番号
* `s` — 最初の文の前に見えるもの
* `texts` — ジョブの文字列
* `z` — 読んだ文の 1 つ
* `cs` — 読んだ文の並びがすること
* `s'` — 最後の文の後に見えるもの -/
theorem Jobs.noted {t : Desk} {j : Nat} {s : Scope} {texts : List String} {z : ReadItem} (hz : JobIn t j s texts z) :
    ∀ {cs s'}, Jobs t j s texts cs s' → (∀ x ∈ z.does.2.notes, x ∈ s'.notes) ∧ ∀ x ∈ z.does.2.kinds, x ∈ s'.kinds := fun h =>
  ⟨fun _ hx => hz.carry (p := (·.notes)) (fun h _ => GoogleSql.Tree.item_noted h _) (fun _ => rfl) h hx,
    fun _ hx => hz.carry (p := (·.kinds)) GoogleSql.Tree.item_kinds (fun _ => rfl) h hx⟩

/-! ## The scripts of a node -/

/-- 意味: 作成で送るジョブの文字列。ビューでは、契約のために足す文が無い。 -/
def creationOf (n : RawNode) : M (List String) :=
  jobsOf (if n.incremental.isNone && n.kind.computed then { n with contract := [] } else n) [] .create

/-- 意味: ノード `n` が、実行の種類 `path` で、`before` が見えるところから、ジョブの文字列 `texts` を送ること。作成、更新、全件更新の 3 つの場合がある。更新は、作成が残すテーブル
`own` が在るところから始まる。自分のテーブルの内容を持ち越す操作では、更新でも作成と同じ文字列を送る。 -/
inductive Sent (desk : String → Desk) (there : GoogleSql.Tree.Surroundings) (n : RawNode) : String → Scope → List String → Prop
  | create {texts} : creationOf n = .ok texts → Sent desk there n "create" (.start n.name none there) texts
  | update {creation cs s own texts} : creationOf n = .ok creation → Jobs (desk "create") 0 (.start n.name none there) creation cs s → s.table? n.name = some own →
      (n.incremental.isSome = true ∧ jobsOf n (own.cols.map (·.1)) .incremental = .ok texts ∨ n.incremental = none ∧ n.kind = .operation ∧ keepsOwn n cs = true ∧ texts = creation) →
      Sent desk there n "incremental" (.start n.name (some own) there) texts
  | refresh {creation cs s own texts inc} : creationOf n = .ok creation → Jobs (desk "create") 0 (.start n.name none there) creation cs s → s.table? n.name = some own →
      n.incremental = some inc → inc.fullRefresh = .allowed → jobsOf n (own.cols.map (·.1)) .refresh = .ok texts →
      Sent desk there n (if texts = creation then "create" else "refresh") (.start n.name none there) texts

/-- 意味: ノード `n` が作成のスクリプトを送り、増分更新のノードなら、更新のスクリプトも送ること。全件更新のスクリプトを送るかどうかは、述べない。 -/
def Sending (desk : String → Desk) (there : GoogleSql.Tree.Surroundings) (n : RawNode) : Prop :=
  (∃ before texts, Sent desk there n "create" before texts) ∧ (n.incremental.isSome = true → ∃ before texts, Sent desk there n "incremental" before texts)

/-- 意味: 読み終えたノード `d` が、扱うモデルについて言うこと。作るか消すモデルの名前（`true`）と、在るものとして変えるか書き出すモデルの名前（`false`）。 -/
def Done.told (d : Done) : List (Bool × String) := d.models.map (true, ·) ++ d.altered.map (false, ·)

theorem told_held {s : Scope} {d : Done} (h1 : s.modelNames ⊆ d.models) (h2 : s.altered ⊆ d.altered) (h3 : s.goneModels ⊆ d.gone) : s.told ⊆ d.told ∧ s.goneModels ⊆ d.gone := by
  refine ⟨fun x hx => ?_, h3⟩
  obtain ⟨b, n⟩ := x
  rcases GoogleSql.Tree.mem_told.1 hx with ⟨e, o, ho, hk, hn⟩ | ⟨e, ha⟩ <;> cases e
  · exact List.mem_append_left _ (List.mem_map.2 ⟨n, h1 (List.mem_eraseDups.2 (List.mem_map.2 ⟨o, List.mem_filter.2 ⟨ho, by simpa using hk⟩, hn⟩)), rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.2 ⟨n, h2 ha, rfl⟩)

/-- 意味: 読み終えたノード `d` が、スクリプトの最後に見えるもの `s` の、記録と、LIKE、COPY、CLONE の見えない元と、テーブルと、始まるときに在るかもしれないまま置き換えるテーブルと、GRANT と ALTER の対象の種類と、読むか変えるテーブルとその文と、残る関数と手続きの名前と、契約の効果で置き換えた処理の名前と、キーと、モデルについて分かっていることを、すべて持つこと。 -/
structure Kept (s : Scope) (d : Done) : Prop where
  notes : s.notes ⊆ d.notes
  assumed : s.assumed ⊆ d.assumed
  tables : s.tables ⊆ d.leaves
  replaced : s.replaced ⊆ d.replaced
  kinds : s.kinds ⊆ d.kinds
  visits : s.visits ⊆ d.visits
  made : s.routines ⊆ d.made
  answered : s.answered ⊆ d.answered
  keys : s.keys ∈ d.keys
  bodies : s.bodies ⊆ d.bodies
  unread : s.unread ⊆ d.unread
  met : s.met ⊆ d.met
  begun : d.begun ⊆ s.begun
  commands : s.commands ⊆ d.commands
  told : s.told ⊆ d.told ∧ s.goneModels ⊆ d.gone

/-- 意味: ノード `n` がスクリプトを送り、送るどのスクリプトも読み終えてあり、その最後に見えるものを、読み終えたノード `d` が持つこと。分岐のために書いた文の並びは、検査を通る（`Desk.follows`）。 -/
def AllNoted (desk : String → Desk) (there : GoogleSql.Tree.Surroundings) (n : RawNode) (d : Done) : Prop :=
  Sending desk there n ∧ ∀ path before texts, Sent desk there n path before texts → ∃ cs s, Jobs (desk path) 0 before texts cs s ∧ Kept s d ∧ (desk path).follows before texts = true

theorem begunIn_mem : ∀ {scopes : List Scope} {s : Scope}, s ∈ scopes → begunIn scopes ⊆ s.begun
  | s :: ss, s', hs, t, ht => by
    obtain ⟨h1, h2⟩ := List.mem_filter.1 ht
    rcases List.mem_cons.1 hs with rfl | hs
    · exact h1
    · exact List.contains_iff_mem.1 (List.all_eq_true.1 h2 s' hs)

/-- 意味: 読み終えたノード `d` が、記録 `notes` と、スクリプトの最後に見えるもの `scopes` の、見えない元と、テーブルと、置き換えるテーブルと、読み飛ばした文の対象の種類と、読むか変えるテーブルと、作ったものと、キーを持つこと。
テーブルと、読むか変えるテーブルは、`scopes` のもののほかには無い。 -/
structure Holds (notes : List String) (scopes : List Scope) (d : Done) : Prop where
  notes : notes ⊆ d.notes
  only : (∀ t ∈ d.leaves, ∃ s ∈ scopes, t ∈ s.tables) ∧ ∀ a ∈ d.visits, ∃ s ∈ scopes, a ∈ s.visits
  scopes : ∀ s ∈ scopes, s.assumed ⊆ d.assumed ∧ s.tables ⊆ d.leaves ∧ s.replaced ⊆ d.replaced ∧ s.kinds ⊆ d.kinds ∧ s.visits ⊆ d.visits ∧
    s.routines ⊆ d.made ∧ s.answered ⊆ d.answered ∧ s.keys ∈ d.keys ∧ s.bodies ⊆ d.bodies ∧ s.unread ⊆ d.unread ∧ s.met ⊆ d.met ∧ d.begun ⊆ s.begun ∧ s.commands ⊆ d.commands ∧ s.told ⊆ d.told ∧ s.goneModels ⊆ d.gone

theorem Holds.scope {notes : List String} {scopes : List Scope} {d : Done} (h : Holds notes scopes d) {s : Scope} (hs : s ∈ scopes) (hn : s.notes ⊆ notes) : Kept s d :=
  let ⟨a, b, c, e, f, g, i, j, k, l, m, o, p, q⟩ := h.scopes s hs
  ⟨fun _ ht => h.notes (hn ht), a, b, c, e, f, g, i, j, k, l, m, o, p, q⟩

/-- 意味: ノード `n` の送るスクリプトのどれかの、最後に見えるものが、`p` を満たすこと。 -/
def Comes (desk : String → Desk) (there : GoogleSql.Tree.Surroundings) (n : RawNode) (p : Scope → Prop) : Prop :=
  ∃ path before texts cs s, Sent desk there n path before texts ∧ Jobs (desk path) 0 before texts cs s ∧ p s

/-- 意味: 読み終えたノード `d` の、残るテーブルの記録と、読むか変えるテーブルの記録が、どれも、ノード `n` の送るスクリプトのどれかの、最後に見えるものから来ること。 -/
def OnlyFrom (desk : String → Desk) (there : GoogleSql.Tree.Surroundings) (n : RawNode) (d : Done) : Prop :=
  (∀ t ∈ d.leaves, Comes desk there n fun s => t ∈ s.tables) ∧ ∀ a ∈ d.visits, Comes desk there n fun s => a ∈ s.visits

theorem Holds.from {notes : List String} {scopes : List Scope} {d : Done} (h : Holds notes scopes d) {desk : String → Desk} {there : GoogleSql.Tree.Surroundings} {n : RawNode}
    (hs : ∀ s ∈ scopes, Comes desk there n (s = ·)) : OnlyFrom desk there n d := by
  refine ⟨fun t ht => ?_, fun a ha => ?_⟩
  · obtain ⟨s, h1, h2⟩ := h.only.1 t ht
    obtain ⟨p, b, ts, cs, _, a1, a2, rfl⟩ := hs s h1
    exact ⟨p, b, ts, cs, s, a1, a2, h2⟩
  · obtain ⟨s, h1, h2⟩ := h.only.2 a ha
    obtain ⟨p, b, ts, cs, _, a1, a2, rfl⟩ := hs s h1
    exact ⟨p, b, ts, cs, s, a1, a2, h2⟩

variable {sha : ByteArray → String} {i : StepInput}

theorem scripted_holds {moved : List String} {tables : List Schema.Table} {x : Mentioned} {source parts notes ex plain fading scopes d cols ex'}
    (h : scripted sha moved tables x source parts notes ex plain fading scopes = .ok (.done d cols ex')) : Holds notes scopes d := by
  unfold scripted at h
  obtain ⟨a, -, h⟩ := bind_ok h
  dsimp only at h
  generalize List.find? _ _ = found at h
  split at h
  · cases h
  · cases h
    exact ⟨fun _ ht => List.mem_eraseDups.2 (List.mem_append_left _ ht), ⟨fun _ ht => List.mem_flatMap.1 ht, fun _ ht => List.mem_flatMap.1 ht⟩, fun s hs => ⟨fun _ ht => List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨s, hs, ht⟩), fun _ ht => List.mem_flatMap.2 ⟨s, hs, ht⟩, fun _ ht => List.mem_flatMap.2 ⟨s, hs, ht⟩, fun _ ht => List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨s, hs, ht⟩), fun _ ht => List.mem_flatMap.2 ⟨s, hs, ht⟩,
      fun _ ht => List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨s, hs, ht⟩), fun _ ht => List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨s, hs, ht⟩), List.mem_map_of_mem hs,
      fun _ ht => List.mem_flatMap.2 ⟨s, hs, ht⟩, fun _ ht => List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨s, hs, ht⟩), fun _ ht => List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨s, hs, ht⟩), begunIn_mem hs, fun _ ht => List.mem_flatMap.2 ⟨s, hs, ht⟩, told_held (fun _ ht => List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨s, hs, ht⟩)) (fun _ ht => List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨s, hs, ht⟩)) fun _ ht => List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨s, hs, ht⟩)⟩⟩

/-- 意味: 読み終えたノード `d` が、前後の文が書くほかのテーブルについて、外部で確認することを、記録に持つこと。操作のほかの、文の並びを送るノードについて言う。

* 1 つ目 — 自分だけが書くことによるテーブル（`relies`）では、ほかの誰も書かないこと（`aloneText`）。成果物から実行するもののすべては分からない要素の名前も挙げる
* 2 つ目 — 前から在るかもしれないまま CREATE OR REPLACE TABLE で作り直すテーブルでは、置き換えられるものであること（`replaceableText`）
* 3 つ目 — 文の前からある行を、加えるのとは違うしかたで変えるなら、同時の変更のために失敗しないこと（`conflictText`）。実行するもののすべては分からない要素の名前も挙げる -/
def Done.Said (d : Done) : Prop := d.raw.kind ≠ .operation → ofStatements d.source = true →
  ∀ w ∈ d.raw.beside, (relies d.raw.name d.source w = true → aloneText d.raw.unseen w ∈ d.notes) ∧
    (d.replaced.any (·.1 == w) = true → replaceableText w ∈ d.notes) ∧
    (changesRows d.raw.name d.source w = true → conflictText d.raw.unseen w ∈ d.notes)

theorem scripted_said {moved : List String} {tables : List Schema.Table} {x : Mentioned} {source parts notes ex plain fading scopes d cols ex'}
    (h : scripted sha moved tables x source parts notes ex plain fading scopes = .ok (.done d cols ex')) : d.Said := by
  unfold scripted at h
  obtain ⟨a, -, h⟩ := bind_ok h
  dsimp only at h
  generalize List.find? _ _ = found at h
  split at h
  · cases h
  · cases h
    have put : ∀ {t}, t ∈ besideNotes x.node source scopes → t ∈ (notes ++ besideNotes x.node source scopes).eraseDups :=
      fun h => List.mem_eraseDups.2 (List.mem_append_right _ h)
    refine fun _ _ w hw => ⟨fun hr => put ?_, fun hr => put ?_, fun hc => put ?_⟩
    · exact List.mem_append_left _ (List.mem_map.2 ⟨w, List.mem_filter.2 ⟨hw, hr⟩, rfl⟩)
    · refine List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨w, List.mem_filter.2 ⟨hw, ?_⟩, rfl⟩))
      obtain ⟨r, h1, h2⟩ := List.any_eq_true.1 hr
      obtain ⟨s, h3, h4⟩ := List.mem_flatMap.1 h1
      exact List.any_eq_true.2 ⟨s, h3, List.any_eq_true.2 ⟨r, h4, h2⟩⟩
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map.2 ⟨w, List.mem_filter.2 ⟨hw, hc⟩, rfl⟩))

theorem operated_holds {D : GoogleSql.Tree.Decls} {moved : List String} {tables : List Schema.Table} {x : Mentioned} {ns outs notes ex fading scopes d cols ex'}
    (h : operated sha D moved tables x ns outs notes ex fading scopes = .ok (.done d cols ex')) : Holds notes scopes d := by
  unfold operated at h
  obtain ⟨a, -, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
      exact ⟨fun _ ht => List.mem_eraseDups.2 (List.mem_cons_of_mem _ ht), ⟨fun _ ht => List.mem_flatMap.1 ht, fun _ ht => List.mem_flatMap.1 ht⟩, fun s hs => ⟨fun _ ht => List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨s, hs, ht⟩), fun _ ht => List.mem_flatMap.2 ⟨s, hs, ht⟩, fun _ ht => List.mem_flatMap.2 ⟨s, hs, ht⟩, fun _ ht => List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨s, hs, ht⟩), fun _ ht => List.mem_flatMap.2 ⟨s, hs, ht⟩,
      fun _ ht => List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨s, hs, ht⟩), fun _ ht => List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨s, hs, ht⟩), List.mem_map_of_mem hs,
      fun _ ht => List.mem_flatMap.2 ⟨s, hs, ht⟩, fun _ ht => List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨s, hs, ht⟩), fun _ ht => List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨s, hs, ht⟩), begunIn_mem hs, fun _ ht => List.mem_flatMap.2 ⟨s, hs, ht⟩, told_held (fun _ ht => List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨s, hs, ht⟩)) (fun _ ht => List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨s, hs, ht⟩)) fun _ ht => List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨s, hs, ht⟩)⟩⟩

theorem Script.read_jobs {w : Script} {desk : String → Desk} {ns s ex} (h : w.read desk sha = .ok (.inr (ns, s, ex))) :
    ∃ cs, Jobs (desk w.path) 0 w.before w.texts cs s ∧ (desk w.path).follows w.before w.texts = true :=
  let ⟨cs, _, h1, _, _, _, _, _, _, _, h2, _⟩ := Script.read_ends h
  ⟨cs, h1, h2⟩

/-- For a node that is made in one way only. -/
theorem allNoted_once {desk : String → Desk} {there : GoogleSql.Tree.Surroundings} {n : RawNode} {d : Done} {texts : List String} {cs s} (hi : n.incremental = none)
    (hc : creationOf n = .ok texts) (hj : Jobs (desk "create") 0 (.start n.name none there) texts cs s) (hk : keepsOwn n cs = false ∨ n.kind ≠ .operation)
    {notes : List String} (hd : Holds notes [s] d) (hs : s.notes ⊆ notes) (hb : (desk "create").follows (.start n.name none there) texts = true) :
    AllNoted desk there n d ∧ OnlyFrom desk there n d := by
  have hn := hd.scope (List.mem_singleton_self s) hs
  refine ⟨⟨⟨⟨_, _, .create hc⟩, fun h => by rw [hi] at h; cases h⟩, ?_⟩, hd.from fun _ h => ⟨_, _, _, _, _, .create hc, hj, List.mem_singleton.1 h⟩⟩
  intro path before ts h
  cases h with
  | create h => cases hc.symm.trans h; exact ⟨_, _, hj, hn, hb⟩
  | update h1 h2 h3 h4 =>
    cases hc.symm.trans h1
    rcases h4 with ⟨h4, -⟩ | ⟨-, h4, h5, -⟩
    · rw [hi] at h4; cases h4
    · cases (hj.unique h2).1
      rcases hk with hk | hk
      · rw [hk] at h5; cases h5
      · exact absurd h4 hk
  | refresh _ _ _ h4 => rw [hi] at h4; cases h4

theorem updateStep_noted {desk : String → Desk} {D : GoogleSql.Tree.Decls} {moved : List String} {x : Mentioned} {creation : List String} {start : Start}
    {inc : Adapter.RawIncremental} {d : Done} {cols ex} (hi : x.node.incremental = some inc) (hc : jobsOf x.node [] .create = .ok creation)
    (h : updateStep sha desk D moved x start creation inc = .ok (.done d cols ex)) : AllNoted desk start.there x.node d ∧ OnlyFrom desk start.there x.node d := by
  have hc' : creationOf x.node = .ok creation := by unfold creationOf; rw [hi]; exact hc
  unfold updateStep at h
  dsimp only at h
  obtain ⟨a, h1, h⟩ := bind_ok h
  split at h
  · cases h
  · rename_i c s ex0
    split at h
    · cases h
    · rename_i own ho
      obtain ⟨cs1, j1, f1⟩ := Script.read_jobs h1
      split at h
      · obtain ⟨_, h, -⟩ := bind_ok h
        cases h
      obtain ⟨texts, h2, h⟩ := bind_ok h
      have hs' : x.node.incremental.isSome = true := by rw [hi]; rfl
      refine and_assoc.2 ⟨⟨⟨_, _, .create hc'⟩, fun hs => ⟨_, _, .update hc' j1 ho (.inl ⟨hs, h2⟩)⟩⟩, ?_⟩
      obtain ⟨refresh, h3, h⟩ := bind_ok h
      obtain ⟨read, h4, h⟩ := bind_ok h
      obtain ⟨_, -, h⟩ := bind_ok h
      split at h
      · cases h
      · split at h
        · rename_i u s1 ex1 _
          have hn := scripted_holds h
          unfold refreshScripts at h3
          split at h3
          · obtain ⟨ts, -, h3⟩ := map_ok h3
            subst h3
            simp only [List.mapM_cons, List.mapM_nil, bind_ok_iff] at h4
            obtain ⟨_, -, _, ⟨_, -, _, h5, h6⟩, h7⟩ := h4
            cases h5; cases h6; cases h7
          · rename_i ha
            cases h3
            simp only [List.mapM_cons, List.mapM_nil, bind_ok_iff] at h4
            obtain ⟨_, h5, _, h6, h7⟩ := h4
            cases h6; cases h7
            obtain ⟨cs2, j2, f2⟩ := Script.read_jobs h5
            refine ⟨?_, hn.from fun s hs => ?_⟩
            rotate_left
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
              rcases hs with rfl | rfl
              · exact ⟨_, _, _, _, _, .create hc', j1, rfl⟩
              · exact ⟨_, _, _, _, _, .update hc' j1 ho (.inl ⟨hs', h2⟩), j2, rfl⟩
            intro path before ts hs
            cases hs with
            | create e => cases hc'.symm.trans e; exact ⟨_, _, j1, hn.scope (by simp) fun t ht => by simp [ht], f1⟩
            | update e1 e2 e3 e4 =>
              cases hc'.symm.trans e1; cases (j1.unique e2).2; cases ho.symm.trans e3
              rcases e4 with ⟨-, e4⟩ | ⟨e4, -⟩
              · cases h2.symm.trans e4; exact ⟨_, _, j2, hn.scope (by simp) fun t ht => by simp [ht], f2⟩
              · rw [hi] at e4; cases e4
            | refresh _ _ _ e4 e5 => cases hi.symm.trans e4; exact absurd e5 ha
        · rename_i u s1 ex1 r s2 ex2 _
          have hn := scripted_holds h
          unfold refreshScripts at h3
          split at h3
          · obtain ⟨ts', h8, h3⟩ := map_ok h3
            subst h3
            simp only [List.mapM_cons, List.mapM_nil, bind_ok_iff] at h4
            obtain ⟨_, h5, _, ⟨_, h9, _, h10, h6⟩, h7⟩ := h4
            cases h10; cases h6; cases h7
            obtain ⟨cs2, j2, f2⟩ := Script.read_jobs h5
            obtain ⟨cs3, j3, f3⟩ := Script.read_jobs h9
            rename_i ha
            refine ⟨?_, hn.from fun s hs => ?_⟩
            rotate_left
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
              rcases hs with rfl | rfl | rfl
              · exact ⟨_, _, _, _, _, .create hc', j1, rfl⟩
              · exact ⟨_, _, _, _, _, .update hc' j1 ho (.inl ⟨hs', h2⟩), j2, rfl⟩
              · exact ⟨_, _, _, _, _, .refresh hc' j1 ho hi ha h8, j3, rfl⟩
            intro path before ts hs
            cases hs with
            | create e => cases hc'.symm.trans e; exact ⟨_, _, j1, hn.scope (by simp) fun t ht => by simp [ht], f1⟩
            | update e1 e2 e3 e4 =>
              cases hc'.symm.trans e1; cases (j1.unique e2).2; cases ho.symm.trans e3
              rcases e4 with ⟨-, e4⟩ | ⟨e4, -⟩
              · cases h2.symm.trans e4; exact ⟨_, _, j2, hn.scope (by simp) fun t ht => by simp [ht], f2⟩
              · rw [hi] at e4; cases e4
            | refresh e1 e2 e3 _ _ e6 =>
              cases hc'.symm.trans e1; cases (j1.unique e2).2; cases ho.symm.trans e3; cases h8.symm.trans e6
              exact ⟨_, _, j3, hn.scope (by simp) fun t ht => by simp [ht], f3⟩
          · cases h3
            simp only [List.mapM_cons, List.mapM_nil, bind_ok_iff] at h4
            obtain ⟨_, -, _, h6, h7⟩ := h4
            cases h6; cases h7
        · cases h

theorem keptStep_noted {desk : String → Desk} {D : GoogleSql.Tree.Decls} {moved : List String} {x : Mentioned} {tables : List Schema.Table} {start : Start}
    {texts fading : List String} {cs s} {d : Done} {cols ex} (hi : x.node.incremental = none) (hc : creationOf x.node = .ok texts)
    (hj : Jobs (desk "create") 0 (.start x.node.name none start.there) texts cs s) (hv : x.node.kind = .operation) (keep : keepsOwn x.node cs = true)
    (h : keptStep sha desk D moved tables x start texts fading = .ok (.done d cols ex)) : AllNoted desk start.there x.node d ∧ OnlyFrom desk start.there x.node d := by
  unfold keptStep at h
  dsimp only at h
  obtain ⟨a, h1, h⟩ := bind_ok h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i own ho
      split at h
      · obtain ⟨b, h2, h⟩ := bind_ok h
        split at h
        · cases h
        · obtain ⟨_, -, h⟩ := bind_ok h
          split at h
          · cases h
          · split at h
            · cases h
            · have hn := scripted_holds h
              obtain ⟨cs1, j1, f1⟩ := Script.read_jobs h1
              obtain ⟨cs2, j2, f2⟩ := Script.read_jobs h2
              refine ⟨⟨⟨⟨_, _, .create hc⟩, fun h => by rw [hi] at h; cases h⟩, ?_⟩, hn.from fun s hs => ?_⟩
              rotate_left
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
                rcases hs with rfl | rfl
                · exact ⟨_, _, _, _, _, .create hc, j1, rfl⟩
                · cases (Jobs.unique j1 hj).1
                  exact ⟨_, _, _, _, _, .update hc j1 ho (.inr ⟨hi, hv, keep, rfl⟩), j2, rfl⟩
              intro path before ts hs
              cases hs with
              | create e => cases hc.symm.trans e; exact ⟨_, _, j1, hn.scope (by simp) fun t ht => by simp [ht], f1⟩
              | update e1 e2 e3 e4 =>
                cases hc.symm.trans e1
                cases (Jobs.unique j1 e2).2; cases ho.symm.trans e3
                rcases e4 with ⟨e4, -⟩ | ⟨-, -, -, rfl⟩
                · rw [hi] at e4; cases e4
                · exact ⟨_, _, j2, hn.scope (by simp) fun t ht => by simp [ht], f2⟩
              | refresh _ _ _ e4 => rw [hi] at e4; cases e4
      · cases h

theorem filesStep_holds {a : Around} {x : Mentioned} {tables : List Schema.Table} {cs s ex' d cols ex}
    (h : filesStep sha a tables x cs s ex' = .ok (.done d cols ex)) : cs = [] ∧ checkScopes x.node tables none [s] = .ok () ∧ Holds s.notes [s] d := by
  unfold filesStep at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · obtain ⟨_, hp, h⟩ := bind_ok h
        obtain ⟨_, -, h⟩ := bind_ok h
        obtain ⟨_, -, h⟩ := bind_ok h
        cases h
        exact ⟨rfl, hp, fun _ ht => List.mem_eraseDups.2 (List.mem_cons_of_mem _ ht), ⟨fun t ht => ⟨s, List.mem_cons_self, ht⟩, fun a ha => ⟨s, List.mem_cons_self, ha⟩⟩, fun t ht => by
          cases List.mem_singleton.1 ht
          exact ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => List.mem_eraseDups.2 h, fun _ h => h, List.mem_cons_self, fun _ h => h, fun _ h => h, fun _ h => List.mem_eraseDups.2 h, nofun, fun _ h => h,
            told_held (fun _ h => h) (fun _ h => h) fun _ h => h⟩⟩
    · cases h

theorem shownStep_holds {ages : List Schema.Table} {D : GoogleSql.Tree.Decls} {moved : List String} {x : Mentioned} {tables : List Schema.Table} {start : Start} {cs s ex' d cols ex}
    (h : shownStep sha ages D moved tables x start cs s ex' = .ok (.done d cols ex)) : keepsOwn x.node cs = false ∧ checkScopes x.node tables none [s] = .ok () ∧ Holds (operationPremise :: s.notes) [s] d := by
  unfold shownStep at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hk
      replace hk : keepsOwn x.node cs = false := by simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hk; exact hk.1.2
      split at h
      · exact absurd h stopReasons_ne
      · split at h
        · split at h
          · cases h
          split at h
          · cases h
          · obtain ⟨_, hp, h⟩ := bind_ok h
            split at h
            · split at h
              · exact ⟨hk, hp, scripted_holds h⟩
              · obtain ⟨_, e, _⟩ := bind_ok h; exact absurd e stopReasons_ne
            · exact ⟨hk, hp, scripted_holds h⟩
        · cases h

theorem operationStep_noted {desk : String → Desk} {D : GoogleSql.Tree.Decls} {moved : List String} {a : Around} {x : Mentioned} {tables : List Schema.Table} {start : Start}
    {texts : List String} {d : Done} {cols ex} (hi : x.node.incremental = none) (hv : x.node.kind = .operation) (hc : creationOf x.node = .ok texts)
    (h : operationStep sha desk D moved a tables x start texts = .ok (.done d cols ex)) : AllNoted desk start.there x.node d ∧ OnlyFrom desk start.there x.node d := by
  unfold operationStep at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨a1, h1, h⟩ := bind_ok h
    split at h
    · cases h
    · have hj := Desk.jobs_ok h1
      split at h
      · cases h
      rename_i hf
      replace hf := by simpa using hf
      split at h
      · obtain ⟨rfl, -, hh⟩ := filesStep_holds h
        exact allNoted_once hi hc hj (.inl (by simp [keepsOwn])) hh (fun _ ht => ht) hf
      split at h
      · obtain ⟨hk, -, hh⟩ := shownStep_holds h
        exact allNoted_once hi hc hj (.inl hk) hh (fun _ ht => List.mem_cons_of_mem _ ht) hf
      split at h
      · cases h
      split at h
      · cases h
      · split at h
        · split at h
          · split at h
            · cases h
            · exact keptStep_noted hi hc hj hv (by assumption) h
          · cases h
        · rename_i hk
          split at h
          · exact absurd h stopReasons_ne
          · split at h
            · cases h
            split at h
            · cases h
            · obtain ⟨_, -, h⟩ := bind_ok h
              exact allNoted_once hi hc hj (.inl (by simpa using hk)) (operated_holds h) (fun _ ht => ht) hf

theorem viewStep_noted {desk : String → Desk} {D : GoogleSql.Tree.Decls} {moved : List String} {x : Mentioned} {tables : List Schema.Table} {start : Start}
    {d : Done} {cols ex} (hi : x.node.incremental = none) (hv : x.node.kind.computed = true)
    (h : viewStep sha desk D moved tables x start = .ok (.done d cols ex)) : AllNoted desk start.there x.node d ∧ OnlyFrom desk start.there x.node d := by
  unfold viewStep at h
  obtain ⟨texts, hc, h⟩ := bind_ok h
  obtain ⟨a, h1, h⟩ := bind_ok h
  split at h
  · cases h
  · obtain ⟨cs, hj, hf⟩ := Script.read_jobs h1
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · obtain ⟨_, -, h⟩ := bind_ok h
          have made : creationOf x.node = .ok texts := by unfold creationOf; rw [ite_eq_left (by rw [hi, hv]; rfl)]; exact hc
          have other : x.node.kind ≠ .operation := fun e => by rw [e] at hv; cases hv
          split at h
          · obtain ⟨_, -, h⟩ := bind_ok h
            split at h
            · cases h
            · exact allNoted_once hi made hj (.inr other) (scripted_holds h) (fun _ ht => ht) hf
          · exact allNoted_once hi made hj (.inr other) (scripted_holds h) (fun _ ht => ht) hf
        · cases h

theorem scriptStep_noted {ds : Descriptors} {rs : List Response} {cs : List ContractDecl} {a : Around} {D : GoogleSql.Tree.Decls} {moved : List String} {tables : List Schema.Table}
    {x : Mentioned} {d : Done} {cols ex} (h : scriptStep sha ds rs cs a D moved tables x = .ok (.done d cols ex)) :
    AllNoted (deskOf ds rs cs D.env tables x.node) (aroundTables x.node tables) x.node d ∧ OnlyFrom (deskOf ds rs cs D.env tables x.node) (aroundTables x.node tables) x.node d := by
  unfold scriptStep at h
  dsimp only at h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨creation, hc, h⟩ := bind_ok h
  split at h
  · rename_i inc hi
    exact updateStep_noted hi hc h
  · rename_i hi
    split at h
    · rename_i hv
      have hv : x.node.kind = .operation := by simpa using hv
      exact operationStep_noted hi hv (by unfold creationOf; rw [hi, hv]; exact hc) h
    · rename_i hk
      split at h
      · rename_i hv
        exact viewStep_noted hi hv h
      · rename_i hv
        obtain ⟨a, h1, h⟩ := bind_ok h
        split at h
        · cases h
        · obtain ⟨_, -, h⟩ := bind_ok h
          obtain ⟨cs, hj, hf⟩ := Script.read_jobs h1
          exact allNoted_once hi (by unfold creationOf; rw [hi, Bool.eq_false_iff.2 hv]; exact hc) hj (.inr (by simpa using hk)) (scripted_holds h) (fun _ ht => ht) hf

theorem updateStep_said {desk : String → Desk} {D : GoogleSql.Tree.Decls} {moved : List String} {x : Mentioned} {creation : List String} {start : Start}
    {inc : Adapter.RawIncremental} {d : Done} {cols ex} (h : updateStep sha desk D moved x start creation inc = .ok (.done d cols ex)) : d.Said := by
  unfold updateStep at h
  dsimp only at h
  obtain ⟨a, -, h⟩ := bind_ok h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · obtain ⟨_, h, -⟩ := bind_ok h; cases h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  split at h
  · cases h
  split at h
  · exact scripted_said h
  · exact scripted_said h
  · cases h

theorem viewStep_said {desk : String → Desk} {D : GoogleSql.Tree.Decls} {moved : List String} {x : Mentioned} {tables : List Schema.Table} {start : Start}
    {d : Done} {cols ex} (h : viewStep sha desk D moved tables x start = .ok (.done d cols ex)) : d.Said := by
  unfold viewStep at h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok h
    split at h
    · obtain ⟨_, -, h⟩ := bind_ok h
      split at h
      · cases h
      · exact scripted_said h
    · exact scripted_said h
  · cases h

theorem scriptStep_said {ds : Descriptors} {rs : List Response} {cs : List ContractDecl} {a : Around} {D : GoogleSql.Tree.Decls} {moved : List String} {tables : List Schema.Table}
    {x : Mentioned} {d : Done} {cols ex} (hd : d.raw = x.node) (h : scriptStep sha ds rs cs a D moved tables x = .ok (.done d cols ex)) : d.Said := by
  unfold scriptStep at h
  dsimp only at h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  split at h
  · exact updateStep_said h
  split at h
  · rename_i hv
    exact fun hk => absurd (hd ▸ (by simpa using hv : x.node.kind = .operation)) hk
  split at h
  · exact viewStep_said h
  · obtain ⟨_, -, h⟩ := bind_ok h
    split at h
    · cases h
    · obtain ⟨_, -, h⟩ := bind_ok h
      exact scripted_said h

/-! ## What is compared between the scripts of a node -/

/-- 意味: スクリプトの後に見えるもの `s` が、`checkScopes` を、作成の後のテーブル `own` とともに通っていること。`n` と `tables` は、読んだノードと、依存先のテーブル。
期限は、文が設定したものを加えて調べることがある。 -/
def Passes (n : RawNode) (tables : List Schema.Table) (own : Option GoogleSql.Tree.ScopeTable) (s : Scope) : Prop :=
  ∃ e extra scopes, (n.expires.loses = true → e.loses = true) ∧ s ∈ scopes ∧ checkScopes { n with expires := e } (tables ++ extra) own scopes = .ok ()

/-- 意味: ノード `n` が送るどのスクリプトも、読み終えてあり、`checkScopes` を通っていること（`Passes`）。更新が、作成の後のテーブルから始まるなら、比べた相手は、それと
同じ列と既定の値を持つ。 -/
def AllPass (desk : String → Desk) (there : GoogleSql.Tree.Surroundings) (n : RawNode) (tables : List Schema.Table) : Prop :=
  ∀ path before texts, Sent desk there n path before texts → ∃ cs s own, Jobs (desk path) 0 before texts cs s ∧ Passes n tables own s ∧
    ∀ o ts, Sent desk there n "incremental" (.start n.name (some o) there) ts → ∃ o', own = some o' ∧ o'.cols = o.cols ∧ o'.defaults = o.defaults

theorem Passes.plain {n : RawNode} {tables : List Schema.Table} {own : Option GoogleSql.Tree.ScopeTable} {scopes : List Scope}
    (h : checkScopes n tables own scopes = .ok ()) {s : Scope} (hs : s ∈ scopes) : Passes n tables own s :=
  ⟨n.expires, [], scopes, id, hs, by rw [List.append_nil]; exact h⟩

/-- The table from which the update starts has the columns and the default values that the creation leaves. -/
theorem Sent.own {desk : String → Desk} {there : GoogleSql.Tree.Surroundings} {n : RawNode} {creation : List String} {cs s own o ts} (hc : creationOf n = .ok creation)
    (hj : Jobs (desk "create") 0 (.start n.name none there) creation cs s) (ho : s.table? n.name = some own)
    (h : Sent desk there n "incremental" (.start n.name (some o) there) ts) :
    ∃ o', some own = some o' ∧ o'.cols = o.cols ∧ o'.defaults = o.defaults := by
  generalize hp : "incremental" = path at h
  generalize hb : GoogleSql.Tree.Scope.start n.name (some o) there = before at h
  cases h with
  | create => exact absurd hp (by decide)
  | update h1 h2 h3 _ =>
    cases hc.symm.trans h1
    cases (hj.unique h2).2
    have e := congrArg (·.tables) hb
    simp only [GoogleSql.Tree.Scope.start, Option.map_some, Option.toList_some, List.cons_append, List.cons.injEq, GoogleSql.Tree.ScopeTable.mk.injEq, true_and, and_true] at e
    cases ho.symm.trans h3
    exact ⟨own, rfl, e.1.symm, e.2.2.1.symm⟩
  | refresh => split at hp <;> exact absurd hp (by decide)

theorem allPass_once {desk : String → Desk} {there : GoogleSql.Tree.Surroundings} {n : RawNode} {tables : List Schema.Table} {own : Option GoogleSql.Tree.ScopeTable} {texts : List String} {cs s}
    (hi : n.incremental = none) (hc : creationOf n = .ok texts) (hj : Jobs (desk "create") 0 (.start n.name none there) texts cs s)
    (hk : keepsOwn n cs = false ∨ n.kind ≠ .operation) (hp : Passes n tables own s) : AllPass desk there n tables := by
  have none {before ts} (h : Sent desk there n "incremental" before ts) : False := by
    generalize hp : "incremental" = path at h
    cases h with
    | create => exact absurd hp (by decide)
    | update h1 h2 h3 h4 =>
      cases hc.symm.trans h1
      rcases h4 with ⟨h4, -⟩ | ⟨-, h4, h5, -⟩
      · rw [hi] at h4; cases h4
      · cases (hj.unique h2).1
        rcases hk with hk | hk
        · rw [hk] at h5; cases h5
        · exact absurd h4 hk
    | refresh => split at hp <;> exact absurd hp (by decide)
  intro path before ts h
  cases h with
  | create h => cases hc.symm.trans h; exact ⟨_, _, own, hj, hp, fun _ _ h => (none h).elim⟩
  | update h1 h2 h3 h4 => exact (none (.update h1 h2 h3 h4)).elim
  | refresh _ _ _ h4 => rw [hi] at h4; cases h4

theorem updateStep_pass {desk : String → Desk} {D : GoogleSql.Tree.Decls} {moved : List String} {x : Mentioned} {creation : List String} {start : Start}
    {inc : Adapter.RawIncremental} {d : Done} {cols ex} (hi : x.node.incremental = some inc) (hc : jobsOf x.node [] .create = .ok creation)
    (h : updateStep sha desk D moved x start creation inc = .ok (.done d cols ex)) : AllPass desk start.there x.node (desk "").tables := by
  have hc' : creationOf x.node = .ok creation := by unfold creationOf; rw [hi]; exact hc
  unfold updateStep at h
  dsimp only at h
  obtain ⟨a, h1, h⟩ := bind_ok h
  split at h
  · cases h
  · rename_i c s ex0
    split at h
    · cases h
    · rename_i own ho
      obtain ⟨cs1, j1, -⟩ := Script.read_jobs h1
      split at h
      · obtain ⟨_, h, -⟩ := bind_ok h
        cases h
      obtain ⟨texts, h2, h⟩ := bind_ok h
      obtain ⟨refresh, h3, h⟩ := bind_ok h
      obtain ⟨read, h4, h⟩ := bind_ok h
      obtain ⟨_, hp, h⟩ := bind_ok h
      have same : ∀ o ts, Sent desk start.there x.node "incremental" (.start x.node.name (some o) start.there) ts → ∃ o', some own = some o' ∧ o'.cols = o.cols ∧ o'.defaults = o.defaults :=
        fun _ _ h => Sent.own hc' j1 ho h
      split at h
      · cases h
      · split at h
        · rename_i u s1 ex1 _
          unfold refreshScripts at h3
          split at h3
          · obtain ⟨ts, -, h3⟩ := map_ok h3
            subst h3
            simp only [List.mapM_cons, List.mapM_nil, bind_ok_iff] at h4
            obtain ⟨_, -, _, ⟨_, -, _, h5, h6⟩, h7⟩ := h4
            cases h5; cases h6; cases h7
          · rename_i ha
            cases h3
            simp only [List.mapM_cons, List.mapM_nil, bind_ok_iff] at h4
            obtain ⟨_, h5, _, h6, h7⟩ := h4
            cases h6; cases h7
            obtain ⟨cs2, j2, -⟩ := Script.read_jobs h5
            intro path before ts hs
            cases hs with
            | create e => cases hc'.symm.trans e; exact ⟨_, _, _, j1, .plain hp (by simp), same⟩
            | update e1 e2 e3 e4 =>
              cases hc'.symm.trans e1; cases (j1.unique e2).2; cases ho.symm.trans e3
              rcases e4 with ⟨-, e4⟩ | ⟨e4, -⟩
              · cases h2.symm.trans e4; exact ⟨_, _, _, j2, .plain hp (by simp), same⟩
              · rw [hi] at e4; cases e4
            | refresh _ _ _ e4 e5 => cases hi.symm.trans e4; exact absurd e5 ha
        · rename_i u s1 ex1 r s2 ex2 _
          unfold refreshScripts at h3
          split at h3
          · obtain ⟨ts', h8, h3⟩ := map_ok h3
            subst h3
            simp only [List.mapM_cons, List.mapM_nil, bind_ok_iff] at h4
            obtain ⟨_, h5, _, ⟨_, h9, _, h10, h6⟩, h7⟩ := h4
            cases h10; cases h6; cases h7
            obtain ⟨cs2, j2, -⟩ := Script.read_jobs h5
            obtain ⟨cs3, j3, -⟩ := Script.read_jobs h9
            intro path before ts hs
            cases hs with
            | create e => cases hc'.symm.trans e; exact ⟨_, _, _, j1, .plain hp (by simp), same⟩
            | update e1 e2 e3 e4 =>
              cases hc'.symm.trans e1; cases (j1.unique e2).2; cases ho.symm.trans e3
              rcases e4 with ⟨-, e4⟩ | ⟨e4, -⟩
              · cases h2.symm.trans e4; exact ⟨_, _, _, j2, .plain hp (by simp), same⟩
              · rw [hi] at e4; cases e4
            | refresh e1 e2 e3 _ _ e6 =>
              cases hc'.symm.trans e1; cases (j1.unique e2).2; cases ho.symm.trans e3; cases h8.symm.trans e6
              exact ⟨_, _, _, j3, .plain hp (by simp), same⟩
          · cases h3
            simp only [List.mapM_cons, List.mapM_nil, bind_ok_iff] at h4
            obtain ⟨_, -, _, h6, h7⟩ := h4
            cases h6; cases h7
        · cases h

theorem keptStep_pass {desk : String → Desk} {D : GoogleSql.Tree.Decls} {moved : List String} {x : Mentioned} {tables : List Schema.Table} {start : Start}
    {texts fading : List String} {d : Done} {cols ex} (hi : x.node.incremental = none) (hc : creationOf x.node = .ok texts)
    (h : keptStep sha desk D moved tables x start texts fading = .ok (.done d cols ex)) : AllPass desk start.there x.node tables := by
  unfold keptStep at h
  dsimp only at h
  obtain ⟨a, h1, h⟩ := bind_ok h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i own ho
      split at h
      · obtain ⟨b, h2, h⟩ := bind_ok h
        split at h
        · cases h
        · obtain ⟨_, hp, h⟩ := bind_ok h
          obtain ⟨cs1, j1, -⟩ := Script.read_jobs h1
          obtain ⟨cs2, j2, -⟩ := Script.read_jobs h2
          have pass {s : Scope} (hs : s ∈ _) : Passes x.node tables (some own) s :=
            ⟨fadingExpiry fading x.node.name x.node.expires, [], _, fun hl => by
              unfold fadingExpiry
              split
              · rfl
              · exact hl, hs, by rw [List.append_nil]; exact hp⟩
          have same : ∀ o ts, Sent desk start.there x.node "incremental" (.start x.node.name (some o) start.there) ts → ∃ o', some own = some o' ∧ o'.cols = o.cols ∧ o'.defaults = o.defaults :=
            fun _ _ h => Sent.own hc j1 ho h
          intro path before ts hs
          cases hs with
          | create e => cases hc.symm.trans e; exact ⟨_, _, _, j1, pass (by simp), same⟩
          | update e1 e2 e3 e4 =>
            cases hc.symm.trans e1
            cases (Jobs.unique j1 e2).2; cases ho.symm.trans e3
            rcases e4 with ⟨e4, -⟩ | ⟨-, -, -, rfl⟩
            · rw [hi] at e4; cases e4
            · exact ⟨_, _, _, j2, pass (by simp), same⟩
          | refresh _ _ _ e4 => rw [hi] at e4; cases e4
      · cases h

theorem operationStep_pass {desk : String → Desk} {D : GoogleSql.Tree.Decls} {moved : List String} {a : Around} {x : Mentioned} {tables : List Schema.Table} {start : Start}
    {texts : List String} {d : Done} {cols ex} (hi : x.node.incremental = none) (hc : creationOf x.node = .ok texts)
    (h : operationStep sha desk D moved a tables x start texts = .ok (.done d cols ex)) : AllPass desk start.there x.node tables := by
  unfold operationStep at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨a1, h1, h⟩ := bind_ok h
    split at h
    · cases h
    · have hj := Desk.jobs_ok h1
      split at h
      · cases h
      split at h
      · obtain ⟨rfl, hp, -⟩ := filesStep_holds h
        exact allPass_once hi hc hj (.inl (by simp [keepsOwn])) (.plain hp (List.mem_singleton.2 rfl))
      split at h
      · obtain ⟨hk, hp, -⟩ := shownStep_holds h
        exact allPass_once hi hc hj (.inl hk) (.plain hp (List.mem_singleton.2 rfl))
      split at h
      · cases h
      split at h
      · cases h
      · split at h
        · split at h
          · split at h
            · cases h
            · exact keptStep_pass hi hc h
          · cases h
        · rename_i hk
          split at h
          · exact absurd h stopReasons_ne
          · split at h
            · cases h
            split at h
            · cases h
            · obtain ⟨_, hp, h⟩ := bind_ok h
              exact allPass_once hi hc hj (.inl (by simpa using hk)) ⟨_, _, _, id, List.mem_singleton.2 rfl, hp⟩

theorem viewStep_pass {desk : String → Desk} {D : GoogleSql.Tree.Decls} {moved : List String} {x : Mentioned} {tables : List Schema.Table} {start : Start}
    {d : Done} {cols ex} (hi : x.node.incremental = none) (hv : x.node.kind.computed = true)
    (h : viewStep sha desk D moved tables x start = .ok (.done d cols ex)) : AllPass desk start.there x.node tables := by
  unfold viewStep at h
  obtain ⟨texts, hc, h⟩ := bind_ok h
  obtain ⟨a, h1, h⟩ := bind_ok h
  split at h
  · cases h
  · obtain ⟨cs, hj, -⟩ := Script.read_jobs h1
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · obtain ⟨_, hp, h⟩ := bind_ok h
          exact allPass_once hi (by unfold creationOf; rw [ite_eq_left (by rw [hi, hv]; rfl)]; exact hc) hj (.inr fun e => by rw [e] at hv; cases hv) (.plain hp (by simp))
        · cases h

theorem scriptStep_pass {ds : Descriptors} {rs : List Response} {cs : List ContractDecl} {a : Around} {D : GoogleSql.Tree.Decls} {moved : List String} {tables : List Schema.Table}
    {x : Mentioned} {d : Done} {cols ex} (h : scriptStep sha ds rs cs a D moved tables x = .ok (.done d cols ex)) :
    AllPass (deskOf ds rs cs D.env tables x.node) (aroundTables x.node tables) x.node tables := by
  unfold scriptStep at h
  dsimp only at h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨creation, hc, h⟩ := bind_ok h
  split at h
  · rename_i inc hi
    exact updateStep_pass hi hc h
  · rename_i hi
    split at h
    · rename_i hv
      have hv : x.node.kind = .operation := by simpa using hv
      exact operationStep_pass hi (by unfold creationOf; rw [hi, hv]; exact hc) h
    · rename_i hk
      split at h
      · rename_i hv
        exact viewStep_pass hi hv h
      · rename_i hv
        obtain ⟨a, h1, h⟩ := bind_ok h
        split at h
        · cases h
        · obtain ⟨_, hp, h⟩ := bind_ok h
          obtain ⟨cs, hj, -⟩ := Script.read_jobs h1
          exact allPass_once hi (by unfold creationOf; rw [hi, Bool.eq_false_iff.2 hv]; exact hc) hj (.inr (by simpa using hk)) (.plain hp (by simp))

theorem scriptStep_free {ds : Descriptors} {rs : List Response} {cs : List ContractDecl} {a : Around} {D : GoogleSql.Tree.Decls} {moved : List String} {tables : List Schema.Table}
    {x : Mentioned} {l : Looked} (h : scriptStep sha ds rs cs a D moved tables x = .ok l) : namesFree a.names (tables.flatMap fun t => t.columns.map (·.name)) x.node = .ok () := by
  unfold scriptStep at h
  dsimp only at h
  obtain ⟨_, h1, -⟩ := bind_ok h
  exact h1

/-! ## The whole run -/

/-- 意味: 読み終えたノード `d` が、SQL `sql` のノード `raw` を読んだものであること。
* 問い合わせだけを送るノードでは、`sql` からテーブルを作る文（`RawNode.wholeText`）への答え `m` があり、その問い合わせについて実行環境に確かめることと、プログラムが作るテーブルについての文と、契約と、計算のたびに変わりうる値についての文を、記録に持つ。呼び出しの名前と引数の型のために断る理由は無い。
  読むテーブルの記録は、答えを読んだ文が名前で挙げるもののすべてを、その文と組にしたものである
* ほかのノードでは、送るどのスクリプトも読み終えてあり、その最後に見えるものを持つ（`AllNoted`）。残るテーブルと、読むか変えるテーブルの記録には、そこから来るものだけがある（`OnlyFrom`） -/
def ReadAs (ds : Descriptors) (rs : List Response) (cs : List ContractDecl) (env : GoogleSql.Tree.Env) (raw : RawNode) (sql : String) (d : Done) : Prop :=
  (queryOnly raw = true → (∃ r m, request ds d.tables cs raw.name (raw.wholeText sql) = .ok r ∧ Answered ds rs r m ∧ GoogleSql.Tree.environmentNotes (raw.wholeText sql) (GoogleSql.Tree.createdQuery m) ⊆ d.notes ∧ externalNotes raw ⊆ d.notes ∧ d.keys = [] ∧
      env.claims (GoogleSql.Tree.createdQuery m) ⊆ d.notes ∧
      ∃ blind, GoogleSql.Tree.nameReasons env.spelling (raw.wholeText sql) (GoogleSql.Tree.stated blind (raw.wholeText sql) false (GoogleSql.Tree.createdQuery m)) = []) ∧
      d.leaves = [] ∧ ∃ stmt, Answers ds rs cs env d.tables raw.name (raw.wholeText sql) stmt ∧ d.visits = stmt.scan.mentions.eraseDups.map (·, .query false stmt)) ∧
    (queryOnly raw = false → AllNoted (deskOf ds rs cs env d.tables raw) (aroundTables raw d.tables) raw d ∧ OnlyFrom (deskOf ds rs cs env d.tables raw) (aroundTables raw d.tables) raw d)

/-- 意味: スクリプトを送るノード `raw` では、読み取りに渡したテーブル `d.tables` と、プロジェクトのテーブルの名前 `names` が、ツールと Flowtract の使う名前と重ならず（`namesFree`）、送るどのスクリプトも、
最後の確認を通っていること（`AllPass`）。 -/
def Free (names : List String) (ds : Descriptors) (rs : List Response) (cs : List ContractDecl) (env : GoogleSql.Tree.Env) (raw : RawNode) (d : Done) : Prop :=
  queryOnly raw = false → AllNoted (deskOf ds rs cs env d.tables raw) (aroundTables raw d.tables) raw d ∧
    namesFree names (d.tables.flatMap fun t => t.columns.map (·.name)) raw = .ok () ∧ AllPass (deskOf ds rs cs env d.tables raw) (aroundTables raw d.tables) raw d.tables

/-- 意味: 読み終えたノード `d` が、`x` を読んだものであること。`names` は、プロジェクトのテーブルの名前。 -/
def Carried (names : List String) (ds : Descriptors) (rs : List Response) (cs : List ContractDecl) (env : GoogleSql.Tree.Env) (x : Mentioned) (d : Done) : Prop :=
  d.raw = x.node ∧ ReadAs ds rs cs env x.node x.sql d ∧ Free names ds rs cs env x.node d ∧ d.Said

theorem understood_names {D : GoogleSql.Tree.Decls} {node sql : String} {whole : Msg} {x} (h : understood D node sql whole = .ok x) :
    GoogleSql.Tree.nameReasons D.env.spelling sql (GoogleSql.Tree.stated D.blind sql false (GoogleSql.Tree.createdQuery whole)) = [] := by
  unfold understood at h
  dsimp only at h
  split at h
  · exact absurd h stopReasons_ne
  · rename_i hs
    exact (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (GoogleSql.Tree.withReasons_ok.1 hs).1).2).1

theorem queryStep_noted {ds : Descriptors} {rs : List Response} {f : Fixed} {D : GoogleSql.Tree.Decls} {moved : List String} {tables : List Schema.Table}
    {x : Mentioned} {d : Done} {cols ex} (h : queryStep sha ds rs f D moved tables x = .ok (.done d cols ex)) :
    ofStatements d.source = false ∧ (∃ r m, request ds d.tables f.contracts x.node.name x.sent = .ok r ∧ Answered ds rs r m ∧ GoogleSql.Tree.environmentNotes x.sent (GoogleSql.Tree.createdQuery m) ⊆ d.notes ∧
      externalNotes x.node ⊆ d.notes ∧ d.keys = [] ∧ D.env.claims (GoogleSql.Tree.createdQuery m) ⊆ d.notes ∧
      ∃ blind, GoogleSql.Tree.nameReasons D.env.spelling x.sent (GoogleSql.Tree.stated blind x.sent false (GoogleSql.Tree.createdQuery m)) = []) ∧
      d.leaves = [] ∧ ∃ stmt, Answers ds rs f.contracts D.env d.tables x.node.name x.sent stmt ∧ d.visits = stmt.scan.mentions.eraseDups.map (·, .query false stmt) := by
  unfold queryStep at h
  split at h
  · cases h
  split at h
  · cases h
  · rename_i r hr
    split at h
    · cases h
    · cases h
    · rename_i m payload hans
      split at h
      · cases h
      · rename_i s cols q hu
        obtain ⟨h1, -, -, h2⟩ := understood_ok hu
        dsimp only at h
        split at h
        · cases h
        split at h
        · cases h
        · cases h
          obtain ⟨-, he⟩ := request_entry hr
          obtain ⟨resp, hf, hrep, hd⟩ := answerOf_some hans
          refine ⟨?_, ⟨r, m, hr, answered_of hans, fun _ ht => List.mem_append_left _ (List.mem_append_left _ ht), fun _ ht => List.mem_append_right _ ht, rfl,
            fun _ ht => List.mem_append_left _ (List.mem_append_right _ ht), D.blind, understood_names hu⟩, rfl, s, ⟨r, resp, payload, m, _, hr, hf, hrep, he ▸ hd, h1, h2⟩, rfl⟩
          generalize x.node.kind = k
          cases k <;> rfl

theorem nodeStep_noted {ds : Descriptors} {rs : List Response} {f : Fixed} {g : Dependency.Graph} {p p' : Progress} {x : Mentioned}
    (h : nodeStep sha ds rs f g p x = .ok p') :
    p'.decls.env = p.decls.env ∧ (p'.done = p.done ∨ ∃ d, p'.done = p.done ++ [d] ∧ d.raw = x.node ∧ Carried f.around.names ds rs f.contracts p.decls.env x d) := by
  unfold nodeStep at h
  dsimp only at h
  generalize (if queryOnly x.node then _ else _ : List String) = deps at h
  split at h
  · cases h; exact ⟨rfl, .inl rfl⟩
  · obtain ⟨l, hl, rfl⟩ := map_ok h
    obtain ⟨he, hd⟩ := next_facts (p := p) (l := l)
    refine ⟨he, hd.imp id ?_⟩
    rintro ⟨d, cols, ex, rfl, hd⟩
    cases hq : queryOnly x.node with
    | true =>
      rw [hq, ite_eq_left rfl] at hl
      have e := (queryStep_done hq hl).1
      exact ⟨d, hd, e, e, ⟨fun _ => (queryStep_noted hl).2, fun hq' => by rw [hq] at hq'; cases hq'⟩, fun hq' => (nomatch hq.symm.trans hq'),
        fun _ hs => by rw [(queryStep_noted hl).1] at hs; cases hs⟩
    | false =>
      rw [hq, ite_eq_right (by decide), namingLate_ok] at hl
      obtain ⟨e, -, ht, -⟩ := scriptStep_done hq hl
      exact ⟨d, hd, e, e, ⟨fun hq' => (nomatch hq.symm.trans hq'), fun _ => by rw [ht]; exact scriptStep_noted hl⟩,
        fun _ => by rw [ht]; exact ⟨(scriptStep_noted hl).1, scriptStep_free hl, scriptStep_pass hl⟩, scriptStep_said e hl⟩

theorem nodeStep_both {ds : Descriptors} {rs : List Response} {f : Fixed} {g : Dependency.Graph} {p p' : Progress} {x : Mentioned}
    (hk : (∀ t ∈ f.static.sources, Keeping p.tables t) ∧ p.Tracks f) (h : nodeStep sha ds rs f g p x = .ok p') :
    ((∀ t ∈ f.static.sources, Keeping p'.tables t) ∧ p'.Tracks f) ∧ p'.decls.env = p.decls.env ∧
      (p'.done = p.done ∨ ∃ d, p'.done = p.done ++ [d] ∧ d.raw = x.node ∧ Carried f.around.names ds rs f.contracts p.decls.env x d ∧
        NodeFacts false ds rs f p.decls.env g p.done x d) := by
  obtain ⟨hi, he, h2⟩ := nodeStep_round hk h
  refine ⟨hi, he, ?_⟩
  rcases (nodeStep_noted h).2 with h1 | ⟨d, a, b, c⟩
  · exact .inl h1
  rcases h2 with h2 | ⟨d', a', -, b'⟩
  · exact .inl h2
  · cases List.append_cancel_left (a.symm.trans a')
    exact .inr ⟨d, a, b, c, b'⟩

theorem atReading_same (d : Done) : d.atReading.raw = d.raw ∧ d.atReading.notes = d.notes ∧ d.atReading.assumed = d.assumed ∧ d.atReading.leaves = d.leaves ∧
    d.atReading.replaced = d.replaced ∧ (d.atReading.kinds = d.kinds ∧ d.atReading.told = d.told ∧ d.atReading.gone = d.gone) ∧ d.atReading.visits = d.visits ∧ d.atReading.tables = d.tables ∧
    d.atReading.made = d.made ∧ d.atReading.answered = d.answered ∧ d.atReading.keys = d.keys ∧ d.atReading.bodies = d.bodies ∧ d.atReading.unread = d.unread ∧ d.atReading.met = d.met ∧ d.atReading.begun = d.begun ∧ d.atReading.commands = d.commands := by
  unfold Done.atReading; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Done.Said.settled {d : Done} (h : d.Said) : d.atReading.Said := by
  unfold Done.atReading
  split
  · exact fun _ hs => by cases hs
  · exact fun _ hs => by cases hs
  · exact h

theorem settled_said {t : String} {ds : List Done} (hd : ∀ d ∈ ds, d.Said) {e : Done} (h : e ∈ settled t ds) : e.Said := by
  unfold Translate.settled at h
  split at h
  · obtain ⟨d, h1, rfl⟩ := List.mem_map.1 h
    split
    · exact (hd d h1).settled
    · exact hd d h1
  · exact hd e h

theorem settled_same {t : String} {ds : List Done} {e : Done} (h : e ∈ settled t ds) :
    ∃ d ∈ ds, e.raw = d.raw ∧ e.notes = d.notes ∧ e.assumed = d.assumed ∧ e.leaves = d.leaves ∧ e.replaced = d.replaced ∧ (e.kinds = d.kinds ∧ e.told = d.told ∧ e.gone = d.gone) ∧ e.visits = d.visits ∧ e.tables = d.tables ∧
      e.made = d.made ∧ e.answered = d.answered ∧ e.keys = d.keys ∧ e.bodies = d.bodies ∧ e.unread = d.unread ∧ e.met = d.met ∧ e.begun = d.begun ∧ e.commands = d.commands := by
  unfold settled at h
  split at h
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
    refine ⟨d, hd, ?_⟩
    split
    · exact atReading_same d
    · exact ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨e, h, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ReadAs.same {ds : Descriptors} {rs : List Response} {cs : List ContractDecl} {env : GoogleSql.Tree.Env} {raw : RawNode} {sql : String} {d e : Done}
    (h : ReadAs ds rs cs env raw sql d) (h1 : e.notes = d.notes) (h2 : e.assumed = d.assumed) (h3 : e.leaves = d.leaves) (h4 : e.replaced = d.replaced)
    (h5 : e.kinds = d.kinds ∧ e.told = d.told ∧ e.gone = d.gone) (h6 : e.visits = d.visits) (h7 : e.tables = d.tables)
    (h8 : e.made = d.made) (h9 : e.answered = d.answered) (h10 : e.keys = d.keys) (h11 : e.bodies = d.bodies) (h12 : e.unread = d.unread) (h13 : e.met = d.met) (h14 : e.begun = d.begun) (h15 : e.commands = d.commands) : ReadAs ds rs cs env raw sql e := by
  refine ⟨fun hq => by rw [h1, h3, h6, h7, h10]; exact h.1 hq, fun hq => ?_⟩
  obtain ⟨⟨hs, ha⟩, hc⟩ := h.2 hq
  rw [h7]
  refine ⟨⟨hs, fun path before texts hp => ?_⟩, by unfold OnlyFrom; rw [h3, h6]; exact hc⟩
  obtain ⟨cs, s, hj, hk, hb⟩ := ha path before texts hp
  exact ⟨cs, s, hj, ⟨h1 ▸ hk.notes, h2 ▸ hk.assumed, h3 ▸ hk.tables, h4 ▸ hk.replaced, h5.1 ▸ hk.kinds, h6 ▸ hk.visits, h8 ▸ hk.made, h9 ▸ hk.answered, h10 ▸ hk.keys, h11 ▸ hk.bodies, h12 ▸ hk.unread, h13 ▸ hk.met, h14 ▸ hk.begun, h15 ▸ hk.commands, h5.2.1 ▸ hk.told.1, h5.2.2 ▸ hk.told.2⟩, hb⟩

theorem Free.same {names : List String} {ds : Descriptors} {rs : List Response} {cs : List ContractDecl} {env : GoogleSql.Tree.Env} {raw : RawNode} {d e : Done}
    (h : Free names ds rs cs env raw d) (h1 : e.notes = d.notes) (h2 : e.assumed = d.assumed) (h3 : e.leaves = d.leaves) (h4 : e.replaced = d.replaced)
    (h5 : e.kinds = d.kinds ∧ e.told = d.told ∧ e.gone = d.gone) (h6 : e.visits = d.visits) (h7 : e.tables = d.tables)
    (h8 : e.made = d.made) (h9 : e.answered = d.answered) (h10 : e.keys = d.keys) (h11 : e.bodies = d.bodies) (h12 : e.unread = d.unread) (h13 : e.met = d.met) (h14 : e.begun = d.begun) (h15 : e.commands = d.commands) : Free names ds rs cs env raw e := fun hq => by
  obtain ⟨⟨hs, ha⟩, hf⟩ := h hq
  rw [h7]
  refine ⟨⟨hs, fun path before texts hp => ?_⟩, hf⟩
  obtain ⟨cs, s, hj, hk, hb⟩ := ha path before texts hp
  exact ⟨cs, s, hj, ⟨h1 ▸ hk.notes, h2 ▸ hk.assumed, h3 ▸ hk.tables, h4 ▸ hk.replaced, h5.1 ▸ hk.kinds, h6 ▸ hk.visits, h8 ▸ hk.made, h9 ▸ hk.answered, h10 ▸ hk.keys, h11 ▸ hk.bodies, h12 ▸ hk.unread, h13 ▸ hk.met, h14 ▸ hk.begun, h15 ▸ hk.commands, h5.2.1 ▸ hk.told.1, h5.2.2 ▸ hk.told.2⟩, hb⟩

theorem settled_facts {t : String} {ds : List Done} {D : Descriptors} {rs : List Response} {f : Fixed} {env : GoogleSql.Tree.Env} {g : Dependency.Graph}
    {Q : Mentioned → Prop} (hd : ∀ k d, ds[k]? = some d → ∃ x, Q x ∧ NodeFacts false D rs f env g (ds.take k) x d) {k : Nat} {e : Done} (h : (settled t ds)[k]? = some e) :
    ∃ x snap, Q x ∧ NodeFacts snap D rs f env g ((settled t ds).take k) x e := by
  obtain ⟨h1, -, h2⟩ := settled_get t ds
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 h
  have hk' : k < ds.length := h1 ▸ hk
  obtain ⟨x, hq, hN⟩ := hd k _ (List.getElem?_eq_getElem hk')
  rcases h2 k hk' hk with e | ⟨-, hs, hr, e⟩
  · exact ⟨x, false, hq, e ▸ hN.settled t⟩
  · exact ⟨x, true, hq, e ▸ (hN.atReading hs hr).settled t⟩

/-- 意味: `tables` が、成果物のノード `raw` を読むときに解析器へ宣言した表であること。渡された変換にある同じ名前のノードが、その宣言のもとでの答えから来る。

* そのノードの読むテーブルは、どれも `tables` にあり、`tables` にあるのは、成果物の宣言する依存先だけである
* `tables` のどの表の列も、渡されたスキーマの宣言か、それより前のノードの処理が作る列である（`ShownTables`）
* 渡されたそのノードの木（`CoreNode.source`）は、`tables` を宣言して得た答えを読んだ文の並びから作ったものである（`Origin`） -/
def ReadWith (i : StepInput) (d : Delivered) (ds : Descriptors) (cs : List ContractDecl) (raw : RawNode) (tables : List Schema.Table) : Prop :=
  ∃ n ∈ d.nodes, n.name = raw.name ∧ (∀ t ∈ n.reads, t ∈ tables.map (·.table)) ∧ (∀ t ∈ tables.map (·.table), t ∈ raw.declaredDeps) ∧
    ShownTables i (d.trees.before n.name) tables ∧
    ∃ sql snap, queryOf cs raw = .ok sql ∧ Origin snap (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) i.declared tables (movedBefore (d.trees.before n.name)) raw sql n.source

/-- 意味: `done` のどのノードも、`d` を渡した変換が、`done` でそれより前にあるノードの後に読んだものであること。どのノードも、成果物から読み取ったものである。読むときに宣言した表は、成果物の宣言する依存先だけであり、表、処理の木、
書き加える前の計画（`Done.plain`）は、渡された宣言と、解析器の答えと、前のノードの処理から決まる（`ReadAfter`）。 -/
def ReadInTurn (i : StepInput) (d : Delivered) (ds : Descriptors) (cs : List ContractDecl) (done : List Done) : Prop :=
  ∀ k e, done[k]? = some e → (∀ rep, i.reading.report = some rep → e.raw ∈ rep.reading.extraction.content.nodes) ∧ queryOf cs e.raw = .ok e.sql ∧ (∀ t ∈ e.tables, t.table ∈ e.raw.declaredDeps) ∧
    ∃ snap, ReadAfter i snap (deskOf ds i.responses cs (d.treeDecls cs).env e.tables e.raw) cs (treesOf (done.take k)) e.tables e.raw e.sql e.source e.plain

/-- 意味: `tables` を宣言して、成果物のノード `raw` の送るスクリプトが読んであること。

* `tables` は、渡された変換のそのノードを読むときに宣言した表である（`ReadWith`）
* 作成のスクリプトを必ず送り、増分更新のノードは更新のスクリプトも送る（`Sending`）
* 送るどのスクリプトも、どの文についても解析器の答えがあり、最後まで読んである（`Jobs`） -/
def Scripted (i : StepInput) (d : Delivered) (ds : Descriptors) (cs : List ContractDecl) (raw : RawNode) (tables : List Schema.Table) : Prop :=
  ReadWith i d ds cs raw tables ∧ Sending (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) (aroundTables raw tables) raw ∧
    ∀ path before texts, Sent (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) (aroundTables raw tables) raw path before texts →
      ∃ commands s, Jobs (deskOf ds i.responses cs (d.treeDecls cs).env tables raw path) 0 before texts commands s

/-- 意味: `done` が、変換 `d` を渡した実行の、読み終えたノードの並びであること。閉包のノードのどれもが、成果物のノードの SQL を読んだもので、その記録は渡された前提に載っている。

* `fits` — ノードどうしを比べる検査を、変換した処理の並び `cs` とともに通っている。渡されたノードの処理は、`cs` のもの、木は、`done` のものである。マテリアライズドビュー
  のための検査（`cachedFault?`）も通っている
* `told` — 閉包のノードについての読み取りの警告は、そのままか、文から分かることに合わせた（`filterSettled`）ものが、渡された変換にある
* `taken` — LIKE、COPY、CLONE の、パイプラインの外の元についての前提が、渡された前提に載っている
* `opened` — 入力テーブルがパーティションの条件を求めないことについての前提が、渡された前提に載っている
* `hooked` — フックが先に作る関数についての前提と、名前だけに結び付く契約についての前提が、渡された前提に載っている
* `keyed` — キーについての前提が、渡された前提に載っている
* `named` — 渡されたどのノードも、`done` のどれかと同じ名前である
* `same` — 渡されたノードの、名前と、種別と、読むものは、`done` のものと、順も同じである
* `models` — 渡されたノードが作るか消すモデルの名前と、変えるか書き出すモデルの名前は、`done` のものと、順も同じである
* `read` — `done` のそれぞれは、成果物のノードを読んだもので、文ごとの前提と、実行環境の全体についての前提が、渡された前提に載っている
* `free` — スクリプトを送るどのノードでも、ツールと Flowtract の使う名前は、プロジェクトのテーブルの名前や、読むテーブルの列の名前と重ならない
* `said` — 前後の文が書くほかのテーブルについて外で確認することが、`done` のそれぞれの記録にある
* `ordered` — ノードの使う関数、手続き、モデルを、順の決まらないプロジェクトの要素が作らない
* `beside` — そのテーブルを、書かないノードは、証明目標のパイプラインでどの名前でも読まない
* `held` — 書くノードが、書く文のほかでそのテーブルを読むなら、渡された警告にある
* `jobs` — いくつものジョブを送りうるノードは、渡された警告にある
* `added` — 行を変える文を書き加えうるノードは、渡された警告にある
* `splits` — 書かれた 1 つの文を 2 つ以上に分けて読んだノードは、渡された警告にある
* `aged` — 前後の文が作り直して読むテーブルの、宣言された期限は、どれも使っている（`agedBeside?`）
* `alone` — 書くほかのテーブルのうち、ほかの誰も同時に書かないことが前提に載っていないものは、渡された警告にある
* `views` — どのノードの書くテーブルも、前のノードのビューは指さない（`viewsFault?`）
* `made` — `done` のそれぞれは、渡されたノードの 1 つと、名前と、木と、読むものと、過去の版と、呼ぶ外部の処理が同じである
* `once` — `done` に、同じ名前のノードは 2 つ無い
* `calls` — 渡されたどのノードの、呼ぶ外部の処理の一覧も、`done` のどれかのものである
* `facts` — `done` のそれぞれの木は、`Done.tables` を宣言して得た答えから来る。何を宣言して読んだかは、`done` でそれより前にあるノードから決まる（`NodeFacts`） -/
structure Finished (ds : Descriptors) (rs : List Response) (f : Fixed) (d : Delivered) (done : List Done) : Prop where
  fits : ∃ cs, crossFault? f.static.tr.name f.static.drops f.static.files f.static.report.reading.writers f.static.report.reading.besides f.static.content.nodes f.contracts done cs = none ∧ d.nodes.map (fun n => (n.name, n.stage)) = cs.map (fun x => (x.name, x.stage)) ∧
    cachedFault? (f.static.sources.map (·.table)) done cs = none ∧ d.trees = done.map (fun e => (e.raw.name, e.source)) ∧ ∀ t ∈ d.inputs, t ∈ f.static.sources ∨ ∃ e ∈ done, t ∈ e.outer
  told : ∀ w ∈ f.static.report.reading.warnings, w.node ∈ f.static.tr.closure → w.code ≠ "disabled_table_is_input" →
    w ∈ d.warnings ∨ ∀ v, filterSettled done w = some v → v.placed f.static.tr.closure ∈ d.warnings
  taken : takenPremises done ⊆ d.statementPremises
  opened : openPremises f.static.files done ⊆ d.statementPremises
  hooked : hookPremises f.static.report.reading.writers f.static.content.nodes f.contracts done ⊆ d.statementPremises
  keyed : keyPremises done ⊆ d.statementPremises
  named : ∀ n ∈ d.nodes, ∃ e ∈ done, e.raw.name = n.name
  same : d.nodes.map (fun n => (n.name, n.kind, n.reads, n.source)) = done.map fun e => (e.raw.name, Adapter.kindName e.raw.kind, e.reads, e.source)
  read : ∀ e ∈ done, ∃ sql, (e.raw, sql) ∈ f.static.sqls ∧ ReadAs ds rs f.contracts (d.treeDecls f.contracts).env e.raw sql e ∧
    (∀ t ∈ e.notes, GoogleSql.Tree.toConfirm t = true → (e.raw.name, t) ∈ d.statementPremises) ∧
    ∀ t ∈ e.notes, t ∈ GoogleSql.Tree.environmentPremises → t ∈ d.readingPremises
  free : ∀ e ∈ done, Free f.around.names ds rs f.contracts (d.treeDecls f.contracts).env e.raw e
  said : ∀ e ∈ done, e.Said
  steady : ∀ w ∈ d.steady, ∃ e ∈ done, w ∈ e.raw.beside ∧ e.raw.kind ≠ .operation ∧ ofStatements e.source = true ∧ relies e.raw.name e.source w = true
  ordered : makerFault? f.static.report.reading.writers f.static.content.nodes done = none
  beside : d.keepsBeside (done.map fun e => (e.raw.name, e.raw.beside)) = true
  held : ∀ e ∈ done, ∀ w ∈ e.raw.beside, ∀ m ∈ d.goal.nodes, m.name = e.raw.name → m.stage.keepsOut (d.besideNames w) = true ∨ heldWarning e.raw.name w ∈ d.warnings
  jobs : ∀ e ∈ done, e.raw.manyJobs = true → jobsWarning e.raw.name ∈ d.warnings
  added : ∀ e ∈ done, mayAdd f.ages e.raw e.tables e.fading = true → addedWarning e.raw.name ∈ d.warnings
  views : ∀ e ∈ done, viewsBefore done e = true
  copies : ∀ e ∈ done, d.copies done e = true → copyWarning e.raw.name ∈ d.warnings
  splits : ∀ e ∈ done, e.splits = true → splitWarning e.raw.name ∈ d.warnings
  alone : ∀ e ∈ done, ∀ w ∈ e.aloneToo, aloneWarning e.raw.name w ∈ d.warnings
  aged : agedBeside? f.ages done = none
  made : ∀ e ∈ done, ∃ n ∈ d.nodes, n.name = e.raw.name ∧ n.source = e.source ∧ n.reads = e.reads ∧ n.versions = e.versions ∧ n.calls = e.calls
  once : (done.map (·.raw.name)).Nodup
  calls : ∀ n ∈ d.nodes, ∃ e ∈ done, n.calls = e.calls
  facts : ∀ k e, done[k]? = some e → ∃ g x snap, (x.node, x.sql) ∈ f.static.sqls ∧ NodeFacts snap ds rs f (d.treeDecls f.contracts).env g (done.take k) x e

/-- The delivered nodes have the names, the kinds, the readings and the statements of the finished ones, in their order. -/
theorem assembled_same {f : Fixed} {p : Progress} {cs : List GoogleSql.Tree.Converted} (h : cs.length = p.done.length) :
    (assembled sha i f p cs).nodes.map (fun n => (n.name, n.kind, n.reads, n.source)) = p.done.map fun e => (e.raw.name, Adapter.kindName e.raw.kind, e.reads, e.source) := by
  simp only [assembled]
  generalize p.done = l at h ⊢
  induction l generalizing cs with
  | nil => cases cs <;> simp_all
  | cons d l ih => cases cs with
    | nil => simp at h
    | cons x cs => simpa [coreNode] using ih (by simpa using h)

/-- The delivered nodes have the names and the stages of the converted ones, in their order. -/
theorem assembled_stages {f : Fixed} {p : Progress} {cs : List GoogleSql.Tree.Converted} (h : cs.map (·.name) = p.done.map (·.raw.name)) :
    (assembled sha i f p cs).nodes.map (fun n => (n.name, n.stage)) = cs.map fun x => (x.name, x.stage) := by
  simp only [assembled]
  generalize p.done = l at h ⊢
  induction l generalizing cs with
  | nil => cases cs <;> simp_all
  | cons d l ih => cases cs with
    | nil => simp at h
    | cons x cs =>
      simp only [List.map_cons, List.cons.injEq] at h
      simpa [coreNode, h.1] using ih h.2

theorem views_apart {x : Option (String × String × String)} {target : String} {drops : Bool} {files : List String} {ws : List Adapter.Writer} {besides : List (String × String)} {nodes : List RawNode} {cs : List ContractDecl} {done : List Done} {L : List GoogleSql.Tree.Converted}
    (h : x.or (crossFault? target drops files ws besides nodes cs done L) = none) {e : Done} (he : e ∈ done) : viewsBefore done e = true := by
  have hc := (Option.or_eq_none_iff.1 h).2
  unfold crossFault? at hc
  simp only [Option.or_eq_none_iff] at hc
  obtain ⟨-, -, -, -, -, -, -, -, hc, -⟩ := hc
  unfold viewsFault? at hc
  have := List.find?_eq_none.1 (Option.map_eq_none_iff.1 hc) e he
  simpa using this

theorem run_noted {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : run sha i = .ok (format, toFile, d)) :
    ∃ f ds done, FixedFacts sha i f ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ Finished ds i.responses f d done := by
  have hno : (d.nodes.map (·.name)).Nodup := by
    obtain ⟨f, _, _, hf, -, -, -, -, -, h3, -⟩ := run_facts h
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hcl, -⟩ := Adapter.delivered_target _ _ _ hf.delivered hf.report hf.target
    rw [h3]; exact (Adapter.targetClosure_sound _ _ _ hcl).1
  unfold run at h
  split at h
  · cases h
  · rename_i f hf
    split at h
    · cases h
    · rename_i ds hds
      split at h
      · cases h
      · rename_i mg hprep
        split at h
        · cases h
        · rename_i p0 hfold
          split at h
          · cases h
          · rename_i d' hfin
            cases h
            unfold finished at hfin
            split at hfin
            · exact absurd hfin stopNeed_ne
            · split at hfin
              · cases hfin
              · split at hfin
                · cases hfin
                · split at hfin
                  · exact absurd hfin stopReasons_ne
                  · rename_i cs hconv
                    have hshape := GoogleSql.Tree.stagesConv_shape (GoogleSql.Tree.Stages.conv_ok hconv).2.2.2
                    have hlen : cs.length = (p0.settled f.static.tr.name).done.length := by simpa [treesOf] using congrArg List.length hshape
                    have hnames : cs.map (·.name) = (p0.settled f.static.tr.name).done.map (·.raw.name) := by
                      simpa [treesOf, Function.comp_def] using congrArg (List.map (·.1)) hshape
                    split at hfin
                    · cases hfin
                    · split at hfin
                      · cases hfin
                      · rename_i hcross
                        dsimp only at hfin
                        split at hfin
                        case isFalse => cases hfin
                        have haged := noticed_aged hfin
                        obtain ⟨d0, hb, rfl⟩ := noticed_ok hfin
                        have kb := (besided_ok hb).2
                        obtain ⟨_, _, rfl, -⟩ := separated_facts (spanned_ok (besided_ok hb).1).1
                        obtain ⟨hm, -, -⟩ := prepared_ok hprep
                        obtain ⟨added, hd, -, hN⟩ := rounds_of (P := fun env before x d => Carried f.around.names ds i.responses f.contracts env x d ∧ NodeFacts false ds i.responses f env mg.2 before x d)
                          nodeStep_both _ _ _ (fixed_facts hf).started hfold
                        have hd : p0.done = added := by simpa using hd
                        have hN' := hN
                        simp only [List.nil_append, ← hd] at hN'
                        have hN : ∀ e ∈ added, ∃ x ∈ mg.1, Carried f.around.names ds i.responses f.contracts (treeDecls f.static.sources f.contracts).env x e := fun e he =>
                          let ⟨k, hk⟩ := List.getElem?_of_mem he
                          let ⟨x, hx, h⟩ := hN k e hk
                          ⟨x, hx, h.1⟩
                        refine ⟨f, ds, (p0.settled f.static.tr.name).done, fixed_facts hf, hds, ⟨cs, (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 hcross).2).1, assembled_stages (sha := sha) (i := i) (f := f) hnames,
                          (Option.or_eq_none_iff.1 hcross).1, (assembled_nodes (sha := sha) (i := i) (f := f) hnames).2, fun _ ht => (List.mem_append.1 ht).imp (fun h => (List.mem_filter.1 h).1) List.mem_flatMap.1⟩, fun _ hw hc hc' => (assembled_told (sha := sha) (i := i) (cs := cs) hw hc hc').imp (List.mem_append_left _) fun h v hv => List.mem_append_left _ (h v hv), fun _ hx => List.mem_append_right _ (List.mem_append_left _ hx), fun _ hx => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hx)))))), fun _ hx => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hx))), fun _ hx => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hx)))), fun n hn => ?_, assembled_same (sha := sha) (i := i) (f := f) hlen, fun e he => ?_, fun e he => ?_,
                          fun e he => settled_said (fun e' h' => (hN e' (hd ▸ h')).elim fun _ hx => hx.2.2.2.2) he, fun w hw => ?_, (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 hcross).2).2, (keepsBeside_told _ _ _).trans kb, fun e he w hw m hm hx => ?_,
                          fun e he hm => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, hm⟩, rfl⟩)))),
                          fun e he hm => List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, hm⟩, rfl⟩)),
                          fun e he => views_apart (x := none) (by simpa using (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 hcross).2).1) he,
                          fun e he hm => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, hm⟩, rfl⟩))))),
                          fun e he hm => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, hm⟩, rfl⟩)))))),
                          fun e he w hw => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨e, he, List.mem_map_of_mem hw⟩)))))), haged,
                          fun e he => ?_, ?_, fun n hn => ?_, fun k e he => ?_⟩
                        · simp only [assembled] at hn
                          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hn
                          simp only [List.length_zipWith] at hk
                          rw [List.getElem_zipWith]
                          exact ⟨_, List.getElem_mem (by omega), rfl⟩
                        · obtain ⟨d, hd', e1, e2, e3, e4, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16⟩ := settled_same he
                          obtain ⟨x, hx, e5, hc⟩ := hN d (hd ▸ hd')
                          have hr : e.raw = x.node := e1.trans e5
                          exact ⟨x.sql, by rw [hr]; exact hm ▸ List.mem_map.2 ⟨x, hx, rfl⟩, by rw [hr]; exact hc.1.same e2 e3 e4 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16.1 e16.2,
                            fun t ht hp => assembled_passed (sha := sha) (i := i) (f := f) (cs := cs) he hp ht,
                            fun t ht hp => assembled_environment (sha := sha) (i := i) (f := f) (cs := cs) he hp ht⟩
                        · obtain ⟨d, hd', e1, e2, e3, e4, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16⟩ := settled_same he
                          obtain ⟨x, -, e5, hc⟩ := hN d (hd ▸ hd')
                          rw [e1.trans e5]
                          exact hc.2.1.same e2 e3 e4 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16.1 e16.2
                        · obtain ⟨e, he, hw⟩ := List.mem_flatMap.1 hw
                          obtain ⟨h1, h2⟩ := List.mem_filter.1 hw
                          simp only [Bool.and_eq_true, bne_iff_ne] at h2
                          exact ⟨e, he, h1, h2.1, h2.2.1, h2.2.2⟩
                        · rw [goal_told] at hm
                          rw [besideNames_told]
                          cases hk : m.stage.keepsOut (Delivered.besideNames _ w) with
                          | true => exact .inl rfl
                          | false => exact .inr (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨e, he, List.mem_map.2 ⟨w, List.mem_filter.2 ⟨hw,
                              List.any_eq_true.2 ⟨m, hm, by simp [hx, hk]⟩⟩, rfl⟩⟩))))
                        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
                          have hk' : k < (assembled sha i f (p0.settled f.static.tr.name) cs).nodes.length := by simp only [assembled, List.length_zipWith]; omega
                          refine ⟨_, List.getElem_mem hk', ?_⟩
                          simp only [assembled, List.getElem_zipWith]
                          exact ⟨rfl, rfl, rfl, rfl, rfl⟩
                        · have h1 := congrArg (List.map (·.1)) (assembled_same (sha := sha) (i := i) (f := f) hlen)
                          rw [List.map_map, List.map_map] at h1
                          exact (show _ = List.map (·.raw.name) (p0.settled f.static.tr.name).done from h1) ▸ hno
                        · simp only [assembled] at hn
                          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hn
                          simp only [List.length_zipWith] at hk
                          rw [List.getElem_zipWith]
                          exact ⟨_, List.getElem_mem (by omega), rfl⟩
                        · obtain ⟨x, snap, hx, h1⟩ := settled_facts (Q := fun x => (x.node, x.sql) ∈ f.static.sqls)
                            (fun k e' h' => let ⟨x, hx, h1⟩ := hN' k e' h'; ⟨x, hm ▸ List.mem_map.2 ⟨x, hx, rfl⟩, h1.2⟩) he
                          exact ⟨_, x, snap, hx, h1⟩

theorem Finished.inTurn {ds : Descriptors} {f : Fixed} {d : Delivered} {done : List Done} (hf : FixedFacts sha i f) (h : Finished ds i.responses f d done) :
    ReadInTurn i d ds f.contracts done := by
  intro k e he
  obtain ⟨g, x, snap, hx, hN⟩ := h.facts k e he
  refine ⟨fun rep hr => ?_, by rw [hN.raw, hN.sql]; exact (hf.nodes _ hx).2.1, fun t ht => hN.raw ▸ (hN.tables _ (List.mem_map_of_mem ht)).1, snap, hN.after hf fun b hb => ?_⟩
  · cases hf.report.symm.trans hr
    exact hN.raw ▸ (hf.nodes _ hx).1
  obtain ⟨_, hm, -⟩ := h.read b (List.mem_of_mem_take hb)
  exact hf.names ▸ List.mem_map_of_mem (f := fun x : RawNode × String => x.1.name) hm

/-- **The tables of a finished node are those its delivered node was read with.** -/
theorem Finished.readWith {ds : Descriptors} {f : Fixed} {d : Delivered} {done : List Done} (hf : FixedFacts sha i f) (h : Finished ds i.responses f d done) {e : Done} (he : e ∈ done) :
    ReadWith i d ds f.contracts e.raw e.tables := by
  obtain ⟨n, hn, h1, h2, h3, -⟩ := h.made e he
  obtain ⟨k, hk⟩ := List.getElem?_of_mem he
  obtain ⟨g, x, snap, hx, hN⟩ := h.facts k e hk
  obtain ⟨-, hq, -, snap, hw, ho, -⟩ := h.inTurn hf k e hk
  obtain ⟨_, -, -, -, ht, -⟩ := h.fits
  have hb : d.trees.before n.name = treesOf (done.take k) := by
    obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hk
    rw [h1, ht]
    have hl' : k < (treesOf done).length := by simpa [treesOf] using hl
    have := before_take (es := treesOf done) (by simpa [treesOf, Function.comp_def] using h.once) hl'
    rw [show (treesOf done)[k].1 = done[k].raw.name by simp [treesOf]] at this
    exact this.trans (by simp [treesOf, List.map_take])
  exact ⟨n, hn, h1, fun t ht => hN.reads t (h3 ▸ ht), fun t ht => hN.raw ▸ (hN.tables t ht).1, hb ▸ hw, e.sql, snap, hq, by rw [h2, hb]; exact ho⟩

theorem Finished.scripted {ds : Descriptors} {f : Fixed} {d : Delivered} {done : List Done} (hf : FixedFacts sha i f) (h : Finished ds i.responses f d done) {e : Done} (he : e ∈ done)
    (hq : queryOnly e.raw = false) : Scripted i d ds f.contracts e.raw e.tables ∧
      AllNoted (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw) (aroundTables e.raw e.tables) e.raw e := by
  obtain ⟨_, _, h1, _⟩ := h.read e he
  have ha := (h1.2 hq).1
  exact ⟨⟨h.readWith hf he, ha.1, fun path before texts hp => let ⟨cs, s, hj, _⟩ := ha.2 path before texts hp; ⟨cs, s, hj⟩⟩, ha⟩

/-- **The premise of every statement that was passed over is delivered.**

題名: 渡された変換では、ほかの SQL も送るノードは作成のスクリプトを、増分更新のノードは更新のスクリプトも送り、作成、更新、全件更新で送るどのスクリプトも最後まで読んであり、そのどの文が残した、文ごとの前提も、ノードの名前とともに、外部で確認する前提に載っている

文が残した前提とは、文を読んだ後に見えるもの（`ReadItem.does`）の記録のうち、実行環境の全体についての前提と、前提でない記録を除いたもの（`Tree.toConfirm`）である。読み飛ばした文についての前提は、
どれもこれに入る（`Tree.silentNotes_toConfirm`）。文を読み飛ばせばその記録が加わることは `Tree.commands_passed` が、それが文を読み終えた後にもあることは `Tree.item_passed` が述べる。

述べていないこと: どの文を読み飛ばしてよいかが正しいこと。問い合わせだけを送るノードについては、読み飛ばす文が無いので、何も述べない。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `ds` — 記述子
* `cs` — 渡された契約の全体
* `n` — 変換したノード
* `raw` — 成果物から読み取った、同じ名前のノード
* `tables` — 解析のときに宣言した表
* `path` — 実行の種類
* `before` — 最初の文の前に見えるもの
* `texts` — ジョブの文字列
* `commands`、`s` — 読んだ文の並びがすることと、最後の文の後に見えるもの
* `z` — 読んだ文の 1 つ。例: `GRANT …`
* `t` — その文が残した前提 -/
theorem step_passed {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ rep ds cs, i.reading.report = some rep ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ contractsOf sha i = .ok cs ∧
      ∀ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ (queryOnly raw = false →
        ∃ tables, Scripted i d ds cs raw tables ∧
          ∀ path before texts, Sent (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) (aroundTables raw tables) raw path before texts →
          (∃ commands s, Jobs (deskOf ds i.responses cs (d.treeDecls cs).env tables raw path) 0 before texts commands s) ∧
            ∀ z, JobIn (deskOf ds i.responses cs (d.treeDecls cs).env tables raw path) 0 before texts z →
              ∀ t ∈ z.does.2.notes, GoogleSql.Tree.toConfirm t = true → (n.name, t) ∈ d.statementPremises) := by
  obtain ⟨f, ds, done, hf, hds, hd⟩ := run_noted (step_done h)
  refine ⟨_, ds, _, hf.report, hds, hf.contracts, fun n hn' => ?_⟩
  obtain ⟨e, hed, he⟩ := hd.named n hn'
  obtain ⟨sql, hm, -, h2, -⟩ := hd.read e hed
  refine ⟨e.raw, (hf.nodes (e.raw, sql) hm).1, he, fun h => ?_⟩
  obtain ⟨h1, -, h3⟩ := hd.scripted hf hed h
  refine ⟨e.tables, h1, fun path before texts hs => ?_⟩
  obtain ⟨cs, s, hj, hk, -⟩ := h3 path before texts hs
  exact ⟨⟨cs, s, hj⟩, fun z hz t ht hp => he ▸ h2 t (hk.notes ((hj.noted hz).1 t ht)) hp⟩

/-- The function that a statement makes, seen from the end of the script. -/
theorem log_unread {s : Scope} {f w : String} {b : Option GoogleSql.Tree.BodyNames} (h1 : f ∈ s.functions) (h2 : (f, w, b) ∈ s.codes) (hl : (GoogleSql.Tree.lastingParts? f).isSome = true) :
    (f, b) ∈ s.bodies ∧ (s.callable.any (GoogleSql.Tree.sameName · f) = true ∨ (f, some w) ∈ s.unread) := by
  refine ⟨List.mem_map.2 ⟨_, List.mem_filter.2 ⟨h2, hl⟩, rfl⟩, ?_⟩
  cases hc : s.callable.any (GoogleSql.Tree.sameName · f) with
  | true => exact .inl rfl
  | false =>
    refine .inr (List.mem_flatMap.2 ⟨f, List.mem_filter.2 ⟨h1, by simp [hl, hc]⟩, ?_⟩)
    have h3 : (f, w, b) ∈ s.codes.filter (·.1 == f) := List.mem_filter.2 ⟨h2, by simp⟩
    split
    · rename_i h4; rw [h4] at h3; cases h3
    · exact List.mem_map.2 ⟨_, h3, rfl⟩

theorem ItemIn.does {t : Desk} {j k : Nat} {s : Scope} {its z} (h : ItemIn t j k s its z) : z.item.read t.env z.before z.answer = .ok z.does := by
  induction h with
  | here _ _ h => exact Desk.reads_ok h
  | later _ _ _ _ ih => exact ih

theorem JobIn.does {t : Desk} {j : Nat} {s : Scope} {texts z} (h : JobIn t j s texts z) : z.item.read t.env z.before z.answer = .ok z.does := by
  induction h with
  | here _ _ _ h => exact h.does
  | later _ _ _ _ _ ih => exact ih

/-- **Every statement that makes a function that stays is there to be compared.**

題名: 渡された変換を作ったノードが、作成、更新、全件更新で送るどのスクリプトの、ジョブの後にも残る関数を作るどの文についても、関数の名前と、本体に書かれた名前が、読み終えたノードに残る。スクリプトの最後に本体を読める関数でなければ、書かれたままの文も残る

契約と比べるもの（`step_defined`）と、本体が読むテーブルを調べるもの（`step_unwritten`）は、この残ったものである。どの文が関数を作るかは、文についての解析器の答えを読んだもの（`Script.Item.makes?`）が決める。
変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `f` — どの回の答えにも同じに決まるもの。成果物のノードと契約を含む
* `ds` — 記述子
* `done` — 読み終えたノードの並び
* `e` — 読み終えたノード
* `path` — 実行の種類。例: `create`
* `before` — 最初の文の前に見えるもの
* `texts` — ジョブの文字列
* `z` — 読んだ文の 1 つ。例: `CREATE OR REPLACE FUNCTION …`
* `n` — 作る関数の名前
* `commands`、`s` — 読んだ文の並びがすることと、最後の文の後に見えるもの -/
theorem step_recorded {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ f ds done, fixed sha i = .ok f ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ Finished ds i.responses f d done ∧
      ∀ e ∈ done, queryOnly e.raw = false →
        ∀ path before texts, Sent (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw) (aroundTables e.raw e.tables) e.raw path before texts →
          ∀ z, JobIn (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw path) 0 before texts z →
            ∀ n, z.item.makes? (z.item.raw (d.treeDecls f.contracts).env z.before z.answer) = some n → (GoogleSql.Tree.lastingParts? n).isSome = true →
              (n, z.written.body) ∈ e.bodies ∧ ((n, some z.written.whole) ∈ e.unread ∨
                ∃ commands s, Jobs (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw path) 0 before texts commands s ∧
                  s.callable.any (GoogleSql.Tree.sameName · n) = true) := by
  obtain ⟨f, ds, done, hf, hds, hd⟩ := run_noted (step_done h)
  refine ⟨f, ds, done, hf.made, hds, hd, fun e he hq path before texts hs z hz n hn hl => ?_⟩
  obtain ⟨-, -, h3⟩ := hd.scripted hf he hq
  obtain ⟨cs, s, hj, hk, -⟩ := h3 path before texts hs
  have hr : z.item.read (d.treeDecls f.contracts).env z.before z.answer = .ok z.does := hz.does
  obtain ⟨h4, h5⟩ := (GoogleSql.Tree.item_made hr).2 n hn
  have hc := hz.carry (p := Scope.log) (fun h => (GoogleSql.Tree.item_made h).1) (fun _ => rfl) hj
  have h6 : n ∈ s.functions := by
    have := hc (List.mem_append_left _ (List.mem_map.2 ⟨n, h4, rfl⟩))
    simpa [GoogleSql.Tree.Scope.log] using this
  have h7 : (n, z.written.whole, z.written.body) ∈ s.codes := by
    have := hc (List.mem_append_right _ (List.mem_map.2 ⟨_, h5, rfl⟩))
    simpa [GoogleSql.Tree.Scope.log, ReadItem.item, widened] using this
  obtain ⟨h8, h9⟩ := log_unread h6 h7 hl
  exact ⟨hk.bodies h8, h9.elim (fun h9 => .inr ⟨cs, s, hj, h9⟩) fun h9 => .inl (hk.unread h9)⟩

/-- 意味: 文 `z` が、黙って読み飛ばされていないこと。`told` は、伝えてある文。

* 読んだ文（`statement`）では、その文か、その一部を読み飛ばすことについての前提（`RawStmt.passedNotes`）が、すべて伝えてある。実行する文を何も残さないなら、関数の定義であるか、
  その文が言うことと対象を挙げる前提（`RawStmt.silentNotes`）が 1 つ以上あり、すべて伝えてある
* 読まなかった部分、1 回も繰り返さない FOR、トランザクションの始まりと終わりについての文が、伝えてある
* 手続きの作成など、確認することだけを残す文（`noted`）の前提が、伝えてある -/
def Spoken (env : GoogleSql.Tree.Env) (z : ReadItem) (told : String → Prop) : Prop :=
  (z.item.kind = .passed true → told GoogleSql.Tree.skippedNote) ∧ (∀ k, z.item.kind = .listed k 0 → told GoogleSql.Tree.unturnedNote) ∧ (∀ b u, z.item.kind = .transaction b u → told GoogleSql.Tree.transactionNote) ∧
    (∀ n ps as ts, z.item.kind = .noted n ps as ts → GoogleSql.Tree.toConfirm n = true → told n) ∧
      ∀ ddl, z.item.kind = .statement ddl → ∃ st joined, z.item.raw env z.before z.answer = .ok (st, joined) ∧ (∀ t ∈ st.passedNotes z.before z.item.place, told t) ∧
        (z.does.1 = [] → (∃ f, st = .function f) ∨ (st.silentNotes z.before z.item.place ≠ [] ∧ ∀ t ∈ st.silentNotes z.before z.item.place, told t))

/-- **No statement is passed over in silence.**

題名: 渡された変換では、ほかの SQL も送るノードのスクリプトの、読み飛ばした文と、文の読み飛ばした部分について、その文が言うことと対象を挙げる前提が、外部で確認する前提に載っている。読まなかった部分と、トランザクションがあることも載っている

どの文の前提かは、文から作る言葉で分かる。GRANT では役割と相手と対象、ALTER と CREATE TABLE では対象と、設定の名前と値と、列の名前である。長い名前と値は縮め、7 つ目からは数だけを書き、
既定の値の式と新しい型は書かない。そのように何かを省いた前提は、省いたことと、スクリプトの中の文の場所を挙げる（`Tree.shortly_whole`）。同じ文字の前提は、1 つにまとめる。

`z` は、解析器が見つけた文を順に読んだものである。スクリプトの文字列のうち、文として取り出さなかった所には、空白と注釈と、スクリプトの構造を書く語しか無いことは、
`Tree.cutItems_cover` が述べる。`SET @@time_zone` は、読み飛ばす文でなく、後の文の読み方を変える文なので、前提は無い。分岐や繰り返しから抜ける語にも、前提は無い。それらがすることは、
どの文を実行するかとして読んである。

述べていないこと: どの文を読み飛ばしてよいかが正しいこと。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `ds` — 記述子
* `cs` — 渡された契約の全体
* `n` — 変換したノード
* `raw` — 成果物から読み取った、同じ名前のノード
* `tables` — 解析のときに宣言した表
* `path` — 実行の種類
* `before` — 最初の文の前に見えるもの
* `texts` — ジョブの文字列
* `z` — 読んだ文の 1 つ。例: `GRANT …`
* `t` — 伝えてある文 -/
theorem step_silent {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ rep ds cs, i.reading.report = some rep ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ contractsOf sha i = .ok cs ∧
      ∀ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ (queryOnly raw = false →
        ∃ tables, Scripted i d ds cs raw tables ∧
          ∀ path before texts, Sent (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) (aroundTables raw tables) raw path before texts →
            ∀ z, JobIn (deskOf ds i.responses cs (d.treeDecls cs).env tables raw path) 0 before texts z →
              Spoken (d.treeDecls cs).env z fun t => (n.name, t) ∈ d.statementPremises) := by
  obtain ⟨rep, ds, cs, h1, h2, h3, hn⟩ := step_passed h
  refine ⟨rep, ds, cs, h1, h2, h3, fun n hn' => ?_⟩
  obtain ⟨raw, hm, he, hq⟩ := hn n hn'
  refine ⟨raw, hm, he, fun h => ?_⟩
  obtain ⟨tables, hs, ha⟩ := hq h
  refine ⟨tables, hs, fun path before texts hp z hz => ?_⟩
  have told := (ha path before texts hp).2 z hz
  have hr : z.item.read (d.treeDecls cs).env z.before z.answer = .ok z.does := hz.does
  refine ⟨fun hk => told _ (GoogleSql.Tree.item_unread hr hk) ?_, fun k hk => told _ (GoogleSql.Tree.item_unturned hr hk) ?_, fun b u hk => told _ (GoogleSql.Tree.item_transaction hr hk) ?_,
    fun n _ _ _ hk => told n (GoogleSql.Tree.item_note hr hk), fun ddl hk => ?_⟩
  · unfold GoogleSql.Tree.toConfirm; rw [GoogleSql.Tree.skippedNote_isPassed, Bool.true_or]
  · unfold GoogleSql.Tree.toConfirm; rw [GoogleSql.Tree.unturnedNote_isPassed, Bool.true_or]
  · exact GoogleSql.Tree.transaction_toConfirm
  · obtain ⟨st, joined, e, h1, h2⟩ := GoogleSql.Tree.item_silent hr hk
    have sure := GoogleSql.Tree.silentNotes_toConfirm (s := z.before) (place := z.item.place) (st := st)
    exact ⟨st, joined, e, fun t ht => told t (h1 t ht) (sure t (List.mem_append_right _ ht)),
      fun h0 => (h2 h0).imp id fun ⟨a, b⟩ => ⟨a, fun t ht => told t (b t ht) (sure t ht)⟩⟩

/-- **An expiration that the project declares is used, or the node is refused.** What `step_ages` says of the tables a node was given, and of those an operation makes, is said here of the tables that the statements around a query make anew.

題名: 前後の文が作り直して後の文が読むテーブルに、期限の宣言があれば、その期限は、ノードの文に届いている

届いているとは、文を読むときに、そのテーブルを、行が期限で消えうるものとして見ていたことである（`Done.tables`）。作り直すだけでは届かないので、そのようなノードは断る（`agedBeside?`）。
操作は、作るテーブルの期限を宣言から取る（`operationAge`）。ここでは述べない。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_ages_beside {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ f ds done, i.reading.report = some f.static.report ∧ Finished ds i.responses f d done ∧
      ∀ e ∈ done, ∀ w ∈ e.raw.beside, (declaredExpiry i.ages w).loses = true → relies e.raw.name e.source w = true → ∃ t ∈ e.tables, t.table = w ∧ t.expires.loses = true := by
  obtain ⟨f, ds, done, hf, -, hd⟩ := run_noted (step_done h)
  refine ⟨f, ds, done, hf.report, hd, fun e he w hw h1 h2 => ?_⟩
  have h3 := List.findSome?_eq_none_iff.1 hd.aged e he
  rw [Option.map_eq_none_iff] at h3
  have h4 := List.find?_eq_none.1 h3 w hw
  rw [hf.ages.1, h1, h2] at h4
  simpa using h4

end Flowtract.Translate
