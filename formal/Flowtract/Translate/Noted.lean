import Flowtract.Translate.StepSound
import Flowtract.GoogleSql.Tree.Script.Notes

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

/-- 意味: スクリプトの中で読んだ文 1 つ。`before` は文の前に見えるもの、`item` は文、`answer` は解析器の答え、`does` は文がすることと、文の後に見えるもの。 -/
structure ReadItem where
  before : Scope
  item : GoogleSql.Tree.Script.Item
  answer : Msg
  does : List Command × Scope

/-- 意味: `z` が、ジョブの文を順に読むときに読む文の 1 つであること。引数は、ジョブの番号、最初の文の番号、最初の文の前に見えるもの、文の並び。 -/
inductive ItemIn (t : Desk) (j : Nat) : Nat → Scope → List GoogleSql.Tree.Script.Item → ReadItem → Prop
  | here {k s it its r m x} : t.statement j k s it = .ok r → Answered t.ds t.responses r m → it.read t.env s m = .ok x → ItemIn t j k s (it :: its) ⟨s, it, m, x⟩
  | later {k s it its r m x z} : t.statement j k s it = .ok r → Answered t.ds t.responses r m → it.read t.env s m = .ok x → ItemIn t j (k + 1) x.2 its z →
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

theorem Items.keep {t : Desk} {j k : Nat} {s : Scope} {its cs s'} (h : Items t j k s its cs s') : s.notes ⊆ s'.notes := by
  induction h with
  | nil => exact fun _ h => h
  | cons _ _ h3 _ ih => exact fun x hx => ih (GoogleSql.Tree.item_noted h3 x hx)

theorem Items.noted {t : Desk} {j k : Nat} {s : Scope} {its z} (hz : ItemIn t j k s its z) : ∀ {cs s'}, Items t j k s its cs s' → z.does.2.notes ⊆ s'.notes := by
  induction hz with
  | here h1 h2 h3 =>
    intro _ _ h
    cases h with
    | cons a1 a2 a3 a4 =>
      cases h1.symm.trans a1
      cases answered_unique h2 a2
      cases h3.symm.trans a3
      exact a4.keep
  | later h1 h2 h3 _ ih =>
    intro _ _ h
    cases h with
    | cons a1 a2 a3 a4 =>
      cases h1.symm.trans a1
      cases answered_unique h2 a2
      cases h3.symm.trans a3
      exact ih a4

theorem Jobs.keep {t : Desk} {j : Nat} {s : Scope} {texts cs s'} (h : Jobs t j s texts cs s') : s.notes ⊆ s'.notes := by
  induction h with
  | nil => exact fun _ h => h
  | cons _ _ _ h4 _ ih => exact fun x hx => ih (h4.keep hx)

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

/-- 題名: 読み終えたスクリプトの最後には、どの文が記録した、外部で確認することも、すべて残っている

変数:
* `t` — スクリプトの読み取りに渡すもの
* `j` — 最初のジョブの番号
* `s` — 最初の文の前に見えるもの
* `texts` — ジョブの文字列
* `z` — 読んだ文の 1 つ
* `cs` — 読んだ文の並びがすること
* `s'` — 最後の文の後に見えるもの -/
theorem Jobs.noted {t : Desk} {j : Nat} {s : Scope} {texts : List String} {z : ReadItem} (hz : JobIn t j s texts z) :
    ∀ {cs s'}, Jobs t j s texts cs s' → ∀ x ∈ z.does.2.notes, x ∈ s'.notes := by
  induction hz with
  | here h1 h2 h3 hz =>
    intro _ _ h
    cases h with
    | cons a1 a2 a3 a4 a5 =>
      cases h1.symm.trans a1
      cases answered_unique h2 a2
      cases h3.symm.trans a3
      exact fun x hx => a5.keep (a4.noted hz hx)
  | later h1 h2 h3 h4 _ ih =>
    intro _ _ h
    cases h with
    | cons a1 a2 a3 a4 a5 =>
      cases h1.symm.trans a1
      cases answered_unique h2 a2
      cases h3.symm.trans a3
      cases h4.unique a4
      exact ih a5

/-! ## The scripts of a node -/

/-- 意味: 作成で送るジョブの文字列。ビューでは、契約のために足す文が無い。 -/
def creationOf (n : RawNode) : M (List String) :=
  jobsOf (if n.incremental.isNone && n.kind.computed then { n with contract := [] } else n) [] .create

/-- 意味: ノード `n` が、実行の種類 `path` で、`before` が見えるところから、ジョブの文字列 `texts` を送ること。作成、更新、全件更新の 3 つの場合がある。更新は、作成が残すテーブル
`own` が在るところから始まる。自分のテーブルの内容を持ち越す操作では、更新でも作成と同じ文字列を送る。 -/
inductive Sent (desk : String → Desk) (there : List GoogleSql.Tree.ScopeTable) (n : RawNode) : String → Scope → List String → Prop
  | create {texts} : creationOf n = .ok texts → Sent desk there n "create" (.start n.name none there) texts
  | update {creation cs s own texts} : creationOf n = .ok creation → Jobs (desk "create") 0 (.start n.name none there) creation cs s → s.table? n.name = some own →
      (n.incremental.isSome = true ∧ jobsOf n (own.cols.map (·.1)) .incremental = .ok texts ∨ n.incremental = none ∧ n.kind = .operation ∧ keepsOwn n cs = true ∧ texts = creation) →
      Sent desk there n "incremental" (.start n.name (some own) there) texts
  | refresh {creation cs s own texts inc} : creationOf n = .ok creation → Jobs (desk "create") 0 (.start n.name none there) creation cs s → s.table? n.name = some own →
      n.incremental = some inc → inc.fullRefresh = .allowed → jobsOf n (own.cols.map (·.1)) .refresh = .ok texts →
      Sent desk there n (if texts = creation then "create" else "refresh") (.start n.name none there) texts

/-- 意味: ノード `n` が作成のスクリプトを送り、増分更新のノードなら、更新のスクリプトも送ること。 -/
def Sending (desk : String → Desk) (there : List GoogleSql.Tree.ScopeTable) (n : RawNode) : Prop :=
  (∃ before texts, Sent desk there n "create" before texts) ∧ (n.incremental.isSome = true → ∃ before texts, Sent desk there n "incremental" before texts)

/-- 意味: ノード `n` がスクリプトを送り、送るどのスクリプトも読み終えてあり、そのどの文の記録も、`notes` にあること。 -/
def AllNoted (desk : String → Desk) (there : List GoogleSql.Tree.ScopeTable) (n : RawNode) (notes : List String) : Prop :=
  Sending desk there n ∧ ∀ path before texts, Sent desk there n path before texts → (∃ cs s, Jobs (desk path) 0 before texts cs s) ∧
    ∀ z, JobIn (desk path) 0 before texts z → ∀ t ∈ z.does.2.notes, t ∈ notes

theorem noted_of {t : Desk} {s s' : Scope} {texts cs} {notes : List String} (h : Jobs t 0 s texts cs s') (hn : s'.notes ⊆ notes) :
    (∃ cs s', Jobs t 0 s texts cs s') ∧ ∀ z, JobIn t 0 s texts z → ∀ x ∈ z.does.2.notes, x ∈ notes :=
  ⟨⟨_, _, h⟩, fun _ hz x hx => hn (h.noted hz x hx)⟩

variable {sha : ByteArray → String} {i : StepInput}

theorem scripted_notes {moved : List String} {tables : List Schema.Table} {x : Mentioned} {source parts notes ex plain fading scopes d cols ex'}
    (h : scripted sha moved tables x source parts notes ex plain fading scopes = .ok (.done d cols ex')) : notes ⊆ d.notes := by
  unfold scripted at h
  obtain ⟨a, -, h⟩ := bind_ok h
  dsimp only at h
  generalize List.find? _ _ = found at h
  split at h
  · cases h
  · cases h
    exact fun _ ht => List.mem_eraseDups.2 ht

theorem operated_notes {D : GoogleSql.Tree.Decls} {moved : List String} {tables : List Schema.Table} {x : Mentioned} {ns outs notes ex fading scopes d cols ex'}
    (h : operated sha D moved tables x ns outs notes ex fading scopes = .ok (.done d cols ex')) : notes ⊆ d.notes := by
  unfold operated at h
  obtain ⟨a, -, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
      exact fun _ ht => List.mem_eraseDups.2 (List.mem_cons_of_mem _ ht)

theorem Script.read_jobs {w : Script} {desk : String → Desk} {ns s ex} (h : w.read desk sha = .ok (.inr (ns, s, ex))) :
    ∃ cs, Jobs (desk w.path) 0 w.before w.texts cs s :=
  let ⟨cs, _, h, _⟩ := Script.read_ends h
  ⟨cs, h⟩

/-- For a node that is made in one way only. -/
theorem allNoted_once {desk : String → Desk} {there : List GoogleSql.Tree.ScopeTable} {n : RawNode} {notes : List String} {texts : List String} {cs s} (hi : n.incremental = none)
    (hc : creationOf n = .ok texts) (hj : Jobs (desk "create") 0 (.start n.name none there) texts cs s) (hk : keepsOwn n cs = false ∨ n.kind ≠ .operation)
    (hn : s.notes ⊆ notes) : AllNoted desk there n notes := by
  refine ⟨⟨⟨_, _, .create hc⟩, fun h => by rw [hi] at h; cases h⟩, ?_⟩
  intro path before ts h
  cases h with
  | create h => cases hc.symm.trans h; exact noted_of hj hn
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
    (h : updateStep sha desk D moved x start creation inc = .ok (.done d cols ex)) : AllNoted desk start.there x.node d.notes := by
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
      obtain ⟨cs1, j1⟩ := Script.read_jobs h1
      split at h
      · obtain ⟨_, h, -⟩ := bind_ok h
        cases h
      obtain ⟨texts, h2, h⟩ := bind_ok h
      refine ⟨⟨⟨_, _, .create hc'⟩, fun hs => ⟨_, _, .update hc' j1 ho (.inl ⟨hs, h2⟩)⟩⟩, ?_⟩
      obtain ⟨refresh, h3, h⟩ := bind_ok h
      obtain ⟨read, h4, h⟩ := bind_ok h
      obtain ⟨_, -, h⟩ := bind_ok h
      split at h
      · cases h
      · split at h
        · rename_i u s1 ex1 _
          have hn := scripted_notes h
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
            obtain ⟨cs2, j2⟩ := Script.read_jobs h5
            intro path before ts hs
            cases hs with
            | create e => cases hc'.symm.trans e; exact noted_of j1 fun t ht => hn (by simp [ht])
            | update e1 e2 e3 e4 =>
              cases hc'.symm.trans e1; cases (j1.unique e2).2; cases ho.symm.trans e3
              rcases e4 with ⟨-, e4⟩ | ⟨e4, -⟩
              · cases h2.symm.trans e4; exact noted_of j2 fun t ht => hn (by simp [ht])
              · rw [hi] at e4; cases e4
            | refresh _ _ _ e4 e5 => cases hi.symm.trans e4; exact absurd e5 ha
        · rename_i u s1 ex1 r s2 ex2 _
          have hn := scripted_notes h
          unfold refreshScripts at h3
          split at h3
          · obtain ⟨ts', h8, h3⟩ := map_ok h3
            subst h3
            simp only [List.mapM_cons, List.mapM_nil, bind_ok_iff] at h4
            obtain ⟨_, h5, _, ⟨_, h9, _, h10, h6⟩, h7⟩ := h4
            cases h10; cases h6; cases h7
            obtain ⟨cs2, j2⟩ := Script.read_jobs h5
            obtain ⟨cs3, j3⟩ := Script.read_jobs h9
            intro path before ts hs
            cases hs with
            | create e => cases hc'.symm.trans e; exact noted_of j1 fun t ht => hn (by simp [ht])
            | update e1 e2 e3 e4 =>
              cases hc'.symm.trans e1; cases (j1.unique e2).2; cases ho.symm.trans e3
              rcases e4 with ⟨-, e4⟩ | ⟨e4, -⟩
              · cases h2.symm.trans e4; exact noted_of j2 fun t ht => hn (by simp [ht])
              · rw [hi] at e4; cases e4
            | refresh e1 e2 e3 _ _ e6 =>
              cases hc'.symm.trans e1; cases (j1.unique e2).2; cases ho.symm.trans e3; cases h8.symm.trans e6
              exact noted_of j3 fun t ht => hn (by simp [ht])
          · cases h3
            simp only [List.mapM_cons, List.mapM_nil, bind_ok_iff] at h4
            obtain ⟨_, -, _, h6, h7⟩ := h4
            cases h6; cases h7
        · cases h

theorem keptStep_noted {desk : String → Desk} {D : GoogleSql.Tree.Decls} {moved : List String} {x : Mentioned} {tables : List Schema.Table} {start : Start}
    {texts fading : List String} {cs s} {d : Done} {cols ex} (hi : x.node.incremental = none) (hc : creationOf x.node = .ok texts)
    (hj : Jobs (desk "create") 0 (.start x.node.name none start.there) texts cs s)
    (h : keptStep sha desk D moved tables x start texts fading = .ok (.done d cols ex)) : AllNoted desk start.there x.node d.notes := by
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
            · have hn := scripted_notes h
              obtain ⟨cs1, j1⟩ := Script.read_jobs h1
              obtain ⟨cs2, j2⟩ := Script.read_jobs h2
              refine ⟨⟨⟨_, _, .create hc⟩, fun h => by rw [hi] at h; cases h⟩, ?_⟩
              intro path before ts hs
              cases hs with
              | create e => cases hc.symm.trans e; exact noted_of j1 fun t ht => hn (by simp [ht])
              | update e1 e2 e3 e4 =>
                cases hc.symm.trans e1
                cases (Jobs.unique j1 e2).2; cases ho.symm.trans e3
                rcases e4 with ⟨e4, -⟩ | ⟨-, -, -, rfl⟩
                · rw [hi] at e4; cases e4
                · exact noted_of j2 fun t ht => hn (by simp [ht])
              | refresh _ _ _ e4 => rw [hi] at e4; cases e4
      · cases h

theorem operationStep_noted {desk : String → Desk} {D : GoogleSql.Tree.Decls} {moved : List String} {a : Around} {x : Mentioned} {tables : List Schema.Table} {start : Start}
    {texts : List String} {d : Done} {cols ex} (hi : x.node.incremental = none) (hc : creationOf x.node = .ok texts)
    (h : operationStep sha desk D moved a tables x start texts = .ok (.done d cols ex)) : AllNoted desk start.there x.node d.notes := by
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
      · split at h
        · split at h
          · split at h
            · cases h
            · exact keptStep_noted hi hc hj h
          · cases h
        · rename_i hk
          split at h
          · exact absurd h stopReasons_ne
          · split at h
            · cases h
            · obtain ⟨_, -, h⟩ := bind_ok h
              exact allNoted_once hi hc hj (.inl (by simpa using hk)) (operated_notes h)

theorem viewStep_noted {desk : String → Desk} {D : GoogleSql.Tree.Decls} {moved : List String} {x : Mentioned} {tables : List Schema.Table} {start : Start}
    {d : Done} {cols ex} (hi : x.node.incremental = none) (hv : x.node.kind.computed = true)
    (h : viewStep sha desk D moved tables x start = .ok (.done d cols ex)) : AllNoted desk start.there x.node d.notes := by
  unfold viewStep at h
  obtain ⟨texts, hc, h⟩ := bind_ok h
  obtain ⟨a, h1, h⟩ := bind_ok h
  split at h
  · cases h
  · obtain ⟨cs, hj⟩ := Script.read_jobs h1
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · obtain ⟨_, -, h⟩ := bind_ok h
          refine allNoted_once hi (by unfold creationOf; rw [ite_eq_left (by rw [hi, hv]; rfl)]; exact hc) hj (.inr fun e => by rw [e] at hv; cases hv) ?_
          split at h
          · obtain ⟨_, -, h⟩ := bind_ok h
            split at h
            · cases h
            · exact scripted_notes h
          · exact scripted_notes h
        · cases h

theorem scriptStep_noted {ds : Descriptors} {rs : List Response} {cs : List ContractDecl} {a : Around} {D : GoogleSql.Tree.Decls} {moved : List String} {tables : List Schema.Table}
    {x : Mentioned} {d : Done} {cols ex} (h : scriptStep sha ds rs cs a D moved tables x = .ok (.done d cols ex)) :
    AllNoted (deskOf ds rs cs D.env tables x.node) (besideTables x.node tables) x.node d.notes := by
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
      exact operationStep_noted hi (by unfold creationOf; rw [hi, hv]; exact hc) h
    · rename_i hk
      split at h
      · rename_i hv
        exact viewStep_noted hi hv h
      · rename_i hv
        obtain ⟨a, h1, h⟩ := bind_ok h
        split at h
        · cases h
        · obtain ⟨_, -, h⟩ := bind_ok h
          obtain ⟨cs, hj⟩ := Script.read_jobs h1
          exact allNoted_once hi (by unfold creationOf; rw [hi, Bool.eq_false_iff.2 hv]; exact hc) hj (.inr (by simpa using hk)) (scripted_notes h)

/-! ## The whole run -/

/-- 意味: 読み終えたノード `d` が、`x` を読んだもので、ほかの SQL も送るノードなら、そのどの文の記録も持つこと。 -/
def Carried (ds : Descriptors) (rs : List Response) (cs : List ContractDecl) (env : GoogleSql.Tree.Env) (x : Mentioned) (d : Done) : Prop :=
  d.raw = x.node ∧ (queryOnly x.node = false → ∃ tables, AllNoted (deskOf ds rs cs env tables x.node) (besideTables x.node tables) x.node d.notes)

theorem nodeStep_noted {ds : Descriptors} {rs : List Response} {f : Fixed} {g : Dependency.Graph} {p p' : Progress} {x : Mentioned}
    (h : nodeStep sha ds rs f g p x = .ok p') :
    p'.decls.env = p.decls.env ∧ (p'.done = p.done ∨ ∃ d, p'.done = p.done ++ [d] ∧ d.raw = x.node ∧ Carried ds rs f.contracts p.decls.env x d) := by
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
      rw [hq] at hl
      have e := (queryStep_done hq hl).1
      exact ⟨d, hd, e, e, fun hq' => by rw [hq] at hq'; cases hq'⟩
    | false =>
      rw [hq] at hl
      have e := (scriptStep_done hq hl).1
      exact ⟨d, hd, e, e, fun _ => ⟨_, scriptStep_noted hl⟩⟩

theorem atReading_notes (d : Done) : d.atReading.notes = d.notes := by
  unfold Done.atReading; split <;> rfl

theorem settled_notes {t : String} {ds : List Done} {e : Done} (h : e ∈ settled t ds) : ∃ d ∈ ds, e.raw = d.raw ∧ e.notes = d.notes := by
  unfold settled at h
  split at h
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
    refine ⟨d, hd, ?_⟩
    split
    · exact ⟨d.atReading_facts.1, atReading_notes d⟩
    · exact ⟨rfl, rfl⟩
  · exact ⟨e, h, rfl, rfl⟩

theorem run_noted {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : run sha i = .ok (format, toFile, d)) :
    ∃ f ds, FixedFacts sha i f ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧
      ∀ n ∈ d.nodes, ∃ raw sql, (raw, sql) ∈ f.static.sqls ∧ raw.name = n.name ∧ (queryOnly raw = false →
        ∃ tables notes, AllNoted (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env tables raw) (besideTables raw tables) raw notes ∧
          ∀ t ∈ notes, GoogleSql.Tree.toConfirm t = true → (n.name, t) ∈ d.statementPremises) := by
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
                  · rename_i cs _
                    split at hfin
                    · cases hfin
                    · split at hfin
                      · cases hfin
                      · dsimp only at hfin
                        split at hfin
                        case isFalse => cases hfin
                        obtain ⟨_, _, rfl, -⟩ := separated_facts hfin
                        obtain ⟨hm, -, -⟩ := prepared_ok hprep
                        obtain ⟨added, hd, -, hN⟩ := rounds_of (P := fun env x d => Carried ds i.responses f.contracts env x d) (I := fun _ => True)
                          (fun _ _ => trivial) (fun _ h => nodeStep_noted h) _ _ _ trivial hfold
                        have hd : p0.done = added := by simpa using hd
                        refine ⟨f, ds, fixed_facts hf, hds, fun n hn => ?_⟩
                        simp only [assembled] at hn
                        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hn
                        simp only [List.length_zipWith] at hk
                        rw [List.getElem_zipWith]
                        have hk : k < (p0.settled f.static.tr.name).done.length := by omega
                        have he := List.getElem_mem hk
                        generalize (p0.settled f.static.tr.name).done[k] = e at he
                        obtain ⟨d, hd', e1, e2⟩ := settled_notes he
                        obtain ⟨x, hx, e3, hc⟩ := hN d (hd ▸ hd')
                        refine ⟨x.node, x.sql, hm ▸ List.mem_map.2 ⟨x, hx, rfl⟩, (congrArg RawNode.name (e1.trans e3)).symm, fun hq => ?_⟩
                        obtain ⟨tables, hc⟩ := hc hq
                        exact ⟨tables, d.notes, hc, fun t ht hp => assembled_passed (sha := sha) (i := i) (f := f) (cs := cs) he hp (e2 ▸ ht)⟩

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
        ∃ tables, Sending (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) (besideTables raw tables) raw ∧
          ∀ path before texts, Sent (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) (besideTables raw tables) raw path before texts →
          (∃ commands s, Jobs (deskOf ds i.responses cs (d.treeDecls cs).env tables raw path) 0 before texts commands s) ∧
            ∀ z, JobIn (deskOf ds i.responses cs (d.treeDecls cs).env tables raw path) 0 before texts z →
              ∀ t ∈ z.does.2.notes, GoogleSql.Tree.toConfirm t = true → (n.name, t) ∈ d.statementPremises) := by
  obtain ⟨f, ds, hf, hds, hn⟩ := run_noted (step_done h)
  refine ⟨_, ds, _, hf.report, hds, hf.contracts, fun n hn' => ?_⟩
  obtain ⟨raw, sql, hm, he, hq⟩ := hn n hn'
  refine ⟨raw, (hf.nodes (raw, sql) hm).1, he, fun h => ?_⟩
  obtain ⟨tables, notes, h1, h2⟩ := hq h
  exact ⟨tables, h1.1, fun path before texts hs => ⟨(h1.2 path before texts hs).1, fun z hz t ht hp => h2 t ((h1.2 path before texts hs).2 z hz t ht) hp⟩⟩

theorem ItemIn.does {t : Desk} {j k : Nat} {s : Scope} {its z} (h : ItemIn t j k s its z) : z.item.read t.env z.before z.answer = .ok z.does := by
  induction h with
  | here _ _ h => exact h
  | later _ _ _ _ ih => exact ih

theorem JobIn.does {t : Desk} {j : Nat} {s : Scope} {texts z} (h : JobIn t j s texts z) : z.item.read t.env z.before z.answer = .ok z.does := by
  induction h with
  | here _ _ _ h => exact h.does
  | later _ _ _ _ _ ih => exact ih

/-- 意味: 文 `z` が、黙って読み飛ばされていないこと。`told` は、伝えてある文。

* 読んだ文（`statement`）では、その文か、その一部を読み飛ばすことについての前提（`RawStmt.passedNotes`）が、すべて伝えてある。実行する文を何も残さないなら、関数の定義であるか、
  その文が言うことと対象を挙げる前提（`RawStmt.silentNotes`）が 1 つ以上あり、すべて伝えてある
* 読まなかった部分、トランザクションの始まりと終わりについての文が、伝えてある
* 手続きの作成など、確認することだけを残す文（`noted`）の前提が、伝えてある -/
def Spoken (env : GoogleSql.Tree.Env) (z : ReadItem) (told : String → Prop) : Prop :=
  (z.item.kind = .passed true → told GoogleSql.Tree.skippedNote) ∧ (∀ b, z.item.kind = .transaction b → told GoogleSql.Tree.transactionNote) ∧
    (∀ n, z.item.kind = .noted n → GoogleSql.Tree.toConfirm n = true → told n) ∧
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
        ∃ tables, Sending (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) (besideTables raw tables) raw ∧
          ∀ path before texts, Sent (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) (besideTables raw tables) raw path before texts →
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
  refine ⟨fun hk => told _ (GoogleSql.Tree.item_unread hr hk) ?_, fun b hk => told _ (GoogleSql.Tree.item_transaction hr hk) ?_,
    fun n hk => told n (GoogleSql.Tree.item_note hr hk), fun ddl hk => ?_⟩
  · unfold GoogleSql.Tree.toConfirm; rw [GoogleSql.Tree.skippedNote_isPassed, Bool.true_or]
  · exact GoogleSql.Tree.transaction_toConfirm
  · obtain ⟨st, joined, e, h1, h2⟩ := GoogleSql.Tree.item_silent hr hk
    have sure := GoogleSql.Tree.silentNotes_toConfirm (s := z.before) (place := z.item.place) (st := st)
    exact ⟨st, joined, e, fun t ht => told t (h1 t ht) (sure t (List.mem_append_right _ ht)),
      fun h0 => (h2 h0).imp id fun ⟨a, b⟩ => ⟨a, fun t ht => told t (b t ht) (sure t ht)⟩⟩

end Flowtract.Translate
