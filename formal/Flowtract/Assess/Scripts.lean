import Flowtract.Translate
import Flowtract.GoogleSql.Tree.Extend

/-!
# Flowtract.Assess.Scripts — a script that was read is read the same in every pipeline that contains it

`Translate.scriptStep` reads the statements of a node from the answers of the analyzer. If it ends with a node that is done, it ends
with the same node when there are more answers and more declarations (`scriptStep_keeps`). A step that still waits for answers, or that
refuses, says nothing of the kind: with more answers it goes on.
-/

namespace Flowtract.Assess

open Flowtract.Proto (Descriptors)
open Flowtract.GoogleSql (Keeps)
open Flowtract.GoogleSql.Tree (Decls Node Scope Stage)
open Flowtract.Translate

variable {sha : ByteArray → String} {ds : Descriptors}

/-- 意味: `rs` にある答えは、どれも、`rs'` から同じ名前で同じ答えとして引ける。 -/
def More (rs rs' : List Response) : Prop := ∀ id r, rs.find? (·.id == id) = some r → rs'.find? (·.id == id) = some r

theorem answerOf_more {rs rs' : List Response} (h : More rs rs') {node : String} {r : Translate.Request} {say : String → String} {a : Proto.Msg × ByteArray}
    (ha : answerOf ds rs node r say = .ok (some a)) : answerOf ds rs' node r say = .ok (some a) := by
  unfold answerOf at ha ⊢
  cases hf : rs.find? (·.id == r.id) with
  | none => rw [hf] at ha; cases ha
  | some resp => rw [hf] at ha; rw [h _ _ hf]; exact ha

/-! ## The jobs -/

theorem items_more {t : Desk} {rs' : List Response} (h : More t.responses rs') {j : Nat} :
    ∀ {its : List GoogleSql.Tree.Script.Item} {k : Nat} {s : Scope} {needed : List Translate.Request} {cs s' ex},
    t.items j k s its needed = .ok (.read cs s' ex) → Desk.items { t with responses := rs' } j k s its needed = .ok (.read cs s' ex)
  | [], k, s, needed, cs, s', ex, he => by simpa only [Desk.items] using he
  | it :: its, k, s, needed, cs, s', ex, he => by
    simp only [Desk.items] at he ⊢
    obtain ⟨r, h1, he⟩ := bind_ok he
    obtain ⟨a, h2, he⟩ := bind_ok he
    split at he
    · split at he
      · cases he
      · have := (Desk.items_ok he).1; simp at this
    · refine bind_ok_iff.2 ⟨r, h1, bind_ok_iff.2 ⟨_, Desk.answer_ok.2 (answerOf_more h (Desk.answer_ok.1 h2)), ?_⟩⟩
      split at he
      · exact absurd he stopReasons_ne
      · rename_i h3
        obtain ⟨b, h4, he⟩ := bind_ok he
        have h3 : Desk.reads { t with responses := rs' } s it _ = _ := h3
        simp only [h3]
        split at he
        · cases he
        · cases he
          exact bind_ok_iff.2 ⟨_, items_more h h4, rfl⟩

theorem jobs_more {t : Desk} {rs' : List Response} (h : More t.responses rs') :
    ∀ {texts : List String} {j : Nat} {s : Scope} {cs s' ex},
    t.jobs j s texts = .ok (.read cs s' ex) → Desk.jobs { t with responses := rs' } j s texts = .ok (.read cs s' ex)
  | [], j, s, cs, s', ex, he => by simpa only [Desk.jobs] using he
  | text :: texts, j, s, cs, s', ex, he => by
    simp only [Desk.jobs] at he ⊢
    obtain ⟨r, h1, he⟩ := bind_ok he
    obtain ⟨a, h2, he⟩ := bind_ok he
    split at he
    · cases he
    · refine bind_ok_iff.2 ⟨r, h1, bind_ok_iff.2 ⟨_, answerOf_more h h2, ?_⟩⟩
      split at he
      · exact absurd he stopReasons_ne
      · rename_i h3
        obtain ⟨b, h4, he⟩ := bind_ok he
        have h3 : GoogleSql.Tree.Script.items (Desk.served { t with responses := rs' }) (Desk.joined { t with responses := rs' } j) text _ = _ := h3
        simp only [h3]
        split at he
        · cases he
        · obtain ⟨c, h5, he⟩ := bind_ok he
          split at he
          · cases he
          · cases he
            exact bind_ok_iff.2 ⟨_, items_more h h4, bind_ok_iff.2 ⟨_, jobs_more h h5, rfl⟩⟩

/-- 意味: `desk'` は、`desk` と、渡された答えだけが違い、`desk` の答えはすべて持つ。 -/
structure Desks (desk desk' : String → Desk) (rs' : List Response) : Prop where
  same : ∀ p, desk' p = { desk p with responses := rs' }
  more : ∀ p, More (desk p).responses rs'

variable {desk desk' : String → Desk} {rs' : List Response}

/-- 補助定理: 途中で読む列の確認は、答えが増えても変わらない。 -/
theorem readsSame_more {w : Script} {t : Desk} {s : GoogleSql.Tree.Scope} (h : More t.responses rs') (he : w.readsSame t s = true) :
    w.readsSame { t with responses := rs' } s = true := by
  unfold Script.readsSame at he ⊢
  cases hk : w.asked with
  | none => rfl
  | some k =>
    rw [hk] at he
    simp only [Option.all_some] at he ⊢
    split at he
    · rename_i hj
      rw [jobs_more h hj]
      exact he
    · cases he

/-- 補助定理: 複製の元の列の確認は、答えが増えても変わらない。 -/
theorem copiesColumns_more {w : Script} {t : Desk} (h : More t.responses rs') (he : w.copiesColumns t = true) :
    w.copiesColumns { t with responses := rs' } = true := by
  unfold Script.copiesColumns at he ⊢
  cases hs : w.source with
  | none => rfl
  | some source =>
    rw [hs] at he
    simp only [Option.all_some] at he ⊢
    split at he
    · rename_i hj
      rw [jobs_more h hj]
      exact he
    · cases he

/-- 補助定理: 複製の代わりの文の形の確認は、答えが増えても変わらない。 -/
theorem copiesForm_more {w : Script} {t : Desk} (h : More t.responses rs') (he : w.copiesForm t = true) :
    w.copiesForm { t with responses := rs' } = true := by
  unfold Script.copiesForm at he ⊢
  cases hs : w.source with
  | none => rfl
  | some source =>
    rw [hs] at he
    simp only [Option.all_some] at he ⊢
    split at he
    · rename_i hj
      rw [jobs_more h hj]
      split at he
      · rename_i hj'
        simp only [jobs_more h hj']
        exact he
      · cases he
    · cases he

theorem copiesAlike_more {w : Script} {t : Desk} (h : More t.responses rs') (he : w.copiesAlike t = true) :
    w.copiesAlike { t with responses := rs' } = true :=
  let ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 he
  Bool.and_eq_true_iff.2 ⟨copiesColumns_more h h1, copiesForm_more h h2⟩

theorem entries_more {t : Desk} (h : More t.responses rs') {j : Nat} : ∀ {its : List GoogleSql.Tree.Script.Item} {k : Nat} {s : Scope} {y},
    t.entries j k s its = some y → Desk.entries { t with responses := rs' } j k s its = some y
  | [], _, _, _, he => he
  | it :: its, k, s, y, he => by
    have hs : Desk.statement { t with responses := rs' } j k s it = t.statement j k s it := rfl
    have hr : ∀ m, Desk.reads { t with responses := rs' } s it m = t.reads s it m := fun _ => rfl
    have hv : ∀ m, Desk.view { t with responses := rs' } it m = t.view it m := fun _ => rfl
    unfold Desk.entries at he ⊢
    rw [hs]
    split at he
    · cases he
    · rename_i r _
      dsimp only
      split at he
      · rename_i m b hm
        rw [answerOf_more h hm]
        dsimp only
        rw [hr, hv]
        split at he
        · split at he
          · obtain ⟨y', h1, rfl⟩ := Option.map_eq_some_iff.1 he
            rw [entries_more h h1]; rfl
          · cases he
        · cases he
      · cases he

theorem readJobs_more {t : Desk} (h : More t.responses rs') : ∀ {texts : List String} {j : Nat} {s : Scope} {js},
    t.readJobs j s texts = some js → Desk.readJobs { t with responses := rs' } j s texts = some js
  | [], _, _, _, he => he
  | text :: texts, j, s, js, he => by
    have hp : Desk.parse { t with responses := rs' } j text = t.parse j text := rfl
    have hg : Desk.served { t with responses := rs' } = t.served := rfl
    have hd : Desk.joined { t with responses := rs' } j = t.joined j := rfl
    unfold Desk.readJobs at he ⊢
    rw [hp]
    split at he
    · cases he
    · dsimp only
      split at he
      · rename_i m b hm
        rw [answerOf_more h hm]
        dsimp only
        rw [hg, hd]
        split at he
        · cases he
        · dsimp only at he ⊢
          split at he
          · cases he
          · rename_i h1
            obtain ⟨js', h2, rfl⟩ := Option.map_eq_some_iff.1 he
            rw [entries_more h h1]
            dsimp only
            rw [readJobs_more h h2]; rfl
      · cases he

/-- 補助定理: 分岐のために書いた文の検査は、答えが増えても変わらない。 -/
theorem follows_more {t : Desk} (h : More t.responses rs') {before : Scope} {texts : List String} {cs s'} (hj : Jobs t 0 before texts cs s') (he : t.follows before texts = true) :
    Desk.follows { t with responses := rs' } before texts = true := by
  obtain ⟨_, hw⟩ := hj.written
  obtain ⟨_, _, h1, -⟩ := hw.readJobs
  rw [Desk.follows_of (readJobs_more h h1)]
  rwa [Desk.follows_of h1] at he

theorem read_more {w : Script} {z} (he : w.read desk sha = .ok (.inr z)) (h : Desks desk desk' rs') : w.read desk' sha = .ok (.inr z) := by
  unfold Script.read at he ⊢
  rw [h.same]
  obtain ⟨a, h1, he⟩ := bind_ok he
  split at he
  · cases he
  · split at he
    · cases he
    rename_i hf
    split at he
    · cases he
    · rename_i hr
      split at he
      · cases he
      · rename_i hy
        refine bind_ok_iff.2 ⟨_, jobs_more (h.more _) h1, ?_⟩
        have h4 := follows_more (h.more _) (Desk.jobs_ok h1) (by simpa using hf)
        have h2 := readsSame_more (h.more _) (by simpa using hr)
        have h3 := copiesAlike_more (h.more _) (by simpa using hy)
        simp only [h2, h3, h4, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact he

theorem mapM_more {α β γ : Type} {f g : α → M (β ⊕ γ)} (h : ∀ a y, f a = .ok (.inr y) → g a = .ok (.inr y)) : ∀ {l : List α} {read}, l.mapM f = .ok read →
    (∀ z ∈ read, ∃ y, z = .inr y) → l.mapM g = .ok read
  | [], _, he, _ => by simpa only [List.mapM_nil] using he
  | a :: l, read, he, hz => by
    rw [List.mapM_cons] at he ⊢
    obtain ⟨b, h1, he⟩ := bind_ok he
    obtain ⟨bs, h2, he⟩ := bind_ok he
    cases he
    obtain ⟨y, rfl⟩ := hz b List.mem_cons_self
    exact bind_ok_iff.2 ⟨_, h _ _ h1, bind_ok_iff.2 ⟨_, mapM_more h h2 fun z hm => hz z (List.mem_cons_of_mem _ hm), rfl⟩⟩

-- a script is not unfolded here: its messages are long texts
theorem reads_more (h : Desks desk desk' rs') {ws : List Script} {read} (he : ws.mapM (·.read desk sha) = .ok read)
    (hz : ∀ z ∈ read, ∃ y, z = .inr y) : ws.mapM (·.read desk' sha) = .ok read :=
  mapM_more (fun _ _ h1 => read_more h1 h) he hz

/-! ## The conversion of the statements -/

theorem convertedAll_within {node : String} : ∀ (ns : List Node) {D D' : Decls}, D.Within D' → Keeps (convertedAll node D ns) (convertedAll node D' ns)
  | [], _, _, _ => by simp only [convertedAll]; exact .refl _
  | x :: xs, D, D', h => by
    intro y hy
    simp only [convertedAll] at hy ⊢
    split at hy
    · exact absurd hy stopReasons_ne
    · rename_i cols _ hq
      simp only [GoogleSql.Tree.Stmt.conv_within h _ _ hq]
      split at hy
      · cases hy
      · rename_i hr
        simp only [convertedAll_within xs (h.add x.name (cols.map (·.1)) (cols.map (·.2))) _ hr]
        exact hy

/-- 意味: 実行の種類ごとの文の並びを、2 通りの宣言と組にしたもの。 -/
abbrev Paired := List (Decls × Decls × List Node)

def Paired.first (ps : Paired) : List (Decls × List Node) := ps.map fun p => (p.1, p.2.2)
def Paired.second (ps : Paired) : List (Decls × List Node) := ps.map fun p => (p.2.1, p.2.2)

theorem parts_within {node : String} : ∀ (ps : Paired), (∀ p ∈ ps, p.1.Within p.2.1) →
    Keeps (ps.first.mapM fun part => convertedAll node part.1 part.2) (ps.second.mapM fun part => convertedAll node part.1 part.2)
  | [], _ => by simp only [Paired.first, Paired.second, List.map_nil]; exact .refl _
  | p :: ps, h => by
    have ih := parts_within (node := node) ps fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [Paired.first, Paired.second, List.map_cons, List.mapM_cons] at ih ⊢
    exact .bind (convertedAll_within _ (h p List.mem_cons_self)) fun _ => .bind ih fun _ => .refl _

/-- 意味: `tables` のどのテーブルについても、実行の前の状態があるかどうかの答えが同じである。 -/
def SameMoved (tables : List Schema.Table) (moved moved' : List String) : Prop :=
  ∀ t ∈ tables.map (·.table), moved.contains t = moved'.contains t

variable {tables : List Schema.Table} {moved moved' : List String}

theorem startNames_congr (hm : SameMoved tables moved moved') :
    startNames moved (tables.map (·.table)) = startNames moved' (tables.map (·.table)) := by
  unfold startNames
  rw [show (tables.map (·.table)).filter moved.contains = (tables.map (·.table)).filter moved'.contains from List.filter_congr hm]

theorem startOf_congr (hm : SameMoved tables moved moved') (n : Adapter.RawNode) : startOf n moved tables = startOf n moved' tables := by
  unfold startOf
  rw [startNames_congr hm, show (tables.map (·.table)).filter moved.contains = (tables.map (·.table)).filter moved'.contains from List.filter_congr hm]

theorem scripted_within {x : Mentioned} {source : Stage} {notes : List String} {ex : List Exchange} {plain : Option GoogleSql.Core.Rel} {fading : List String} {scopes : List GoogleSql.Tree.Scope} (ps : Paired)
    (hp : ∀ p ∈ ps, p.1.Within p.2.1) (hm : SameMoved tables moved moved') :
    Keeps (scripted sha moved tables x source ps.first notes ex plain fading scopes) (scripted sha moved' tables x source ps.second notes ex plain fading scopes) := by
  have hf : ps.first.flatMap (·.2) = ps.second.flatMap (·.2) := by
    simp only [Paired.first, Paired.second, List.flatMap_map]
  have hd : ∀ read past : List String, ((tables.map (·.table)).filter fun d => read.contains (now moved d) || past.contains d) =
      (tables.map (·.table)).filter fun d => read.contains (now moved' d) || past.contains d := fun read past =>
    List.filter_congr fun t ht => by
      show (read.contains (now moved t) || past.contains t) = (read.contains (now moved' t) || past.contains t)
      unfold now
      rw [hm t ht]
  unfold scripted
  refine .bind (parts_within ps hp) fun conv => ?_
  dsimp only
  rw [hf]
  simp only [hd]
  exact .refl _

/-! ## The step -/

theorem first_read {w : Script} {ws : List Script} {a l} (h : (w :: ws).mapM (·.read desk sha) = .ok (a :: l)) : w.read desk sha = .ok a := by
  rw [List.mapM_cons] at h
  obtain ⟨_, h1, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  cases h
  exact h1


/-- 意味: 途中のテーブルの名前のうち、プロジェクトのテーブルが使っているか、ワイルドカードテーブルが合うもの。 -/
def clash (names : List String) (n : Adapter.RawNode) : Option String :=
  n.helpers.find? fun x => names.any fun s => s == x || Schema.Table.covers { table := s, columns := [] } x

/-- 意味: ノードの SQL が途中のテーブルの名前を使っていないことは、プロジェクトによらない。だから、別のプロジェクトのテーブルの名前についてだけ確かめればよい。 -/
theorem namesFree_of {names names' columns : List String} {n : Adapter.RawNode} {u : Unit} (h : namesFree names columns n = .ok u)
    (hn : clash names' n = none) : namesFree names' columns n = .ok () := by
  unfold clash at hn
  unfold namesFree at h ⊢
  split at h
  · cases h
  · split at h
    · cases h
    · simp only [hn]
      exact h

theorem parts_more {t : Desk} {rs' : List Response} {n : Adapter.RawNode} {there : GoogleSql.Tree.Surroundings} {path : Adapter.RunPath} {texts : List String} {b : Bool} {cs s ex}
    (hr : More t.responses rs') (h : t.parts n there path texts = .ok b) (hj : t.jobs 0 (.start n.name none there) texts = .ok (.read cs s ex)) :
    Desk.parts { t with responses := rs' } n there path texts = .ok b := by
  unfold Desk.parts at h ⊢
  split at h
  · rename_i ho; rw [ite_eq_left ho]; exact h
  · rename_i ho
    rw [ite_eq_right ho, jobs_more hr hj]
    rwa [hj] at h

theorem parts_true_more {t : Desk} {rs' : List Response} {n : Adapter.RawNode} {there : GoogleSql.Tree.Surroundings} {path : Adapter.RunPath} {texts : List String}
    (hr : More t.responses rs') (h : t.parts n there path texts = .ok true) : Desk.parts { t with responses := rs' } n there path texts = .ok true := by
  have h0 := h
  unfold Desk.parts at h0
  split at h0
  · cases h0
  · obtain ⟨a, h1, h2⟩ := bind_ok h0
    split at h2
    · cases h2
    · exact parts_more hr h h1

theorem refreshScripts_more {n : Adapter.RawNode} {start : Start} {own : GoogleSql.Tree.ScopeTable} {creation columns : List String} {inc : Adapter.RawIncremental}
    {l : List Script} {read} (hk : Desks desk desk' rs') (h : refreshScripts desk n start own creation columns inc = .ok l) (he : l.mapM (·.read desk sha) = .ok read)
    (hz : ∀ z ∈ read, ∃ y, z = .inr y) : refreshScripts desk' n start own creation columns inc = .ok l := by
  unfold refreshScripts at h ⊢
  split at h
  · rename_i hf
    rw [ite_eq_left hf]
    obtain ⟨ts, h1, h⟩ := bind_ok h
    obtain ⟨b, h2, h⟩ := bind_ok h
    refine bind_ok_iff.2 ⟨ts, h1, bind_ok_iff.2 ⟨b, ?_, h⟩⟩
    rw [hk.same]
    cases b with
    | true => exact parts_true_more (hk.more _) h2
    | false =>
      cases h
      rw [List.mapM_cons] at he
      obtain ⟨z, h3, he⟩ := bind_ok he
      obtain ⟨_, _, he⟩ := bind_ok he
      cases he
      obtain ⟨⟨_, _, _⟩, rfl⟩ := hz z List.mem_cons_self
      obtain ⟨_, _, h4⟩ := Script.read_same h3
      exact parts_more (hk.more _) h2 h4
  · rename_i hf
    rw [ite_eq_right hf]; exact h

section
variable {D D' : Decls} {x : Mentioned} {start : Start} {d : Done} {cols : List (String × GoogleSql.Core.SqlType)} {ex : List Exchange}

theorem updateStep_keeps {creation : List String} {inc : Adapter.RawIncremental}
    (h : updateStep sha desk D moved x start creation inc = .ok (.done d cols ex)) (ht : (desk "").tables = tables)
    (hk : Desks desk desk' rs') (hw : D.Within D') (hm : SameMoved tables moved moved') :
    updateStep sha desk' D' moved' x start creation inc = .ok (.done d cols ex) := by
  have ht' : (desk' "").tables = tables := by rw [hk.same]; exact ht
  unfold updateStep at h ⊢
  dsimp only at h ⊢
  rw [ht] at h
  rw [ht']
  obtain ⟨a, h1, h⟩ := bind_ok h
  split at h
  · cases h
  · refine bind_ok_iff.2 ⟨_, read_more h1 hk, ?_⟩
    split at h
    · cases h
    · rename_i own ho
      simp only [ho]
      split at h
      · cases h
      rename_i hmade
      rw [ite_eq_right hmade]
      obtain ⟨texts, h2, h⟩ := bind_ok h
      obtain ⟨refresh, h3, h⟩ := bind_ok h
      obtain ⟨read, h4, h⟩ := bind_ok h
      obtain ⟨_, h5, h⟩ := bind_ok h
      have more : (∀ z ∈ read, ∃ y, z = .inr y) → refreshScripts desk' x.node start own creation (own.cols.map (·.1)) inc = .ok refresh := fun hz => by
        rw [List.mapM_cons] at h4
        obtain ⟨_, _, h4⟩ := bind_ok h4
        obtain ⟨_, h6, h4⟩ := bind_ok h4
        cases h4
        exact refreshScripts_more hk h3 h6 fun z hm => hz z (List.mem_cons_of_mem _ hm)
      refine bind_ok_iff.2 ⟨texts, h2, ?_⟩
      have hs := hw.add x.node.name (own.cols.map (·.1)) (own.cols.filterMap (·.2.sql?))
      split at h
      · cases h
      · rename_i hn
        split at h
        · refine bind_ok_iff.2 ⟨refresh, more (by simp), bind_ok_iff.2 ⟨_, reads_more hk h4 (by simp), ?_⟩⟩
          dsimp only
          refine bind_ok_iff.2 ⟨_, h5, ?_⟩
          rw [ite_eq_right hn]
          exact scripted_within [(D, D', _), (_, _, _)] (by
            intro p hp
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            · exact hw
            · exact hs) hm _ h
        · refine bind_ok_iff.2 ⟨refresh, more (by simp), bind_ok_iff.2 ⟨_, reads_more hk h4 (by simp), ?_⟩⟩
          dsimp only
          refine bind_ok_iff.2 ⟨_, h5, ?_⟩
          rw [ite_eq_right hn]
          exact scripted_within [(D, D', _), (_, _, _), (D, D', _)] (by
            intro p hp
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl
            · exact hw
            · exact hs
            · exact hw) hm _ h
        · split at h
          · cases h
          rename_i hl
          refine bind_ok_iff.2 ⟨refresh, more (by simp), bind_ok_iff.2 ⟨_, reads_more hk h4 (by simp), ?_⟩⟩
          dsimp only
          refine bind_ok_iff.2 ⟨_, h5, ?_⟩
          rw [ite_eq_right hn, ite_eq_right hl]
          exact scripted_within [(D, D', _), (_, _, _), (D, D', _), (_, _, _)] (by
            intro p hp
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl
            · exact hw
            · exact hs
            · exact hw
            · exact hs) hm _ h
        · cases h

theorem keptStep_keeps {texts fading : List String} (h : keptStep sha desk D moved tables x start texts fading = .ok (.done d cols ex))
    (hk : Desks desk desk' rs') (hw : D.Within D') (hm : SameMoved tables moved moved') :
    keptStep sha desk' D' moved' tables x start texts fading = .ok (.done d cols ex) := by
  unfold keptStep at h ⊢
  dsimp only at h ⊢
  obtain ⟨a, h1, h⟩ := bind_ok h
  split at h
  · cases h
  · refine bind_ok_iff.2 ⟨_, read_more h1 hk, ?_⟩
    split at h
    · cases h
    · rename_i own ho
      simp only [ho]
      split at h
      · rename_i hmade
        rw [ite_eq_left hmade]
        obtain ⟨b, h2, h⟩ := bind_ok h
        split at h
        · cases h
        · refine bind_ok_iff.2 ⟨_, read_more h2 hk, ?_⟩
          dsimp only
          obtain ⟨_, h3, h⟩ := bind_ok h
          refine bind_ok_iff.2 ⟨_, h3, ?_⟩
          split at h
          · cases h
          rename_i h4
          split at h
          · cases h
          rename_i h5
          split at h
          · cases h
          rename_i h6
          rw [ite_eq_right h4, ite_eq_right h5, ite_eq_right h6]
          have hs := hw.add (fadingNode fading x.node).name (own.cols.map (·.1)) (own.cols.filterMap (·.2.sql?))
          exact scripted_within [(D, D', _), (_, _, _)] (by
            intro p hp
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            · exact hw
            · exact hs) hm _ h
      · cases h

theorem one_part (hw : D.Within D') (ns : List Node) : ∀ p ∈ ([(D, D', ns)] : Paired), p.1.Within p.2.1 := by
  intro p hp
  rw [List.mem_singleton] at hp
  subst hp
  exact hw

theorem lastingPlan_keeps {n : Adapter.RawNode} {start : Start} {texts : List String} {q : GoogleSql.Core.Rel}
    (h : lastingPlan sha desk D tables n start texts = .ok (.inr q)) (hk : Desks desk desk' rs') (hw : D.Within D') :
    lastingPlan sha desk' D' tables n start texts = .ok (.inr q) := by
  unfold lastingPlan at h ⊢
  obtain ⟨a, h1, h⟩ := bind_ok h
  split at h
  · cases h
  · rename_i c _ _
    refine bind_ok_iff.2 ⟨_, read_more h1 (rs' := rs') ⟨fun p => by rw [hk.same], hk.more⟩, ?_⟩
    dsimp only
    split at h
    · rename_i hq
      rw [GoogleSql.Tree.Stmt.conv_within hw _ _ hq]
      exact h
    · exact absurd h stopReasons_ne
  · cases h

theorem viewStep_keeps (h : viewStep sha desk D moved tables x start = .ok (.done d cols ex))
    (hk : Desks desk desk' rs') (hw : D.Within D') (hm : SameMoved tables moved moved') :
    viewStep sha desk' D' moved' tables x start = .ok (.done d cols ex) := by
  unfold viewStep at h ⊢
  obtain ⟨texts, h1, h⟩ := bind_ok h
  obtain ⟨a, h2, h⟩ := bind_ok h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hu
      split at h
      · cases h
      · rename_i hf
        split at h
        · refine bind_ok_iff.2 ⟨texts, h1, bind_ok_iff.2 ⟨_, read_more h2 hk, ?_⟩⟩
          simp only
          rw [ite_eq_right hf]
          obtain ⟨_, h3, h⟩ := bind_ok h
          refine bind_ok_iff.2 ⟨_, h3, ?_⟩
          split at h
          · rename_i hl
            rw [ite_eq_left hl]
            obtain ⟨_, h4, h⟩ := bind_ok h
            split at h
            · cases h
            · exact bind_ok_iff.2 ⟨_, lastingPlan_keeps h4 hk hw, scripted_within [(D, D', _)] (one_part hw _) hm _ h⟩
          · rename_i hl
            rw [ite_eq_right hl]
            exact scripted_within [(D, D', _)] (one_part hw _) hm _ h
        · cases h

/-- 題名: 読み終えたスクリプトのノードは、答えと宣言が増えても、同じ結果になる

**A script that was read is read the same with more answers and more declarations.**

意味: スクリプトのノードを読み終えたなら、答えと、見えるテーブルを増やし、プロジェクトのテーブルの名前と、実行の前の状態を持つほかの
ノードを替えても、結果は同じである。条件は、読んだ答えと、宣言されていたテーブルが同じ内容で残ること、依存先のそれぞれが、実行の前の状態を
持つかどうかが同じこと、操作でないこと（書いてよいテーブルが、まわりのノードによる）、途中のテーブルの名前を、新しいプロジェクトのテーブルも使っていないこと。 -/
theorem scriptStep_keeps {rs rs' : List Response} {cs : List ContractDecl} {a a' : Around}
    (h : scriptStep sha ds rs cs a D moved tables x = .ok (.done d cols ex)) (hop : x.node.kind ≠ .operation) (hr : More rs rs') (hw : D.Within D') (he : D'.env = D.env)
    (hn : clash a'.names x.node = none) (hm : SameMoved tables moved moved') :
    scriptStep sha ds rs' cs a' D' moved' tables x = .ok (.done d cols ex) := by
  have hk : Desks (fun path => ⟨ds, rs, tables, cs, D.env, x.node.name, path, jobPlaces x.node path, x.node.creations, authored x.node, x.node.ordering⟩) (fun path => ⟨ds, rs', tables, cs, D.env, x.node.name, path, jobPlaces x.node path, x.node.creations, authored x.node, x.node.ordering⟩) rs' :=
    ⟨fun _ => rfl, fun _ => hr⟩
  unfold scriptStep at h ⊢
  dsimp only at h ⊢
  rw [he, ← startOf_congr hm]
  obtain ⟨_, h0, h⟩ := bind_ok h
  obtain ⟨_, hb, h⟩ := bind_ok h
  obtain ⟨creation, h1, h⟩ := bind_ok h
  refine bind_ok_iff.2 ⟨(), namesFree_of h0 hn, bind_ok_iff.2 ⟨_, hb, bind_ok_iff.2 ⟨creation, h1, ?_⟩⟩⟩
  split at h
  · exact updateStep_keeps h rfl hk hw hm
  · have hop : (x.node.kind == .operation) = false := beq_eq_false_iff_ne.2 hop
    simp only [hop, Bool.false_eq_true, ite_false] at h ⊢
    split at h
    · rename_i hv
      rw [ite_eq_left hv]
      exact viewStep_keeps h hk hw hm
    · rename_i hv
      rw [ite_eq_right hv]
      obtain ⟨split, h4, h⟩ := bind_ok h
      cases split with
      | true => exact bind_ok_iff.2 ⟨_, parts_true_more hr h4, keptStep_keeps h hk hw hm⟩
      | false =>
      obtain ⟨a, h2, h⟩ := bind_ok h
      split at h
      · cases h
      · obtain ⟨_, h3, h⟩ := bind_ok h
        obtain ⟨_, _, h5⟩ := Script.read_same h2
        refine bind_ok_iff.2 ⟨_, parts_more hr h4 h5, ?_⟩
        exact bind_ok_iff.2 ⟨_, read_more h2 hk, bind_ok_iff.2 ⟨_, h3, scripted_within [(D, D', _)] (one_part hw _) hm _ h⟩⟩

end
end Flowtract.Assess
