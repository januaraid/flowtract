import Flowtract.Whole.Slice
import Flowtract.Whole.RunExists

/-!
# Flowtract.Whole.Occurs — there are runs of the kind the claim speaks about

A theorem about every run says nothing if no run satisfies its hypotheses. Here a run is given for every content of the inputs, every clock, every choice of the values that are not determined, and every state of the target before the run: absent, a table with rows, or a view. In it nothing departs from an ordinary run. So the
hypotheses of `one_table_verified` about the artifact's node, the analyzer, the surroundings, the printed premises, the names and the stated assumptions hold together as soon as the inputs fit their declarations, the external processing keeps its contracts, the sizes are within INT64 and the clock stands between 2000 and 2099.

It is not said that the statement succeeds: a run that stops at an error is a run in this sense.
-/

namespace Flowtract.Whole

open GoogleSql.Core (Clock Fns Err Table RunWorld Callee Args)
open Translate (FullTables FullRow ContractDecl)
open Verify (Case Input PrintedPremise printedPremises)

variable {U : Type}

/-- 意味: ツールが名前 `T` に見るもの。`st` は、そこに在るもの。 -/
def objectOf : Option Thing → Object
  | some (.view _) => .view
  | some (.rows ..) => .table
  | _ => .absent

/-- 意味: ツールが、在るもの `st` に見る列。 -/
def columnsOf : Option Thing → Columns
  | some (.rows cs _) => cs
  | _ => []

/-- 意味: `st` が、無いことか、テーブルか、ビューであること。 -/
def Relation : Option Thing → Prop
  | none | some (.rows ..) | some (.view _) => True
  | _ => False

open Classical in
/-- **Every name of the model can be given a moment**, for every record. -/
theorem timed_some (S : Setup U) : ∃ f, { S with speak := f }.Timed Setup.wholly := by
  let f : String → Option String × Nat := fun k =>
    if k = S.target ∧ S.Viewed then (none, S.read)
    else if h : ∃ u, S.Stands (some k) u then (some k, h.choose)
    else if h : ∃ x : Option String × Nat, S.Stands x.1 x.2 then h.choose else (none, 0)
  refine ⟨f, fun k => ?_, fun h => ite_eq_left ⟨rfl, h⟩, fun k h1 h2 => ?_⟩
  · show S.Stands (f k).1 (f k).2 ∨ ∀ k' u, ¬ S.Stands k' u
    unfold f
    split
    · rename_i h; exact .inl ⟨h.2, rfl⟩
    · split
      · rename_i h; exact .inl h.choose_spec
      · split
        · rename_i h; exact .inl h.choose_spec
        · rename_i h; exact .inr fun k' u h' => h ⟨(k', u), h'⟩
  · have h : ∃ u, S.Stands (some k) u := h2
    have e : f k = (some k, h.choose) := by
      unfold f
      rw [ite_eq_right fun h => h1 h.1 h.2, dite_eq_left h]
    show (f k).1 = some k ∧ S.Stands (some k) (f k).2
    rw [e]
    exact ⟨rfl, h.choose_spec⟩

/-- Something stands under every name at every moment, in a run of one node. -/
theorem holds_some {s : Site} {look : Look} {n : Node} {r : Record} (hr : IsRun s look [n] r) (u : Nat) (x : Key) : ∃ h, r.Holds s u x h := by
  by_cases h : ∃ m e t, r.Left u x m e t
  · obtain ⟨m, e, t, h⟩ := h
    refine ⟨_, _, .inl ⟨m, e, t, h, fun m' e' t' h' => ?_, rfl⟩, .inl rfl⟩
    obtain ⟨c, l, h1, h2, -⟩ := h
    obtain ⟨c', l', h3, h4, -⟩ := h'
    obtain ⟨a, ha, rfl⟩ := hr.named _ _ h1
    obtain ⟨b, hb, rfl⟩ := hr.named _ _ h3
    cases List.mem_singleton.1 ha; cases List.mem_singleton.1 hb
    rw [h1] at h3; cases h3
    rw [h2] at h4; cases h4
    exact Nat.le_refl _
  · exact ⟨_, _, .inr ⟨fun m e t h' => h ⟨m, e, t, h'⟩, rfl⟩, .inl rfl⟩

theorem over_some {s : Site} {look : Look} {n : Node} {r : Record} (hr : IsRun s look [n] r) : ∃ u, r.Over u := by
  by_cases h : ∃ c e l, r n.name = some c ∧ c.fate = .ended e l
  · obtain ⟨c, e, l, h1, h2⟩ := h
    refine ⟨e, fun k c' h3 e' l' h4 => ?_⟩
    obtain ⟨a, ha, rfl⟩ := hr.named _ _ h3
    cases List.mem_singleton.1 ha
    rw [h1] at h3; cases h3
    rw [h2] at h4; cases h4
    exact Nat.le_refl _
  · refine ⟨0, fun k c h1 e l h2 => ?_⟩
    obtain ⟨a, ha, rfl⟩ := hr.named _ _ h1
    cases List.mem_singleton.1 ha
    exact absurd ⟨c, e, l, h1, h2⟩ h

/-- 題名: 入力の内容、時計、値を定めきっていない関数の値、外部の処理の答え、実行の前の対象が何であっても、何も外れることの起きない実行がある

変数:
* `cs` — プロジェクトの契約
* `n` — 何も待たないノード
* `Writes` — 解析器の答えが述べる、スクリプトの場所に書かれたもの。1 つの答えについて 1 通りなら、何でもよい
* `C`、`F`、`O`、`X` — 時計、引数で決まる関数の値、そのほかの関数の値、外部の処理の答え
* `H` — 入力テーブルの内容
* `st` — 実行の前に、対象の名前に在るもの。「なし」は、無いこと
* `look` — ツールが実行の前に見たもの -/
theorem run_occurs (cs : List ContractDecl) {n : Node} (hn : n.after = []) (C : Clock) (F O : Fns) (X : GoogleSql.Core.Site → Callee → Args → Except Err Table) (H : FullTables U) (hw : H GoogleSql.Core.workName = none)
    {st : Option Thing} (hst : Relation st) {look : Look} (hlook : look.object n.name = objectOf st ∧ look.columns n.name = columnsOf st) :
    ∃ S : Setup U, S.look = look ∧ S.nodes = [n] ∧ S.target = n.name ∧ S.tables = H ∧ S.Behind ∧ S.Timed Setup.wholly ∧ Lawful cs look [n] S.site S.nature ∧ IsRun S.site look [n] S.record ∧ (∀ d, ¬ S.nature.departs d) ∧ S.site.start (.table n.name) = some st ∧
      (∀ u, S.nature.full u = H ∧ S.nature.time u = C ∧ ∀ k, S.answers k u = ⟨⟨C, F.mix O⟩, X⟩) ∧ S.world = ⟨fun _ => C, F, X, fun _ => O⟩ := by
  let x : Nature U := ⟨fun _ => C, F, fun _ _ => O, fun _ _ => X, fun _ => O, fun _ => X, fun _ => H, fun _ => False⟩
  let s : Site :=
    { world := fun k => ⟨fun _ => none, fun _ _ _ _ => False, fun _ _ _ => functions cs C (F.mix O) X k, fun _ => False, fun _ _ => .unknown, fun _ _ _ _ => False, fun _ _ => False, fun _ _ _ => False⟩
      reader := fun _ => functions cs C (F.mix O) X ""
      outer := fun _ => H.stored
      gone := fun _ _ _ => False
      start := fun k => if k = .table n.name then some st else none }
  have hfew : s.start.Few := ⟨[], fun m h => by rcases h with h | h <;> simp [s] at h⟩
  have hself : s.start (.table n.name) = some st := ite_eq_left rfl
  obtain ⟨r, hr, -⟩ := run_of_order (s := s) (look := look) (ns := [n]) (List.Perm.refl [n]) (by simp) hfew (fun past m rest e k hk => by
    have : m ∈ [n] := e ▸ List.mem_append_right _ (.head _)
    cases List.mem_singleton.1 this
    rw [hn] at hk; cases hk)
  obtain ⟨u, hu⟩ := over_some hr
  obtain ⟨h, hh⟩ := Classical.axiomOfChoice (holds_some hr u)
  obtain ⟨f, hf⟩ := timed_some ⟨look, [n], s, x, r, n.name, u, h, H, fun _ => (none, 0)⟩
  have hw' : ({ look := look, nodes := [n], site := s, nature := x, record := r, target := n.name, read := u, house := h, tables := H, speak := f } : Setup U).world = ⟨fun _ => C, F, X, fun _ => O⟩ := by
    unfold Setup.world Setup.answers
    congr
    · funext k; cases (f k.node).1 <;> rfl
    · funext k; cases (f k).1 <;> rfl
  refine ⟨⟨look, [n], s, x, r, n.name, u, h, H, f⟩, rfl, rfl, rfl, rfl, ⟨hu, hh⟩, hf, ⟨fun k t i => .refl _, fun _ => .refl _, fun u m rows h r => ?_, fun u r h => ?_, fun _ _ _ h => h.elim, fun k => ?_, fun m t h => ?_, fun m => ?_⟩, hr, fun _ h => h, hself, fun _ => ⟨rfl, rfl, fun k => by cases k <;> rfl⟩, hw'⟩
  · show (∃ t, _ ∧ _) ↔ _
    dsimp only
    rw [show H m = some rows from h]
    simp
  · obtain ⟨t, h, -⟩ := h
    dsimp only at h
    rw [hw] at h; cases h
  · constructor
    · intro h
      by_cases e : k = .table n.name
      · exact ⟨n, List.mem_singleton.2 rfl, e⟩
      · exact absurd (ite_eq_right e) h
    · rintro ⟨m, hm, rfl⟩
      cases List.mem_singleton.1 hm
      rw [show s.start _ = _ from hself]; exact nofun
  · by_cases e : m = n.name
    · subst e
      cases (hself.symm.trans h)
      match t, hst with
      | .rows .., _ | .view _, _ => trivial
    · cases (ite_eq_right fun h => e (Key.table.inj h) : s.start (.table m) = none).symm.trans h
  · by_cases e : m = n.name
    · subst e
      rw [show s.start _ = _ from hself]
      match st, hst with
      | none, _ | some (.view _), _ => exact hlook.1
      | some (.rows ..), _ => exact hlook
    · rw [show s.start (.table m) = none from ite_eq_right fun h => e (Key.table.inj h)]; trivial

/-- 意味: 前提 `q` が、時計 `C` と、関数の値と外部の処理の答え `w`、実行の世界 `E`、入力の内容 `H`、実行の前の対象 `st` について述べること。文だけで述べる前提は、ここでは何も求めない。 -/
def Suits (i : Input) (all : List GoogleSql.Core.Contract) (c : Case) (w : GoogleSql.Core.World) (E : RunWorld) (H : FullTables U) (T : String) (st : Option Thing) (look : Look) : PrintedPremise → Prop
  | .premise (.existingSchema e) => e.table = T → ∀ cs l, st = some (.rows cs l) → cs.Meet e.columns ∧ ∀ r ∈ l, GoogleSql.Core.Row.Typed r (e.columns.map (·.type))
  | .premise (.inputSchema t) => ∃ rows, H t.table = some rows ∧ (∀ r ∈ rows, r.Fits t.columns) ∧ Verify.schemaHolds t H.kept
  | .reading text ns => (text = Adapter.viewOverViewPremise → T ∈ ns → ∀ x, st = some x → (∃ q, x = .view q) ∨ look.asked = true) ∧
      (text = Adapter.snapshotOverPremise → T ∈ ns → ∀ x, st = some x → ∃ cs l, x = .rows cs l)
  | .contract _ reader x => ∀ y, (x.apart reader).of? all = some y → w.Conforms [(x.apart reader).seen y]
  | .environment kind _ => ∀ E', E.Varies E' → ∀ s, GoogleSql.Core.Closure.SizeFits E' (i.model.at c).nodes (i.model.at c).target H.kept s kind
  | .clock _ => w.env.toClock.InService
  | .inputsUnchanged ts => ∀ n ∈ ts, (H n).isSome = true
  | _ => True

/-- **All that `one_table_verified` supposes of a run can hold together**, for every artifact with a table of the smallest kind and every answer of the analyzer. Whatever satisfies the premises in the sense of the goals (`Suits`, and `ha` for the assumptions of the
author) is met by a run that satisfies every one of these hypotheses. So the claim is not empty because two of them contradict each other.

That `Suits` itself can be met is what the proof of satisfiability shows that every established verification has to bring.

題名: 目標の意味での前提を満たすどの入力と環境についても、成果物から送られ、解析器の答えのとおりに受け取られ、報告に載るどの前提も満たす実行がある

変数:
* `i`、`L`、`r` — 検証の入力、Lean の環境にある命題と前提の値、報告
* `c` — 実行の場合
* `sha`、`si`、`cs` — 変換の段の引数と、プロジェクトの契約
* `Says` — 解析器の答えが述べる問い合わせ。1 つの答えに 1 つだけ述べる
* `Writes` — 解析器の答えが述べる、スクリプトの働き。1 つの答えの並びに 1 つだけ述べる
* `j`、`t`、`T`、`sql` — 成果物、その中のテーブルの要素、テーブルの名前、その問い合わせ
* `C`、`F`、`O`、`X`、`H`、`st`、`look` — `run_occurs` のもの -/
theorem premises_met {i : Input} {L : Verify.Project} {r : Report} {c : Case} {sha : ByteArray → String} {si : Translate.StepInput} (cs : List ContractDecl) {Says : Saying} (hsays : Says.Settled) {Writes : Scripting} (hwrites : Writes.Settled) {j t : Adapter.Json} {T sql : String}
    (hc : Dataform.Compiled si.read j) (ht : t ∈ Dataform.section j "tables") (hs : Dataform.Plain t T sql) (hal : Dataform.Alone j t) (C : Clock) (F O : Fns)
    (X : GoogleSql.Core.Site → Callee → Args → Except Err Table) (H : FullTables U) (hw : H GoogleSql.Core.workName = none) {st : Option Thing} (hst : Relation st) {look : Look} (hlook : look.object T = objectOf st ∧ look.columns T = columnsOf st)
    (hp : ∀ p ∈ printedPremises i r, Suits i L.contracts c ⟨⟨C, F.mix O⟩, X⟩ ⟨fun _ => C, F, X, fun _ => O⟩ H T st look p)
    (ha : ∀ a ∈ i.stated, ∀ d : AssumptionDef, L.assume a = some d.toPremise → @d.holds ⟨C, fun _ => C⟩ H.kept) :
    ∃ (speech : Speech) (S : Setup U), Spoken sha si cs Says Writes speech T ∧ Sent si speech T S.nodes ∧ S.look = look ∧ S.target = T ∧ S.tables = H ∧ S.Behind ∧ S.Timed Setup.wholly ∧ S.site.start (.table T) = some st ∧
      Lawful cs S.look S.nodes S.site S.nature ∧ Happens cs S.site S.look S.nodes (said (printedPremises i r)) S.nature S.record ∧ (∀ p ∈ printedPremises i r, S.Means i L.contracts c p) ∧ (∀ ts, S.Names ts [] []) ∧
      ∀ a ∈ i.stated, ∀ d : AssumptionDef, L.assume a = some d.toPremise → @d.holds S.moment S.tables.kept := by
  obtain ⟨speech, hspoken⟩ := spoken_some sha si cs hsays hwrites
  let n := Dataform.node speech T sql
  obtain ⟨S, rfl, h2, h3, rfl, hb, htm, h4, h5, h6, h7, h8, h9⟩ := run_occurs cs (n := n) rfl C F O X H hw hst hlook
  have hmoment : S.moment = ⟨C, fun _ => C⟩ := by unfold Setup.moment; simp only [(h8 _).2.1]
  refine ⟨speech, S, hspoken T, ⟨j, hc, t, ht, sql, hs, hal, h2⟩, rfl, h3, rfl, hb, htm, h7, h2 ▸ h4, h2 ▸ .inl h5, fun p hp' => ⟨fun d _ => h6 d, ?_⟩, fun ts => ⟨fun t _ => ?_, nofun, nofun, hw⟩, by rw [hmoment]; exact ha⟩
  rotate_left
  · by_cases h : ∃ k u, S.Stands k u
    · obtain ⟨k, u, h⟩ := h; exact .inl ⟨k, _, u, trivial, h, by rw [(h8 u).1]⟩
    · refine .inr fun k P u _ h' => h ⟨k, u, ?_⟩
      cases k with
      | none => exact h'
      | some k => obtain ⟨c, x, i, a, -, b⟩ := h'; exact ⟨c, x, i, a, trivial, b⟩
  have h := hp p hp'
  cases p with
  | premise p =>
    cases p with
    | noInterference _ | standardUpdate => trivial
    | existingSchema e =>
      intro cs l hl
      have : e.table = T := by
        obtain ⟨m, hm, e'⟩ := (h4.placed _).1 (by rw [hl]; exact nofun)
        cases List.mem_singleton.1 hm; exact Key.table.inj e'
      rw [this, show S.site.start (.table T) = _ from h7] at hl
      exact h this cs l (Option.some.inj hl)
    | inputSchema t =>
      obtain ⟨rows, a, b, e⟩ := h
      exact fun k v _ => ⟨rows, by rw [(h8 v).1]; exact a, b, by rw [(h8 v).1]; exact e⟩
  | sqlValidity | statementSuccess _ _ | rowsVisible _ => trivial
  | reading text ns =>
    have known : ∀ m, S.site.start (.table m) ≠ some (some .other) := fun m e => by
      obtain ⟨m', hm', e'⟩ := (h4.placed _).1 (by rw [e]; exact nofun)
      cases List.mem_singleton.1 hm'; cases Key.table.inj e'
      cases h7.symm.trans e; exact hst
    have only : ∀ {m x}, S.site.start (.table m) = some (some x) → m = T ∧ st = some x := fun {m x} hx => by
      obtain ⟨m', hm', e'⟩ := (h4.placed _).1 (by rw [hx]; exact nofun)
      cases List.mem_singleton.1 hm'; cases Key.table.inj e'
      exact ⟨rfl, Option.some.inj (h7.symm.trans hx)⟩
    refine ⟨fun _ m _ => known m, fun e m hm x hx => ?_, fun _ m _ => known m, fun e m hm x hx => ?_⟩
    · obtain ⟨rfl, hx⟩ := only hx; exact h.1 e hm x hx
    · obtain ⟨rfl, hx⟩ := only hx; exact h.2 e hm x hx
  | contract _ reader x => exact fun y hy k v _ => by rw [(h8 v).2.2]; exact h y hy
  | environment kind _ => exact fun E' hE s => h E' (by rw [← h9]; exact hE) s
  | clock ns => exact ⟨fun k v _ => by rw [(h8 v).2.1]; exact h, fun _ _ u v _ _ _ _ => by rw [(h8 u).2.1, (h8 v).2.1]; exact Int.le_refl _⟩
  | inputsUnchanged ts => exact fun m hm k v _ => by rw [(h8 v).1]; exact h m hm

end Flowtract.Whole
