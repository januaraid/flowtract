import Flowtract.Whole.Slice
import Flowtract.Whole.RunExists

/-!
# Flowtract.Whole.Occurs — there are runs of the kind the claim speaks about

A theorem about every run says nothing if no run satisfies its hypotheses. Here a run is given for every content of the inputs, every clock, every choice of the values that are not determined, and every state of the target before the run: absent, a table with rows, or a view. In it nothing departs from an ordinary run. So the
hypotheses of `one_table_verified` about the surroundings and the printed premises hold together as soon as the inputs fit their declarations, the external processing keeps its contracts, the sizes are within INT64 and the clock stands between 2000 and 2099.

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
  | some (.rows _) => .table
  | _ => .absent

/-- 意味: `st` が、無いことか、テーブルか、ビューであること。 -/
def Relation : Option Thing → Prop
  | none | some (.rows _) | some (.view _) => True
  | _ => False

/-- 題名: 入力の内容、時計、値を定めきっていない関数の値、外部の処理の答え、実行の前の対象が何であっても、何も外れることの起きない実行がある

変数:
* `cs` — プロジェクトの契約
* `n` — 何も待たないノード
* `C`、`F`、`O`、`X` — 時計、引数で決まる関数の値、そのほかの関数の値、外部の処理の答え
* `H` — 入力テーブルの内容
* `st` — 実行の前に、対象の名前に在るもの。「なし」は、無いこと
* `look` — ツールが実行の前に見たもの -/
theorem run_occurs (cs : List ContractDecl) {n : Node} (hn : n.after = []) (C : Clock) (F O : Fns) (X : GoogleSql.Core.Site → Callee → Args → Except Err Table) (H : FullTables U) (hw : H GoogleSql.Core.workName = none)
    {st : Option Thing} (hst : Relation st) {look : Look} (hlook : look.object n.name = objectOf st) :
    ∃ S : Setup U, S.look = look ∧ S.nodes = [n] ∧ S.tables = H ∧ Lawful cs look [n] S.site S.nature ∧ IsRun S.site look [n] S.record ∧ (∀ d, ¬ S.nature.departs d) ∧ S.site.start (.table n.name) = some st ∧
      (∀ u, S.nature.full u = H ∧ S.nature.time u = C ∧ ∀ k, S.answers k u = ⟨⟨C, F.mix O⟩, X⟩) ∧ (∀ k, S.world k = ⟨fun _ => C, F, X, fun _ => O⟩) ∧ ∃ u, S.Stands n.name u := by
  let x : Nature U := ⟨fun _ => C, F, fun _ _ => O, fun _ _ => X, fun _ => O, fun _ => X, fun _ => H, fun _ => False⟩
  let s : Site :=
    { world := fun k => ⟨fun _ => none, fun _ _ _ _ => False, fun _ _ _ => functions cs C (F.mix O) X k, fun _ => False, fun _ _ => .unknown, fun _ _ _ _ => False, fun _ _ => False⟩
      reader := fun _ => functions cs C (F.mix O) X ""
      outer := fun _ => H.stored
      start := fun k => if k = .table n.name then some st else none }
  have hfew : s.start.Few := ⟨[], fun m h => by rcases h with h | h <;> simp [s] at h⟩
  have hself : s.start (.table n.name) = some st := ite_eq_left rfl
  obtain ⟨r, hr, -⟩ := run_of_order (s := s) (look := look) (ns := [n]) (List.Perm.refl [n]) (by simp) hfew (fun past m rest e k hk => by
    have : m ∈ [n] := e ▸ List.mem_append_right _ (.head _)
    cases List.mem_singleton.1 this
    rw [hn] at hk; cases hk)
  obtain ⟨c, hc⟩ : ∃ c, r n.name = some c := by
    by_cases h : ∀ m ∈ [n], ¬ r.Stopped m.name
    · obtain ⟨c, _, _, h, -⟩ := hr.whole h n (List.mem_singleton.2 rfl); exact ⟨c, h⟩
    · simp only [List.mem_singleton, forall_eq, Classical.not_not] at h
      obtain ⟨c, h, -⟩ := h; exact ⟨c, h⟩
  refine ⟨⟨look, [n], s, x, r, H⟩, rfl, rfl, rfl, ⟨fun _ _ _ => Int.le_refl _, fun k t i => .refl _, fun _ => .refl _, fun u m rows h r => ?_, fun u r h => ?_, fun k => ?_, fun _ m hm => ?_⟩, hr, fun _ h => h, hself, fun _ => ⟨rfl, rfl, fun _ => rfl⟩, fun _ => rfl, _, c, 0, hc, rfl⟩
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
  · cases List.mem_singleton.1 hm
    rw [show s.start _ = _ from hself, hlook]
    match st, hst with
    | none, _ | some (.rows _), _ | some (.view _), _ => rfl

/-- 意味: 前提 `q` が、時計 `C` と、関数の値と外部の処理の答え `w`、実行の世界 `E`、入力の内容 `H`、実行の前の対象 `st` について述べること。文だけで述べる前提は、ここでは何も求めない。 -/
def Suits (i : Input) (all : List GoogleSql.Core.Contract) (c : Case) (w : GoogleSql.Core.World) (E : RunWorld) (H : FullTables U) (T : String) (st : Option Thing) : PrintedPremise → Prop
  | .premise (.existingSchema e) => e.table = T → ∀ l, st = some (.rows l) → ∀ r ∈ l, GoogleSql.Core.Row.Typed r (e.columns.map (·.type))
  | .premise (.inputSchema t) => ∃ rows, H t.table = some rows ∧ (∀ r ∈ rows, r.Fits t.columns) ∧ Verify.schemaHolds t H.kept
  | .contract _ reader x => ∀ y, (x.apart reader).of? all = some y → w.Conforms [(x.apart reader).seen y]
  | .environment kind _ => ∀ E', E.Varies E' → ∀ s, GoogleSql.Core.Closure.SizeFits E' (i.model.at c).nodes (i.model.at c).target H.kept s kind
  | .clock _ => w.env.toClock.InService
  | .inputsUnchanged ts => ∀ n ∈ ts, (H n).isSome = true
  | _ => True

/-- **The hypotheses about a run can hold together.** Whatever satisfies the premises in the sense of the goals (`Suits`) is met by a run that satisfies every printed premise.

題名: 目標の意味での前提を満たすどの入力と環境についても、報告に載るどの前提も満たす実行がある

変数:
* `i`、`r` — 検証の入力と報告
* `all` — プロジェクトの契約の定数
* `c` — 実行の場合
* `cs`、`n`、`C`、`F`、`O`、`X`、`H`、`st`、`look` — `run_occurs` のもの -/
theorem premises_met {i : Input} {r : Report} {all : List GoogleSql.Core.Contract} {c : Case} (cs : List ContractDecl) {n : Node} (hn : n.after = []) (C : Clock) (F O : Fns)
    (X : GoogleSql.Core.Site → Callee → Args → Except Err Table) (H : FullTables U) (hw : H GoogleSql.Core.workName = none) {st : Option Thing} (hst : Relation st) {look : Look} (hlook : look.object n.name = objectOf st)
    (hp : ∀ p ∈ printedPremises i r, Suits i all c ⟨⟨C, F.mix O⟩, X⟩ ⟨fun _ => C, F, X, fun _ => O⟩ H n.name st p) :
    ∃ S : Setup U, S.look = look ∧ S.nodes = [n] ∧ S.tables = H ∧ S.site.start (.table n.name) = some st ∧ Lawful cs S.look S.nodes S.site S.nature ∧
      Happens S.site S.look S.nodes (said (printedPremises i r)) S.nature S.record ∧ (∀ p ∈ printedPremises i r, S.Means i all c p) ∧ ∀ ts, S.Names ts := by
  obtain ⟨S, rfl, h2, rfl, h4, h5, h6, h7, h8, h9, u, h10⟩ := run_occurs cs hn C F O X H hw hst hlook
  refine ⟨S, rfl, h2, rfl, h7, h2 ▸ h4, h2 ▸ .inl h5, fun p hp' => ?_, fun ts => ⟨fun t _ => .inl ⟨_, u, h10, by rw [(h8 u).1]⟩, hw⟩⟩
  have without : ∀ t, S.Without t := fun t d _ => h6 d
  have h := hp p hp'
  cases p with
  | premise p =>
    cases p with
    | noInterference _ | standardUpdate => exact without _
    | existingSchema e =>
      intro l hl
      have : e.table = n.name := by
        obtain ⟨m, hm, e'⟩ := (h4.placed _).1 (by rw [hl]; exact nofun)
        cases List.mem_singleton.1 hm; exact Key.table.inj e'
      rw [this, h7] at hl
      exact h this l (Option.some.inj hl)
    | inputSchema t =>
      obtain ⟨rows, a, b, e⟩ := h
      exact fun k v _ => ⟨rows, by rw [(h8 v).1]; exact a, b, by rw [(h8 v).1]; exact e⟩
  | sqlValidity | reading _ _ | statementSuccess _ _ | rowsVisible _ => exact without _
  | contract _ reader x => exact fun y hy k v _ => by rw [(h8 v).2.2]; exact h y hy
  | environment kind _ => exact fun E' hE s => h E' (by rw [← h9]; exact hE) s
  | clock ns => exact fun k v _ _ => by rw [(h8 v).2.1]; exact h
  | inputsUnchanged ts => exact fun m hm k v _ => by rw [(h8 v).1]; exact h m hm

end Flowtract.Whole
