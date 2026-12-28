import Flowtract.Translate.StepSound
import Flowtract.GoogleSql.Tree.Failed

/-!
# Flowtract.Translate.Faithful — an established verification speaks about the SQL of this run

`step_preserved` puts the parts together for one run of the tool that ended with a translation:
what is established of the delivered closure, under the contracts of the project, holds of every run
that the resolved trees permit — on input tables with **all** their declared columns, also those whose
type has no value semantics. What those columns hold is arbitrary, and the conclusion does not
mention it: they are left out of the model without a loss (`FullTables.ok`).
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Core (Row Value Table Database RunWorld Each)

/-! ## Input tables with all their columns -/

/-- 意味: 値の意味を持たない型の列も含めた、表の 1 行。そのような列の値は、`U` の何であってもよい。 -/
abbrev FullRow (U : Type) := List (Value ⊕ U)

/-- 意味: モデルに入る列だけを残した行。 -/
def FullRow.kept {U : Type} (r : FullRow U) : Row := r.filterMap Sum.getLeft?

/-- 意味: 解析器の木の側から見た行。モデルに入らない列は、読んでも値が無い。 -/
def FullRow.stored {U : Type} (r : FullRow U) : GoogleSql.Tree.Stored := fun i => r[i]?.bind Sum.getLeft?

/-- 意味: 行が、宣言された列のとおりに並んでいること。 -/
def FullRow.Fits {U : Type} (cs : List Schema.Column) (r : FullRow U) : Prop :=
  Each (fun c x => (columnType? c).isSome = x.isLeft) cs r

/-- 意味: すべての列を持つテーブルの、実行の前の内容。無いテーブルには内容が無い。 -/
abbrev FullTables (U : Type) := String → Option (List (FullRow U))

/-- 意味: 形式モデルに渡される内容。 -/
def FullTables.kept {U : Type} (F : FullTables U) : Database := fun n => (F n).map (·.map FullRow.kept)

/-- 意味: 解析器の木の側から見た内容。 -/
def FullTables.stored {U : Type} (F : FullTables U) : GoogleSql.Tree.Tables := .stored fun n => (F n).map (·.map FullRow.stored)

/-- 意味: 宣言されたテーブルがどれも在り、その行が、どれも宣言された列のとおりに並んでいること。 -/
def FullTables.Fits {U : Type} (F : FullTables U) (ts : List Schema.Table) : Prop :=
  ∀ t ∈ ts, ∃ rows, F t.table = some rows ∧ ∀ r ∈ rows, r.Fits t.columns

theorem kept_place {U : Type} : ∀ {cs : List Schema.Column} {r : FullRow U} {k i p : Nat}, r.Fits cs → (placesFrom k cs)[i]? = some (some p) →
    ∃ v, r.stored i = some v ∧ k ≤ p ∧ r.kept[p - k]? = some v
  | [], _, _, _, _, _, h => by simp [placesFrom] at h
  | c :: cs, [], _, _, _, hf, _ => hf.elim
  | c :: cs, x :: r, k, i, p, hf, h => by
    obtain ⟨h1, h2⟩ := hf
    cases x with
    | inl v =>
      simp only [Sum.isLeft_inl] at h1
      simp only [placesFrom, h1, ↓reduceIte] at h
      cases i with
      | zero => cases h; exact ⟨v, rfl, Nat.le_refl _, by simp [FullRow.kept]⟩
      | succ i =>
        obtain ⟨w, h3, h4, h5⟩ := kept_place (r := r) h2 h
        refine ⟨w, h3, by omega, ?_⟩
        rw [show p - k = (p - (k + 1)) + 1 by omega]
        simpa [FullRow.kept] using h5
    | inr u =>
      simp only [Sum.isLeft_inr] at h1
      simp only [placesFrom, h1, Bool.false_eq_true, ↓reduceIte] at h
      cases i with
      | zero => cases h
      | succ i =>
        obtain ⟨w, h3, h4, h5⟩ := kept_place (r := r) h2 h
        exact ⟨w, h3, h4, h5⟩

theorem kept_length {U : Type} : ∀ {cs : List Schema.Column} {r : FullRow U}, r.Fits cs →
    r.kept.length = (cs.filterMap fun c => (columnType? c).map (c, ·)).length
  | [], [], _ => rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | c :: cs, x :: r, ⟨h1, h2⟩ => by
    have ih := kept_length h2
    cases x with
    | inl v =>
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (h1.trans rfl)
      simpa [FullRow.kept, ht] using ih
    | inr u =>
      have ht : columnType? c = none := by simpa using h1
      rw [List.filterMap_cons, ht]; exact ih

/-- 題名: 宣言に合う完全な入力テーブルから値の意味を持つ列だけを残したものは、同じ内容の入力である

**A column without value semantics is left out without a loss.** -/
theorem FullTables.ok {U : Type} {F : FullTables U} {ts : List Schema.Table} (h : F.Fits ts) (cs : List ContractDecl) :
    GoogleSql.Tree.TablesOk (treeDecls ts cs) F.stored F.kept := by
  intro n l hl ρo _ res hr
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hl
  obtain ⟨_, hr, rfl⟩ := hr
  obtain ⟨rows, hrows, hm⟩ := h t (List.mem_of_find?_eq_some ht)
  rw [show t.table = n by simpa using List.find?_some ht] at hrows
  replace hr : (F n).map (·.map FullRow.stored) = some _ := hr
  rw [hrows] at hr; cases hr
  refine ⟨_, _, rfl, (show F.kept n = some (rows.map FullRow.kept) by simp [FullTables.kept, hrows]), Each.of_map _ _ fun r hr => ⟨?_, fun i p hp => ?_⟩⟩
  · simpa [layout, modelColumns] using kept_length (hm r hr)
  · obtain ⟨v, h1, -, h2⟩ := kept_place (hm r hr) hp
    exact ⟨v, h1, h2⟩

/-- Rows of a declared table with the same modelled columns look the same to the trees. -/
theorem FullRow.stored_eq {U : Type} : ∀ {cs : List Schema.Column} {r r' : FullRow U}, r.Fits cs → r'.Fits cs → r.kept = r'.kept →
    r.stored = r'.stored
  | [], [], [], _, _, _ => rfl
  | [], _ :: _, _, h, _, _ => h.elim
  | [], [], _ :: _, _, h, _ => h.elim
  | _ :: _, [], _, h, _, _ => h.elim
  | _ :: _, _ :: _, [], _, h, _ => h.elim
  | c :: cs, x :: r, x' :: r', ⟨h1, h2⟩, ⟨h1', h2'⟩, hk => by
    have hx := h1.symm.trans h1'
    cases x with
    | inl v => cases x' with
      | inl v' =>
        simp only [FullRow.kept, List.filterMap_cons, Sum.getLeft?_inl, List.cons.injEq] at hk
        have ih := FullRow.stored_eq h2 h2' hk.2
        funext i
        cases i with
        | zero => simp [FullRow.stored, hk.1]
        | succ i => simpa [FullRow.stored] using congrFun ih i
      | inr => cases hx
    | inr u => cases x' with
      | inl => cases hx
      | inr u' =>
        simp only [FullRow.kept, List.filterMap_cons, Sum.getLeft?_inr] at hk
        have ih := FullRow.stored_eq h2 h2' hk
        funext i
        cases i with
        | zero => simp [FullRow.stored]
        | succ i => simpa [FullRow.stored] using congrFun ih i

theorem FullTables.stored_eq {U : Type} {F F' : FullTables U} {ts : List Schema.Table} (hF : F.Fits ts) (hF' : F'.Fits ts)
    (hk : ∀ t ∈ ts, F.kept t.table = F'.kept t.table) (hn : ∀ n, n ∉ ts.map (·.table) → F n = F' n) : F.stored = F'.stored := by
  have key : (fun n => (F n).map (·.map FullRow.stored)) = fun n => (F' n).map (·.map FullRow.stored) := by
    funext n
    by_cases h : n ∈ ts.map (·.table)
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
      obtain ⟨l, h1, h2⟩ := hF t ht
      obtain ⟨l', h1', h2'⟩ := hF' t ht
      have e : l.map FullRow.kept = l'.map FullRow.kept := by simpa [FullTables.kept, h1, h1'] using hk t ht
      have rows : ∀ {l l' : List (FullRow U)}, (∀ r ∈ l, r.Fits t.columns) → (∀ r ∈ l', r.Fits t.columns) →
          l.map FullRow.kept = l'.map FullRow.kept → l.map FullRow.stored = l'.map FullRow.stored := by
        intro l
        induction l with
        | nil => intro l' _ _ h; cases l' with
          | nil => rfl
          | cons => cases h
        | cons r l ih => intro l' h1 h2 h; cases l' with
          | nil => cases h
          | cons r' l' =>
            simp only [List.map_cons, List.cons.injEq] at h ⊢
            exact ⟨FullRow.stored_eq (h1 r (.head _)) (h2 r' (.head _)) h.1,
              ih (fun r hr => h1 r (.tail _ hr)) (fun r hr => h2 r (.tail _ hr)) h.2⟩
      simp only [h1, h1', Option.map_some, rows h2 h2' e]
    · rw [hn n h]
  unfold FullTables.stored
  rw [key]

/-- Only the declared tables count. -/
theorem _root_.Flowtract.GoogleSql.Tree.TablesOk.view {ts : List Schema.Table} {cs : List ContractDecl} {T : GoogleSql.Tree.Tables} {db db' : Database}
    (h : GoogleSql.Tree.TablesOk (treeDecls ts cs) T db) (hk : ∀ t ∈ ts, db t.table = db' t.table) : GoogleSql.Tree.TablesOk (treeDecls ts cs) T db' := by
  intro n l hl ρo hc res hr
  obtain ⟨t, ht, -⟩ := Option.map_eq_some_iff.1 hl
  have e : db n = db' n := by simpa [show t.table = n by simpa using List.find?_some ht] using hk t (List.mem_of_find?_eq_some ht)
  obtain ⟨a, u, h1, h2, h3⟩ := h n l hl ρo (show ∃ u, db n = some u from e ▸ hc) res hr
  exact ⟨a, u, h1, show db' n = some u from e ▸ h2, h3⟩

/-! ## The contracts of the project promise at least what the tree meaning uses -/

theorem ContractDecl.Describes.weaker {d : ContractDecl} {x : GoogleSql.Core.Contract} (h : d.Describes x) : d.contract.Weaker (d.seen x) := by
  obtain ⟨h1, h2, h3, -, h4, -, h5, -⟩ := h
  obtain ⟨e1, e2, e3, e4, -⟩ := d.seen_data x
  generalize d.seen x = c at e1 e2 e3 e4 ⊢
  replace h1 := e1.trans h1; replace h2 := e2.trans h2; replace h4 := e3.trans h4; replace h5 := e4.trans h5
  refine ⟨h1.symm, fun a ha => ?_, fun a o _ ho => ?_, nofun⟩
  · simpa only [GoogleSql.Core.Contract.TypedArgs, ContractDecl.contract, h2, h4] using ha
  · cases o with
    | ok t => exact ⟨by simpa only [GoogleSql.Core.Contract.Shape, ContractDecl.contract, h2, h5] using ho.1, trivial⟩
    | error e => exact ⟨ho.1, trivial⟩

/-- Every contract of the closure has its place among those of the goals, which promise at least its data. -/
theorem Delivered.goal_contract {d : Delivered} {all : List GoogleSql.Core.Contract} (ha : d.ContractsOk all) {x : ContractDecl} (hx : x ∈ d.contracts) :
    ∃ c ∈ d.contractsOf all, x.contract.Weaker c ∧ c.callee = x.callee ∧ c.form = x.form := by
  have hm : x.apart d.reader ∈ d.goalContracts := List.mem_map_of_mem hx
  have hd : (x.apart d.reader).contract = x.contract := by unfold ContractDecl.apart; split <;> rfl
  obtain ⟨c, h1, h2⟩ := ha _ hm
  have w := h2.weaker
  have e : ((x.apart d.reader).seen c).form = (x.apart d.reader).contract.form := (ContractDecl.seen_data _ c).2.1.trans h2.2.1
  rw [hd] at w e
  exact ⟨_, List.mem_filterMap.2 ⟨_, hm, by rw [h1]; rfl⟩, w, w.callee.symm, e⟩

/-! ## The runs of the SQL, case by case -/

/-- 意味: 契約の定数 `all` のもとでの、場合 `p` に文から見えるテーブルと契約。 -/
def Delivered.declsAt (d : Delivered) (all : List GoogleSql.Core.Contract) (p : String → GoogleSql.Core.Branch) : GoogleSql.Core.Decls :=
  { tables := fun n => ((d.inputs ++ d.present p).find? (fun t => @decide (t.table = n) (GoogleSql.Core.nameEq _ _))).map fun t => (modelColumns t).map (·.2)
    contracts := d.contractsOf all }

/-- 意味: 場合 `p` に、渡された変換の SQL を、依存の順に実行した後の、対象の内容か、エラーとして許されるもの。各ノードの解析木の意味だけで
述べ、形式モデルを使わない。 -/
def Delivered.Ev (d : Delivered) (cs : List ContractDecl) (p : String → GoogleSql.Core.Branch) (E : RunWorld) {U : Type} (F : FullTables U)
    (res : Except GoogleSql.Core.Err Table) : Prop :=
  GoogleSql.Tree.Pipeline.Ev F.stored (fun n => GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at n) n) (d.trees.nodes p) (d.trees.final d.target) res

variable {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered}

/-- A world that satisfies the project's contracts satisfies what the conversion knows of them. -/
theorem treeDecls_conforms {p : String → GoogleSql.Core.Branch} {all : List GoogleSql.Core.Contract} (ha : d.ContractsOk all) {E : RunWorld} (hE : E.Conforms (d.declsAt all p).contracts)
    (cs : List ContractDecl) : E.Conforms (d.caseDecls cs p).core.contracts := fun n => (hE n).weaken fun c' hc' => by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc'
  obtain ⟨c, h1, h2, -⟩ := d.goal_contract ha hx
  exact ⟨c, h1, h2⟩

theorem treeDecls_fits {p : String → GoogleSql.Core.Branch} {all : List GoogleSql.Core.Contract} {db : GoogleSql.Core.Database} (hf : (d.declsAt all p).Fits db) (cs : List ContractDecl) :
    (d.caseDecls cs p).core.Fits db := fun n ts hn => hf n ts <| by
  simpa [GoogleSql.Tree.Decls.core, Delivered.caseDecls, treeDecls, Delivered.declsAt, GoogleSql.Core.decide_nameEq, layout, Function.comp_def] using hn

/-- The contract a call was matched with is the one the list of contracts names for its callee. -/
theorem known_of {d : Delivered} {cs : List ContractDecl} (h1 : ∀ c ∈ cs, c ∈ d.contracts ∨ c ∈ d.unusedContracts) (h2 : ∀ c ∈ d.contracts, ∃ n ∈ d.nodes, c.callee ∈ n.calls)
    (h3 : ∀ c ∈ d.unusedContracts, ∀ n ∈ d.nodes, c.callee ∉ n.calls) (hd : (d.contracts.map (·.callee)).Nodup) (p : String → GoogleSql.Core.Branch) :
    (d.caseDecls cs p).Known := by
  intro e he c' hk
  obtain ⟨x, hx, ex⟩ := externs_declared (cs := cs) he
  rw [ex] at hk ⊢
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hk)
  have e : y.contract.callee = x.contract.callee := by simpa using List.find?_some hk
  change y.callee = x.callee at e
  have hx : x ∈ d.contracts := by
    rcases h1 x hx with hx | hx
    · exact hx
    · obtain ⟨n, hn, h4⟩ := h2 y hy
      exact absurd (e ▸ h4) (h3 x hx n hn)
  rw [GoogleSql.Tree.eq_of_callee hd hy hx e]

/-- **A translation whose model was converted from its trees**, in every case. Every theorem about the meaning needs only this.

意味: `d` の形式モデルが、どの場合でも、`d` の解析木のパイプラインを変換したものであり、呼び出しの契約が決まること。 -/
structure Delivered.Sound (d : Delivered) (cs : List ContractDecl) : Prop where
  converts : ∀ p, GoogleSql.Tree.Pipeline.conv (d.caseDecls cs p) (d.trees.nodes p) (d.trees.final d.target) = .ok (d.stages.closure p)
  known : ∀ p, (d.caseDecls cs p).Known
  distinct : (d.contracts.map (·.callee)).Nodup
  final : ∀ n, d.stages.final n = d.trees.final n

theorem step_sound (h : step sha i = .done format toFile d) {cs : List ContractDecl} (hc : contractsOf sha i = .ok cs) : d.Sound cs := by
  obtain ⟨cs', hc', h1, h2, h3⟩ := step_contracts h
  obtain rfl : cs' = cs := Except.ok.inj (hc'.symm.trans hc)
  exact ⟨step_converts h hc, known_of (fun c hx => (h1 c).1 hx) h2 h3 (step_checked h).distinct, (step_checked h).distinct, step_final h hc⟩

/-- 題名: 宣言に合う完全な入力テーブルは、どれも読むことができる -/
theorem FullTables.run {U : Type} {F : FullTables U} {ts : List Schema.Table} (h : F.Fits ts) (cs : List ContractDecl) :
    GoogleSql.Tree.TablesRun (treeDecls ts cs) F.stored := by
  intro n l hl
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hl
  obtain ⟨rows, hrows, hm⟩ := h t (List.mem_of_find?_eq_some ht)
  rw [show t.table = n by simpa using List.find?_some ht] at hrows
  refine ⟨_, ⟨_, (show (F n).map (·.map FullRow.stored) = some (rows.map FullRow.stored) by simp [hrows]), rfl⟩, ?_⟩
  rintro _ ⟨⟩ r hr i p hp
  obtain ⟨r, hr', rfl⟩ := List.mem_map.1 hr
  obtain ⟨v, h1, -⟩ := kept_place (hm r hr') hp
  exact ⟨v, h1⟩

/-- `step_preserved`, for every translation converted from its trees. -/
theorem Delivered.Sound.preserved {d : Delivered} {cs : List ContractDecl} (h : d.Sound cs) (p : String → GoogleSql.Core.Branch)
    {all : List GoogleSql.Core.Contract} (ha : d.ContractsOk all) {E : RunWorld} (hE : E.Conforms (d.declsAt all p).contracts)
    {U : Type} {F : FullTables U} (hF : F.Fits (d.inputs ++ d.present p)) (hf : (d.declsAt all p).Fits F.kept) {post : Table → Prop}
    (H : ∀ E', E.Varies E' → GoogleSql.Core.Closure.Holds E' (d.stages.closure p) (d.trees.final d.target) F.kept post) {res}
    (hv : d.Ev cs p E F res) :
    ∃ t, res = .ok t ∧ post t := by
  exact GoogleSql.Tree.Pipeline.preserved (h.converts p) (treeDecls_conforms ha hE cs) (treeDecls_fits hf cs) (FullTables.ok hF cs) H hv

/-- `step_run`, for every translation converted from its trees. -/
theorem Delivered.Sound.run {d : Delivered} {cs : List ContractDecl} (h : d.Sound cs) (p : String → GoogleSql.Core.Branch)
    {all : List GoogleSql.Core.Contract} (ha : d.ContractsOk all) {E : RunWorld} (hE : E.Conforms (d.declsAt all p).contracts)
    {U : Type} {F : FullTables U} (hF : F.Fits (d.inputs ++ d.present p)) :
    ∃ E' : RunWorld, E'.env = E.env ∧ E'.Conforms (d.declsAt all p).contracts ∧
      (∀ c ∈ (d.declsAt all p).contracts, ∀ s a, c.TypedArgs a → E'.ext s c.callee a = E.ext s c.callee a) ∧
      ∃ res, d.Ev cs p E' F res := by
  have hn := d.contractsOf_nodup h.distinct ha
  let E' : RunWorld := { E with ext := (GoogleSql.Tree.fitted (E.at "") (d.declsAt all p).contracts).ext }
  have hat : ∀ n, E'.at n = GoogleSql.Tree.fitted (E.at n) (d.declsAt all p).contracts := fun _ => rfl
  refine ⟨E', rfl, fun n => hat n ▸ GoogleSql.Tree.fitted_conforms hn (hE n), fun c hc s a ht => GoogleSql.Tree.fitted_typed hn (hE "") hc s ht, ?_⟩
  refine GoogleSql.Tree.Pipeline.run (h.converts p) (fun n => ⟨h.known p, ?_⟩) (FullTables.run hF cs)
  intro c hk s a t he r hr
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hk)
  obtain ⟨c, h4, -, h5, h6⟩ := d.goal_contract ha hy
  have := GoogleSql.Tree.fitted_widths (w := E.at n) c h4 s a t (by rw [h5]; exact he) r hr
  rw [this, h6]; rfl

/-- `step_realized`, for every translation converted from its trees. -/
theorem Delivered.Sound.realized {d : Delivered} {cs : List ContractDecl} (h : d.Sound cs) (p : String → GoogleSql.Core.Branch)
    {all : List GoogleSql.Core.Contract} (ha : d.ContractsOk all) {E : RunWorld} (hE : E.Conforms (d.declsAt all p).contracts)
    {U : Type} {F : FullTables U} (hF : F.Fits (d.inputs ++ d.present p)) {db : Database} (hk : ∀ t ∈ d.inputs ++ d.present p, F.kept t.table = db t.table)
    (hf : (d.declsAt all p).Fits db) (st : Nat → GoogleSql.Core.Step) (hok : ((d.stages.closure p).written E (d.trees.final d.target) st db).ok = true) :
    d.Ev cs p E F
      (.ok ((d.stages.closure p).written E (d.trees.final d.target) st db).rows) :=
  GoogleSql.Tree.Pipeline.realized (h.converts p) (h.known p) (treeDecls_conforms ha hE cs) (treeDecls_fits hf cs)
    ((FullTables.ok hF cs).view hk) (FullTables.run hF cs) st hok

/-- `step_failed`, for every translation converted from its trees. -/
theorem Delivered.Sound.failed {d : Delivered} {cs : List ContractDecl} (h : d.Sound cs) (p : String → GoogleSql.Core.Branch)
    {all : List GoogleSql.Core.Contract} (ha : d.ContractsOk all) {E : RunWorld} (hE : E.Conforms (d.declsAt all p).contracts)
    {U : Type} {F : FullTables U} (hF : F.Fits (d.inputs ++ d.present p)) {db : Database} (hk : ∀ t ∈ d.inputs ++ d.present p, F.kept t.table = db t.table)
    (hf : (d.declsAt all p).Fits db) (st : Nat → GoogleSql.Core.Step) (hok : ((d.stages.closure p).written E (d.trees.final d.target) st db).ok = false) :
    ∃ E' : RunWorld, E'.env = E.env ∧ E'.Conforms (d.declsAt all p).contracts ∧
      (∀ c ∈ (d.declsAt all p).contracts, ∀ s a, c.TypedArgs a → E'.ext s c.callee a = E.ext s c.callee a) ∧
      ∃ e, d.Ev cs p E' F (.error e) := by
  have hn := d.contractsOf_nodup h.distinct ha
  let E' : RunWorld := { E with ext := (GoogleSql.Tree.fitted (E.at "") (d.declsAt all p).contracts).ext }
  have hat : ∀ n, E'.at n = GoogleSql.Tree.fitted (E.at n) (d.declsAt all p).contracts := fun _ => rfl
  have typed : ∀ c ∈ (d.declsAt all p).contracts, ∀ s a, c.TypedArgs a → E'.ext s c.callee a = E.ext s c.callee a :=
    fun c hc s a ht => GoogleSql.Tree.fitted_typed hn (hE "") hc s ht
  refine ⟨E', rfl, fun n => hat n ▸ GoogleSql.Tree.fitted_conforms hn (hE n), typed, ?_⟩
  refine GoogleSql.Tree.Pipeline.fails (E := E) (x' := E'.ext) (h.converts p) (treeDecls_conforms ha hE cs) (fun n c' hc' s a ht => ?_) (fun n => ⟨h.known p, ?_⟩)
    (treeDecls_fits hf cs) ((FullTables.ok hF cs).view hk) (FullTables.run hF cs) st hok
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc'
    obtain ⟨c, h1, w, -⟩ := d.goal_contract ha hx
    rw [w.callee]
    exact typed c h1 s a (w.typed a ht)
  · intro c hk s a t he r hr
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hk)
    obtain ⟨c, h4, -, h5, h6⟩ := d.goal_contract ha hy
    have := GoogleSql.Tree.fitted_widths (w := E.at n) c h4 s a t (by rw [h5]; exact he) r hr
    rw [this, h6]; rfl

/-- **What is established of the delivered closure holds of the SQL of this run**, as its resolved trees say it.

題名: 渡された形式モデルで成り立つことは、この実行の SQL の解析木が表すパイプラインの、どの実行でも成り立つ

契約がプロジェクトの定数にあるとおりで、外部の処理がその契約に従うとき、形式モデルのどの実行も失敗せず、対象の行が `post` を満たすなら、
解析木の意味で許されるどの実行も失敗せず、対象の行は `post` を満たす。入力テーブルは、値の意味を持たない型の列も含めた、宣言された列の
すべてを持つ。そのような列に何が入っていても、結論は変わらない。

解析木の意味で許される実行が必ずあることは、`step_run` が示す。

述べていないこと: 解析木の意味が GoogleSQL の意味であること。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `cs` — 渡された契約の全体
* `p` — 場合。例: どのテーブルも既に在り、全件更新は求められていない
* `all` — プロジェクトの契約の定数
* `E` — 日付と、外部の処理の答え
* `F` — すべての列を持つ入力テーブル
* `U` — 値の意味を持たない列の値
* `post` — 対象の行について成り立つべきこと
* `res` — 解析木の意味で許される、対象の内容か、エラー -/
theorem step_preserved (h : step sha i = .done format toFile d) {cs : List ContractDecl} (hc : contractsOf sha i = .ok cs) (p : String → GoogleSql.Core.Branch)
    {all : List GoogleSql.Core.Contract} (ha : d.ContractsOk all) {E : RunWorld} (hE : E.Conforms (d.declsAt all p).contracts)
    {U : Type} {F : FullTables U} (hF : F.Fits (d.inputs ++ d.present p)) (hf : (d.declsAt all p).Fits F.kept) {post : Table → Prop}
    (H : ∀ E', E.Varies E' → GoogleSql.Core.Closure.Holds E' (d.stages.closure p) (d.trees.final d.target) F.kept post) {res}
    (hv : d.Ev cs p E F res) :
    ∃ t, res = .ok t ∧ post t :=
  (step_sound h hc).preserved p ha hE hF hf H hv

/-- **Columns without value semantics do not matter**: two inputs that differ in such columns only permit the same outcomes.

題名: 値の意味を持たない型の列の中身だけが違う 2 つの入力では、渡された変換の SQL に許される結果は同じである

2 つの入力は、どちらも宣言された列のとおりに並び、値の意味を持つ列の内容が、行の数と順序も含めて等しいとする。このとき、解析木の意味で
許される結果は、成功して得られる行も、エラーも、ちょうど同じである。利用者が、使わない列ごとの前提を書く必要は無い。

解析木の意味では、このような列に値が無く、読む式には許される結果が無い。変換が受け付けた SQL がこのような列を読まないことは、許される
結果が必ずあること（`step_run`）と合わせて言える。

述べていないこと: 解析木の意味が GoogleSQL の意味であること。解析器が知らない型の列。そのような列を持つ表を読む文は、変換が断る。

変数:
* `d` — 渡された変換
* `cs` — 渡された契約の全体
* `p` — 場合。例: どのテーブルも既に在り、全件更新は求められていない
* `E` — 日付と、外部の処理の答え
* `U` — 値の意味を持たない列の値。例: `NUMERIC` の値
* `F`、`F'` — すべての列を持つ入力テーブル。例: `raw.orders` の `NUMERIC` の列だけが違う 2 つの内容
* `n` — 入力として宣言されていない名前
* `res` — 解析木の意味で許される、対象の内容か、エラー -/
theorem unread_irrelevant (d : Delivered) (cs : List ContractDecl) (p : String → GoogleSql.Core.Branch) (E : RunWorld) {U : Type} {F F' : FullTables U}
    (hF : F.Fits (d.inputs ++ d.present p)) (hF' : F'.Fits (d.inputs ++ d.present p)) (hk : ∀ t ∈ d.inputs ++ d.present p, F.kept t.table = F'.kept t.table)
    (hn : ∀ n, n ∉ (d.inputs ++ d.present p).map (·.table) → F n = F' n) (res : Except GoogleSql.Core.Err Table) :
    d.Ev cs p E F res ↔
      d.Ev cs p E F' res := by
  unfold Delivered.Ev; rw [FullTables.stored_eq hF hF' hk hn]

/-- **The SQL of this run has a run**: `step_preserved` is not empty.

題名: 渡された変換の SQL には、解析木の意味で許される実行が必ずある

契約に従うどの外部の処理についても、型の合う呼び出しの答えを何も変えずに、解析木の意味で許される、対象の内容かエラーがあるようにできる。変えるのは、
型の合わない呼び出しへの答えだけである（契約は、そのような呼び出しについて何も述べない）。したがって、変換が受け付けた SQL の中に、意味の決まりが無い
書き方が残っていて、そのために `step_preserved` が空虚に成り立つことは無い。

述べていないこと: エラーの無い実行が存在すること。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `cs` — 渡された契約の全体
* `p` — 場合。例: どのテーブルも既に在り、全件更新は求められていない
* `all` — プロジェクトの契約の定数
* `E` — 日付と、外部の処理の答え
* `F` — すべての列を持つ入力テーブル
* `U` — 値の意味を持たない列の値 -/
theorem step_run (h : step sha i = .done format toFile d) {cs : List ContractDecl} (hc : contractsOf sha i = .ok cs) (p : String → GoogleSql.Core.Branch)
    {all : List GoogleSql.Core.Contract} (ha : d.ContractsOk all) {E : RunWorld} (hE : E.Conforms (d.declsAt all p).contracts)
    {U : Type} {F : FullTables U} (hF : F.Fits (d.inputs ++ d.present p)) :
    ∃ E' : RunWorld, E'.env = E.env ∧ E'.Conforms (d.declsAt all p).contracts ∧
      (∀ c ∈ (d.declsAt all p).contracts, ∀ s a, c.TypedArgs a → E'.ext s c.callee a = E.ext s c.callee a) ∧
      ∃ res, d.Ev cs p E' F res :=
  (step_sound h hc).run p ha hE hF

/-- **What the SQL as written gives in the model, the trees of the SQL permit**: the way back of `step_preserved`.

題名: 渡された変換を書かれたとおりに実行して得られる結果は、解析器の木の意味でも許される結果である

条件を書かれた位置のまま評価する実行（`Closure.written`）が成功したとき、その対象の行は、同じ時刻と組み込み関数の値、外部の処理の同じ答え、同じ入力テーブルの下で、
解析木の意味でも、同じ行の同じ並びとして得られる。だから、この実行で要件を破る結果が見つかれば、それは渡された SQL の結果であり、変換が
作り出したものではない。

失敗した実行については、`step_failed` が述べる。

述べていないこと: 条件を早く評価する実行の結果が、解析木の意味で許されること。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `cs` — 渡された契約の全体
* `p` — 場合。例: どのテーブルも既に在り、全件更新は求められていない
* `all` — プロジェクトの契約の定数
* `E` — 日付と、外部の処理の答え
* `F` — すべての列を持つ入力テーブル
* `db` — `F` の、形式モデルから見た内容。例: 反例の入力
* `U` — 値の意味を持たない列の値
* `st` — エンジンの選択 -/
theorem step_realized (h : step sha i = .done format toFile d) {cs : List ContractDecl} (hc : contractsOf sha i = .ok cs) (p : String → GoogleSql.Core.Branch)
    {all : List GoogleSql.Core.Contract} (ha : d.ContractsOk all) {E : RunWorld} (hE : E.Conforms (d.declsAt all p).contracts)
    {U : Type} {F : FullTables U} (hF : F.Fits (d.inputs ++ d.present p)) {db : Database} (hk : ∀ t ∈ d.inputs ++ d.present p, F.kept t.table = db t.table)
    (hf : (d.declsAt all p).Fits db) (st : Nat → GoogleSql.Core.Step) (hok : ((d.stages.closure p).written E (d.trees.final d.target) st db).ok = true) :
    d.Ev cs p E F
      (.ok ((d.stages.closure p).written E (d.trees.final d.target) st db).rows) :=
  (step_sound h hc).realized p ha hE hF hk hf st hok

/-- **Where the SQL as written fails in the model, the trees of the SQL permit an error**: the other half of `step_realized`.

題名: 渡された変換を書かれたとおりに実行して失敗する入力では、解析器の木の意味でも、エラーになる実行が許される

条件を書かれた位置のまま評価する実行（`Closure.written`）が失敗したとき、同じ時刻と組み込み関数の値、外部の処理の同じ答え、同じ入力テーブルの下で、解析木の意味でも、
対象の内容の代わりにエラーで終わる実行がある。だから、この実行で正常実行が破れれば、それは渡された SQL の意味でも破れている。外部の処理の答えは、
型の合わない呼び出しについてだけ変えることがある（契約は、そのような呼び出しについて何も述べない。`step_run` と同じ）。

述べていないこと: 解析木の意味で許されるエラーが、形式モデルの実行が記録したものと同じ種類で、同じ場所にあること。形式モデルが失敗とともに記録するエラーの
一覧には、条件で除かれる行を先に評価したときのエラーも入り、解析木の意味はそれを許さない。条件を早く評価する実行だけで起こる失敗が、解析木の意味で許されること。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `cs` — 渡された契約の全体
* `p` — 場合。例: どのテーブルも既に在り、全件更新は求められていない
* `all` — プロジェクトの契約の定数
* `E` — 日付と、外部の処理の答え
* `F` — すべての列を持つ入力テーブル
* `db` — `F` の、形式モデルから見た内容。例: 反例の入力
* `U` — 値の意味を持たない列の値
* `st` — エンジンの選択 -/
theorem step_failed (h : step sha i = .done format toFile d) {cs : List ContractDecl} (hc : contractsOf sha i = .ok cs) (p : String → GoogleSql.Core.Branch)
    {all : List GoogleSql.Core.Contract} (ha : d.ContractsOk all) {E : RunWorld} (hE : E.Conforms (d.declsAt all p).contracts)
    {U : Type} {F : FullTables U} (hF : F.Fits (d.inputs ++ d.present p)) {db : Database} (hk : ∀ t ∈ d.inputs ++ d.present p, F.kept t.table = db t.table)
    (hf : (d.declsAt all p).Fits db) (st : Nat → GoogleSql.Core.Step) (hok : ((d.stages.closure p).written E (d.trees.final d.target) st db).ok = false) :
    ∃ E' : RunWorld, E'.env = E.env ∧ E'.Conforms (d.declsAt all p).contracts ∧
      (∀ c ∈ (d.declsAt all p).contracts, ∀ s a, c.TypedArgs a → E'.ext s c.callee a = E.ext s c.callee a) ∧
      ∃ e, d.Ev cs p E' F (.error e) :=
  (step_sound h hc).failed p ha hE hF hk hf st hok

/-! ## Inputs that change during the run

An external input is written by others, at any time. `H n` is what the statement `n` finds. The goals are about one database `F`, in which every
reading has a name of its own. -/

/-- 意味: 場合 `p` に、渡された変換の SQL を、入力が変わってよい実行で実行した後の、対象の内容か、エラーとして許されるもの。`H n` は、文 `n` の見つける、入力テーブルと、実行の前の状態。
対象がビューなら、`H d.target` は、実行の後に対象を読む文の見つける内容。 -/
def Delivered.EvAt (d : Delivered) (cs : List ContractDecl) (p : String → GoogleSql.Core.Branch) (E : RunWorld) {U : Type} (H : String → FullTables U)
    (res : Except GoogleSql.Core.Err Table) : Prop :=
  GoogleSql.Tree.Pipeline.EvAt (fun n => (H n).stored) (fun n => GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at n) n) (d.trees.nodes p) (d.trees.final d.target) res

/-- 意味: `d` のパイプラインに、対象がビューなら、それを読む文を加えたもの。 -/
def Delivered.read (d : Delivered) : GoogleSql.Tree.Stages := d.trees.withReader d.target

/-- 意味: 場合 `p` に、文 `k` が、ビューを通してでも、`m` を読むこと。 -/
def Delivered.Reads (d : Delivered) (p : String → GoogleSql.Core.Branch) (k m : String) : Prop := d.read.runs p k ∧ d.read.readsIn d.readers p k m = true

/-- 意味: `F` が、`H` のどの読み取りの内容も、その読み取りの名前で持つこと。読み取りの名前は `Stages.nameIn` が決める。例: 文 `mart.sales` の読む `raw.orders` は、ほかにも読む文が
あれば `raw.orders@mart.sales`、無ければ `raw.orders`。 -/
def Delivered.Holds (d : Delivered) (p : String → GoogleSql.Core.Branch) {U : Type} (H : String → FullTables U) (F : FullTables U) : Prop :=
  ∀ k m, d.Reads p k m → H (GoogleSql.Tree.finder d.target k) m = F (d.read.nameIn d.readers p k m)

theorem step_separate (h : step sha i = .done format toFile d) {cs : List ContractDecl} (hc : contractsOf sha i = .ok cs) : d.Separate cs := by
  obtain ⟨f, hf, hs⟩ := run_separate (step_done h)
  cases (fixed_facts hf).contracts.symm.trans hc
  exact hs

/-- The goals are about a translation whose model was converted from its trees. -/
theorem Delivered.Separate.sound {d : Delivered} {cs : List ContractDecl} (hs : d.Separate cs) (hd : d.Sound cs) : d.goal.Sound cs := by
  obtain ⟨-, e2, -⟩ := d.goal_same
  rcases hs.goal with ⟨-, h⟩ | ⟨⟨L, hL, hn⟩, ht, -, hf, -⟩
  · rw [h]; exact hd
  · have e1 := d.goal_same.1
    rw [← ht, ← e1] at hL
    obtain ⟨h1, h2⟩ := stages_agree hL hn hf.states
    refine ⟨fun p => ?_, fun p => ?_, hf.distinct, fun n => by rw [h1]; exact GoogleSql.Tree.stagesOf_final hL n⟩
    · rw [← h2, h1]; exact GoogleSql.Tree.Stages.conv_case hL p
    · have := hd.known p
      unfold Delivered.caseDecls at this ⊢
      rw [e2]; exact this

private theorem given_tables (D : GoogleSql.Tree.Decls) (T) : ∀ args, GoogleSql.Tree.meaning.Given { D with tables := T } args = GoogleSql.Tree.meaning.Given D args
  | [] => rfl
  | .scalar v :: as => by simp only [GoogleSql.Tree.meaning.Given, given_tables D T as]
  | .model n i :: as => by simp only [GoogleSql.Tree.meaning.Given, given_tables D T as]; rfl
  | .relation rows :: as => by simp only [GoogleSql.Tree.meaning.Given, given_tables D T as]

/-- What a function means does not depend on which tables are declared. -/
theorem meaning_tables (D : GoogleSql.Tree.Decls) (T) (w : GoogleSql.Core.World) (n : String) :
    GoogleSql.Tree.meaning { D with tables := T } w n = GoogleSql.Tree.meaning D w n := by
  unfold GoogleSql.Tree.meaning
  rw [show GoogleSql.Tree.meaning.Given { D with tables := T } = GoogleSql.Tree.meaning.Given D from funext (given_tables D T)]
  rfl

/-- 題名: 証明目標の形式モデルの表す SQL は、入力が文ごとに変わってよい、この実行の SQL と、同じ結果を許す

**Both directions**: what is proved over one database holds however the inputs change while the pipeline runs, and a counterexample is a history of
the inputs.

変数:
* `d` — 渡された変換
* `cs` — 渡された契約の全体
* `p` — 場合
* `E` — 日付と、外部の処理の答え
* `H` — 文ごとに、その見つける入力テーブルの内容
* `F` — どの読み取りの内容も、その名前で持つ、1 つのデータベース
* `U` — 値の意味を持たない列の値
* `res` — 対象の内容か、エラー -/
theorem Delivered.Separate.ev {d : Delivered} {cs : List ContractDecl} (hs : d.Separate cs) (p : String → GoogleSql.Core.Branch) (E : RunWorld) {U : Type}
    {H : String → FullTables U} {F : FullTables U} (hF : d.Holds p H F) (res : Except GoogleSql.Core.Err Table) : d.EvAt cs p E H res ↔ d.goal.Ev cs p E F res := by
  have key := hs.good.result_same hs.settled p (T := fun n => (H n).stored) (T' := F.stored)
    (M := fun n => GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at n) n) (fun k hk m hm r => by
      have := hF k m ⟨hk, hm⟩
      simp only [FullTables.stored, GoogleSql.Tree.Tables.stored, Delivered.read] at this ⊢
      rw [this]) res
  refine key.trans ?_
  have e2 : (fun n => GoogleSql.Tree.meaning (d.goal.caseDecls cs p) (E.at n) n) = fun n => GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at n) n := by
    funext n
    unfold Delivered.caseDecls; rw [d.goal_same.2.1]
    exact meaning_tables ({ Translate.treeDecls (d.inputs ++ d.present p) cs with contracts := d.contracts.map (·.contract) }) _ _ _
  unfold Delivered.Ev
  rw [e2, d.goal_same.1]
  rcases hs.goal with ⟨h1, h2⟩ | ⟨-, h2, -⟩
  · rw [h2, GoogleSql.Tree.splitFor_nodes_none h1]
  · rw [h2, GoogleSql.Tree.splitFor_final]

theorem Delivered.Separate.fit {d : Delivered} {cs : List ContractDecl} (hs : d.Separate cs) (hd : d.Checked) : d.goal.Fit := by
  rcases hs.goal with ⟨-, h⟩ | ⟨-, -, -, h, -⟩
  · rw [h]; exact hd.fit
  · exact h

/-- No two tables of the goals share a name. -/
theorem Delivered.Separate.tables {d : Delivered} {cs : List ContractDecl} (hs : d.Separate cs) (hn : ((d.inputs ++ d.states).map (·.table)).Nodup) :
    ((d.goal.inputs ++ d.goal.states).map (·.table)).Nodup := by
  rcases hs.goal with ⟨-, h⟩ | ⟨-, -, -, -, h, -⟩
  · rw [h]; exact hn
  · exact h

theorem Delivered.tied_one {d : Delivered} {x : String × List String} (hx : x ∈ d.tied) {m : String} (hm : m ∈ x.2) : x = (x.1, [m]) := by
  obtain ⟨t, ht, hx⟩ := List.mem_filterMap.1 hx
  split at hx
  · cases hx; rw [List.mem_singleton.1 hm]
  · cases hx

/-- 意味: 1 回の実行で、文ごとに見つける入力の内容 `H` が、起こりうるものであること。どの文も、宣言のとおりのテーブルを見つける。違ってよいのは外部の入力の内容だけで、実行の前の状態と、
1 つに決まった過去の時点の版は、どの文にも同じである。1 つの SQL の文は、いくつかの問い合わせになっていても、1 つの時点の内容を見つける。前までの実行が残した内容の名前（`Delivered.tied`）は、それを残したテーブルの、実行の前の行を持つ。

例: 文 `mart.a` は、朝の `raw.orders` を、文 `mart.b` は、行の加わった昼の `raw.orders` を見つける。 -/
structure Delivered.History (d : Delivered) (p : String → GoogleSql.Core.Branch) {U : Type} (H : String → FullTables U) : Prop where
  fits : ∀ k, (H k).Fits (d.inputs ++ d.present p)
  absent : ∀ k, ∀ t ∈ d.states, (p t.table).present = (H k t.table).isSome
  same : ∀ k k' m, varies d.steady (d.inputs.map (·.table)) m = false → H k m = H k' m
  one : ∀ k k', d.trees.sameStatement p k k' → H k = H k'
  tied : ∀ k, ∀ x ∈ d.tied, ∀ m ∈ x.2, (H k).kept x.1 = (H k).kept m

/-- The reader of a target that is a view is a statement of its own. -/
theorem Delivered.finder_same (d : Delivered) {cs : List ContractDecl} (hs : d.Separate cs) {p : String → GoogleSql.Core.Branch} {α : Type} {H : String → α}
    (hH : ∀ k k', d.trees.sameStatement p k k' → H k = H k') {k k' : String} (h : (d.trees.withReader d.target).sameStatement p k k') :
    H (GoogleSql.Tree.finder d.target k) = H (GoogleSql.Tree.finder d.target k') := by
  have off : ∀ {e : String × GoogleSql.Tree.Stage}, e ∈ d.trees → ∀ x ∈ e.2.nodes e.1 (p e.1), x.name ≠ GoogleSql.Tree.readerName := by
    intro e he x hx e1
    have hm : GoogleSql.Tree.readerName ∈ d.trees.names := List.mem_flatMap.2 ⟨e, he, e1 ▸ GoogleSql.Tree.Stage.nodes_names hx⟩
    have hn := hs.good.nodup
    have hs := hs.settled
    unfold GoogleSql.Tree.Stages.settled at hs
    unfold GoogleSql.Tree.Stages.withReader at hn
    cases hv : d.trees.viewed? d.target with
    | none => rw [hv] at hs; simp [hm] at hs
    | some s =>
      rw [hv] at hn
      rw [GoogleSql.Tree.Stages.names, List.flatMap_append] at hn
      exact (List.nodup_append.1 hn).2.2 _ hm _ (by simp [GoogleSql.Tree.Stage.names, GoogleSql.Tree.Stage.made]) rfl
  obtain ⟨e, he, ⟨x, hx, h1, rfl⟩, ⟨y, hy, h2, rfl⟩, h3⟩ := h
  have he : e ∈ d.trees ∨ ∃ s, e = (GoogleSql.Tree.readerName, GoogleSql.Tree.Stage.single false s) := by
    unfold GoogleSql.Tree.Stages.withReader at he
    split at he
    · rcases List.mem_append.1 he with h | h
      · exact .inl h
      · exact .inr ⟨_, List.mem_singleton.1 h⟩
    · exact .inl he
  rcases he with he | ⟨s, rfl⟩
  · unfold GoogleSql.Tree.finder
    rw [ite_eq_right (off he x hx), ite_eq_right (off he y hy)]
    exact hH _ _ ⟨e, he, ⟨x, hx, h1, rfl⟩, ⟨y, hy, h2, rfl⟩, h3⟩
  · simp only [GoogleSql.Tree.Stage.nodes, List.mem_singleton] at hx hy
    rw [hx, hy]

/-- 意味: `k` が、場合 `p` にパイプラインが実行する文の名前であること。対象がビューなら、パイプラインの後にそれを読む文も数え、その名前は対象の名前。 -/
def Delivered.Finds (d : Delivered) (p : String → GoogleSql.Core.Branch) (k : String) : Prop := ∃ j, d.read.runs p j ∧ k = GoogleSql.Tree.finder d.target j

/-- In every case there is a statement that runs: the one that makes the target, or the one that reads it. -/
theorem step_finds (h : step sha i = .done format toFile d) {cs : List ContractDecl} (hs : d.Separate cs) (p : String → GoogleSql.Core.Branch) : ∃ k, d.Finds p k := by
  suffices ∃ j, d.read.runs p j from this.elim fun j h => ⟨_, j, h, rfl⟩
  have hs := hs.settled
  unfold GoogleSql.Tree.Stages.settled at hs
  unfold Delivered.read GoogleSql.Tree.Stages.withReader
  cases hv : d.trees.viewed? d.target with
  | some s =>
    exact ⟨_, _, List.mem_flatMap.2 ⟨(GoogleSql.Tree.readerName, .single false s.read), List.mem_append_right _ (.head _), .head _⟩, rfl, rfl⟩
  | none =>
    rw [hv] at hs
    simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hs
    obtain ⟨f, _, _, -, -, -, -, -, -, -, -, ⟨_, hconv, -⟩, -⟩ := run_facts (step_done h)
    obtain ⟨-, -, ⟨x, hx, h4, h5, -⟩, hsc⟩ := GoogleSql.Tree.Stages.conv_ok hconv
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx
    have hne := step_target_own h n hn h4
    obtain ⟨-, -, -, hf, -⟩ := step_made h n hn hne p
    have hq : n.source.query? = none := by
      cases hq : n.source.query? with
      | none => rfl
      | some q =>
        have hu : n.source.isUpdate = false := by cases hu : n.source <;> simp_all [GoogleSql.Tree.Stage.query?, GoogleSql.Tree.Stage.isUpdate]
        rw [hu] at hf
        have h1 := hs.1
        rw [← h4, show d.trees.final n.name = n.name from hf] at h1
        have h2 := (List.mem_filter.1 h1).2
        simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h2
        exact absurd (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hx, by simp [hq]⟩, rfl⟩) h2
    obtain ⟨v, ho⟩ := Option.ne_none_iff_exists'.1 hne
    obtain ⟨y, hy, h1, -⟩ := GoogleSql.Tree.stagesConv_last p hsc _ hx (by cases hu : n.source <;> simp_all [GoogleSql.Tree.Stage.query?, GoogleSql.Tree.Stage.isView] <;> split at hq <;> simp_all)
      (by cases hu : n.source <;> simp_all [GoogleSql.Tree.Stage.query?, GoogleSql.Tree.Stage.isCached]) v ho
    exact ⟨_, y, List.mem_flatMap.2 ⟨_, hx, hy⟩, h1, rfl⟩

/-- 題名: 証明目標は、入力のどんな変わり方も含む

文ごとに違う内容の入力を見つける、どの実行にも、証明目標の語る 1 つのデータベースがある。それは、読み取りの名前ごとにその内容を持ち、宣言のとおりで、実行の前の状態の有無も、
場合のとおりである。だから、証明された要件は、実行の途中で入力がどう変わっても成り立つ。変わり方を限るのは、作成者の書く前提だけである。

変数:
* `d` — 渡された変換
* `cs` — 渡された契約の全体
* `p` — 場合
* `H` — 文ごとに、その見つける内容
* `k₀` — 場合 `p` に実行する、どれか 1 つの文の名前。`step_finds` が、いつも在ることを述べる
* `k` — 実行する文の名前
* `U` — 値の意味を持たない列の値 -/
theorem Delivered.Separate.covers {d : Delivered} {cs : List ContractDecl} (hs : d.Separate cs) {p : String → GoogleSql.Core.Branch} {U : Type} {H : String → FullTables U}
    (hH : d.History p H) {k₀ : String} (hk₀ : d.Finds p k₀) :
    ∃ F : FullTables U, d.Holds p H F ∧ F.Fits (d.goal.inputs ++ d.goal.present p) ∧ (∀ t ∈ d.goal.states, (p t.table).present = (F t.table).isSome) ∧
      (∀ t ∈ d.inputs ++ d.states, ∃ k, d.Finds p k ∧ F t.table = H k t.table) ∧ ∀ a ∈ d.readers.added, ∃ k, d.Finds p k ∧ F a.2 = H k a.1 := by
  obtain ⟨F, h1, h2⟩ := hs.good.every_history p (fun k m => H (GoogleSql.Tree.finder d.target k) m)
    (fun y => match d.readers.added.find? (·.2 == y) with | some a => H k₀ a.1 | none => H k₀ y) (fun k k' _ _ m hm => hH.same _ _ m hm)
    (fun k k' h => funext fun m => congrFun (d.finder_same hs hH.one h) m)
  have plain : ∀ y, (∀ a ∈ d.readers.added, a.2 ≠ y) → ∃ k, d.Finds p k ∧ F y = H k y := by
    intro y hy
    by_cases h : ∃ k m, d.Reads p k m ∧ d.read.nameIn d.readers p k m = y
    · obtain ⟨k, m, ⟨hk, hm⟩, e⟩ := h
      have := h1 k hk m hm
      obtain rfl := hs.good.reading_plain p hk e hy
      exact ⟨_, ⟨k, hk, rfl⟩, (congrArg F e).symm.trans this⟩
    · refine ⟨k₀, hk₀, (h2 y fun k hk m hm e => h ⟨k, m, ⟨hk, hm⟩, e⟩).trans ?_⟩
      rw [List.find?_eq_none.2 fun a ha => by simpa using hy a ha]
  have named : ∀ a ∈ d.readers.added, ∃ k, d.Finds p k ∧ F a.2 = H k a.1 := by
    intro a ha
    by_cases h : ∃ k m, d.Reads p k m ∧ d.read.nameIn d.readers p k m = a.2
    · obtain ⟨k, m, ⟨hk, hm⟩, e⟩ := h
      have := h1 k hk m hm
      obtain rfl := hs.good.reading_of p hk hm e ha
      exact ⟨_, ⟨k, hk, rfl⟩, (congrArg F e).symm.trans this⟩
    · refine ⟨k₀, hk₀, (h2 a.2 fun k hk m hm e => h ⟨k, m, ⟨hk, hm⟩, e⟩).trans ?_⟩
      cases hf : d.readers.added.find? (·.2 == a.2) with
      | none => exact absurd (List.find?_eq_none.1 hf a ha) (by simp)
      | some b => dsimp only; rw [hs.good.one b (List.mem_of_find?_eq_some hf) a ha (by simpa using List.find?_some hf)]
  have fresh : ∀ t ∈ d.inputs ++ d.states, ∀ a ∈ d.readers.added, a.2 ≠ t.table := by
    intro t ht a ha e
    rcases hs.goal with ⟨h, -⟩ | ⟨-, -, -, -, -, -, h⟩
    · rw [h] at ha; cases ha
    · exact (h a ha).1 (e ▸ List.mem_map_of_mem ht)
  have states : d.goal.states = d.states := by
    rcases hs.goal with ⟨-, h⟩ | ⟨-, -, -, -, -, h, -⟩
    · rw [h]
    · exact h
  have kept : ∀ t ∈ d.states, ∃ k, d.Finds p k ∧ F t.table = H k t.table := by
    intro t ht
    exact plain _ (fresh t (List.mem_append_right _ ht))
  refine ⟨F, fun k m h => (h1 k h.1 m h.2).symm, ?_, ?_, fun t ht => plain _ (fresh t ht), named⟩
  · have hin : ∀ t ∈ d.inputs, ∃ rows, F t.table = some rows ∧ ∀ r ∈ rows, r.Fits t.columns := by
      intro t ht
      obtain ⟨k, -, e⟩ := plain _ (fresh t (List.mem_append_left _ ht))
      rw [e]; exact hH.fits k t (List.mem_append_left _ ht)
    intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · rcases hs.goal with ⟨-, h⟩ | ⟨-, -, h, -⟩
      · rw [h] at ht; exact hin t ht
      · rw [h] at ht
        obtain ⟨u, hu, ht⟩ := List.mem_flatMap.1 ht
        rcases List.mem_cons.1 ht with rfl | ht
        · exact hin t hu
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 hy)
          obtain ⟨ha, e⟩ := List.mem_filter.1 ha
          obtain ⟨k, -, e'⟩ := named a ha
          obtain ⟨rows, h1, h2⟩ := hH.fits k u (List.mem_append_left _ hu)
          exact ⟨rows, by rw [show ({ u with table := a.2 } : Schema.Table).table = a.2 from rfl, e', show a.1 = u.table by simpa using e]; exact h1, h2⟩
    · have ht : t ∈ d.present p := by unfold Delivered.present at ht ⊢; rwa [states] at ht
      obtain ⟨k, -, e⟩ := kept t (List.mem_filter.1 ht).1
      rw [e]; exact hH.fits k t (List.mem_append_right _ ht)
  · intro t ht
    rw [states] at ht
    obtain ⟨k, -, e⟩ := kept t ht
    rw [e]; exact hH.absent k t ht

/-- 題名: 複数の文が読む入力の、テーブル名だけの名前の内容は、どの読み取りの内容であってもよい

**The plain name is no hidden choice.** A database of the goals, with the content of any reading put under the plain name, is a database of the goals for the same
history. So a requirement that writes the plain name is proved only if it holds whichever reading is meant.

変数:
* `d` — 渡された変換
* `cs` — 渡された契約の全体
* `p` — 場合
* `H` — 文ごとに、その見つける内容
* `F` — 証明目標の語るデータベース
* `t` — 複数の文が読む入力。例: `raw.orders`
* `r` — その読み取りの名前の 1 つ。例: `raw.orders@mart.sales`
* `U` — 値の意味を持たない列の値 -/
theorem Delivered.Separate.plain_any {d : Delivered} {cs : List ContractDecl} (hs : d.Separate cs) (hn : ((d.inputs ++ d.states).map (·.table)).Nodup)
    {p : String → GoogleSql.Core.Branch} {U : Type} {H : String → FullTables U} {F : FullTables U} (hH : d.Holds p H F) (hF : F.Fits (d.goal.inputs ++ d.goal.present p))
    (ha : ∀ t ∈ d.goal.states, (p t.table).present = (F t.table).isSome) {t r : String} (ht : t ∈ d.inputs.map (·.table)) (hr : (t, r) ∈ d.readers.added) :
    let F' : FullTables U := fun n => if n = t then F r else F n
    d.Holds p H F' ∧ F'.Fits (d.goal.inputs ++ d.goal.present p) ∧ ∀ t ∈ d.goal.states, (p t.table).present = (F' t.table).isSome := by
  intro F'
  have none : ∀ k m, d.Reads p k m → d.read.nameIn d.readers p k m ≠ t := fun k m hk e => by
    obtain ⟨q, hq, h1, -⟩ := hs.good.runs p hk.1
    have hm := (GoogleSql.Tree.Readers.readsIn_of h1).1 hk.2
    rw [show d.read.nameIn d.readers p k = q.name from GoogleSql.Tree.Readers.nameIn_of h1] at e
    rcases GoogleSql.Tree.Readers.name_cases q m with ⟨-, a⟩ | a
    · obtain rfl : m = t := a.symm.trans e
      exact hs.good.plain q hq _ hr hm e
    · have ha := GoogleSql.Tree.Readers.added_of hq a
      rcases hs.goal with ⟨h, -⟩ | ⟨-, -, -, -, -, -, h⟩
      · rw [h] at ha; cases ha
      · exact (h _ ha).1 (by rw [List.map_append]; exact List.mem_append_left _ (e ▸ ht))
  have other : ∀ n, n ≠ t → F' n = F n := fun n h => ite_eq_right h
  rcases hs.goal with ⟨h, -⟩ | ⟨-, -, hi, -, hn', hst, -⟩
  · rw [h] at hr; cases hr
  have off : ∀ x ∈ d.goal.states, x.table ≠ t := by
    intro x hx e
    rw [hst] at hx
    rw [List.map_append] at hn
    exact (List.nodup_append.1 hn).2.2 _ ht _ (List.mem_map_of_mem hx) e.symm
  refine ⟨fun k m hk => (hH k m hk).trans (other _ (none k m hk)).symm, fun x hx => ?_, fun x hx => by rw [other _ (off x hx)]; exact ha x hx⟩
  by_cases e : x.table = t
  · rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
      have same : x = u := GoogleSql.Tree.unique_of_nodup (List.nodup_append.1 (by rw [List.map_append] at hn'; exact hn')).1 hx
        (by rw [hi]; exact List.mem_flatMap.2 ⟨u, hu, .head _⟩) e
      subst same
      obtain ⟨rows, h1, h2⟩ := hF { x with table := r } (List.mem_append_left _ (by
        rw [hi]
        exact List.mem_flatMap.2 ⟨x, hu, .tail _ (List.mem_map.2 ⟨r, List.mem_eraseDups.2 (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hr, by simp⟩, rfl⟩), rfl⟩)⟩))
      exact ⟨rows, (ite_eq_left rfl).trans h1, h2⟩
    · exact absurd e (off x (List.mem_filter.1 hx).1)
  · rw [other _ e]; exact hF x hx

/-- Every input with several readings, and the readings, are inputs of the goals. -/
theorem Delivered.Separate.among_added {d : Delivered} {cs : List ContractDecl} (hs : d.Separate cs) :
    ∀ x ∈ d.among, x.1 ∈ d.inputs.map (·.table) ∧ x.2 ≠ [] ∧ ∀ r ∈ x.2, (x.1, r) ∈ d.readers.added := by
  intro x hx
  rw [hs.among] at hx
  obtain ⟨t, ht, hx⟩ := List.mem_filterMap.1 hx
  dsimp only at hx
  split at hx
  · cases hx
  · rename_i hn
    cases hx
    refine ⟨List.mem_map_of_mem ht, fun e => hn (List.isEmpty_iff.2 e), fun r hr => ?_⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 hr)
    obtain ⟨ha, e⟩ := List.mem_filter.1 ha
    rwa [← beq_iff_eq.1 e]

theorem Delivered.Separate.among_goal {d : Delivered} {cs : List ContractDecl} (hs : d.Separate cs) :
    ∀ x ∈ d.among, x.1 ∈ d.goal.inputs.map (·.table) ∧ x.2 ≠ [] ∧ ∀ r ∈ x.2, r ∈ d.goal.inputs.map (·.table) := by
  intro x hx
  obtain ⟨h1, h2, h3⟩ := hs.among_added x hx
  obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ h2
  rcases hs.goal with ⟨h, -⟩ | ⟨-, -, hi, -⟩
  · have := h3 r hr; rw [h] at this; cases this
  · obtain ⟨t, ht, e⟩ := List.mem_map.1 h1
    rw [hi]
    refine ⟨List.mem_map.2 ⟨t, List.mem_flatMap.2 ⟨t, ht, .head _⟩, e⟩, h2, fun r hr => List.mem_map.2 ⟨{ t with table := r }, List.mem_flatMap.2 ⟨t, ht, .tail _ ?_⟩, rfl⟩⟩
    exact List.mem_map.2 ⟨r, List.mem_eraseDups.2 (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨h3 r hr, by simp [e]⟩, rfl⟩), rfl⟩

/-- 題名: 複数の文が読むどの入力についても、テーブル名だけの名前が指す読み取りを、入力ごとに自由に選べる

**What the goals say of the plain names is no premise about the real tables**: for every choice of one reading per input there is a database of the goals for the
same history, in which each plain name has the content of the chosen reading, and nothing else is changed. So a requirement that writes a plain name is
proved only if it holds whichever reading is meant, unless an assumption of the author ties the name to a reading (`Verify.unchanged`).

変数:
* `d` — 渡された変換
* `cs` — 渡された契約の全体
* `p` — 場合
* `H` — 文ごとに、その見つける内容
* `F` — 証明目標の語るデータベース
* `chosen` — 入力ごとに選んだ読み取り。例: `raw.orders` に `raw.orders@mart.sales`
* `F'` — テーブル名だけの名前が、選んだ読み取りの内容を持つデータベース
* `U` — 値の意味を持たない列の値 -/
theorem Delivered.Separate.named_any {d : Delivered} {cs : List ContractDecl} (hs : d.Separate cs) (hn : ((d.inputs ++ d.states).map (·.table)).Nodup)
    {p : String → GoogleSql.Core.Branch} {U : Type} {H : String → FullTables U} {F : FullTables U} (hH : d.Holds p H F) (hF : F.Fits (d.goal.inputs ++ d.goal.present p))
    (ha : ∀ t ∈ d.goal.states, (p t.table).present = (F t.table).isSome) (chosen : String → String) (hc : ∀ x ∈ d.among, chosen x.1 ∈ x.2) :
    ∃ F' : FullTables U, d.Holds p H F' ∧ F'.Fits (d.goal.inputs ++ d.goal.present p) ∧ (∀ t ∈ d.goal.states, (p t.table).present = (F' t.table).isSome) ∧
      (∀ x ∈ d.among, F' x.1 = F (chosen x.1)) ∧ ∀ n, n ∉ d.among.map (·.1) → F' n = F n := by
  have fresh : ∀ x ∈ d.among, ∀ r ∈ x.2, r ∉ d.inputs.map (·.table) := by
    intro x hx r hr h
    have h3 := (hs.among_added x hx).2.2 r hr
    rcases hs.goal with ⟨e, -⟩ | ⟨-, -, -, -, -, -, e⟩
    · rw [e] at h3; cases h3
    · exact (e _ h3).1 (List.map_append ▸ List.mem_append_left _ h)
  suffices ∀ l : List (String × List String), (∀ x ∈ l, x ∈ d.among) → ∃ F' : FullTables U, d.Holds p H F' ∧ F'.Fits (d.goal.inputs ++ d.goal.present p) ∧
      (∀ t ∈ d.goal.states, (p t.table).present = (F' t.table).isSome) ∧ (∀ x ∈ l, F' x.1 = F (chosen x.1)) ∧ ∀ n, n ∉ l.map (·.1) → F' n = F n from
    this d.among fun _ h => h
  intro l
  induction l with
  | nil => exact fun _ => ⟨F, hH, hF, ha, nofun, fun _ _ => rfl⟩
  | cons x l ih =>
    intro hl
    obtain ⟨G, h1, h2, h3, h4, h5⟩ := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have hx := hl x (.head _)
    obtain ⟨k1, -, k3⟩ := hs.among_added x hx
    obtain ⟨g1, g2, g3⟩ := hs.plain_any hn h1 h2 h3 k1 (k3 _ (hc x hx))
    have key : G (chosen x.1) = F (chosen x.1) := h5 _ fun h => by
      obtain ⟨y, hy, e⟩ := List.mem_map.1 h
      exact fresh x hx _ (hc x hx) (e ▸ (hs.among_added y (hl y (List.mem_cons_of_mem _ hy))).1)
    refine ⟨_, g1, g2, g3, fun y hy => ?_, fun n h => ?_⟩
    · by_cases e : y.1 = x.1
      · simp only [e, ↓reduceIte, key]
      · refine (ite_eq_right e).trans ?_
        rcases List.mem_cons.1 hy with rfl | hy
        · exact absurd rfl e
        · exact h4 y hy
    · simp only [List.map_cons, List.mem_cons, not_or] at h
      simp only [h.1, ↓reduceIte]
      exact h5 n h.2

/-- 題名: 証明目標の語るどのデータベースも、入力のある変わり方である

だから、確認された反例の入力は、文ごとに内容の変わりうる入力の、起こりうる 1 つの変わり方を表す。

変数:
* `d` — 渡された変換
* `cs` — 渡された契約の全体
* `p` — 場合
* `F` — 証明目標の語るデータベース。宣言のとおりで、ほかのテーブルを持たない
* `U` — 値の意味を持たない列の値 -/
theorem Delivered.Separate.history {d : Delivered} {cs : List ContractDecl} (hs : d.Separate cs) (hn : ((d.inputs ++ d.states).map (·.table)).Nodup)
    {p : String → GoogleSql.Core.Branch} {U : Type} {F : FullTables U} (hF : F.Fits (d.goal.inputs ++ d.goal.present p))
    (ha : ∀ t ∈ d.goal.states, (p t.table).present = (F t.table).isSome) (ho : ∀ n, n ∉ (d.goal.inputs ++ d.goal.states).map (·.table) → F n = none)
    (hk : ∀ x ∈ d.tied, ∀ m ∈ x.2, F.kept x.1 = F.kept m) :
    ∃ H : String → FullTables U, d.Holds p H F ∧ d.History p H := by
  obtain ⟨H, h1, h2, h3⟩ := hs.good.back hs.settled p F
  have facts : ∀ a ∈ d.readers.added, d.goal.inputs = d.goalInputs d.readers ∧ d.goal.states = d.states ∧ a.2 ∉ (d.inputs ++ d.states).map (·.table) ∧
      (a.1 ∈ (d.inputs ++ d.states).map (·.table) → varies d.steady (d.inputs.map (·.table)) a.1 = true) := by
    intro a ha
    rcases hs.goal with ⟨h, -⟩ | ⟨-, -, h, -, -, h', h''⟩
    · rw [h] at ha; cases ha
    · exact ⟨h, h', h'' a ha⟩
  have states : d.goal.states = d.states := by
    rcases hs.goal with ⟨-, h⟩ | ⟨-, -, -, -, -, h, -⟩
    · rw [h]
    · exact h
  have inputs : ∀ t ∈ d.inputs, t ∈ d.goal.inputs := by
    intro t ht
    rcases hs.goal with ⟨-, h⟩ | ⟨-, -, h, -⟩
    · rw [h]; exact ht
    · rw [h]; exact List.mem_flatMap.2 ⟨t, ht, .head _⟩
  have inputs' : ∀ t ∈ d.goal.inputs, t.table ∈ d.inputs.map (·.table) ∨ ∃ b ∈ d.readers.added, b.2 = t.table ∧ b.1 ∈ d.inputs.map (·.table) := by
    intro t ht
    rcases hs.goal with ⟨-, h⟩ | ⟨-, -, h, -⟩
    · rw [h] at ht; exact .inl (List.mem_map_of_mem ht)
    · rw [h] at ht
      obtain ⟨u, hu, ht⟩ := List.mem_flatMap.1 ht
      rcases List.mem_cons.1 ht with rfl | ht
      · exact .inl (List.mem_map_of_mem hu)
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 hy)
        obtain ⟨ha, e⟩ := List.mem_filter.1 ha
        exact .inr ⟨a, ha, rfl, List.mem_map.2 ⟨u, hu, by simpa using (beq_iff_eq.1 e).symm⟩⟩
  -- a new name of what is no table of the pipeline's surroundings is no table of the goals either
  have away : ∀ a ∈ d.readers.added, a.1 ∉ (d.inputs ++ d.states).map (·.table) → F a.2 = none := by
    intro a ha hx
    refine ho _ fun hy => ?_
    obtain ⟨t, ht, e⟩ := List.mem_map.1 hy
    rcases List.mem_append.1 ht with ht | ht
    · rcases inputs' t ht with h | ⟨b, hb, e', h⟩
      · exact (facts a ha).2.2.1 (by rw [List.map_append]; exact List.mem_append_left _ (e ▸ h))
      · rw [hs.good.one b hb a ha (e'.trans e)] at h
        exact hx (by rw [List.map_append]; exact List.mem_append_left _ h)
    · rw [states] at ht
      exact (facts a ha).2.2.1 (List.mem_map.2 ⟨t, List.mem_append_right _ ht, e⟩)
  have still : ∀ m ∈ (d.inputs ++ d.states).map (·.table), varies d.steady (d.inputs.map (·.table)) m = false → ∀ k, H k m = F m := by
    intro m hm hv k
    rcases h2 k m with h | ⟨a, ha, rfl, -⟩
    · exact h
    · rw [(facts a ha).2.2.2 hm] at hv; cases hv
  have state : ∀ t ∈ d.states, ∀ k, H k t.table = F t.table := by
    intro t ht k
    refine still _ (List.mem_map_of_mem (List.mem_append_right _ ht)) (Bool.eq_false_iff.2 fun hv => ?_) k
    simp only [varies, Bool.and_eq_true, List.contains_iff_mem] at hv
    rw [List.map_append] at hn
    exact (List.nodup_append.1 hn).2.2 _ hv.1.2 _ (List.mem_map_of_mem ht) rfl
  refine ⟨fun k m => if m ∈ (d.inputs ++ d.states).map (·.table) then H k m else none, fun k m hk => ?_, ⟨fun k t ht => ?_, fun k t ht => ?_, fun k k' m hv => ?_, fun k k' h => by rw [h3 k k' h], fun k x hx m hm => ?_⟩⟩
  · dsimp only
    split
    · exact h1 k m hk.1 hk.2
    · rename_i hx
      rcases GoogleSql.Tree.Readers.nameIn_cases (rs := d.readers) (es := d.read) p k m with h | h
      · rw [h]
        refine (ho _ fun hy => ?_).symm
        obtain ⟨t, ht, e⟩ := List.mem_map.1 hy
        rcases List.mem_append.1 ht with ht | ht
        · rcases inputs' t ht with h | ⟨b, hb, e', -⟩
          · exact hx (by rw [List.map_append]; exact List.mem_append_left _ (e ▸ h))
          · obtain ⟨r, hr, h3, -⟩ := hs.good.runs p hk.1
            exact (hs.good.reader r hr).2.2.2.2 m ((GoogleSql.Tree.Readers.readsIn_of h3).1 hk.2) b hb (e'.trans e)
        · rw [states] at ht
          exact hx (List.mem_map.2 ⟨t, List.mem_append_right _ ht, e⟩)
      · exact (away _ h hx).symm
  · have hsub : t ∈ d.inputs ++ d.states := (List.mem_append.1 ht).elim (List.mem_append_left _) fun h => List.mem_append_right _ (List.mem_filter.1 h).1
    rw [ite_eq_left (List.mem_map_of_mem hsub)]
    rcases List.mem_append.1 ht with ht | ht
    · rcases h2 k t.table with h | ⟨a, ha, e, h⟩
      · rw [h]; exact hF t (List.mem_append_left _ (inputs t ht))
      · obtain ⟨rows, h3, h4⟩ := hF { t with table := a.2 } (List.mem_append_left _ (by
          rw [(facts a ha).1]
          exact List.mem_flatMap.2 ⟨t, ht, .tail _ (List.mem_map.2 ⟨a.2, List.mem_eraseDups.2 (List.mem_map.2 ⟨a, List.mem_filter.2 ⟨ha, by simpa using e⟩, rfl⟩), rfl⟩)⟩))
        exact ⟨rows, h.trans h3, h4⟩
    · obtain ⟨ht, hp⟩ := List.mem_filter.1 ht
      rw [state t ht k]
      exact hF t (List.mem_append_right _ (List.mem_filter.2 ⟨states ▸ ht, hp⟩))
  · rw [ite_eq_left (List.mem_map_of_mem (List.mem_append_right _ ht)), state t ht k]
    exact ha t (states ▸ ht)
  · split
    · rename_i hm; rw [still m hm hv k, still m hm hv k']
    · rfl
  · obtain ⟨h1', -, h3'⟩ := d.tied_states x hx
    have at' : ∀ n ∈ d.states.map (·.table), (if n ∈ (d.inputs ++ d.states).map (·.table) then H k n else none) = F n := fun n hn => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hn
      rw [ite_eq_left (List.mem_map_of_mem (List.mem_append_right _ ht)), state t ht k]
    have := hk x hx m hm
    simp only [FullTables.kept] at this ⊢
    rw [at' _ h1', at' _ (h3' m hm)]
    exact this

end Flowtract.Translate
