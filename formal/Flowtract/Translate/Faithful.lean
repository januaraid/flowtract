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
    ∃ t, res = .ok t ∧ post t := by
  exact GoogleSql.Tree.Pipeline.preserved (step_converts h hc p) (treeDecls_conforms ha hE cs) (treeDecls_fits hf cs) (FullTables.ok hF cs) H hv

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

/-- The contract a call was matched with is the one the list of contracts names for its callee. -/
theorem step_known (h : step sha i = .done format toFile d) {cs : List ContractDecl} (hc : contractsOf sha i = .ok cs) (p : String → GoogleSql.Core.Branch) : (d.caseDecls cs p).Known := by
  obtain ⟨cs', hc', h1, h2, h3⟩ := step_contracts h
  obtain rfl : cs' = cs := Except.ok.inj (hc'.symm.trans hc)
  intro e he c' hk
  obtain ⟨x, hx, ex⟩ := externs_declared (cs := cs') he
  rw [ex] at hk ⊢
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hk)
  have e : y.contract.callee = x.contract.callee := by simpa using List.find?_some hk
  change y.callee = x.callee at e
  have hx : x ∈ d.contracts := by
    rcases (h1 x).1 hx with hx | hx
    · exact hx
    · obtain ⟨n, hn, h4⟩ := h2 y hy
      exact absurd (e ▸ h4) (h3 x hx n hn)
  rw [GoogleSql.Tree.eq_of_callee (step_checked h).distinct hy hx e]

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
      ∃ res, d.Ev cs p E' F res := by
  have hch : d.Checked := step_checked h
  have hn := hch.contracts_distinct ha
  let E' : RunWorld := { E with ext := (GoogleSql.Tree.fitted (E.at "") (d.declsAt all p).contracts).ext }
  have hat : ∀ n, E'.at n = GoogleSql.Tree.fitted (E.at n) (d.declsAt all p).contracts := fun _ => rfl
  refine ⟨E', rfl, fun n => hat n ▸ GoogleSql.Tree.fitted_conforms hn (hE n), fun c hc s a ht => GoogleSql.Tree.fitted_typed hn (hE "") hc s ht, ?_⟩
  refine GoogleSql.Tree.Pipeline.run (step_converts h hc p) (fun n => ⟨step_known h hc p, ?_⟩) (FullTables.run hF cs)
  intro c hk s a t he r hr
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hk)
  obtain ⟨c, h4, -, h5, h6⟩ := d.goal_contract ha hy
  have := GoogleSql.Tree.fitted_widths (w := E.at n) c h4 s a t (by rw [h5]; exact he) r hr
  rw [this, h6]; rfl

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
  GoogleSql.Tree.Pipeline.realized (step_converts h hc p) (step_known h hc p) (treeDecls_conforms ha hE cs) (treeDecls_fits hf cs)
    ((FullTables.ok hF cs).view hk) (FullTables.run hF cs) st hok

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
      ∃ e, d.Ev cs p E' F (.error e) := by
  have hch : d.Checked := step_checked h
  have hn := hch.contracts_distinct ha
  let E' : RunWorld := { E with ext := (GoogleSql.Tree.fitted (E.at "") (d.declsAt all p).contracts).ext }
  have hat : ∀ n, E'.at n = GoogleSql.Tree.fitted (E.at n) (d.declsAt all p).contracts := fun _ => rfl
  have typed : ∀ c ∈ (d.declsAt all p).contracts, ∀ s a, c.TypedArgs a → E'.ext s c.callee a = E.ext s c.callee a :=
    fun c hc s a ht => GoogleSql.Tree.fitted_typed hn (hE "") hc s ht
  refine ⟨E', rfl, fun n => hat n ▸ GoogleSql.Tree.fitted_conforms hn (hE n), typed, ?_⟩
  refine GoogleSql.Tree.Pipeline.fails (E := E) (x' := E'.ext) (step_converts h hc p) (treeDecls_conforms ha hE cs) (fun n c' hc' s a ht => ?_) (fun n => ⟨step_known h hc p, ?_⟩)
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

end Flowtract.Translate
