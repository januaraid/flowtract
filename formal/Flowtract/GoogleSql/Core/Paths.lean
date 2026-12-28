import Flowtract.GoogleSql.Core.Within

/-!
# Flowtract.GoogleSql.Core.Paths — a pipeline whose tables may have a state before the run

What a node does can depend on whether its table is there. An incremental table is created the first
time, updated afterwards, and created anew by a full refresh. A closure of `Core.Closure` is one
sequence of statements, so a pipeline with such nodes is a **family of closures**, one for every
combination of these cases (`Stages.closure`), and everything proved about closures holds for
each member.

* The state of a table before the run is in the input database, **under the name of the node**.
  What the node makes has the name `after n`, and later nodes read that name. So a statement that
  reads the table itself reads the state, and nothing is ever overwritten.
* A script of several statements is a `Segment`: every statement gives a new version of a table, under
  a name of its own; the last one is `after n`. That a failing statement ends the run, and that a later
  statement reads what an earlier one wrote, is the meaning of a closure.
* What later nodes may read of a script is the list of its `Output`s: for each table the name of its last
  version. The list may be empty: then only the success of the statements counts.
* Which member of the family a run takes is decided by the input database (is the table there?)
  and by whether a full refresh is asked for. A property is required of every member, so the flag needs no place in the
  world of a run: a run with the flag and one without it are both runs the project permits.

`Stages.WellTyped` checks all members at once, without going through the combinations.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 自分のテーブルの状態に応じて処理が変わるノードについて、1 回の実行がどの場合にあたるか。実行の前にテーブルがあるかと、
全件更新が求められているか。 -/
structure Branch where
  present : Bool
  refresh : Bool
  deriving DecidableEq, Repr

/-- 意味: スクリプトの文 1 つが作るテーブル。問い合わせと、結果の列の型の並び。論理ビューは作らない。`gate` があれば、その条件が成り立つときだけ、
問い合わせを計算する。 -/
structure Made where
  rel : Rel
  cols : List SqlType
  gate : Option Gate

/-- 意味: 文 1 つの結果の行を、どう渡すか。保存する。 -/
def Made.delivery (m : Made) : Delivery := ⟨m.cols, false, m.gate⟩

@[simp] theorem Decls.left_made {D : Decls} {n : String} {m : Made} : D.left n m.delivery = D.set n m.cols := rfl

/-- 意味: 文 1 つが読むテーブルの名前。条件のために読むものを、条件が成り立つかどうかによらず、含む。 -/
def Made.reads (m : Made) : List String := m.delivery.readsBy Rel.tables m.rel

/-- 意味: 文 1 つが作るテーブルを、閉包のノードとして書いたもの。 -/
def Made.node (m : Made) : Node := .result m.rel m.delivery

/-- 意味: 1 つのノードの中で順に実行する文。どの文も、新しい名前のテーブルを作る。名前と、作るテーブル。 -/
abbrev Segment := List (String × Made)

def Segment.closure (s : Segment) : Closure := s.map fun x => (x.1, x.2.node)

/-- 意味: スクリプトの後に、後のノードが読めるテーブル。
* `table` — プロジェクトの中での、テーブルの名前。
* `version` — その最後の内容が、閉包の中で持つ名前。文の 1 つが、この名前のテーブルを作る。
* `cols` — 列の型。 -/
structure Output where
  table : String
  version : String
  cols : List SqlType

/-- 意味: 後のノードが読む名前と、列の型。 -/
def Output.told (o : Output) : String × List SqlType := (o.version, o.cols)

/-- 意味: 自分のテーブルの、実行の前の状態に応じて処理が変わるノード。
* `cols` — テーブルの列の型。実行の前の状態も、実行の後の内容も、この列を持つ。
* `create` — テーブルがまだ無いときの処理。
* `update` — テーブルがあるときの処理。実行の前の内容を読んでよい。
* `refresh` — 全件更新のときの処理。全件更新が許されていなければ「なし」。
* `rebuild` — テーブルが実行の前に在るときの、全件更新の処理。実行の前の内容を読んでよい。`refresh` と同じ処理なら「なし」。 -/
structure Update where
  cols : List SqlType
  create : Segment
  update : Segment
  refresh : Option Segment
  rebuild : Option Segment

/-- 意味: `Update` のうち、全件更新の処理が、テーブルが実行の前に在るかどうかによらないもの。項目の意味は、`Update` の同じ名前の項目と同じ。 -/
structure Update.Plain where
  cols : List SqlType
  create : Segment
  update : Segment
  refresh : Option Segment

/-- 意味: パイプラインのノード。
* `result` — 1 つの問い合わせの結果。作り直すテーブル（`Stage.table`）か、実行の後に読む問い合わせ（`Stage.reading`）。
* `view` — 論理ビュー。
* `script` — 複数の文。`outs` は、文が作るテーブルのうち、後のノードが読めるもの。1 つのテーブルを作り直すノードでは、ノードの名前のテーブル
  だけ。空なら、文が成功することだけに意味がある。自分のテーブルの、実行の前の内容は読まない。
* `kept` — 実行の前の状態に応じて処理が変わるテーブル。
* `cached` — マテリアライズドビュー。実行のたびに問い合わせの結果を計算して持ち、読む文には、問い合わせの結果そのものとして見える。 -/
inductive Stage where
  | result (q : Rel) (cols : Delivery)
  | view (q : Rel) (cols : List SqlType)
  | script (s : Segment) (outs : List Output)
  | kept (u : Update)
  | cached (q : Rel) (cols : List SqlType)

/-- 意味: 1 つの問い合わせで作り直すテーブル。 -/
@[match_pattern] abbrev Stage.table (q : Rel) (cols : List SqlType) : Stage := .result q ⟨cols, false, none⟩

/-- 意味: 実行の後に読む、対象の論理ビュー。行は、保存されず、値を変えずに読まれる。 -/
@[match_pattern] abbrev Stage.reading (q : Rel) (cols : List SqlType) : Stage := .result q ⟨cols, true, none⟩

/-- The form in which a goal is written wherever the full refresh does the same with and without the table.

意味: 実行の前の状態に応じて処理が変わるテーブルで、全件更新の処理が、テーブルが実行の前に在るかどうかによらないもの。 -/
abbrev Stage.update (u : Update.Plain) : Stage := .kept ⟨u.cols, u.create, u.update, u.refresh, none⟩

abbrev Stages := List (String × Stage)

/-- 意味: ノード `n` が作る、実行の後のテーブルの、モデルの中での名前。名前 `n` そのものは、実行の前の状態を指す。 -/
def after (n : String) : String := n ++ "@after"

/-- The rows a materialized view keeps. No query reads this name: a reader reads the view `n`. It is there for the failures of the creation and
of the refresh, which are failures of the run although no reader meets them.

意味: マテリアライズドビュー `n` が持つ行の、モデルの中での名前。どの問い合わせもこの名前を読まない（読む文は、ビュー `n` を読む）。作成と更新の計算の失敗を、
パイプラインの実行の失敗として数えるために置く。 -/
def refreshOf (n : String) : String := n ++ "@kept"

/-- 意味: モデルの中のノードの名前 `n` を、利用者の書いた名前にしたもの。マテリアライズドビューの作成と更新の計算（`refreshOf`）は、そのビューの名前で示す。 -/
def ownerOf (n : String) : String := if "@kept".toList <:+ n.toList then String.ofList (n.toList.take (n.toList.length - 5)) else n

theorem ownerOf_refreshOf (n : String) : ownerOf (refreshOf n) = n := by
  have h : (refreshOf n).toList = n.toList ++ "@kept".toList := by simp [refreshOf]
  have l : ("@kept".toList).length = 5 := by decide
  unfold ownerOf
  rw [h, ite_eq_left (List.suffix_append ..), List.length_append, l, Nat.add_sub_cancel, List.take_left, String.ofList_toList]

/-- 意味: どの場合の文も並べたもの。場合によらず文のすべてを数えるものは、どれもここから作る。 -/
abbrev Update.every (u : Update) : Segment := u.create ++ u.update ++ u.refresh.getD [] ++ u.rebuild.getD []

/-- 意味: その場合に実行する文の並び。全件更新が求められても、許されていなければ、ふつうの実行をする。全件更新では、テーブルが実行の前に在り、そのときの処理（`rebuild`）を
別に持つなら、それを実行する。 -/
def Update.segment (u : Update) (b : Branch) : Segment :=
  let usual := if b.present then u.update else u.create
  if b.refresh then u.refresh.elim usual fun r => if b.present then u.rebuild.getD r else r else usual

/-- 意味: 名前のノードが、実行の前の状態を持つノードなら、その定義。 -/
def Stage.state? : Stage → Option Update
  | .kept u => some u
  | _ => none

def Stage.isView : Stage → Bool
  | .view .. => true
  | _ => false

/-- 意味: 1 つのノードの、その場合の処理。 -/
def Stage.closure (n : String) (b : Branch) : Stage → Closure
  | .result q cols => [(n, .result q cols)]
  | .view q cols => [(n, .view q cols)]
  | .cached q cols => [(refreshOf n, .result q cols), (n, .view q cols)]
  | .script s _ => s.closure
  | .kept u => (u.segment b).closure

namespace Stages

/-- 意味: パイプラインの、1 つの場合の閉包。`p` は、ノードごとの場合。 -/
def closure (es : Stages) (p : String → Branch) : Closure := es.flatMap fun x => x.2.closure x.1 (p x.1)

/-- 意味: 実行の前の状態を持つノードの、名前と定義。 -/
def states (es : Stages) : List (String × Update) := es.filterMap fun x => x.2.state?.map (x.1, ·)

/-- 意味: 名前のノードの結果が、閉包の中で持つ名前。 -/
def final (es : Stages) (n : String) : String := if (es.states.lookup n).isSome then after n else n

/-- 意味: その場合に、入力に加わるテーブル。実行の前にあるテーブルの状態。 -/
def stateDecls (es : Stages) (p : String → Branch) (D : Decls) : Decls :=
  { D with tables := fun n => match es.states.lookup n with
      | some u => if (p n).present then some u.cols else none
      | none => D.tables n }

end Stages

/-! ## All cases at once -/

/-- 意味: 宣言に、名前と列の型の組 `outs` のテーブルを、順に加えたもの。 -/
def Decls.sets (D : Decls) (outs : List (String × List SqlType)) : Decls := outs.foldl (fun D o => D.set o.1 o.2) D

/-- 意味: 文の並びの後で読める表。 -/
def Segment.decls (D : Decls) (s : Segment) : Decls := s.foldl (fun D x => D.set x.1 x.2.cols) D

/-- 意味: 文の並びの名前が互いに異なり、どの問い合わせにも型が付き、`outs` のどの名前の表も、文の 1 つが、その列で作ること。その後に、確かめるだけの文があってもよい。 -/
def Segment.ok (D : Decls) (vs : Views) (outs : List (String × List SqlType)) (s : Segment) : Bool :=
  Closure.typed D vs s.closure && decide (s.map (·.1)).Nodup && outs.all fun o => decide (o ∈ s.map fun x => (x.1, x.2.cols))

theorem Segment.ok_iff {D : Decls} {vs : Views} {outs : List (String × List SqlType)} {s : Segment} :
    s.ok D vs outs = true ↔
      (Closure.typed D vs s.closure = true ∧ (s.map (·.1)).Nodup) ∧ ∀ o ∈ outs, o ∈ s.map fun x => (x.1, x.2.cols) := by
  simp only [Segment.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]

/-- 意味: ノードが閉包の中で使う名前のすべて。実行の前の状態の名前も含む。 -/
def Stage.names (n : String) : Stage → List String
  | .result .. | .view .. => [n]
  | .cached .. => [refreshOf n, n]
  | .script s _ => (s.map (·.1)).eraseDups
  | .kept u => n :: (u.every.map (·.1)).eraseDups

/-- 意味: ノードが書く列の型のすべて。 -/
def Stage.written : Stage → List SqlType
  | .result _ d => d.types
  | .view _ cols | .cached _ cols => cols
  | .script s outs => outs.flatMap (·.cols) ++ s.flatMap (·.2.cols)
  | .kept u => u.cols ++ u.every.flatMap (·.2.cols)

namespace Stages

def names (es : Stages) : List String := es.flatMap fun x => x.2.names x.1

/-- 意味: どのノードの、どの場合の問い合わせにも型が付くこと。作成と全件更新の処理は、実行の前の状態を読めない。更新の処理と、テーブルが在るときの全件更新の処理は、読める。後のノードは、
ノードが作った表だけを読める。 -/
def typed (D : Decls) : Views → Stages → Bool
  | _, [] => true
  | vs, (n, .view q cols) :: rest => decide ((vs.plan q).type? D [] = some cols) && typed D ((n, vs.plan q) :: vs) rest
  | vs, (n, .result q cols) :: rest => decide ((vs.plan q).type? D [] = some cols.types) && cols.typed D && typed (D.left n cols) vs rest
  | vs, (n, .cached q cols) :: rest => decide ((vs.plan q).type? D [] = some cols) && typed D ((n, vs.plan q) :: vs) rest
  | vs, (_, .script s outs) :: rest => s.ok D vs (outs.map Output.told) && typed (D.sets (outs.map Output.told)) vs rest
  | vs, (n, .kept u) :: rest =>
    u.create.ok D vs [(after n, u.cols)] &&
      (u.update.ok (D.set n u.cols) vs [(after n, u.cols)] && u.rebuild.all fun s => s.ok (D.set n u.cols) vs [(after n, u.cols)]) &&
      (u.refresh.all fun s => s.ok D vs [(after n, u.cols)]) && typed (D.set (after n) u.cols) vs rest

/-- 意味: パイプラインの形が整っていること。どの場合の閉包も `Closure.WellTyped` である（`WellTyped.closure`）。 -/
structure WellTyped (D : Decls) (es : Stages) : Prop where
  names : es.names.Nodup
  inputs : ∀ n ∈ es.names, D.tables n = none
  types : typed D [] es = true
  columns : ∀ x ∈ es, x.2.written.all SqlType.exists = true

instance {D : Decls} {es : Stages} : Decidable (WellTyped D es) :=
  have := @List.nodupDecidable _ nameEq es.names
  decidable_of_iff (es.names.Nodup ∧ (∀ n ∈ es.names, D.tables n = none) ∧ typed D [] es = true ∧
    ∀ x ∈ es, x.2.written.all SqlType.exists = true) ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩

end Stages

theorem Segment.closure_names (s : Segment) : s.closure.map (·.1) = s.map (·.1) := by simp [Segment.closure, Function.comp_def]

theorem Segment.typed_append : ∀ (s : Segment) {D : Decls} {vs : Views} {rest : Closure},
    Closure.typed D vs (s.closure ++ rest) = (Closure.typed D vs s.closure && Closure.typed (s.decls D) vs rest)
  | [], _, _, _ => rfl
  | x :: s, D, vs, rest => by
    have := Segment.typed_append s (D := D.set x.1 x.2.cols) (vs := vs) (rest := rest)
    simp only [Segment.closure, Segment.decls, Made.node, List.map_cons, List.cons_append, Closure.typed, List.foldl_cons, Bool.and_assoc, Decls.left_made] at this ⊢
    rw [this]

theorem Decls.sets_other : ∀ (outs : List (String × List SqlType)) {D : Decls} {m : String}, m ∉ outs.map (·.1) →
    (D.sets outs).tables m = D.tables m
  | [], _, _, _ => rfl
  | o :: outs, D, m, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    exact (Decls.sets_other outs (D := D.set o.1 o.2) h.2).trans (by simp [Decls.set, h.1])

/-- Declarations that hold the tables `outs` with their columns still hold them when they are added to a smaller declaration. -/
theorem Decls.sets_within : ∀ (outs : List (String × List SqlType)) {D D' : Decls}, D.Within D' → (∀ o ∈ outs, D'.tables o.1 = some o.2) →
    (D.sets outs).Within D'
  | [], _, _, h, _ => h
  | o :: outs, D, D', h, ho => Decls.sets_within outs (D := D.set o.1 o.2) ⟨fun m ts hm => by
      simp only [Decls.set] at hm
      split at hm
      · rename_i e; cases hm; rw [e]; exact ho o List.mem_cons_self
      · exact h.tables m ts hm, h.contracts⟩ fun x hx => ho x (List.mem_cons_of_mem _ hx)

theorem Segment.decls_other : ∀ (s : Segment) {D : Decls} {m : String}, m ∉ s.map (·.1) → (s.decls D).tables m = D.tables m
  | [], _, _, _ => rfl
  | x :: s, D, m, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    exact (Segment.decls_other s (D := D.set x.1 x.2.cols) h.2).trans (by simp [Decls.set, h.1])

theorem Segment.decls_contracts : ∀ (s : Segment) {D : Decls}, (s.decls D).contracts = D.contracts
  | [], _ => rfl
  | x :: s, D => Segment.decls_contracts s (D := D.set x.1 x.2.cols)

theorem Segment.decls_made : ∀ {s : Segment} {D : Decls} {out : String} {cols : List SqlType}, (s.map (·.1)).Nodup →
    (out, cols) ∈ s.map (fun x => (x.1, x.2.cols)) → (s.decls D).tables out = some cols
  | [], _, _, _, _, h => nomatch h
  | x :: s, D, out, cols, hn, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hn
    rcases List.mem_cons.1 h with e | h
    · cases e
      exact (Segment.decls_other s (D := D.set x.1 x.2.cols) h1).trans (by simp [Decls.set])
    · exact Segment.decls_made (D := D.set x.1 x.2.cols) h2 h

theorem Update.segment_cases (u : Update) (b : Branch) :
    u.segment b = u.create ∨ (b.present = true ∧ u.segment b = u.update) ∨ (∃ s, u.refresh = some s ∧ u.segment b = s) ∨
      (b.present = true ∧ ∃ s, u.rebuild = some s ∧ u.segment b = s) := by
  unfold Update.segment
  cases hr : u.refresh <;> cases hb : u.rebuild <;> cases b.present <;> cases b.refresh <;> simp

/-- Whatever a run executes is one of the statements the node lists. -/
theorem Update.segment_every (u : Update) (b : Branch) : ∀ x ∈ u.segment b, x ∈ u.every := by
  intro x hx
  simp only [List.mem_append]
  rcases u.segment_cases b with e | ⟨-, e⟩ | ⟨s, hs, e⟩ | ⟨-, s, hs, e⟩ <;> rw [e] at hx
  · exact .inl (.inl (.inl hx))
  · exact .inl (.inl (.inr hx))
  · exact .inl (.inr (by simpa [hs] using hx))
  · exact .inr (by simpa [hs] using hx)

theorem Stage.closure_names (n : String) (b : Branch) (x : Stage) : ∀ m ∈ (x.closure n b).map (·.1),
    m ∈ x.names n ∧ (x.state?.isSome → m ∈ (x.names n).tail) := by
  cases x with
  | result q cols | view q cols | cached q cols => simp [Stage.closure, Stage.names, Stage.state?]
  | script s cols =>
    intro m hm
    rw [Stage.closure, Segment.closure_names] at hm
    exact ⟨List.mem_eraseDups.2 hm, nofun⟩
  | kept u =>
    intro m hm
    rw [Stage.closure, Segment.closure_names] at hm
    have : m ∈ (u.every.map (·.1)).eraseDups := by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
      exact List.mem_eraseDups.2 (List.mem_map_of_mem (u.segment_every b x hx))
    exact ⟨List.mem_cons_of_mem _ this, fun _ => this⟩

namespace Stages

variable {p : String → Branch}

theorem mem_states {es : Stages} {n : String} {u : Update} : (n, u) ∈ es.states ↔ (n, .kept u) ∈ es := by
  simp only [states, List.mem_filterMap, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨m, x⟩, hx, v, hv, he⟩
    cases x <;> simp only [Stage.state?] at hv <;> cases hv
    cases he; exact hx
  · exact fun h => ⟨_, h, u, rfl, rfl⟩

theorem lookup_state {es : Stages} {n : String} {u : Update} (h : es.states.lookup n = some u) : (n, .kept u) ∈ es := by
  refine mem_states.1 ?_
  generalize es.states = l at h
  induction l with
  | nil => cases h
  | cons a l ih =>
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; simp_all
    · exact List.mem_cons_of_mem _ (ih h)

theorem names_cons (x : String × Stage) (es : Stages) : names (x :: es) = x.2.names x.1 ++ names es := rfl

theorem closure_cons (x : String × Stage) (es : Stages) : closure (x :: es) p = x.2.closure x.1 (p x.1) ++ closure es p := rfl

theorem state_mem_names {es : Stages} {n : String} {u : Update} (h : (n, .kept u) ∈ es) : n ∈ es.names :=
  List.mem_flatMap.2 ⟨_, h, List.mem_cons_self⟩

/-- The statements of one node, followed by the rest of the pipeline. `D₀` is what these statements may read. -/
private theorem typed_segment {D D₀ D' : Decls} {vs : Views} {s : Segment} {outs : List (String × List SqlType)} {rest : Closure}
    (hw : D.Within D') (h0 : D₀.Within D') (ok : s.ok D₀ vs outs = true) (hf : ∀ m ∈ s.map (·.1), D.tables m = none)
    (h : (D.sets outs).Within (s.decls D') → Closure.typed (s.decls D') vs rest = true) :
    Closure.typed D' vs (s.closure ++ rest) = true := by
  obtain ⟨⟨ht, hn⟩, ho⟩ := Segment.ok_iff.1 ok
  have base : D.Within (s.decls D') := by
    refine ⟨fun m ts hm => ?_, fun f c e => by rw [Decls.contract?, Segment.decls_contracts]; exact hw.contracts f c e⟩
    rw [Segment.decls_other _ fun e => by rw [hf m e] at hm; cases hm]
    exact hw.tables m ts hm
  rw [Segment.typed_append, Bool.and_eq_true]
  exact ⟨Closure.typed_within _ h0 ht, h (Decls.sets_within outs base fun o hm => Segment.decls_made (out := o.1) (cols := o.2) hn (ho o hm))⟩

private theorem out_mem {D : Decls} {vs : Views} {s : Segment} {outs : List (String × List SqlType)} (ok : s.ok D vs outs = true) :
    ∀ m ∈ outs.map (·.1), m ∈ s.map (·.1) := by
  intro m hm
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ((Segment.ok_iff.1 ok).2 o ho)
  exact List.mem_map.2 ⟨x, hx, rfl⟩

private theorem typed_closure : ∀ (es : Stages) {D D' : Decls} {vs : Views}, D.Within D' →
    (∀ n u, (n, .kept u) ∈ es → (p n).present = true → D'.tables n = some u.cols) →
    es.names.Nodup → (∀ m ∈ es.names, D.tables m = none) → typed D vs es = true → Closure.typed D' vs (es.closure p) = true
  | [], _, _, _, _, _, _, _, _ => rfl
  | (n, .view q cols) :: rest, D, D', vs, hw, hs, hn, hf, h => by
    simp only [typed, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [closure_cons, Stage.closure, List.cons_append, List.nil_append, Closure.typed, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨Rel.type_within hw h.1, typed_closure rest hw (fun m u hm => hs m u (List.mem_cons_of_mem _ hm)) (List.nodup_append.1 hn).2.1
      (fun m hm => hf m (List.mem_append_right _ hm)) h.2⟩
  | (n, .result q cols) :: rest, D, D', vs, hw, hs, hn, hf, h => by
    simp only [typed, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [closure_cons, Stage.closure, List.cons_append, List.nil_append, Closure.typed, Bool.and_eq_true, decide_eq_true_eq]
    obtain ⟨-, h2, h3⟩ := List.nodup_append.1 hn
    have ne : ∀ m ∈ (names rest), m ≠ n := fun m hm e => h3 n (by simp [Stage.names]) m hm e.symm
    refine ⟨⟨Rel.type_within hw h.1.1, Delivery.typed_within hw h.1.2⟩, typed_closure rest (hw.left n cols) (fun m u hm hp => ?_) h2 (fun m hm => ?_) h.2⟩
    · simp only [Decls.left_tables, ne m (state_mem_names hm), ↓reduceIte]
      exact hs m u (List.mem_cons_of_mem _ hm) hp
    · simp only [Decls.left_tables, ne m hm, ↓reduceIte]
      exact hf m (List.mem_append_right _ hm)
  | (n, .cached q cols) :: rest, D, D', vs, hw, hs, hn, hf, h => by
    rw [names_cons] at hn
    simp only [typed, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [closure_cons, Stage.closure, List.cons_append, List.nil_append, Closure.typed, Bool.and_eq_true, decide_eq_true_eq]
    obtain ⟨-, h2, h3⟩ := List.nodup_append.1 hn
    have hk : D.tables (refreshOf n) = none := hf _ (List.mem_append_left _ (by simp [Stage.names]))
    have hw' : D.Within (D'.set (refreshOf n) cols) := ⟨fun m ts hm => by
      have ne : m ≠ refreshOf n := fun e => by rw [e, hk] at hm; cases hm
      simp only [Decls.set, ne, ↓reduceIte]; exact hw.tables m ts hm, hw.contracts⟩
    have ne : ∀ m ∈ names rest, m ≠ refreshOf n := fun m hm e => h3 (refreshOf n) (by simp [Stage.names]) m hm e.symm
    refine ⟨⟨Rel.type_within hw h.1, rfl⟩, Rel.type_within hw' h.1, typed_closure rest hw' (fun m u hm hp => ?_) h2 (fun m hm => hf m (List.mem_append_right _ hm)) h.2⟩
    simp only [Decls.left_stored, Decls.set, ne m (state_mem_names hm), ↓reduceIte]
    exact hs m u (List.mem_cons_of_mem _ hm) hp
  | (n, .script s outs) :: rest, D, D', vs, hw, hs, hn, hf, h => by
    rw [names_cons] at hn
    simp only [typed, Bool.and_eq_true] at h
    obtain ⟨-, h2, h3⟩ := List.nodup_append.1 hn
    have hin : ∀ m ∈ s.map (·.1), m ∈ Stage.names n (.script s outs) := fun m hm => List.mem_eraseDups.2 hm
    have ne : ∀ m ∈ (names rest), m ∉ s.map (·.1) := fun m hm e => h3 m (hin m e) m hm rfl
    refine typed_segment hw hw h.1 (fun m hm => hf m (List.mem_append_left _ (hin m hm))) fun hw' =>
      typed_closure rest hw' (fun m v hm hp => ?_) h2 (fun m hm => ?_) h.2
    · rw [Segment.decls_other _ (ne m (state_mem_names hm))]
      exact hs m v (List.mem_cons_of_mem _ hm) hp
    · exact (Decls.sets_other (outs.map Output.told) fun e => ne m hm (out_mem h.1 m e)).trans (hf m (List.mem_append_right _ hm))
  | (n, .kept u) :: rest, D, D', vs, hw, hs, hn, hf, h => by
    rw [names_cons] at hn
    simp only [typed, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hc, hu, hb⟩, hr⟩, ht⟩ := h
    obtain ⟨-, h2, h3⟩ := List.nodup_append.1 hn
    have hin : ∀ m ∈ (u.segment (p n)).map (·.1), m ∈ Stage.names n (.kept u) := fun m hm =>
      (Stage.closure_names n (p n) (.kept u) m (by rw [Stage.closure, Segment.closure_names]; exact hm)).1
    have ok : ∃ D₀ : Decls, D₀.Within D' ∧ (u.segment (p n)).ok D₀ vs [(after n, u.cols)] = true := by
      have state (hp : (p n).present = true) : (D.set n u.cols).Within D' := ⟨fun m ts hm => by
        simp only [Decls.set] at hm
        split at hm
        · rename_i e'; cases hm; rw [e']; exact hs n u List.mem_cons_self hp
        · exact hw.tables m ts hm, hw.contracts⟩
      rcases u.segment_cases (p n) with e | ⟨hp, e⟩ | ⟨s, hs', e⟩ | ⟨hp, s, hs', e⟩ <;> rw [e]
      · exact ⟨D, hw, hc⟩
      · exact ⟨_, state hp, hu⟩
      · exact ⟨D, hw, by simpa [hs'] using hr⟩
      · exact ⟨_, state hp, by simpa [hs'] using hb⟩
    obtain ⟨D₀, h0, ok⟩ := ok
    have ne : ∀ m ∈ (names rest), m ∉ (u.segment (p n)).map (·.1) := fun m hm e => h3 m (hin m e) m hm rfl
    refine typed_segment hw h0 ok (fun m hm => hf m (List.mem_append_left _ (hin m hm))) fun hw' =>
      typed_closure rest hw' (fun m v hm hp => ?_) h2 (fun m hm => ?_) ht
    · rw [Segment.decls_other _ (ne m (state_mem_names hm))]
      exact hs m v (List.mem_cons_of_mem _ hm) hp
    · exact (Decls.sets_other [(after n, u.cols)] fun e => ne m hm (out_mem ok m e)).trans (hf m (List.mem_append_right _ hm))

private theorem closure_nodup : ∀ (es : Stages) {D : Decls} {vs : Views}, es.names.Nodup → typed D vs es = true →
    ((es.closure p).map (·.1)).Nodup
  | [], _, _, _, _ => List.nodup_nil
  | (n, x) :: rest, D, vs, hn, h => by
    rw [names_cons] at hn
    obtain ⟨h1, h2, h3⟩ := List.nodup_append.1 hn
    have sub : ∀ m ∈ (closure rest p).map (·.1), m ∈ (names rest) := by
      intro m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm
      obtain ⟨z, hz, hy⟩ := List.mem_flatMap.1 hy
      exact List.mem_flatMap.2 ⟨z, hz, (Stage.closure_names z.1 (p z.1) z.2 _ (List.mem_map_of_mem hy)).1⟩
    rw [closure_cons, List.map_append]
    refine List.nodup_append.2 ⟨?_, ?_, fun a ha b hb => h3 a (Stage.closure_names n (p n) x a ha).1 b (sub b hb)⟩
    · cases x with
      | result | view => simp [Stage.closure]
      | cached q cols => simpa [Stage.closure, Stage.names] using h1
      | script s outs =>
        simp only [typed, Bool.and_eq_true] at h
        rw [Stage.closure, Segment.closure_names]; exact (Segment.ok_iff.1 h.1).1.2
      | kept u =>
        simp only [typed, Bool.and_eq_true] at h
        rw [Stage.closure, Segment.closure_names]
        rcases u.segment_cases (p n) with e | ⟨-, e⟩ | ⟨s, hs', e⟩ | ⟨-, s, hs', e⟩ <;> rw [e]
        · exact (Segment.ok_iff.1 h.1.1.1).1.2
        · exact (Segment.ok_iff.1 h.1.1.2.1).1.2
        · have := h.1.2; simp only [hs', Option.all_some] at this; exact (Segment.ok_iff.1 this).1.2
        · have := h.1.1.2.2; simp only [hs', Option.all_some] at this; exact (Segment.ok_iff.1 this).1.2
    · cases x <;> simp only [typed, Bool.and_eq_true] at h <;> exact closure_nodup rest h2 h.2

private theorem same_of_mem {α β : Type} {f : α → List β} : ∀ {l : List α}, (l.flatMap f).Nodup → ∀ x ∈ l, ∀ y ∈ l, ∀ a,
    a ∈ f x → a ∈ f y → x = y
  | [], _, _, h, _, _, _, _, _ => nomatch h
  | z :: l, hn, x, hx, y, hy, a, ha, hb => by
    rw [List.flatMap_cons] at hn
    obtain ⟨-, h2, h3⟩ := List.nodup_append.1 hn
    rcases List.mem_cons.1 hx with ex | hx' <;> rcases List.mem_cons.1 hy with ey | hy'
    · rw [ex, ey]
    · exact absurd rfl (h3 a (ex ▸ ha) a (List.mem_flatMap.2 ⟨y, hy', hb⟩))
    · exact absurd rfl (h3 a (ey ▸ hb) a (List.mem_flatMap.2 ⟨x, hx', ha⟩))
    · exact same_of_mem h2 x hx' y hy' a ha hb

theorem lookup_isSome {es : Stages} {n : String} {u : Update} (h : (n, .kept u) ∈ es) : ∃ v, es.states.lookup n = some v := by
  have := mem_states.2 h
  generalize es.states = l at this
  induction l with
  | nil => cases this
  | cons a l ih =>
    rw [List.lookup_cons]
    cases e : n == a.1 with
    | true => exact ⟨_, rfl⟩
    | false =>
      rcases List.mem_cons.1 this with rfl | h
      · simp at e
      · exact ih h

/-- A stage with a state is found under its name. -/
theorem lookup_of_mem {es : Stages} (hn : es.names.Nodup) {n : String} {u : Update} (h : (n, .kept u) ∈ es) :
    es.states.lookup n = some u := by
  obtain ⟨v, hv⟩ := lookup_isSome h
  have := same_of_mem hn _ h _ (lookup_state hv) n List.mem_cons_self List.mem_cons_self
  simp only [Prod.mk.injEq, Stage.kept.injEq, true_and] at this
  rw [hv, this]

theorem names_append (a b : Stages) : names (a ++ b) = names a ++ names b := by simp only [names, List.flatMap_append]

private theorem after_mem {D : Decls} {vs : Views} {n : String} {u : Update} {cols : List SqlType}
    (h : u.create.ok D vs [(after n, cols)] = true) : after n ∈ Stage.names n (.kept u) := by
  simp only [Stage.names, List.mem_cons, List.mem_eraseDups, List.map_append, List.mem_append]
  exact .inr (.inl (.inl (.inl (out_mem h (after n) (by simp)))))

private theorem views_segment : ∀ (s : Segment) (vs : Views) (rest : Closure), Closure.views vs (s.closure ++ rest) = Closure.views vs rest
  | [], _, _ => rfl
  | _ :: s, vs, rest => views_segment s vs rest

/-- What the nodes behind a node with a state are typed with: none of the names that node uses, except the table it makes. -/
private theorem typed_after : ∀ (pre : Stages) {post : Stages} {n : String} {u : Update} {D : Decls} {vs : Views},
    typed D vs (pre ++ (n, .kept u) :: post) = true → (names (pre ++ (n, .kept u) :: post)).Nodup →
    (∀ m ∈ names (pre ++ (n, .kept u) :: post), D.tables m = none) →
    after n ∈ Stage.names n (.kept u) ∧ ∃ D₁ : Decls, (∀ m ∈ names ((n, .kept u) :: post), D₁.tables m = none) ∧
      typed (D₁.set (after n) u.cols) (Closure.views vs (closure pre p)) post = true
  | [], _, _, _, D, _, h, _, hf => by
    simp only [List.nil_append, typed, Bool.and_eq_true] at h
    exact ⟨after_mem h.1.1.1, D, hf, h.2⟩
  | (m, x) :: pre, post, n, u, D, vs, h, hn, hf => by
    have hn' : (Stage.names m x ++ names (pre ++ (n, .kept u) :: post)).Nodup := hn
    have hf' : ∀ k ∈ Stage.names m x ++ names (pre ++ (n, .kept u) :: post), D.tables k = none := hf
    have h' : typed D vs ((m, x) :: (pre ++ (n, .kept u) :: post)) = true := h
    obtain ⟨-, h2, h3⟩ := List.nodup_append.1 hn'
    have more : ∀ outs : List (String × List SqlType), (∀ o ∈ outs.map (·.1), o ∈ Stage.names m x) →
        ∀ k ∈ names (pre ++ (n, .kept u) :: post), (D.sets outs).tables k = none := fun outs ho k hk =>
      (Decls.sets_other outs fun e => h3 k (ho k e) k hk rfl).trans (hf' k (List.mem_append_right _ hk))
    cases x with
    | view q cols =>
      simp only [typed, Bool.and_eq_true] at h'
      exact typed_after pre h'.2 h2 fun k hk => hf' k (List.mem_append_right _ hk)
    | cached q cols =>
      simp only [typed, Bool.and_eq_true] at h'
      exact typed_after pre h'.2 h2 fun k hk => hf' k (List.mem_append_right _ hk)
    | result q cols =>
      simp only [typed, Bool.and_eq_true] at h'
      exact typed_after pre h'.2 h2 fun k hk => by
        rw [Decls.left_tables]
        have e : k ≠ m := fun e => h3 m (by simp [Stage.names]) k hk e.symm
        simp only [e, ↓reduceIte]; exact hf' k (List.mem_append_right _ hk)
    | script s outs =>
      simp only [typed, Bool.and_eq_true] at h'
      have r := typed_after pre h'.2 h2 (more (outs.map Output.told) fun o ho => List.mem_eraseDups.2 (out_mem h'.1 o ho))
      have e : Closure.views vs (closure ((m, .script s outs) :: pre) p) = Closure.views vs (closure pre p) := views_segment s vs (closure pre p)
      rw [e]
      exact r
    | kept v =>
      simp only [typed, Bool.and_eq_true] at h'
      have r := typed_after pre h'.2 h2 (more [(after m, v.cols)] (by simpa using after_mem h'.1.1.1))
      have e : Closure.views vs (closure ((m, .kept v) :: pre) p) = Closure.views vs (closure pre p) :=
        views_segment (v.segment (p m)) vs (closure pre p)
      rw [e]
      exact r

/-- **What later nodes read of a node with a state is the table it makes**: neither the state before the run nor a table a
statement of the node makes on the way. -/
theorem reads_after {D : Decls} {pre post : Stages} {n : String} {u : Update} (h : WellTyped D (pre ++ (n, .kept u) :: post)) :
    after n ∈ Stage.names n (.kept u) ∧
    Closure.Reads (fun m => m ∉ Stage.names n (.kept u) ∨ m = after n) (Closure.views [] (closure pre p)) (closure post p) := by
  obtain ⟨ho, D₁, hf, ht⟩ := typed_after (p := p) pre h.types h.names h.inputs
  refine ⟨ho, ?_⟩
  have hn := h.names
  rw [names_append] at hn
  have hn : (Stage.names n (.kept u) ++ names post).Nodup := (List.nodup_append.1 hn).2.1
  obtain ⟨-, hp, hd⟩ := List.nodup_append.1 hn
  have none_post : ∀ m ∈ names post, (D₁.set (after n) u.cols).tables m = none := fun m hm => by
    have ne : m ≠ after n := fun e => hd (after n) ho m hm e.symm
    simp only [Decls.set, ne, ↓reduceIte]
    exact hf m (List.mem_append_right _ hm)
  have none_own : ∀ m ∈ Stage.names n (.kept u), post.states.lookup m = none := fun m hm => by
    cases hl : post.states.lookup m with
    | none => rfl
    | some v => exact absurd rfl (hd m hm m (state_mem_names (lookup_state hl)))
  have hw : (D₁.set (after n) u.cols).Within (post.stateDecls (fun _ => ⟨true, false⟩) (D₁.set (after n) u.cols)) := by
    refine ⟨fun m ts hm => ?_, fun _ _ e => e⟩
    simp only [stateDecls]
    cases hl : post.states.lookup m with
    | none => exact hm
    | some v => rw [none_post m (state_mem_names (lookup_state hl))] at hm; cases hm
  have typedPost := typed_closure (p := p) post hw
    (fun m v hm _ => by simp [stateDecls, lookup_of_mem hp hm]) hp none_post ht
  refine Closure.typed_reads _ (fun m hm => ?_) typedPost
  by_cases e : m = after n
  · exact .inr e
  · refine .inl fun hin => ?_
    have : (post.stateDecls (fun _ => ⟨true, false⟩) (D₁.set (after n) u.cols)).tables m = none := by
      simp only [stateDecls, none_own m hin, Decls.set, e, ↓reduceIte]
      exact hf m (List.mem_append_left _ hin)
    have hm : ((post.stateDecls (fun _ => ⟨true, false⟩) (D₁.set (after n) u.cols)).tables m).isSome = true := hm
    rw [this] at hm
    cases hm

/-- No name of a table the run makes is the name of a state. -/
theorem lookup_closure {es : Stages} (hn : es.names.Nodup) {m : String} (hm : m ∈ (closure es p).map (·.1)) :
    es.states.lookup m = none := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm
  obtain ⟨z, hz, hy⟩ := List.mem_flatMap.1 hy
  obtain ⟨h1, h2⟩ := Stage.closure_names z.1 (p z.1) z.2 _ (List.mem_map_of_mem hy)
  cases hl : es.states.lookup y.1 with
  | none => rfl
  | some u =>
    obtain rfl := same_of_mem hn _ hz _ (lookup_state hl) y.1 h1 List.mem_cons_self
    have h3 := (List.pairwise_flatMap.1 hn).1 _ hz
    exact absurd (h2 rfl) (List.nodup_cons.1 h3).1

/-- 題名: 形の整ったパイプラインでは、どのノードにテーブルがあり、どのノードに全件更新が求められたとしても、その場合の閉包は形が整っている

**One check covers every combination of the cases.** -/
theorem WellTyped.closure {D : Decls} {es : Stages} (h : WellTyped D es) (p : String → Branch) :
    Closure.WellTyped (es.stateDecls p D) (es.closure p) := by
  refine ⟨closure_nodup es h.names h.types, fun m hm => ?_, typed_closure es (D := D) ⟨fun n ts hn => ?_, fun _ _ e => e⟩ (fun n u hu hp => ?_) h.names h.inputs h.types, fun x hx => ?_⟩
  · simp only [stateDecls, lookup_closure h.names hm]
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm
    obtain ⟨z, hz, hy⟩ := List.mem_flatMap.1 hy
    exact h.inputs _ (List.mem_flatMap.2 ⟨z, hz, (Stage.closure_names z.1 (p z.1) z.2 _ (List.mem_map_of_mem hy)).1⟩)
  · simp only [stateDecls]
    cases hl : es.states.lookup n with
    | none => exact hn
    | some u => rw [h.inputs n (state_mem_names (lookup_state hl))] at hn; cases hn
  · simp [stateDecls, lookup_of_mem h.names hu, hp]
  · obtain ⟨⟨n, z⟩, hz, hx⟩ := List.mem_flatMap.1 hx
    have hc := h.columns _ hz
    cases z with
    | result q cols | view q cols => cases List.mem_singleton.1 hx; exact hc
    | cached q cols =>
      have hx : x ∈ [(refreshOf n, Node.result q cols), (n, Node.view q cols)] := hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hc
      · cases List.mem_singleton.1 hx; exact hc
    | script s outs =>
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact List.all_eq_true.2 fun t ht => List.all_eq_true.1 hc t (List.mem_append_right _ (List.mem_flatMap.2 ⟨y, hy, ht⟩))
    | kept u =>
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have : y ∈ u.every := u.segment_every _ y hy
      refine List.all_eq_true.2 fun t ht => List.all_eq_true.1 hc t ?_
      exact List.mem_append_right _ (List.mem_flatMap.2 ⟨y, this, ht⟩)

/-! ## What a node reads -/

/-- 意味: 文の並びが、外から読むテーブルの名前。前の文が作った表は含まない。 -/
def reads : Segment → List String
  | [] => []
  | x :: rest => x.2.reads ++ (reads rest).filter (· ≠ x.1)

/-- 意味: ノードが、自分のテーブルが実行の前に無くても実行する処理で読むテーブルの名前。作成と全件更新の処理を含み、テーブルが在るときだけの処理（更新と、`Update.rebuild`）は含まない。 -/
def readsOf : Stage → List String
  | .result q d => d.readsBy Rel.tables q
  | .view q _ | .cached q _ => q.tables
  | .script s _ => reads s
  | .kept u => reads u.create ++ reads (u.refresh.getD [])

/-- 意味: ノードが、自分のテーブルが実行の前に在るときだけの処理で読むテーブルの名前。更新の処理と、テーブルが在るときの全件更新の処理（`Update.rebuild`）。 -/
def readsOnUpdate : Stage → List String
  | .kept u => reads u.update ++ reads (u.rebuild.getD [])
  | _ => []

/-- 意味: 名前のノードが作る、そのノードの名前の表の、列の型。自分の名前の表を作らないノードでは「なし」。 -/
def schemaOf (es : Stages) (n : String) : Option (List SqlType) :=
  (es.lookup n).bind fun
    | .result _ d => some d.types
    | .view _ cols | .cached _ cols => some cols
    | .script _ outs => (outs.find? (·.table = n)).map (·.cols)
    | .kept u => some u.cols

/-- 題名: 実行の前の状態の名前には、どの場合のどの文も書かない。したがって、その名前の表は、実行のどの時点でも、実行の前の内容である -/
theorem state_not_written {es : Stages} (h : es.names.Nodup) (p : String → Branch) :
    ∀ x ∈ es.states, x.1 ∉ (es.closure p).map (·.1) := by
  rintro ⟨n, u⟩ hu hm
  obtain ⟨y, hy, (he : y.1 = n)⟩ := List.mem_map.1 hm
  obtain ⟨⟨m, x⟩, hx, hy⟩ := List.mem_flatMap.1 hy
  have h1 := Stage.closure_names m (p m) x n (List.mem_map.2 ⟨y, hy, he⟩)
  have hs := mem_states.1 hu
  have e := same_of_mem h _ hx _ hs n h1.1 (by simp [Stage.names])
  cases e
  have hn : (Stage.names n (.kept u)).Nodup := by
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hs
    simp only [names, List.flatMap_append, List.flatMap_cons] at h
    exact (List.nodup_append.1 (List.nodup_append.1 h).2.1).1
  exact (List.nodup_cons.1 hn).1 (h1.2 rfl)

/-- 題名: マテリアライズドビューのあるパイプラインが失敗しないなら、その作成と更新の計算にも、失敗は起こりえない

**A failure of the refresh is a failure of the run**, although no query reads the rows it keeps: what is shown for the closure
covers every way in which the query of the view may be evaluated on all of its rows.

変数:
* `E` — 外部の処理と時刻
* `vs` — 前にある論理ビューの計画
* `n` — マテリアライズドビュー。例: `mart.daily_revenue_mv`
* `q` — その問い合わせ
* `cols` — その列の型
* `rest` — 後のノード
* `db` — 前のノードを実行した後のデータベース
* `inv` — 実行の後に成り立つこと
* `ch` — 許される評価のしかたの 1 つ -/
theorem kept_never_fails {E : RunWorld} {vs : Views} {n : String} {q : Rel} {cols : List SqlType} {rest : Closure} {db : Database}
    {inv : Database → Prop} (h : Closure.Good E vs ((refreshOf n, .result q cols) :: (n, .view q cols) :: rest) db inv) :
    ∀ ch, ((vs.plan q).answer cols (E.at (refreshOf n)) db ch (refreshOf n)).errs = [] :=
  fun ch => (Closure.good_table.1 h ch).1

/-- 題名: 実行のどの時点でも、実行の前の状態の名前の表は、入力のデータベースのものである

**The state before the run that a requirement speaks about is the one the node receives.** After any part `a` of the nodes of any case, the table with the name
of a node that keeps its content is the one of the input. What the node makes has another name (`after`), so a requirement can speak about both.

変数:
* `es` — パイプラインのノードの並び
* `p` — 場合。例: どのテーブルも既に在り、全件更新は求められていない
* `a`、`b` — その場合に実行するノードの、ある時点までのものと、残り
* `x` — 実行の前の状態を持つノード。例: 注文の履歴のテーブル
* `E` — 日付と、外部の処理の答え
* `vs` — 前に定義されたビュー
* `st` — エンジンが選ぶこと
* `db` — 入力のデータベース -/
theorem state_kept {es : Stages} (h : es.names.Nodup) (p : String → Branch) {a b : Closure} (hab : es.closure p = a ++ b) :
    ∀ x ∈ es.states, ∀ (E : RunWorld) (vs : Views) (st : Nat → Step) (db : Database), (Closure.runNodes E vs a st db).db x.1 = db x.1 :=
  fun x hx _ vs st db => Closure.runNodes_other a vs st db fun hm => state_not_written h p x hx (by rw [hab, List.map_append]; exact List.mem_append_left _ hm)

/-! ## The sizes that may be measured -/

/-- 意味: 文の並びが測りうる大きさの種類。 -/
def segmentSizes (vs : Views) (s : Segment) : List SizeKind := s.flatMap fun x => ((vs.plan x.2.rel).push []).sizes

/-- 意味: どれかの場合に測りうる、大きさの種類。実行の前の状態を持つノードが無ければ、ただ 1 つの場合について `Closure.sizes` が挙げるもの。 -/
def sizes (es : Stages) (target : String) : List SizeKind :=
  if es.states = [] then Closure.sizes (es.closure fun _ => ⟨true, false⟩) target else SizeKind.among (go [] es)
where go : Views → Stages → List SizeKind
  | _, [] => []
  | vs, (n, .view q _) :: rest => go ((n, vs.plan q) :: vs) rest
  | vs, (_, .result q _) :: rest => ((vs.plan q).push []).sizes ++ go vs rest
  | vs, (n, .cached q _) :: rest => ((vs.plan q).push []).sizes ++ go ((n, vs.plan q) :: vs) rest
  | vs, (_, .script s _) :: rest => segmentSizes vs s ++ go vs rest
  | vs, (_, .kept u) :: rest => segmentSizes vs u.every ++ go vs rest

/-- Without a node that has a state, there is one case. -/
theorem closure_const : ∀ {es : Stages}, es.states = [] → ∀ p q : String → Branch, es.closure p = es.closure q
  | [], _, _, _ => rfl
  | (n, x) :: rest, h, p, q => by
    have hr : states rest = [] := List.eq_nil_iff_forall_not_mem.2 fun y hy => by
      have := mem_states.2 (List.mem_cons_of_mem (n, x) (mem_states.1 hy)); simp [h] at this
    rw [closure_cons, closure_cons, closure_const hr p q]
    cases x with
    | kept u => exact absurd (mem_states.2 (List.mem_cons_self (a := (n, Stage.kept u)) (l := rest))) (by simp [h])
    | _ => rfl

theorem segment_go (vs : Views) (rest : Closure) : ∀ s : Segment,
    Closure.sizes.go vs (s.closure ++ rest) = segmentSizes vs s ++ Closure.sizes.go vs rest
  | [] => rfl
  | x :: s => by
    have := segment_go vs rest s
    simp only [Segment.closure, segmentSizes, Made.node, List.map_cons, List.cons_append, Closure.sizes.go, List.flatMap_cons, List.append_assoc] at this ⊢
    rw [this]

theorem sizes_closure : ∀ (es : Stages) (vs : Views), ∀ k ∈ Closure.sizes.go vs (es.closure p), k ∈ sizes.go vs es
  | [], _, _, h => h
  | (n, x) :: rest, vs, k, h => by
    have ih := sizes_closure rest
    rw [closure_cons] at h
    cases x with
    | view q cols => exact ih _ k h
    | result q cols | cached q cols =>
      simp only [Stage.closure, List.cons_append, List.nil_append, Closure.sizes.go, sizes.go, List.mem_append] at h ⊢
      exact h.imp_right (ih _ k)
    | script s outs =>
      simp only [Stage.closure, segment_go, sizes.go, List.mem_append] at h ⊢
      exact h.imp_right (ih _ k)
    | kept u =>
      simp only [Stage.closure, segment_go, sizes.go, List.mem_append] at h ⊢
      refine h.imp (fun h => ?_) (ih _ k)
      obtain ⟨y, hy, hk⟩ := List.mem_flatMap.1 h
      exact List.mem_flatMap.2 ⟨y, u.segment_every _ y hy, hk⟩

/-- With a node that keeps its content, every case has a node that is no view. -/
theorem closure_not_views {D : Decls} {es : Stages} (h : WellTyped D es) (he : es.states ≠ []) : (es.closure p).all (·.2.isView) = false := by
  obtain ⟨⟨n, u⟩, hu⟩ := List.exists_mem_of_ne_nil _ he
  have hw := h.closure p
  have hm := mem_states.1 hu
  have : u.segment (p n) ≠ [] := by
    obtain ⟨pre, post, he⟩ := List.append_of_mem hm
    have : ∀ {pre : Stages} {D vs}, typed D vs (pre ++ (n, .kept u) :: post) = true → ∃ D₁ D₂ D₃ vs,
        u.create.ok D₁ vs [(after n, u.cols)] = true ∧ u.update.ok D₂ vs [(after n, u.cols)] = true ∧
          (u.refresh.all fun s => s.ok D₃ vs [(after n, u.cols)]) = true ∧ (u.rebuild.all fun s => s.ok D₂ vs [(after n, u.cols)]) = true := by
      intro pre
      induction pre with
      | nil =>
        intro D vs ht
        simp only [List.nil_append, typed, Bool.and_eq_true] at ht
        exact ⟨_, _, _, _, ht.1.1.1, ht.1.1.2.1, ht.1.2, ht.1.1.2.2⟩
      | cons x pre ih =>
        obtain ⟨m, x⟩ := x
        intro D vs ht
        cases x <;> simp only [List.cons_append, typed, Bool.and_eq_true] at ht <;> exact ih ht.2
    obtain ⟨_, _, _, _, h1, h2, h3, h4⟩ := this (he ▸ h.types)
    intro hn
    rcases u.segment_cases (p n) with e | ⟨-, e⟩ | ⟨s, hs, e⟩ | ⟨-, s, hs, e⟩
    · rw [← e, hn] at h1; simp [Segment.ok] at h1
    · rw [← e, hn] at h2; simp [Segment.ok] at h2
    · rw [hs, ← e, hn] at h3; simp [Segment.ok] at h3
    · rw [hs, ← e, hn] at h4; simp [Segment.ok] at h4
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ this
  refine List.all_eq_false.2 ⟨(y.1, y.2.node), List.mem_flatMap.2 ⟨_, hm, List.mem_map.2 ⟨y, hy, rfl⟩⟩, by simp [Made.node, Node.isView]⟩

/-- 題名: どの場合に測られる大きさの種類も、全体の一覧に載る -/
theorem sizes_all {D : Decls} {es : Stages} (h : WellTyped D es) (t t' : String) (ht : es.states = [] → t = t') :
    ∀ k ∈ Closure.sizes (es.closure p) t, k ∈ es.sizes t' := by
  intro k hk
  unfold sizes
  split
  · rename_i he; rw [closure_const he _ p, ← ht he]; exact hk
  · rename_i he
    have hv := closure_not_views (p := p) h he
    simp only [Closure.sizes, hv, Bool.false_eq_true, ↓reduceIte, SizeKind.mem_among] at hk
    exact SizeKind.mem_among.2 (sizes_closure es [] k hk)

/-! ## Which node has no type -/

/-- 意味: ノードに型が付かない理由。
* `query` — テーブル、ビュー、スクリプトの文に、述べられた列の型が付かない。
* `create`、`update`、`refresh`、`rebuild` — 実行の前の状態を持つノードの、初回の作成、更新、全件更新、テーブルが在るときの全件更新の処理の文に型が付かないか、結果の列が
  テーブルの列と違う。 -/
inductive Fault where
  | query
  | create
  | update
  | refresh
  | rebuild
  deriving DecidableEq, Repr

/-- 意味: 名前のノードに型が付かない理由。付けば「なし」。 -/
def fault (D : Decls) (vs : Views) (n : String) : Stage → Option Fault
  | .result q d => if (vs.plan q).type? D [] = some d.types ∧ d.typed D = true then none else some .query
  | .view q cols | .cached q cols => if (vs.plan q).type? D [] = some cols then none else some .query
  | .script s outs => if s.ok D vs (outs.map Output.told) then none else some .query
  | .kept u =>
    if u.create.ok D vs [(after n, u.cols)] then
      if u.update.ok (D.set n u.cols) vs [(after n, u.cols)] then
        if u.refresh.all (·.ok D vs [(after n, u.cols)]) then
          if u.rebuild.all (·.ok (D.set n u.cols) vs [(after n, u.cols)]) then none else some .rebuild
        else some .refresh
      else some .update
    else some .create

/-- 意味: ノードの後で、後のノードが読める表とビュー。 -/
def grow (D : Decls) (vs : Views) (n : String) : Stage → Decls × Views
  | .view q _ | .cached q _ => (D, (n, vs.plan q) :: vs)
  | .result _ d => (D.left n d, vs)
  | .script _ outs => (D.sets (outs.map Output.told), vs)
  | .kept u => (D.set (after n) u.cols, vs)

/-- 意味: 依存の順で、最初に型が付かないノードと、その理由。 -/
def culprit (D : Decls) : Views → Stages → Option (String × Fault)
  | _, [] => none
  | vs, (n, x) :: rest =>
    match fault D vs n x with
    | some f => some (n, f)
    | none => culprit (grow D vs n x).1 (grow D vs n x).2 rest

/-- 題名: どの問い合わせにも型が付くのは、型の付かないノードが見つからないとき、かつそのときに限る -/
theorem typed_iff_culprit : ∀ (es : Stages) {D : Decls} {vs : Views}, typed D vs es = true ↔ culprit D vs es = none
  | [], _, _ => by simp [typed, culprit]
  | (n, x) :: rest, D, vs => by
    have ih := fun D vs => typed_iff_culprit rest (D := D) (vs := vs)
    cases x <;> simp only [typed, culprit, fault, grow, Bool.and_eq_true, decide_eq_true_eq, ih]
    case kept u =>
      cases u.create.ok D vs [(after n, u.cols)] <;> cases u.update.ok (D.set n u.cols) vs [(after n, u.cols)] <;>
        cases (u.refresh.all fun s => s.ok D vs [(after n, u.cols)]) <;> cases (u.rebuild.all fun s => s.ok (D.set n u.cols) vs [(after n, u.cols)]) <;> simp
    all_goals split <;> simp_all

/-- 意味: ノードの並びの後で読める表とビュー。 -/
def reached : Decls → Views → Stages → Decls × Views
  | D, vs, [] => (D, vs)
  | D, vs, (n, x) :: rest => reached (grow D vs n x).1 (grow D vs n x).2 rest

/-- 題名: 報告される原因のノードは、依存の順で最初に型の付かないノードであり、それより前のノードには型が付いている -/
theorem culprit_spec : ∀ (es : Stages) {D : Decls} {vs : Views} {n : String} {f : Fault}, culprit D vs es = some (n, f) →
    ∃ pre x post, es = pre ++ (n, x) :: post ∧ typed D vs pre = true ∧ fault (reached D vs pre).1 (reached D vs pre).2 n x = some f
  | [], _, _, _, _, h => nomatch h
  | (m, x) :: rest, D, vs, n, f, h => by
    simp only [culprit] at h
    cases hf : fault D vs m x with
    | some g => simp only [hf, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨[], x, rest, rfl, rfl, hf⟩
    | none =>
      simp only [hf] at h
      obtain ⟨pre, y, post, rfl, h1, h2⟩ := culprit_spec rest h
      refine ⟨(m, x) :: pre, y, post, rfl, (typed_iff_culprit _).2 ?_, h2⟩
      simp only [culprit, hf]; exact (typed_iff_culprit _).1 h1

end Stages

end Flowtract.GoogleSql.Core
