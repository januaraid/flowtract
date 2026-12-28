import Flowtract.GoogleSql.Tree.WrittenForm
import Flowtract.GoogleSql.Tree.Stages
import Flowtract.Translate.Declare
import Flowtract.Translate.Dropped
import Flowtract.Translate.Evaluations

/-!
# Flowtract.Translate.FormsWritten — the two premises about what no document settles, asked of the statements as they are written

`Translate.droppedPremise` and `Translate.evaluationsPremise` are printed for what the plan shows (`droppedNodes`, `crossedIn`). They are printed as well where the written form of a statement shows it (`GoogleSql.Tree.WrittenForm`), so that whether a premise is printed never rests on the conversion
alone.
-/

namespace Flowtract.Translate

open GoogleSql.Tree (WrittenForm FormEnv NamedForm Stmt Stage Stages)

/-- 意味: 契約 `cs` の下で、文の書き方を決めるもの。`views` は、パイプラインの前のビュー。 -/
def formEnv (cs : List ContractDecl) (views : String → Option NamedForm) : FormEnv where
  vol f := GoogleSql.Tree.drawsAnew f.name || (treeDecls [] cs).externs.any fun e => decide (e.name = f.name) && !e.repeats
  same f := (treeDecls [] cs).externs.any (fun e => decide (e.name = f.name)) && (treeDecls [] cs).externs.all fun e => !decide (e.name = f.name) || e.repeats
  views := views

/-- 意味: 文 `s` の書き方。 -/
def _root_.Flowtract.GoogleSql.Tree.Stmt.form (s : Stmt) (cs : List ContractDecl) (views : String → Option NamedForm) : WrittenForm := s.scan.form (formEnv cs views) []

/-- 意味: 処理のどの場合の文も、名前と、ビューかどうかとともに並べたもの。 -/
def _root_.Flowtract.GoogleSql.Tree.Stage.written (n : String) : Stage → List (String × Bool × Stmt)
  | .single v s => [(n, v, s)]
  | .cached s => [(n, true, s)]
  | .script s _ => s.map fun x => (x.name, x.isView, x.stmt)
  | .update c u r w => (GoogleSql.Tree.everyCase c u r w).map fun x => (x.name, x.isView, x.stmt)

/-- 意味: 文を順に読み、それぞれの書き方を `n` とともに並べたものと、そこまでに作ったビュー。 -/
def formsOf (cs : List ContractDecl) (n : String) : List (String × NamedForm) → List (String × Bool × Stmt) → List (String × WrittenForm) × List (String × NamedForm)
  | vs, [] => ([], vs)
  | vs, (m, v, s) :: rest =>
    let f := s.form cs (List.lookup · vs)
    let y := formsOf cs n (if v then (m, f.named (s.output.map (·.2))) :: vs else vs) rest
    ((n, f) :: y.1, y.2)

/-- 意味: パイプラインのどの文の書き方も、ノードの名前とともに並べたもの。 -/
def writtenForms (cs : List ContractDecl) : List (String × NamedForm) → Stages → List (String × WrittenForm)
  | _, [] => []
  | vs, (n, x) :: es => let y := formsOf cs n vs (x.written n); y.1 ++ writtenForms cs y.2 es

/-- 意味: 名前の並び `a` に、書き方 `fs` のうち `p` のあるものの名前で、まだ無いものを加えたもの。 -/
def withForms (a : List String) (fs : List (String × WrittenForm)) (p : WrittenForm → Bool) : List String :=
  a ++ (((fs.filter fun x => p x.2).map (·.1)).eraseDups.filter fun n => !a.contains n)

/-- 意味: 関数に渡らない行での失敗が考えられるノードの名前。変換した計画 `es` から分かるものと、処理の並び `trees` の書き方から分かるもの。 -/
def droppingNodes (cs : List ContractDecl) (trees : Stages) (es : GoogleSql.Core.Stages) : List String :=
  withForms (droppedNodes [] es) (writtenForms cs [] trees) (·.folds)

/-- 意味: 書き方だけから、いくつもの行が読む変わりうる行があると分かるノードについての、前提の一覧に書く所の文。どの所かは、分からない。 -/
def writtenPlace : String := "somewhere in the queries of this node; which place it is, is not known, so every JOIN, UNNEST and subquery over rows made by a function whose value can differ, by LIMIT, or by a sample has to be looked at"

/-- 意味: いくつもの行が読む、変わりうる行のあるノードについての前提のうち、計画 `es` からは分からず、処理の並び `trees` の書き方からだけ分かるもの。`used` は、閉包が呼ぶ契約。 -/
def writtenEvaluations (cs used : List ContractDecl) (trees : Stages) (es : GoogleSql.Core.Stages) : List (String × String) :=
  ((((writtenForms cs [] trees).filter fun x => x.2.again).map (·.1)).eraseDups.filter fun n => !((evaluationPremises used es).map (·.1)).contains n).map (·, evaluationsPremise [writtenPlace])

theorem withForms_mem {a : List String} {fs : List (String × WrittenForm)} {p : WrittenForm → Bool} {n : String} (h : n ∈ a ∨ ∃ w, (n, w) ∈ fs ∧ p w = true) : n ∈ withForms a fs p := by
  by_cases ha : n ∈ a
  · exact List.mem_append_left _ ha
  · obtain ⟨w, h1, h2⟩ := h.resolve_left ha
    exact List.mem_append_right _ (List.mem_filter.2 ⟨List.mem_eraseDups.2 (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨h1, h2⟩, rfl⟩), by simpa using ha⟩)

/-- 題名: 書き方が、いくつもの行が読む変わりうる行を示すどのノードについても、1 回だけ計算するという前提が挙がる

変数:
* `cs`、`used` — 契約の全体と、閉包が呼ぶもの
* `trees`、`es` — ノードの処理の並びと、変換した計画
* `n`、`w` — ノードの名前と、その文の書き方 -/
theorem evaluations_written {cs used : List ContractDecl} {trees : Stages} {es : GoogleSql.Core.Stages} {n : String} {w : WrittenForm} (h : (n, w) ∈ writtenForms cs [] trees) (hw : w.again = true) :
    ∃ ps, (n, evaluationsPremise ps) ∈ evaluationPremises used es ++ writtenEvaluations cs used trees es := by
  by_cases ha : n ∈ (evaluationPremises used es).map (·.1)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact ⟨_, List.mem_append_left _ hx⟩
  · exact ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨n, List.mem_filter.2 ⟨List.mem_eraseDups.2 (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨h, hw⟩, rfl⟩), by simpa using ha⟩, rfl⟩)⟩

end Flowtract.Translate
