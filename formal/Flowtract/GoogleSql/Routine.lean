/-!
# Flowtract.GoogleSql.Routine — when two names can be the same function, procedure or model

A name in SQL has the form `project.dataset.name`, or `dataset.name`. For the short form the documentation of BigQuery says that the project is the one
that runs the statement. No artifact records that project: a compile result has a project for its tables, and the credentials or the settings of the run can
name another. So two names are compared for **every** default project: they can be the same routine if some default project makes them so (`mayName_iff`).

BigQuery tells the names of functions apart by letter case, and the analyzer does not. Two names that differ in letter case only count as the same here,
because every use of this comparison is a refusal or a warning, never an acceptance.
-/

namespace Flowtract.GoogleSql

/-- 意味: プロジェクト、データセット、名前に分けたもの。プロジェクトの名前は `.` を含みうる（ドメインの付いたプロジェクト `example.com:shop`）ので、
後ろの 2 つより前のすべてを、プロジェクトとする。 -/
def grouped (l : List String) : List String := match l.reverse with
  | n :: d :: p :: ps => [".".intercalate (p :: ps).reverse, d, n]
  | _ => l

/-- 意味: 名前を、プロジェクト、データセット、名前に分けた部分。小文字にする。どの文字を含むかは調べない。
例: `` p.Mart.f `` では `p`、`mart`、`f`。`` example.com:shop.mart.2_load `` では `example.com:shop`、`mart`、`2_load`。 -/
def routineParts (name : String) : List String :=
  grouped <| ((name.toList.map Char.toLower).foldr (fun c l => if c = '.' then [] :: l else match l with
    | [] => [[c]]
    | w :: ws => (c :: w) :: ws) [[]]).map String.ofList

/-- 意味: 既定のプロジェクトが `project`（小文字）であるときに、名前が指すもの。データセットから始まる名前には、既定のプロジェクトを付ける。
例: 既定のプロジェクトが `p` なら、`mart.f` は `p`、`mart`、`f`。 -/
def resolved (project name : String) : List String :=
  match routineParts name with
  | [d, n] => [project, d, n]
  | l => l

/-- 意味: 部分に分けた 2 つの名前が、同じ関数、手続き、モデルを指しうること。プロジェクトの無い名前は、どのプロジェクトのものとも比べる。 -/
def mayParts : List String → List String → Bool
  | [d, n], [_, d', n'] | [_, d, n], [d', n'] => d == d' && n == n'
  | l, l' => l == l'

/-- 意味: 2 つの名前が、同じ関数、手続き、モデルを指しうること。大文字と小文字は区別しない。
例: `mart.f` と `p.mart.f`。`q.mart.f` と `p.mart.f` は、そうでない。 -/
def mayName (a b : String) : Bool := mayParts (routineParts a) (routineParts b)

/-- **Two names count as apart only if no default project makes them the same.**

題名: 2 つの名前が同じものを指しうると判定するのは、既定のプロジェクトによっては同じ名前になるとき、かつそのときだけである

変数:
* `a`、`b` — 関数、手続き、モデルの名前。例: `mart.f` と `p.mart.f`
* `p`、`q` — それぞれの名前を書いた文を実行するプロジェクト -/
theorem mayName_iff {a b : String} : mayName a b = true ↔ ∃ p q, resolved p a = resolved q b := by
  unfold mayName resolved
  generalize routineParts a = l
  generalize routineParts b = l'
  unfold mayParts
  split
  · rename_i d n x d' n'
    simp only [Bool.and_eq_true, beq_iff_eq, List.cons.injEq, and_true]
    exact ⟨fun h => ⟨x, x, rfl, h⟩, fun ⟨_, _, _, h⟩ => h⟩
  · rename_i x d n d' n'
    simp only [Bool.and_eq_true, beq_iff_eq, List.cons.injEq, and_true]
    exact ⟨fun h => ⟨x, x, rfl, h⟩, fun ⟨_, _, _, h⟩ => h⟩
  · rename_i h1 h2
    rw [beq_iff_eq]
    constructor
    · rintro rfl; exact ⟨"", "", rfl⟩
    · rintro ⟨p, q, h⟩
      split at h <;> split at h
      · simp only [List.cons.injEq, and_true] at h; rw [h.2.1, h.2.2]
      · exact (h1 _ _ _ _ _ rfl h.symm).elim
      · exact (h2 _ _ _ _ _ h rfl).elim
      · exact h

theorem mayName_self (a : String) : mayName a a = true := mayName_iff.2 ⟨"", "", rfl⟩

example : mayName "mart.F" "p.mart.f" = true ∧ mayName "q.mart.f" "p.mart.f" = false ∧ mayName "mart.g" "p.mart.f" = false ∧ mayName "f" "p.mart.f" = false ∧
    mayName "mart.2_load" "example.com:shop.mart.2_load" = true ∧ mayName "com:shop.mart.load" "example.com:shop.mart.load" = false := by
  decide +kernel

end Flowtract.GoogleSql
