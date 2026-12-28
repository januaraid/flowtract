import Flowtract.Schema

/-!
# Flowtract.GoogleSql.Routine — when two names can be the same function, procedure or model

A name in SQL has the form `project.dataset.name`, or `dataset.name`. For the short form the documentation of BigQuery says that the project is the one
that runs the statement. No artifact records that project: a compile result has a project for its tables, and the credentials or the settings of the run can
name another. So two names are compared for **every** default project: they can be the same routine if some default project makes them so (`mayName_iff`).

BigQuery tells the names of functions apart by letter case, and the analyzer does not. Two names that differ in letter case only count as the same here,
because every use of this comparison is a refusal or a warning, never an acceptance.

A name found in a text can hold an escape (`` `n\x65t` ``), whose value is not decided here. Such a name counts as the same as every name that agrees with it before the escape (`hiddenName`), and no
name it can denote is missed (`mayName_met`).
-/

namespace Flowtract.GoogleSql

/-- 意味: BigQuery の関数の名前空間。ここに無い `x.f` の形の名前は、データセット `x` のルーチンとみなす。 -/
def functionSpaces : List String := ["ML", "AI", "OBJ", "NET", "KEYS", "AEAD", "HLL_COUNT", "KLL_QUANTILES", "VECTOR_INDEX"]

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

/-- 意味: 部分のどれかに、逆引用符の間で別の文字を表しうる文字（`\` など、`Schema.quotedChar` でないもの）があること。 -/
def hidden (l : List String) : Bool := l.any fun s => s.toList.any (!Schema.quotedChar ·)

/-- 意味: 部分を `.` でつないだ文字の並び。 -/
def partsText (l : List String) : List Char := (".".intercalate l).toList

/-- A name with a dataset and no project can be a routine of any project, and the name of a project can hold a `.` (`example.com:shop`), so there every name with an escape counts.

意味: `l` に `hidden` の部分があるとき、`l` が、部分に分けた名前 `l'` を指しうること。`l` の、その文字より前だけが確かで、その文字は `.` を表すこともある。`l'` がデータセットから始まる名前なら、
既定のプロジェクトによりうるので、いつも指しうるとする。ほかでは、`l` のその文字より前が、`l'` の始まりか、`l'` のプロジェクトを除いた残りの始まりと合えば、指しうる。 -/
def hiddenParts (l l' : List String) : Bool := match l' with
  | [_, _] => true
  | _ => Schema.mayStandFor (partsText l) (partsText l') || Schema.mayStandFor (partsText l) (partsText l'.tail)

/-- 意味: 2 つの名前のどちらかの値が分からず（`hidden`）、そのために同じものを指しうること。 -/
def hiddenName (l l' : List String) : Bool :=
  if hidden l then hidden l' || hiddenParts l l' else hidden l' && hiddenParts l' l

/-- 意味: 部分に分けた、値の分かる 2 つの名前が、同じ関数、手続き、モデルを指しうること。プロジェクトの無い名前は、どのプロジェクトのものとも比べる。 -/
def sameParts : List String → List String → Bool
  | [d, n], [_, d', n'] | [_, d, n], [d', n'] => d == d' && n == n'
  | l, l' => l == l'

/-- 意味: 部分に分けた 2 つの名前が、同じ関数、手続き、モデルを指しうること（`sameParts`、`hiddenName`）。 -/
def mayParts (l l' : List String) : Bool := hiddenName l l' || sameParts l l'

/-- 意味: 2 つの名前が、同じ関数、手続き、モデルを指しうること。大文字と小文字は区別しない。
例: `mart.f` と `p.mart.f`。`q.mart.f` と `p.mart.f` は、そうでない。 -/
def mayName (a b : String) : Bool := mayParts (routineParts a) (routineParts b)

/-- 意味: 2 つの名前が、どちらの値も分かり、大文字と小文字のほかは同じ名前であること。プロジェクトの無い名前は、プロジェクトのある名前と同じだとは言わない。 -/
def sureName (a b : String) : Bool := !hiddenName (routineParts a) (routineParts b) && routineParts a == routineParts b

/-- **Two names count as apart only if no default project makes them the same, and no escape can.**

題名: 2 つの名前が同じものを指しうると判定するのは、既定のプロジェクトによっては同じ名前になるときと、値の分からない書き方のために同じでありうるとき、かつそのときだけである

変数:
* `a`、`b` — 関数、手続き、モデルの名前。例: `mart.f` と `p.mart.f`
* `p`、`q` — それぞれの名前を書いた文を実行するプロジェクト -/
theorem mayName_iff {a b : String} : mayName a b = true ↔
    hiddenName (routineParts a) (routineParts b) = true ∨ ∃ p q, resolved p a = resolved q b := by
  unfold mayName mayParts resolved
  rw [Bool.or_eq_true]
  refine or_congr_right ?_
  generalize routineParts a = l
  generalize routineParts b = l'
  unfold sameParts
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

theorem mayName_self (a : String) : mayName a a = true := mayName_iff.2 (.inr ⟨"", "", rfl⟩)

/-! ## No escape is overlooked -/

/-- The parts of a name, written with a `.` between them, are the name in lower case. -/
theorem partsText_routineParts (a : String) : partsText (routineParts a) = a.toList.map Char.toLower := by
  have split : ∀ cs : List Char, ∃ w ws, cs.foldr (fun c l => if c = '.' then [] :: l else match l with
      | [] => [[c]]
      | w :: ws => (c :: w) :: ws) [[]] = w :: ws ∧ ['.'].intercalate (w :: ws) = cs := by
    intro cs
    induction cs with
    | nil => exact ⟨[], [], rfl, by simp⟩
    | cons c cs ih =>
      obtain ⟨w, ws, h1, h2⟩ := ih
      rw [List.foldr_cons, h1]
      by_cases hc : c = '.'
      · subst hc
        exact ⟨[], w :: ws, rfl, by rw [List.intercalate_cons_cons, h2]; rfl⟩
      · refine ⟨c :: w, ws, by rw [ite_eq_right hc], ?_⟩
        rw [← h2]
        cases ws with
        | nil => simp
        | cons x xs => rw [List.intercalate_cons_cons, List.intercalate_cons_cons]; rfl
  have group : ∀ l : List String, partsText (grouped l) = partsText l := by
    intro l
    unfold grouped
    split
    · rename_i n d p ps h
      have e : l = (p :: ps).reverse ++ [d, n] := by rw [← List.reverse_reverse l, h]; simp
      rw [e]
      unfold partsText
      rw [String.intercalate_append_of_ne_nil (by simp) (by simp)]
      simp [String.intercalate_cons_cons, String.append_assoc]
    · rfl
  unfold routineParts
  rw [group]
  obtain ⟨w, ws, h1, h2⟩ := split (a.toList.map Char.toLower)
  rw [h1]
  unfold partsText
  rw [String.toList_intercalate, List.map_map, show (String.toList ∘ String.ofList) = id from funext fun _ => String.toList_ofList, List.map_id]
  exact h2

/-- A character that can stand for another one is still there in the parts. -/
theorem hidden_routineParts {a : String} {c : Char} (hc : c ∈ a.toList) (h : Schema.quotedChar c = false) : hidden (routineParts a) = true := by
  have key : ∀ l : List String, ∀ x ∈ partsText l, Schema.quotedChar x = false → hidden l = true := by
    intro l
    induction l with
    | nil => intro x hx; simp [partsText] at hx
    | cons s l ih =>
      intro x hx hq
      unfold hidden
      rw [List.any_cons, Bool.or_eq_true]
      have here (h : x ∈ s.toList) : s.toList.any (!Schema.quotedChar ·) = true := List.any_eq_true.2 ⟨x, h, by rw [hq]; rfl⟩
      by_cases hl : l = []
      · subst hl
        exact .inl (here (by simpa [partsText] using hx))
      · unfold partsText at hx
        rw [String.intercalate_cons_of_ne_nil hl, String.toList_append, String.toList_append, List.mem_append, List.mem_append] at hx
        rcases hx with (hx | hx) | hx
        · exact .inl (here hx)
        · rw [show x = '.' by simpa using hx] at hq
          exact absurd hq (by decide)
        · exact .inr (ih x hx hq)
  exact key _ c.toLower (by rw [partsText_routineParts]; exact List.mem_map_of_mem hc) (Schema.quotedChar_toLower h)

/-- 意味: 書かれた 2 つの名前 `a` と `b` が、同じ関数、手続き、モデルを指しうること。どちらかの名前に別の文字を表す書き方があれば、それが何を表すとしても（`Schema.Denotes`）、また、文を実行するプロジェクトが
何であっても、同じものを指すことがあれば、指しうるとする。 -/
def Meet (a b : String) : Prop :=
  ∃ a' b' p q, Schema.Denotes a.toList a'.toList ∧ Schema.Denotes b.toList b'.toList ∧ resolved p a' = resolved q b'

/-- What a name with an escape denotes is found by looking at what stands before the escape. -/
private theorem hiddenParts_denotes {a a' b p q : String} {before after rest : List Char} {c : Char} (hc : Schema.quotedChar c = false) (ha : a.toList = before ++ c :: after)
    (ha' : a'.toList = before ++ rest) (h : resolved p a' = resolved q b) : hiddenParts (routineParts a) (routineParts b) = true := by
  have fits : Schema.mayStandFor (partsText (routineParts a)) (partsText (routineParts a')) = true := by
    rw [partsText_routineParts, partsText_routineParts, ha, ha']
    exact Schema.mayStandFor_denotes (.hidden before hc after rest)
  unfold hiddenParts
  split
  · rfl
  · rename_i h2
    have e : resolved q b = routineParts b := by
      unfold resolved
      split
      · rename_i h3; exact (h2 _ _ h3).elim
      · rfl
    rw [Bool.or_eq_true]
    rw [e] at h
    unfold resolved at h
    split at h
    · rename_i h3
      rw [h3] at fits
      rw [← h]; exact .inr fits
    · rw [← h]; exact .inl fits

/-- **Two names that can mean the same routine never count as apart.** What an escape stands for is left open: anything can follow what stands before it.

題名: 書かれた 2 つの名前が、別の文字を表す書き方の値と、既定のプロジェクトによっては同じものを指すなら、同じものを指しうると判定される

別の文字を表す書き方の値は、決めていない。その書き方より前は書かれたとおりで、後は何でもよいとする。

変数:
* `a`、`b` — 書かれた名前。例: `p.fn.n\x65t` と `fn.net` -/
theorem mayName_met {a b : String} (h : Meet a b) : mayName a b = true := by
  obtain ⟨a', b', p, q, ha, hb, h⟩ := h
  have inside {x x' : String} (hx : Schema.Denotes x.toList x'.toList) : x' = x ∨ ∃ before c after rest, Schema.quotedChar c = false ∧ x.toList = before ++ c :: after ∧ x'.toList = before ++ rest := by
    generalize e : x.toList = l at hx
    generalize e' : x'.toList = l' at hx
    cases hx with
    | plain _ => exact .inl (String.toList_inj.1 (e'.trans e.symm))
    | hidden before hc after rest => exact .inr ⟨before, _, after, rest, hc, rfl, rfl⟩
  have seen {x : String} {before after : List Char} {c : Char} (hc : Schema.quotedChar c = false) (hx : x.toList = before ++ c :: after) : hidden (routineParts x) = true :=
    hidden_routineParts (by rw [hx]; exact List.mem_append_right _ List.mem_cons_self) hc
  refine mayName_iff.2 ?_
  rcases inside ha with rfl | ⟨s, c, t, r, hc, h1, h2⟩
  · rcases inside hb with rfl | ⟨s, c, t, r, hc, h1, h2⟩
    · exact .inr ⟨p, q, h⟩
    · refine .inl ?_
      unfold hiddenName
      rw [seen hc h1, hiddenParts_denotes hc h1 h2 h.symm]
      cases hidden (routineParts a') <;> rfl
  · refine .inl ?_
    unfold hiddenName
    rw [seen hc h1]
    rcases inside hb with rfl | ⟨s', c', t', r', hc', h1', -⟩
    · rw [hiddenParts_denotes hc h1 h2 h]; simp
    · rw [seen hc' h1']; rfl

example : mayName "p.fn.n\\x65t" "p.fn.net" = true ∧ mayName "fn.net" "p.fn.n\\x65t" = true ∧ mayName "p.fn.n\\x65t" "p.fn.mean" = false ∧
    mayName "p.fn\\x2enet" "p.fn.net" = true ∧ mayName "p.fn.n\\x65t" "count" = false ∧ mayName "example.com\\x3ashop.fn.net" "fn.net" = true := by
  decide +kernel

example : mayName "mart.F" "p.mart.f" = true ∧ mayName "q.mart.f" "p.mart.f" = false ∧ mayName "mart.g" "p.mart.f" = false ∧ mayName "f" "p.mart.f" = false ∧
    mayName "mart.2_load" "example.com:shop.mart.2_load" = true ∧ mayName "com:shop.mart.load" "example.com:shop.mart.load" = false := by
  decide +kernel

end Flowtract.GoogleSql
