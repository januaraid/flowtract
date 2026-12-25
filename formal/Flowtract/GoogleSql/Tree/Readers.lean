import Flowtract.GoogleSql.Core.Groups
import Flowtract.GoogleSql.Tree.Reads

/-!
# Flowtract.GoogleSql.Tree.Readers — which name a statement of a pipeline has for a reading

`Reads` says what it is to give every reading a name of its own. Here this is done to a pipeline with its cases (`Stages.split`): for every statement of
every case there is a `Reader` with the names it reads, through views too, and the new names of some of them. The readers may come from
anywhere; `Readers.ok` is what is checked of them, and all that the theorems use.

A view that a statement reads under a new name gets a copy, behind the view. Copies that say the same have one name. The view itself stays.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Branch refreshOf)

/-- 意味: 文 1 つの読むもの。`stage`、`branch`、`stmt` は、ノード、その場合の番号（作成 0、更新 1、全件更新 2。場合の無いノードでは 0）、文の作るテーブルの名前。
* `reach` — 文が、ビューを通してでも、読む名前
* `names` — そのうち、この文が別の名前で読むものと、その名前 -/
structure Reader where
  stage : String
  branch : Nat
  stmt : String
  reach : List String
  names : List (String × String)
  deriving DecidableEq, Repr

/-- 意味: 文が `m` を読む名前。 -/
def Reader.name (r : Reader) (m : String) : String := (r.names.lookup m).getD m

abbrev Readers := List Reader

namespace Readers

/-- 意味: ノード `n` の場合 `b` の文 `k` の読むもの。 -/
def of (rs : Readers) (n : String) (b : Nat) (k : String) : Option Reader := rs.find? fun r => r.stage == n && r.branch == b && r.stmt == k

/-- 意味: ノード `n` の場合 `b` の文 `k` が `m` を読む名前。 -/
def nameOf (rs : Readers) (n : String) (b : Nat) (k m : String) : String := ((rs.of n b k).map (·.name m)).getD m

/-- 意味: 新しい名前のすべて。もとの名前との組。 -/
def added (rs : Readers) : List (String × String) := rs.flatMap (·.names)

/-- 意味: ビュー `k` の写し。新しい名前と、それを読む文の名前に書き直した問い合わせ。 -/
def copies (rs : Readers) (k : String) (s : Stmt) : List (String × Stmt) :=
  (rs.filterMap (·.names.lookup k)).eraseDups.filterMap fun x => (rs.find? (·.names.lookup k == some x)).map fun r => (x, s.rename r.name)

end Readers

/-- 意味: 文の並びの読む名前を、書き直したもの。 -/
def renameNodes (rs : Readers) (n : String) (b : Nat) (ns : List Node) : List Node :=
  ns.map fun x => ⟨x.name, x.isView, x.stmt.rename (rs.nameOf n b x.name)⟩

/-- 意味: ノード 1 つの処理の、読む名前を書き直したもの。ビューには写しを加える。マテリアライズドビューは、作成と更新の計算と、読まれるビューとに分ける。 -/
def Stage.split (rs : Readers) (n : String) : Stage → Stages
  | .single true s => (n, .single true s) :: (rs.copies n s).map fun v => (v.1, .single true v.2)
  | .single false s => [(n, .single false (s.rename (rs.nameOf n 0 n)))]
  | .cached s => (refreshOf n, .single false (s.saved.rename (rs.nameOf n 0 (refreshOf n)))) :: (n, .single true s) :: (rs.copies n s).map fun v => (v.1, .single true v.2)
  | .script s outs => [(n, .script (renameNodes rs n 0 s) outs)]
  | .update c u r => [(n, .update (renameNodes rs n 0 c) (renameNodes rs n 1 u) (r.map (renameNodes rs n 2)))]

/-- 意味: どの文も、入力を自分の読み取りの名前で読むように書き直したパイプライン。 -/
def Stages.split (rs : Readers) (es : Stages) : Stages := es.flatMap fun x => x.2.split rs x.1

/-! ## What is checked -/

/-- 意味: 場合に応じて選ばれる文の並びの番号。 -/
def Stage.branch (b : Branch) : Stage → Nat
  | .update _ _ r => if b.refresh && r.isSome then 2 else if b.present then 1 else 0
  | _ => 0

/-- 意味: ノードの、テーブルを作る文を、場合の番号ごとに並べたもの。 -/
def Stage.branches (n : String) : Stage → List (Nat × List Node)
  | .single true _ => []
  | .single false s => [(0, [⟨n, false, s⟩])]
  | .cached s => [(0, [⟨refreshOf n, false, s.saved⟩])]
  | .script s _ => [(0, s)]
  | .update c u r => (0, c) :: (1, u) :: r.toList.map (2, ·)

/-- 意味: ほかの文が、読むたびに評価する問い合わせ。 -/
def Stage.query? : Stage → Option Stmt
  | .single true s | .cached s => some s
  | _ => none

/-- 意味: ビューの名前。 -/
def Stages.viewNames (es : Stages) : List String := (es.filter (·.2.query?.isSome)).map (·.1)

/-- 意味: ビューのほかの、パイプラインの使う名前。 -/
def Stages.tabNames (es : Stages) : List String := es.names.filter (!es.viewNames.contains ·)

/-- 意味: 2 つの文が、同じ 1 回の実行にあってよいこと。 -/
def Reader.together (r r' : Reader) : Bool := r.stage != r'.stage || (r.branch == r'.branch && r.stmt != r'.stmt)

/-- 意味: 文 `r` の読むビュー `k` の問い合わせ `s` について、確かめること。読むものは文の読むもので、`k` のほか。`r` がビューを新しい名前で読むなら、その名前の写しは `r` の名前に書き直したもので、
もとの名前で読むなら、書き直すものが無い。 -/
def Readers.viewOk (rs : Readers) (r : Reader) (k : String) (s : Stmt) : Bool :=
  match r.names.lookup k with
  | none => s.scan.only fun m => r.reach.contains m && m != k && r.name m == m
  | some x => match rs.find? (·.names.lookup k == some x) with
    | some r' => s.scan.only fun m => r.reach.contains m && m != k && r'.name m == r.name m
    | none => false

/-- **What is checked of the names.** `outside m`: the content of `m` may differ from statement to statement.

意味: 読み取りの名前について確かめること。
1. パイプラインのノードの名前も、使う名前も重ならず、再帰の作業テーブルの名前ではない。
2. どの場合のどの文にも、その読むものがある。
3. 1 つの文の読む名前は、書き直した後も互いに違う。文の作るテーブルの名前は変えない。新しい名前は、もとからある名前ではない。
4. 新しい名前は、もとの名前を 1 つに決める。
5. ビューの写しは、それを読む文の名前に書き直したものである。
6. 1 回の実行にある 2 つの文は、文ごとに内容が違いうるものを、同じ名前で読まない。 -/
def Readers.ok (rs : Readers) (outside : String → Bool) (es : Stages) : Bool :=
  let tabs := es.tabNames
  let all := es.names
  let added := rs.added
  decide all.Nodup && decide (es.map (·.1)).Nodup && !all.contains Core.workName &&
  (es.all fun e => (e.2.branches e.1).all fun b => b.2.all fun x => !x.isView && tabs.contains x.name &&
    (rs.of e.1 b.1 x.name).any fun r => x.stmt.scan.only r.reach.contains) &&
  (rs.all fun r => r.reach.contains Core.workName && r.name Core.workName == Core.workName && decide (r.reach.map r.name).Nodup &&
    (r.names.all fun x => !tabs.contains x.1 && !all.contains x.2) && r.reach.all fun m => !(added.any (·.2 == m))) &&
  (added.all fun a => added.all fun b => a.2 != b.2 || a.1 == b.1) &&
  (es.all fun e => e.2.query?.all fun s => rs.all fun r => !r.reach.contains e.1 || rs.viewOk r e.1 s) &&
  rs.all fun r => rs.all fun r' => !r.together r' || r.reach.all fun m => !r'.reach.contains m || r.name m != r'.name m || (!outside m && r.name m == m)

/-- 意味: 場合 `p` に、文 `k` の読むもの。 -/
def Stages.readerIn (es : Stages) (rs : Readers) (p : String → Branch) (k : String) : Option Reader :=
  (es.find? fun e => (e.2.nodes e.1 (p e.1)).any fun x => x.name == k && !x.isView).bind fun e => rs.of e.1 (e.2.branch (p e.1)) k

/-- 意味: 場合 `p` に、文 `k` が `m` を読む名前。 -/
def Stages.nameIn (es : Stages) (rs : Readers) (p : String → Branch) (k m : String) : String := ((es.readerIn rs p k).map (·.name m)).getD m

/-- 意味: 場合 `p` に、文 `k` が、ビューを通してでも、`m` を読むこと。 -/
def Stages.readsIn (es : Stages) (rs : Readers) (p : String → Branch) (k m : String) : Bool := (es.readerIn rs p k).any (·.reach.contains m)

/-- 意味: 場合 `p` に実行する文の名前。 -/
def Stages.runs (es : Stages) (p : String → Branch) (k : String) : Prop := ∃ x ∈ es.nodes p, x.isView = false ∧ x.name = k

namespace Readers

variable {rs : Readers} {outside : String → Bool} {es : Stages}

/-- The parts of the check, as the proofs use them. -/
structure Good (rs : Readers) (outside : String → Bool) (es : Stages) : Prop where
  nodup : es.names.Nodup
  keys : (es.map (·.1)).Nodup
  work : Core.workName ∉ es.names
  statement : ∀ e ∈ es, ∀ b ∈ e.2.branches e.1, ∀ x ∈ b.2, x.isView = false ∧ x.name ∈ es.tabNames ∧
    ∃ r, rs.of e.1 b.1 x.name = some r ∧ x.stmt.scan.only r.reach.contains = true
  reader : ∀ r ∈ rs, Core.workName ∈ r.reach ∧ r.name Core.workName = Core.workName ∧ (r.reach.map r.name).Nodup ∧
    (∀ x ∈ r.names, x.1 ∉ es.tabNames ∧ x.2 ∉ es.names) ∧ ∀ m ∈ r.reach, ∀ x ∈ rs.added, x.2 ≠ m
  one : ∀ a ∈ rs.added, ∀ b ∈ rs.added, a.2 = b.2 → a.1 = b.1
  view : ∀ e ∈ es, ∀ s, e.2.query? = some s → ∀ r ∈ rs, e.1 ∈ r.reach → rs.viewOk r e.1 s = true
  apart : ∀ r ∈ rs, ∀ r' ∈ rs, r.together r' = true → ∀ m ∈ r.reach, m ∈ r'.reach → r.name m = r'.name m → outside m = false ∧ r.name m = m

theorem ok_good (h : rs.ok outside es = true) : rs.Good outside es := by
  simp only [ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
    List.contains_eq_mem, decide_eq_false_iff_not, Option.any_eq_true, Option.all_eq_true, List.any_eq_false] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h1'⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨h1, h1', h2, fun e he b hb x hx => ?_, fun r hr => ?_, fun a ha b hb e => (h5 a ha b hb).resolve_left (· e), fun e he s hs r hr hm => ?_, fun r hr r' hr' ht m hm hm' e => ?_⟩
  · obtain ⟨⟨a, b⟩, r, c, d⟩ := h3 e he b hb x hx
    exact ⟨a, b, r, c, by simpa [Function.comp_def] using d⟩
  · obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := h4 r hr
    exact ⟨a, b, c, d, e⟩
  · exact (h6 e he s hs r hr).resolve_left (· hm)
  · rcases h7 r hr r' hr' with h | h
    · rw [ht] at h; cases h
    · rcases h m hm with (h | h) | h
      · exact absurd hm' h
      · exact absurd e h
      · exact h

end Readers

/-! ## The nodes of a case -/

theorem Stage.nodes_branch {n : String} {b : Branch} {st : Stage} {x : Node} (hx : x ∈ st.nodes n b) (hv : x.isView = false) :
    ∃ ns, (st.branch b, ns) ∈ st.branches n ∧ x ∈ ns := by
  cases st with
  | single v s =>
    simp only [Stage.nodes, List.mem_singleton] at hx; subst hx
    cases v with
    | true => cases hv
    | false => exact ⟨_, .head _, .head _⟩
  | cached s =>
    simp only [Stage.nodes, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨_, .head _, .head _⟩
    · cases hv
  | script s outs => exact ⟨s, .head _, hx⟩
  | update c u r =>
    simp only [Stage.nodes] at hx
    simp only [Stage.branch, Stage.branches]
    cases r <;> cases h1 : b.present <;> cases h2 : b.refresh <;> simp_all

/-- Two nodes of a pipeline share no name. -/
theorem Stages.apart_names : ∀ {es : Stages}, es.names.Nodup → ∀ {e e'}, e ∈ es → e' ∈ es → ∀ {m}, m ∈ e.2.names e.1 → m ∈ e'.2.names e'.1 → e = e'
  | [], _, _, _, h, _, _, _, _ => nomatch h
  | x :: es, hn, e, e', h, h', m, hm, hm' => by
    obtain ⟨-, h2, h3⟩ := List.nodup_append.1 (show (x.2.names x.1 ++ Stages.names es).Nodup from hn)
    rcases List.mem_cons.1 h with rfl | a <;> rcases List.mem_cons.1 h' with rfl | b
    · rfl
    · exact absurd rfl (h3 m hm m (List.mem_flatMap.2 ⟨e', b, hm'⟩))
    · exact absurd rfl (h3 m hm' m (List.mem_flatMap.2 ⟨e, a, hm⟩))
    · exact Stages.apart_names h2 a b hm hm'

theorem Stage.nodes_names {n : String} {b : Branch} {st : Stage} {x : Node} (hx : x ∈ st.nodes n b) : x.name ∈ st.names n :=
  Stage.made_names _ _ _ (Stage.nodes_made n b st _ (List.mem_map_of_mem hx))

namespace Readers
section
variable {rs : Readers} {outside : String → Bool} {es : Stages} (hg : rs.Good outside es) (p : String → Branch)
include hg

/-- The reader of a statement is the one of its node and branch. -/
theorem Good.readerIn {e} (he : e ∈ es) {x : Node} (hx : x ∈ e.2.nodes e.1 (p e.1)) (hv : x.isView = false) :
    es.readerIn rs p x.name = rs.of e.1 (e.2.branch (p e.1)) x.name := by
  unfold Stages.readerIn
  have hx' : ((e.2.nodes e.1 (p e.1)).any fun y => y.name == x.name && !y.isView) = true := List.any_eq_true.2 ⟨x, hx, by simp [hv]⟩
  cases hf : es.find? fun e => (e.2.nodes e.1 (p e.1)).any fun y => y.name == x.name && !y.isView with
  | none => exact absurd hx' (List.find?_eq_none.1 hf e he)
  | some e' =>
    obtain ⟨y, hy, h1⟩ := List.any_eq_true.1 (show ((e'.2.nodes e'.1 (p e'.1)).any fun y => y.name == x.name && !y.isView) = true from List.find?_some (p := fun e : String × Stage => (Stage.nodes e.1 (p e.1) e.2).any fun y => y.name == x.name && !y.isView) hf)
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    have : e' = e := Stages.apart_names hg.nodup (List.mem_of_find?_eq_some hf) he (h1.1 ▸ Stage.nodes_names hy) (Stage.nodes_names hx)
    rw [this]; rfl

theorem Good.runs {k : String} (h : es.runs p k) : ∃ r ∈ rs, es.readerIn rs p k = some r ∧ r.stmt = k ∧ ∃ e ∈ es, r.stage = e.1 ∧ r.branch = e.2.branch (p e.1) := by
  obtain ⟨x, hx, hv, rfl⟩ := h
  obtain ⟨e, he, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨ns, hb, hn⟩ := Stage.nodes_branch hx hv
  obtain ⟨-, -, r, hr, -⟩ := hg.statement e he _ hb x hn
  have := List.find?_some hr
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact ⟨r, List.mem_of_find?_eq_some hr, (hg.readerIn p he hx hv).trans hr, this.2, e, he, this.1.1, this.1.2⟩

theorem Good.nameOf {e} (he : e ∈ es) {x : Node} (hx : x ∈ e.2.nodes e.1 (p e.1)) (hv : x.isView = false) :
    rs.nameOf e.1 (e.2.branch (p e.1)) x.name = es.nameIn rs p x.name := by
  funext m; unfold Readers.nameOf Stages.nameIn; rw [hg.readerIn p he hx hv]

theorem Good.segment {e} (he : e ∈ es) : ∀ {ns : List Node}, (∀ x ∈ ns, x ∈ e.2.nodes e.1 (p e.1) ∧ x.isView = false) →
    renameNodes rs e.1 (e.2.branch (p e.1)) ns = splitBy (es.nameIn rs p) rs.copies ns
  | [], _ => rfl
  | ⟨k, v, s⟩ :: ns, h => by
    obtain ⟨h1, h2⟩ := h _ (.head _)
    cases (show v = false from h2)
    rw [splitBy, ← hg.nameOf p he h1 h2, ← Good.segment he fun x hx => h x (.tail _ hx)]
    rfl

/-- 題名: 書き直したパイプラインの、どの場合の文の並びも、もとのその場合の文の並びを書き直したものである -/
theorem Good.split_nodes : (es.split rs).nodes p = splitBy (es.nameIn rs p) rs.copies (es.nodes p) := by
  have copies : ∀ (vs : List (String × Stmt)), Stages.nodes (vs.map fun v => (v.1, Stage.single true v.2)) p = vs.map fun v => ⟨v.1, true, v.2⟩ := by
    intro vs
    induction vs with
    | nil => rfl
    | cons v vs ih => exact congrArg (_ :: ·) ih
  have one : ∀ e ∈ es, Stages.nodes (e.2.split rs e.1) p = splitBy (es.nameIn rs p) rs.copies (e.2.nodes e.1 (p e.1)) := by
    rintro ⟨n, st⟩ he
    have stores : ∀ x ∈ st.nodes n (p n), x.isView = false → True := fun _ _ _ => trivial
    cases st with
    | single v s =>
      cases v with
      | true =>
        show (⟨n, true, s⟩ : Node) :: Stages.nodes ((rs.copies n s).map fun v => (v.1, Stage.single true v.2)) p = _
        rw [copies]; simp only [Stage.nodes, splitBy, List.append_nil]
      | false =>
        have := hg.nameOf p he (x := ⟨n, false, s⟩) (.head _) rfl
        simp only [Stage.nodes, splitBy, ← this]; rfl
    | cached s =>
      have := hg.nameOf p he (x := ⟨refreshOf n, false, s.saved⟩) (.head _) rfl
      show (⟨refreshOf n, false, _⟩ : Node) :: ⟨n, true, s⟩ :: Stages.nodes ((rs.copies n s).map fun v => (v.1, Stage.single true v.2)) p = _
      rw [copies]; simp only [Stage.nodes, splitBy, List.append_nil, ← this]; rfl
    | script s outs =>
      have := hg.segment p he (ns := s) fun x hx => ⟨hx, (hg.statement _ he (0, s) (.head _) x hx).1⟩
      rw [show (Stage.script s outs).nodes n (p n) = s from rfl, ← this]
      exact List.append_nil _
    | update c u r =>
      have h1 := hg.segment p he (ns := (Stage.update c u r).nodes n (p n)) fun x hx => ⟨hx, by
        have h2 := fun b hb => (hg.statement _ he b hb x · |>.1)
        simp only [Stage.nodes] at hx
        simp only [Stage.branches] at h2
        cases r <;> cases h3 : (p n).present <;> cases h4 : (p n).refresh <;> simp_all⟩
      rw [← h1]
      refine (List.append_nil _).trans ?_
      simp only [Stage.nodes, Stage.branch]
      cases r <;> cases (p n).present <;> cases (p n).refresh <;> rfl
  have key : ∀ l : Stages, (∀ e ∈ l, e ∈ es) → (l.split rs).nodes p = splitBy (es.nameIn rs p) rs.copies (l.nodes p) := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons e l ih =>
      intro h
      show Stages.nodes (e.2.split rs e.1 ++ Stages.split rs l) p = splitBy _ _ (e.2.nodes e.1 (p e.1) ++ Stages.nodes l p)
      rw [splitBy_append, ← one e (h _ (.head _)), ← ih fun x hx => h x (.tail _ hx)]
      exact List.flatMap_append
  exact key es fun _ h => h


/-- What a node of a case is: a statement of one of the lists, or the view of a node. -/
theorem Good.node {x : Node} (hx : x ∈ es.nodes p) : ∃ e ∈ es, x ∈ e.2.nodes e.1 (p e.1) ∧ (x.isView = true → x.name = e.1 ∧ e.2.query? = some x.stmt) := by
  obtain ⟨e, he, hx⟩ := List.mem_flatMap.1 hx
  refine ⟨e, he, hx, fun hv => ?_⟩
  obtain ⟨n, st⟩ := e
  have never : ∀ b ∈ st.branches n, x ∉ b.2 := fun b hb hm => by
    have := (hg.statement _ he b hb x hm).1; rw [hv] at this; cases this
  cases st with
  | single v s =>
    simp only [Stage.nodes, List.mem_singleton] at hx; subst hx
    cases (show v = true from hv); exact ⟨rfl, rfl⟩
  | cached s =>
    simp only [Stage.nodes, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · cases hv
    · exact ⟨rfl, rfl⟩
  | script s outs => exact absurd hx (never (0, s) (.head _))
  | update c u r =>
    have h1 := never (0, c) (.head _)
    have h2 := never (1, u) (.tail _ (.head _))
    have h3 : ∀ s, r = some s → x ∉ s := fun s hs => never (2, s) (.tail _ (.tail _ (by subst hs; exact .head _)))
    simp only [Stage.nodes] at hx
    cases r <;> cases h4 : (p n).present <;> cases h5 : (p n).refresh <;> simp_all

omit hg p in
theorem lookup_mem {l : List (String × String)} {m x : String} (h : l.lookup m = some x) : (m, x) ∈ l := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    obtain ⟨k, v⟩ := a
    by_cases e : m = k
    · subst e; simp at h; subst h; exact .head _
    · simp only [List.lookup_cons, beq_eq_false_iff_ne.2 e] at h; exact .tail _ (ih h)

omit hg in
theorem name_cases (r : Reader) (m : String) : (r.names.lookup m = none ∧ r.name m = m) ∨ (m, r.name m) ∈ r.names := by
  unfold Reader.name
  cases h : r.names.lookup m with
  | none => exact .inl ⟨rfl, rfl⟩
  | some x => exact .inr (lookup_mem h)

omit hg p in
theorem added_of {r : Reader} (hr : r ∈ rs) {x : String × String} (h : x ∈ r.names) : x ∈ rs.added := List.mem_flatMap.2 ⟨r, hr, h⟩

omit p in
/-- A new name of a reading decides the name that is read. -/
theorem Good.name_eq {r r' : Reader} (hr : r ∈ rs) (hr' : r' ∈ rs) {m m' : String} (hm : m ∈ r.reach) (hm' : m' ∈ r'.reach) (h : r.name m = r'.name m') : m = m' := by
  rcases name_cases r m with ⟨-, a⟩ | a <;> rcases name_cases r' m' with ⟨-, b⟩ | b
  · rw [a, b] at h; exact h
  · exact absurd (h.symm.trans a) ((hg.reader r hr).2.2.2.2 m hm _ (added_of hr' b))
  · exact absurd (h.trans b) ((hg.reader r' hr').2.2.2.2 m' hm' _ (added_of hr a))
  · exact hg.one _ (added_of hr a) _ (added_of hr' b) h

omit p in
/-- A name of the pipeline is no new name. -/
theorem Good.name_plain {r : Reader} (hr : r ∈ rs) {m k : String} (hk : k ∈ es.names) (h : r.name m = k) : m = k := by
  rcases name_cases r m with ⟨-, a⟩ | a
  · exact a.symm.trans h
  · exact absurd (h ▸ hk) ((hg.reader r hr).2.2.2.1 _ a).2

omit hg p in
theorem nameIn_of {p : String → Branch} {k : String} {r : Reader} (h : es.readerIn rs p k = some r) : es.nameIn rs p k = r.name := by
  funext m; simp [Stages.nameIn, h]

omit hg p in
theorem readsIn_of {p : String → Branch} {k : String} {r : Reader} (h : es.readerIn rs p k = some r) {m : String} : es.readsIn rs p k m = true ↔ m ∈ r.reach := by
  simp [Stages.readsIn, h]

omit hg p in
/-- Two replacements that agree on the names a query reads give the same query. -/
theorem rename_agree {q : String → Bool} {σ ρ : String → String} (h : ∀ m, q m = true → σ m = ρ m) {s : Stmt} (hs : s.scan.only q = true) :
    s.rename σ = s.rename ρ := by
  have : (s.scan.rename σ).rename (id : String → String) = s.scan.rename ρ :=
    Scan.rename_twice (p := q) (fun hd n a is hn => by simp only [Swap.names_scan, Scan.rename, h n hn, id_eq]) s.scan hs
  rw [Scan.rename_id] at this
  simp only [Stmt.rename, this]

omit hg p in
theorem stmt_rename_id (s : Stmt) : s.rename (id : String → String) = s := by simp only [Stmt.rename, Scan.rename_id]

/-- The names of one case, with contents that are the same for a statement and for the reading it has. -/
theorem Good.toNames {T : String → Tables} {T' : Tables} (hT : ∀ n, es.runs p n → ∀ m, es.readsIn rs p n m = true → ∀ r, T n m r ↔ T' (es.nameIn rs p n m) r) :
    Split.Names (es.nameIn rs p) (fun n y => (((es.readerIn rs p n).map (·.reach)).getD []).find? (es.nameIn rs p n · == y) |>.getD y) (es.runs p) (es.readsIn rs p) T T' where
  back n hn m hm := by
    obtain ⟨r, hr, h1, -⟩ := hg.runs p hn
    have hm := (readsIn_of h1).1 hm
    simp only [nameIn_of h1, h1, Option.map_some, Option.getD_some]
    cases hf : r.reach.find? (r.name · == r.name m) with
    | none => exact absurd (List.find?_eq_none.1 hf m hm) (by simp)
    | some m' =>
      have := List.find?_some hf
      exact hg.name_eq hr hr (List.mem_of_find?_eq_some hf) hm (by simpa using this)
  work n hn := by
    obtain ⟨r, hr, h1, -⟩ := hg.runs p hn
    exact ⟨(readsIn_of h1).2 (hg.reader r hr).1, by rw [nameIn_of h1]; exact (hg.reader r hr).2.1⟩
  holds := hT

theorem Good.fine {x : Node} (hx : x ∈ es.nodes p) : Split.Fine (es.nameIn rs p) rs.copies (es.runs p) (es.readsIn rs p) es.tabNames x := by
  obtain ⟨e, he, hxe, hq⟩ := hg.node p hx
  constructor
  · intro hv
    obtain ⟨ns, hb, hn⟩ := Stage.nodes_branch hxe hv
    obtain ⟨-, ht, r, hr, ho⟩ := hg.statement e he _ hb x hn
    have h1 := (hg.readerIn p he hxe hv).trans hr
    refine ⟨⟨x, hx, hv, rfl⟩, ht, ?_, fun n hn m hm => ⟨fun h => ?_, ?_⟩⟩
    · rw [show es.readsIn rs p x.name = r.reach.contains from funext fun m => by simp [Stages.readsIn, h1]]; exact ho
    · obtain ⟨r', hr', h2, -⟩ := hg.runs p hn
      rw [nameIn_of h2] at h
      exact hg.name_plain hr' (List.mem_filter.1 ht).1 h
    · rintro rfl
      obtain ⟨r', hr', h2, -⟩ := hg.runs p hn
      rw [nameIn_of h2]
      rcases name_cases r' x.name with ⟨-, a⟩ | a
      · exact a
      · exact absurd ht ((hg.reader r' hr').2.2.2.1 _ a).1
  · intro hv
    obtain ⟨hk, hs⟩ := hq hv
    have hmem : x.name ∈ es.names := List.mem_flatMap.2 ⟨e, he, Stage.nodes_names hxe⟩
    have hvn : x.name ∈ es.viewNames := hk ▸ List.mem_map_of_mem (List.mem_filter.2 ⟨he, by simp [hs]⟩)
    -- a copy has a new name, under which a statement reads the view
    have copy : ∀ v ∈ rs.copies x.name x.stmt, (x.name, v.1) ∈ rs.added ∧ v.1 ∉ es.names := by
      intro v hv
      obtain ⟨y, hy, h1⟩ := List.mem_filterMap.1 hv
      obtain ⟨r, -, h2⟩ := Option.map_eq_some_iff.1 h1
      obtain ⟨r', hr', h3⟩ := List.mem_filterMap.1 (List.mem_eraseDups.1 hy)
      subst h2
      exact ⟨added_of hr' (lookup_mem h3), ((hg.reader r' hr').2.2.2.1 _ (lookup_mem h3)).2⟩
    refine ⟨fun h => ?_, fun v hv => ⟨fun h => (copy v hv).2 (h ▸ hmem), fun h => (copy v hv).2 (List.mem_filter.1 h).1⟩, ?_, fun n hn => ?_⟩
    · have := (List.mem_filter.1 h).2
      simp [hvn] at this
    · unfold Readers.copies
      have key : ∀ l : List String, (l.filterMap fun y => (rs.find? (·.names.lookup x.name == some y)).map fun r => (y, x.stmt.rename r.name)).map (·.1) |>.Sublist l := by
        intro l
        induction l with
        | nil => exact .slnil
        | cons y l ih =>
          rw [List.filterMap_cons]
          cases rs.find? (·.names.lookup x.name == some y) with
          | none => exact .cons _ ih
          | some r => exact .cons_cons _ ih
      exact (key _).nodup (Core.nodup_eraseDups _ _ (Nat.le_refl _))
    · obtain ⟨r, hr, h1, -⟩ := hg.runs p hn
      rw [nameIn_of h1]
      refine ⟨fun m hm e => ⟨fun h => e (hg.name_plain hr hmem h), fun v hv h => e ?_⟩, fun hm => ?_⟩
      · have hm := (readsIn_of h1).1 hm
        rcases name_cases r m with ⟨-, a⟩ | a
        · exact absurd (h.symm.trans a) ((hg.reader r hr).2.2.2.2 m hm _ (copy v hv).1)
        · exact hg.one _ (added_of hr a) _ (copy v hv).1 h
      · have hm := (readsIn_of h1).1 hm
        have hok := hg.view e he x.stmt hs r hr (hk ▸ hm)
        rw [← hk] at hok
        have hw := (hg.reader r hr).1
        have hne : Core.workName ≠ x.name := fun h => hg.work (h ▸ hmem)
        unfold Readers.viewOk at hok
        split at hok
        · rename_i hl
          refine ⟨⟨_, hok, by simp [hw, hne, (hg.reader r hr).2.1], fun m h => ?_⟩, .inl ⟨by simp [Reader.name, hl], ?_⟩⟩
          · simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, bne_iff_ne] at h
            exact ⟨(readsIn_of h1).2 h.1.1, h.1.2⟩
          · exact (rename_agree (ρ := id) (fun m h => by simpa using (Bool.and_eq_true_iff.1 h).2) hok).trans (stmt_rename_id _)
        · rename_i y hl
          split at hok
          · rename_i r' hf
            have hr' := List.mem_of_find?_eq_some hf
            refine ⟨⟨_, hok, by simp [hw, hne, (hg.reader r hr).2.1, (hg.reader r' hr').2.1], fun m h => ?_⟩, .inr ?_⟩
            · simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, bne_iff_ne] at h
              exact ⟨(readsIn_of h1).2 h.1.1, h.1.2⟩
            · refine List.mem_filterMap.2 ⟨y, List.mem_eraseDups.2 (List.mem_filterMap.2 ⟨r, hr, hl⟩), ?_⟩
              rw [hf, Option.map_some, rename_agree (fun m h => by simpa using (Bool.and_eq_true_iff.1 h).2) hok]
              simp [Reader.name, hl]
          · cases hok

/-- 題名: 読み取りの名前で書き直したパイプラインは、どの場合にも、もとのパイプラインを、文ごとに内容の違ってよい入力の上で実行したものと、同じ結果を許す

変数:
* `T` — 文ごとに、その文の見つける入力の内容
* `T'` — 書き直したパイプラインのデータベース。`hT`: どの読み取りの名前にも、その文の見つける内容を持つ -/
theorem Good.split_same {T : String → Tables} {T' : Tables} {M : String → Meaning}
    (hT : ∀ n, es.runs p n → ∀ m, es.readsIn rs p n m = true → ∀ r, T n m r ↔ T' (es.nameIn rs p n m) r) {target : String} (ht : target ∈ es.tabNames) (r) :
    Pipeline.EvAt T M (es.nodes p) target r ↔ Pipeline.Ev T' M ((es.split rs).nodes p) target r := by
  rw [hg.split_nodes p]
  exact Pipeline.split_same (hg.toNames p hT) (fun _ hx => hg.fine p hx) ht r

/-- 題名: 名前を付けた読み取りは、入力のどんな変わり方も表せる

`H n m` は、文 `n` の見つける、名前 `m` の内容。`outside` でない名前（実行の前の状態など）の内容だけは、どの文にも同じとする。そのとき、読み取りの名前ごとに
その文の見つける内容を持つ 1 つの割り当てがある。どの文の読み取りでもない名前には、好きな内容 `d` を持たせられる。 -/
theorem Good.every_history {α : Type} (H : String → String → α) (d : String → α)
    (hH : ∀ n n', es.runs p n → es.runs p n' → ∀ m, outside m = false → H n m = H n' m) :
    ∃ F : String → α, (∀ n, es.runs p n → ∀ m, es.readsIn rs p n m = true → F (es.nameIn rs p n m) = H n m) ∧
      ∀ y, (∀ n, es.runs p n → ∀ m, es.readsIn rs p n m = true → es.nameIn rs p n m ≠ y) → F y = d y := by
  classical
  refine ⟨fun y => if h : ∃ x : String × String, es.runs p x.1 ∧ es.readsIn rs p x.1 x.2 = true ∧ es.nameIn rs p x.1 x.2 = y then H h.choose.1 h.choose.2 else d y,
    fun n hn m hm => ?_, fun y hy => ?_⟩
  · have he : ∃ x : String × String, es.runs p x.1 ∧ es.readsIn rs p x.1 x.2 = true ∧ es.nameIn rs p x.1 x.2 = es.nameIn rs p n m := ⟨(n, m), hn, hm, rfl⟩
    refine (dite_eq_left he).trans ?_
    obtain ⟨hn', hm', e⟩ := he.choose_spec
    generalize he.choose.1 = n' at hn' hm' e ⊢
    generalize he.choose.2 = m' at hm' e ⊢
    obtain ⟨a, ha, h1, s1, x, hx, t1, b1⟩ := hg.runs p hn
    obtain ⟨b, hb, h2, s2, y, hy, t2, b2⟩ := hg.runs p hn'
    rw [nameIn_of h1, nameIn_of h2] at e
    have hma := (readsIn_of h1).1 hm
    have hmb := (readsIn_of h2).1 hm'
    cases hg.name_eq hb ha hmb hma e
    by_cases hnn : n = n'
    · subst hnn; rfl
    · have ht : a.together b = true := by
        unfold Reader.together
        by_cases hs : a.stage = b.stage
        · have : a.branch = b.branch := by rw [b1, b2, unique_of_nodup hg.keys hx hy (t1.symm.trans (hs.trans t2))]
          simp [this, s1, s2, hnn]
        · simp [hs]
      exact (hH n n' hn hn' m (hg.apart a ha b hb ht m hma hmb e.symm).1).symm
  · refine dite_eq_right ?_
    rintro ⟨x, h1, h2, h3⟩
    exact hy _ h1 _ h2 h3

end
end Readers

end Flowtract.GoogleSql.Tree
