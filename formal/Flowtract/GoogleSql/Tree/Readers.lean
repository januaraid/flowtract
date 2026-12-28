import Flowtract.GoogleSql.Core.Groups
import Flowtract.GoogleSql.Tree.Reads
import Flowtract.GoogleSql.Tree.Script.Nodes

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

/-- 意味: 文の並びの読む名前を、書き直したもの。文を実行するかどうかを決める条件は、そのまま残る（`renameNodes_gates`）。 -/
def renameNodes (rs : Readers) (n : String) (b : Nat) (ns : List Node) : List Node :=
  ns.map fun x => ⟨x.name, x.isView, x.stmt.rename (rs.nameOf n b x.name), x.gate⟩

/-- 題名: 読む名前を書き直しても、どの文も、もとのままの条件の下で実行される。条件の値を持つテーブルの名前も、文の直前の版の名前も変わらない

**Renaming the readings drops and changes no condition.**

変数:
* `rs` — 文ごとの、読むものと新しい名前
* `n`、`b` — ノードと、その場合の番号
* `ns` — 文の並び。例: `IF n > 0 THEN INSERT …` の INSERT と、その前の、条件の計算 -/
theorem renameNodes_gates (rs : Readers) (n : String) (b : Nat) (ns : List Node) :
    (renameNodes rs n b ns).map (fun x => (x.name, x.gate)) = ns.map fun x => (x.name, x.gate) := by
  simp only [renameNodes, List.map_map, Function.comp_def]

/-- 意味: ノード 1 つの処理の、読む名前を書き直したもの。ビューには写しを加える。マテリアライズドビューは、作成と更新の計算と、読まれるビューとに分ける。 -/
def Stage.split (rs : Readers) (n : String) : Stage → Stages
  | .single true s => (n, .single true s) :: (rs.copies n s).map fun v => (v.1, .single true v.2)
  | .single false s => [(n, .single false (s.rename (rs.nameOf n 0 n)))]
  | .cached s => (refreshOf n, .single false (s.saved.rename (rs.nameOf n 0 (refreshOf n)))) :: (n, .single true s) :: (rs.copies n s).map fun v => (v.1, .single true v.2)
  | .script s outs => [(n, .script (renameNodes rs n 0 s) outs)]
  | .update c u r w => [(n, .update (renameNodes rs n 0 c) (renameNodes rs n 1 u) (r.map (renameNodes rs n 2)) (w.map (renameNodes rs n 3)))]

/-- 意味: どの文も、入力を自分の読み取りの名前で読むように書き直したパイプライン。 -/
def Stages.split (rs : Readers) (es : Stages) : Stages := es.flatMap fun x => x.2.split rs x.1

/-! ## What is checked -/

/-- 意味: 場合に応じて選ばれる文の並びの番号。 -/
def Stage.branch (b : Branch) : Stage → Nat
  | .update _ _ r w => if b.refresh && r.isSome then (if b.present && w.isSome then 3 else 2) else if b.present then 1 else 0
  | _ => 0

/-- 意味: ノードの、テーブルを作る文を、場合の番号ごとに並べたもの。 -/
def Stage.branches (n : String) : Stage → List (Nat × List Node)
  | .single true _ => []
  | .single false s => [(0, [⟨n, false, s, none⟩])]
  | .cached s => [(0, [⟨refreshOf n, false, s.saved, none⟩])]
  | .script s _ => [(0, s)]
  | .update c u r w => (0, c) :: (1, u) :: (r.toList.map (2, ·) ++ w.toList.map (3, ·))

/-- 意味: ほかの文が、読むたびに評価する問い合わせ。 -/
def Stage.query? : Stage → Option Stmt
  | .single true s | .cached s => some s
  | _ => none

/-- 意味: ビューの名前。 -/
def Stages.viewNames (es : Stages) : List String := (es.filter (·.2.query?.isSome)).map (·.1)

/-- 意味: ビューのほかの、パイプラインの使う名前。 -/
def Stages.tabNames (es : Stages) : List String := es.names.filter (!es.viewNames.contains ·)

/-- 意味: 2 つの問い合わせが、同じ 1 回の実行にあってよい、違う SQL の文のものであること。 -/
def Reader.together (r r' : Reader) : Bool := r.stage != r'.stage || (r.branch == r'.branch && statementOf r.stmt != statementOf r'.stmt)

/-- 意味: 2 つの問い合わせが、1 つの SQL の文のものであること。1 つの文は、1 つの時点の内容を読む。 -/
def Reader.joined (r r' : Reader) : Bool := r.stage == r'.stage && r.branch == r'.branch && statementOf r.stmt == statementOf r'.stmt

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
2. どの場合のどの文にも、その読むものがある。文の条件が読むもの、つまり条件の値と、文の直前の版も、その 1 つで、書き直さない。
3. 1 つの文の読む名前は、書き直した後も互いに違う。文の作るテーブルの名前は変えない。新しい名前は、もとからある名前ではない。
4. 新しい名前は、もとの名前を 1 つに決める。
5. ビューの写しは、それを読む文の名前に書き直したものである。
6. 1 回の実行にある 2 つの文は、文ごとに内容が違いうるものを、同じ名前で読まない。
7. どれかの文が別の名前で読むものを、もとの名前で読む文は無い。だから、もとの名前は、どの読み取りの名前でもない。
8. 1 つの SQL の文がいくつかの問い合わせになっていれば、どれも、同じものを同じ名前で読む。 -/
def Readers.ok (rs : Readers) (outside : String → Bool) (es : Stages) : Bool :=
  let tabs := es.tabNames
  let all := es.names
  let added := rs.added
  let olds := (added.map (·.1)).eraseDups
  decide all.Nodup && decide (es.map (·.1)).Nodup && !all.contains Core.workName &&
  (es.all fun e => (e.2.branches e.1).all fun b => b.2.all fun x => !x.isView && tabs.contains x.name &&
    (rs.of e.1 b.1 x.name).any fun r => x.stmt.scan.only r.reach.contains && x.gate.all fun g => g.reads.all fun m => r.reach.contains m && r.name m == m) &&
  (rs.all fun r => r.reach.contains Core.workName && r.name Core.workName == Core.workName && decide (r.reach.map r.name).Nodup &&
    (r.names.all fun x => !tabs.contains x.1 && !all.contains x.2) && r.reach.all fun m => !(added.any (·.2 == m))) &&
  (added.all fun a => added.all fun b => a.2 != b.2 || a.1 == b.1) &&
  (es.all fun e => e.2.query?.all fun s => rs.all fun r => !r.reach.contains e.1 || rs.viewOk r e.1 s) &&
  (rs.all fun r => rs.all fun r' => !r.together r' || r.reach.all fun m => !r'.reach.contains m || r.name m != r'.name m || (!outside m && r.name m == m)) &&
  (rs.all fun r => olds.all fun m => !r.reach.contains m || r.name m != m) &&
  rs.all fun r => rs.all fun r' => !r.joined r' || r.reach.all fun m => !r'.reach.contains m || r.name m == r'.name m

/-- 意味: 場合 `p` に、文 `k` の読むもの。 -/
def Stages.readerIn (es : Stages) (rs : Readers) (p : String → Branch) (k : String) : Option Reader :=
  (es.find? fun e => (e.2.nodes e.1 (p e.1)).any fun x => x.name == k && !x.isView).bind fun e => rs.of e.1 (e.2.branch (p e.1)) k

/-- 意味: 場合 `p` に、文 `k` が `m` を読む名前。 -/
def Stages.nameIn (es : Stages) (rs : Readers) (p : String → Branch) (k m : String) : String := ((es.readerIn rs p k).map (·.name m)).getD m

/-- 意味: 場合 `p` に、文 `k` が、ビューを通してでも、`m` を読むこと。 -/
def Stages.readsIn (es : Stages) (rs : Readers) (p : String → Branch) (k m : String) : Bool := (es.readerIn rs p k).any (·.reach.contains m)

/-- 意味: 場合 `p` に実行する問い合わせ `k` と `k'` が、1 つの SQL の文のものであること。落とす行の上の計算は、行を変える文と 1 つの文である（`Script.numbers`）。 -/
def Stages.sameStatement (es : Stages) (p : String → Branch) (k k' : String) : Prop :=
  ∃ e ∈ es, (∃ x ∈ e.2.nodes e.1 (p e.1), x.isView = false ∧ x.name = k) ∧ (∃ y ∈ e.2.nodes e.1 (p e.1), y.isView = false ∧ y.name = k') ∧ statementOf k = statementOf k'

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
    ∃ r, rs.of e.1 b.1 x.name = some r ∧ x.stmt.scan.only r.reach.contains = true ∧ ∀ g, x.gate = some g → ∀ m ∈ g.reads, m ∈ r.reach ∧ r.name m = m
  reader : ∀ r ∈ rs, Core.workName ∈ r.reach ∧ r.name Core.workName = Core.workName ∧ (r.reach.map r.name).Nodup ∧
    (∀ x ∈ r.names, x.1 ∉ es.tabNames ∧ x.2 ∉ es.names) ∧ ∀ m ∈ r.reach, ∀ x ∈ rs.added, x.2 ≠ m
  one : ∀ a ∈ rs.added, ∀ b ∈ rs.added, a.2 = b.2 → a.1 = b.1
  view : ∀ e ∈ es, ∀ s, e.2.query? = some s → ∀ r ∈ rs, e.1 ∈ r.reach → rs.viewOk r e.1 s = true
  apart : ∀ r ∈ rs, ∀ r' ∈ rs, r.together r' = true → ∀ m ∈ r.reach, m ∈ r'.reach → r.name m = r'.name m → outside m = false ∧ r.name m = m
  plain : ∀ r ∈ rs, ∀ a ∈ rs.added, a.1 ∈ r.reach → r.name a.1 ≠ a.1
  joined : ∀ r ∈ rs, ∀ r' ∈ rs, r.joined r' = true → ∀ m ∈ r.reach, m ∈ r'.reach → r.name m = r'.name m

theorem ok_good (h : rs.ok outside es = true) : rs.Good outside es := by
  simp only [ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
    List.contains_eq_mem, decide_eq_false_iff_not, Option.any_eq_true, Option.all_eq_true, List.any_eq_false] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h1'⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  refine ⟨h1, h1', h2, fun e he b hb x hx => ?_, fun r hr => ?_, fun a ha b hb e => (h5 a ha b hb).resolve_left (· e), fun e he s hs r hr hm => ?_, fun r hr r' hr' ht m hm hm' e => ?_,
    fun r hr a ha hm => (h8 r hr _ (List.mem_eraseDups.2 (List.mem_map_of_mem ha))).resolve_left (· hm),
    fun r hr r' hr' hj m hm hm' => (((h9 r hr r' hr').resolve_left fun h => by rw [hj] at h; cases h) m hm).resolve_left (· hm')⟩
  · obtain ⟨⟨a, b⟩, r, c, d, g⟩ := h3 e he b hb x hx
    exact ⟨a, b, r, c, by simpa [Function.comp_def] using d, g⟩
  · obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := h4 r hr
    exact ⟨a, b, c, d, e⟩
  · exact (h6 e he s hs r hr).resolve_left (· hm)
  · rcases h7 r hr r' hr' with h | h
    · rw [ht] at h; cases h
    · rcases h m hm with (h | h) | h
      · exact absurd hm' h
      · exact absurd e h
      · exact h

/-- 題名: 検査を通った名前の書き直しでは、条件の付いた文は、条件の値も、文の直前の版も、もとの名前のままで読む。別の読み取りの名前になることは無い

**The flag and the version before are never renamed.** With `renameNodes_gates` the renamed statement runs under the same condition and reads for it what it
read before.

変数:
* `rs` — 文ごとの、読むものと新しい名前
* `outside` — 文ごとに内容が違いうるもの
* `es` — パイプライン
* `e`、`b` — ノードと、その場合の 1 つ
* `x` — 条件の付いた文
* `g` — その条件
* `m` — 条件のために読むもの。条件の値のテーブルか、文の直前の版 -/
theorem ok_gate (h : rs.ok outside es = true) {e : String × Stage} (he : e ∈ es) {b : Nat × List Node} (hb : b ∈ e.2.branches e.1) {x : Node} (hx : x ∈ b.2)
    {g : Core.Gate} (hg : x.gate = some g) {m : String} (hm : m ∈ g.reads) : rs.nameOf e.1 b.1 x.name m = m := by
  obtain ⟨-, -, r, hr, -, h1⟩ := (ok_good h).statement e he b hb x hx
  unfold nameOf
  rw [hr]
  exact (h1 g hg m hm).2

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
  | update c u r w =>
    simp only [Stage.nodes] at hx
    simp only [Stage.branch, Stage.branches]
    cases r <;> cases w <;> cases h1 : b.present <;> cases h2 : b.refresh <;> simp_all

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
  | ⟨k, v, s, g⟩ :: ns, h => by
    obtain ⟨h1, h2⟩ := h _ (.head _)
    cases (show v = false from h2)
    rw [splitBy, ← hg.nameOf p he h1 h2, ← Good.segment he fun x hx => h x (.tail _ hx)]
    rfl

/-- 題名: 書き直したパイプラインの、どの場合の文の並びも、もとのその場合の文の並びを書き直したものである -/
theorem Good.split_nodes : (es.split rs).nodes p = splitBy (es.nameIn rs p) rs.copies (es.nodes p) := by
  have copies : ∀ (vs : List (String × Stmt)), Stages.nodes (vs.map fun v => (v.1, Stage.single true v.2)) p = vs.map fun v => ⟨v.1, true, v.2, none⟩ := by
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
        show (⟨n, true, s, none⟩ : Node) :: Stages.nodes ((rs.copies n s).map fun v => (v.1, Stage.single true v.2)) p = _
        rw [copies]; simp only [Stage.nodes, splitBy, List.append_nil]
      | false =>
        have := hg.nameOf p he (x := ⟨n, false, s, none⟩) (.head _) rfl
        simp only [Stage.nodes, splitBy, ← this]; rfl
    | cached s =>
      have := hg.nameOf p he (x := ⟨refreshOf n, false, s.saved, none⟩) (.head _) rfl
      show (⟨refreshOf n, false, _, none⟩ : Node) :: ⟨n, true, s, none⟩ :: Stages.nodes ((rs.copies n s).map fun v => (v.1, Stage.single true v.2)) p = _
      rw [copies]; simp only [Stage.nodes, splitBy, List.append_nil, ← this]; rfl
    | script s outs =>
      have := hg.segment p he (ns := s) fun x hx => ⟨hx, (hg.statement _ he (0, s) (.head _) x hx).1⟩
      rw [show (Stage.script s outs).nodes n (p n) = s from rfl, ← this]
      exact List.append_nil _
    | update c u r w =>
      have h1 := hg.segment p he (ns := (Stage.update c u r w).nodes n (p n)) fun x hx => ⟨hx, by
        have h2 := fun b hb => (hg.statement _ he b hb x · |>.1)
        simp only [Stage.nodes] at hx
        simp only [Stage.branches] at h2
        cases r <;> cases w <;> cases h3 : (p n).present <;> cases h4 : (p n).refresh <;> simp_all⟩
      rw [← h1]
      refine (List.append_nil _).trans ?_
      simp only [Stage.nodes, Stage.branch]
      cases r <;> cases w <;> cases (p n).present <;> cases (p n).refresh <;> rfl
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
theorem Good.node {x : Node} (hx : x ∈ es.nodes p) : ∃ e ∈ es, x ∈ e.2.nodes e.1 (p e.1) ∧ (x.isView = true → x.name = e.1 ∧ e.2.query? = some x.stmt ∧ x.gate = none) := by
  obtain ⟨e, he, hx⟩ := List.mem_flatMap.1 hx
  refine ⟨e, he, hx, fun hv => ?_⟩
  obtain ⟨n, st⟩ := e
  have never : ∀ b ∈ st.branches n, x ∉ b.2 := fun b hb hm => by
    have := (hg.statement _ he b hb x hm).1; rw [hv] at this; cases this
  cases st with
  | single v s =>
    simp only [Stage.nodes, List.mem_singleton] at hx; subst hx
    cases (show v = true from hv); exact ⟨rfl, rfl, rfl⟩
  | cached s =>
    simp only [Stage.nodes, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · cases hv
    · exact ⟨rfl, rfl, rfl⟩
  | script s outs => exact absurd hx (never (0, s) (.head _))
  | update c u r w =>
    have h1 := never (0, c) (.head _)
    have h2 := never (1, u) (.tail _ (.head _))
    have h3 : ∀ s, r = some s → x ∉ s := fun s hs => never (2, s) (.tail _ (.tail _ (by subst hs; exact .head _)))
    have h3' : ∀ s, w = some s → x ∉ s := fun s hs => never (3, s) (.tail _ (.tail _ (List.mem_append_right _ (by subst hs; exact .head _))))
    simp only [Stage.nodes] at hx
    cases r <;> cases w <;> cases h4 : (p n).present <;> cases h5 : (p n).refresh <;> simp_all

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
    Scan.rename_twice (p := q) (τ := .names id) (ρ := .names ρ) (fun hd n a is hn => by simp only [Swap.names_scan, Scan.rename, h n hn, id_eq]) (Swap.names_over σ) (Swap.names_lone σ) rfl rfl s.scan hs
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
    obtain ⟨-, ht, r, hr, ho, -⟩ := hg.statement e he _ hb x hn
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
  · intro g hx'
    have hv : x.isView = false := by
      cases hv : x.isView with
      | false => rfl
      | true => rw [(hq hv).2.2] at hx'; cases hx'
    obtain ⟨ns, hb, hn⟩ := Stage.nodes_branch hxe hv
    obtain ⟨-, -, r, hr, -, hk⟩ := hg.statement e he _ hb x hn
    have h1 := (hg.readerIn p he hxe hv).trans hr
    exact ⟨hv, fun m hm => ⟨(readsIn_of h1).2 (hk g hx' m hm).1, by rw [nameIn_of h1]; exact (hk g hx' m hm).2⟩⟩
  · intro hv
    obtain ⟨hk, hs, -⟩ := hq hv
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

omit hg in
theorem same_runs {k k' : String} (h : es.sameStatement p k k') : es.runs p k ∧ es.runs p k' := by
  obtain ⟨e, he, ⟨x, hx, h1, h2⟩, ⟨y, hy, h3, h4⟩, -⟩ := h
  exact ⟨⟨x, List.mem_flatMap.2 ⟨e, he, hx⟩, h1, h2⟩, ⟨y, List.mem_flatMap.2 ⟨e, he, hy⟩, h3, h4⟩⟩

omit hg in
theorem same_symm {k k' : String} (h : es.sameStatement p k k') : es.sameStatement p k' k :=
  let ⟨e, he, h1, h2, h3⟩ := h; ⟨e, he, h2, h1, h3.symm⟩

theorem Good.same_trans {k k' k'' : String} (h : es.sameStatement p k k') (h' : es.sameStatement p k' k'') : es.sameStatement p k k'' := by
  obtain ⟨e, he, h1, ⟨y, hy, -, rfl⟩, h2⟩ := h
  obtain ⟨e', he', ⟨z, hz, -, h4⟩, h5, h3⟩ := h'
  cases Stages.apart_names hg.nodup he he' (Stage.nodes_names hy) (h4 ▸ Stage.nodes_names hz)
  exact ⟨e, he, h1, h5, h2.trans h3⟩

omit hg in
theorem same_refl {k : String} (h : es.runs p k) : es.sameStatement p k k := by
  obtain ⟨x, hx, h1, h2⟩ := h
  obtain ⟨e, he, hx⟩ := List.mem_flatMap.1 hx
  exact ⟨e, he, ⟨x, hx, h1, h2⟩, ⟨x, hx, h1, h2⟩, rfl⟩

/-- 題名: 1 つの SQL の文がいくつかの問い合わせになっていても、どれも、同じものを同じ名前で読む -/
theorem Good.same_name {k k' m : String} (h : es.sameStatement p k k') (hm : es.readsIn rs p k m = true) (hm' : es.readsIn rs p k' m = true) :
    es.nameIn rs p k m = es.nameIn rs p k' m := by
  obtain ⟨a, ha, h1, s1, x, hx, t1, b1⟩ := hg.runs p (same_runs p h).1
  obtain ⟨b, hb, h2, s2, y, hy, t2, b2⟩ := hg.runs p (same_runs p h).2
  obtain ⟨e, he, ⟨u, hu, hv, eu⟩, ⟨w, hw, hv', ew⟩, hs⟩ := h
  have r1 := eu ▸ hg.readerIn p he hu hv
  have r2 := ew ▸ hg.readerIn p he hw hv'
  rw [h1] at r1; rw [h2] at r2
  have f1 := List.find?_some r1.symm
  have f2 := List.find?_some r2.symm
  simp only [Bool.and_eq_true, beq_iff_eq] at f1 f2
  rw [nameIn_of h1, nameIn_of h2]
  exact hg.joined a ha b hb (by simp [Reader.joined, f1.1.1, f1.1.2, f2.1.1, f2.1.2, s1, s2, hs]) m ((readsIn_of h1).1 hm) ((readsIn_of h2).1 hm')

/-- 題名: 名前を付けた読み取りは、入力のどんな変わり方も表せる

`H n m` は、文 `n` の見つける、名前 `m` の内容。`outside` でない名前（実行の前の状態など）の内容だけは、どの文にも同じとする。そのとき、読み取りの名前ごとに
その文の見つける内容を持つ 1 つの割り当てがある。1 つの SQL の文から来る問い合わせどうしは、同じ内容を見つけるものとする（`hS`）。どの文の読み取りでもない名前には、好きな内容 `d` を持たせられる。 -/
theorem Good.every_history {α : Type} (H : String → String → α) (d : String → α)
    (hH : ∀ n n', es.runs p n → es.runs p n' → ∀ m, outside m = false → H n m = H n' m) (hS : ∀ n n', es.sameStatement p n n' → H n = H n') :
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
    by_cases hnn : es.sameStatement p n n'
    · rw [hS n n' hnn]
    · have ht : a.together b = true := by
        unfold Reader.together
        by_cases hs : a.stage = b.stage
        · have : a.branch = b.branch := by rw [b1, b2, unique_of_nodup hg.keys hx hy (t1.symm.trans (hs.trans t2))]
          have hd : statementOf n ≠ statementOf n' := by
            intro hd
            cases unique_of_nodup hg.keys hx hy (t1.symm.trans (hs.trans t2))
            obtain ⟨u, hu, hv, eu⟩ := hn
            obtain ⟨w, hw, hv', ew⟩ := hn'
            obtain ⟨e1, he1, hu⟩ := List.mem_flatMap.1 hu
            obtain ⟨e2, he2, hw⟩ := List.mem_flatMap.1 hw
            have k1 := List.find?_some ((eu ▸ hg.readerIn p he1 hu hv).symm.trans h1)
            have k2 := List.find?_some ((ew ▸ hg.readerIn p he2 hw hv').symm.trans h2)
            simp only [Bool.and_eq_true, beq_iff_eq] at k1 k2
            cases unique_of_nodup hg.keys he1 hx (k1.1.1.symm.trans t1)
            cases unique_of_nodup hg.keys he2 hx (k2.1.1.symm.trans t2)
            exact hnn ⟨_, hx, ⟨u, hu, hv, eu⟩, ⟨w, hw, hv', ew⟩, hd⟩
          simp [this, s1, s2, hd]
        · simp [hs]
      exact (hH n n' hn hn' m (hg.apart a ha b hb ht m hma hmb e.symm).1).symm
  · refine dite_eq_right ?_
    rintro ⟨x, h1, h2, h3⟩
    exact hy _ h1 _ h2 h3

omit hg p in
theorem nameIn_cases (p : String → Branch) (k m : String) : es.nameIn rs p k m = m ∨ (m, es.nameIn rs p k m) ∈ rs.added := by
  unfold Stages.nameIn Stages.readerIn
  cases hf : (es.find? fun e => (e.2.nodes e.1 (p e.1)).any fun x => x.name == k && !x.isView).bind fun e => rs.of e.1 (e.2.branch (p e.1)) k with
  | none => exact .inl rfl
  | some r =>
    obtain ⟨e, -, h1⟩ := Option.bind_eq_some_iff.1 hf
    exact (name_cases r m).imp (·.2) (added_of (List.mem_of_find?_eq_some h1))

omit hg p in
theorem nameIn_none (h : rs.added = []) (p : String → Branch) (n : String) : es.nameIn rs p n = id := by
  funext m
  unfold Stages.nameIn Stages.readerIn
  cases hf : (es.find? fun e => (e.2.nodes e.1 (p e.1)).any fun x => x.name == n && !x.isView).bind fun e => rs.of e.1 (e.2.branch (p e.1)) n with
  | none => rfl
  | some r =>
    obtain ⟨e, -, h1⟩ := Option.bind_eq_some_iff.1 hf
    have : r.names = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by
      have := added_of (List.mem_of_find?_eq_some h1) hx; rw [h] at this; cases this
    simp [Reader.name, this]

omit hg p in
theorem copies_none (h : rs.added = []) (k : String) (s : Stmt) : rs.copies k s = [] := by
  have : rs.filterMap (·.names.lookup k) = [] := List.filterMap_eq_nil_iff.2 fun r hr => by
    cases hl : r.names.lookup k with
    | none => rfl
    | some x => have := added_of hr (lookup_mem hl); rw [h] at this; cases this
  unfold Readers.copies; rw [this]; rfl

omit hg in
/-- Without a new name nothing is written anew. -/
theorem splitBy_none (h : rs.added = []) : ∀ ns : List Node, splitBy (es.nameIn rs p) rs.copies ns = ns
  | [] => rfl
  | ⟨n, true, s, g⟩ :: ns => by rw [splitBy, copies_none h, splitBy_none h ns]; rfl
  | ⟨n, false, s, g⟩ :: ns => by rw [splitBy, nameIn_none h, stmt_rename_id, splitBy_none h ns]

omit hg p in
/-- The names of the readings leave the tables with a state as they are. -/
theorem split_final (es : Stages) (rs : Readers) (n : String) : (es.split rs).final n = es.final n := by
  have one : ∀ (k : String) (st : Stage), (Stages.stateNames (st.split rs k)) = Stages.stateNames [(k, st)] := by
    intro k st
    have copies : ∀ vs : List (String × Stmt), Stages.stateNames (vs.map fun v => (v.1, Stage.single true v.2)) = [] := by
      intro vs; induction vs with
      | nil => rfl
      | cons v vs ih => exact ih
    cases st with
    | single v s => cases v with
      | true => exact copies _
      | false => rfl
    | cached s => exact copies _
    | script => rfl
    | update => rfl
  have : (es.split rs).stateNames = es.stateNames := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      have h1 : Stages.stateNames (Stages.split rs (e :: es)) = Stages.stateNames (e.2.split rs e.1) ++ Stages.stateNames (Stages.split rs es) := by
        unfold Stages.stateNames Stages.split; simp only [List.flatMap_cons, List.filter_append, List.map_append]
      have h2 : Stages.stateNames (e :: es) = Stages.stateNames [e] ++ Stages.stateNames es := by
        unfold Stages.stateNames; rw [show e :: es = [e] ++ es from rfl, List.filter_append, List.map_append]
      rw [h1, h2, one, ih]
  unfold Stages.final; rw [this]

/-- A new name of a reading in a case is the name of the input it is a reading of. -/
theorem Good.reading_of {n m y t : String} (hn : es.runs p n) (hm : es.readsIn rs p n m = true) (h : es.nameIn rs p n m = y) (ht : (t, y) ∈ rs.added) : m = t := by
  obtain ⟨r, hr, h1, -⟩ := hg.runs p hn
  rw [nameIn_of h1] at h
  rcases name_cases r m with ⟨-, a⟩ | a
  · exact absurd (h.symm.trans a) ((hg.reader r hr).2.2.2.2 m ((readsIn_of h1).1 hm) _ ht)
  · exact hg.one _ (added_of hr a) _ ht h

/-- A name that is no new one is read as the input of this name. -/
theorem Good.reading_plain {n m y : String} (hn : es.runs p n) (h : es.nameIn rs p n m = y) (hy : ∀ x ∈ rs.added, x.2 ≠ y) : m = y := by
  obtain ⟨r, hr, h1, -⟩ := hg.runs p hn
  rw [nameIn_of h1] at h
  rcases name_cases r m with ⟨-, a⟩ | a
  · exact a.symm.trans h
  · exact absurd h (hy _ (added_of hr a))

end
end Readers

/-! ## The reader of the target

A target that is a view is evaluated by whoever reads it after the run, on the inputs this reader finds. So the reader counts as one more
statement, and its readings have names like those of every other. In the pipeline of the goals the query of the target is written with these names
(`Stages.splitFor`). -/

/-- 意味: 対象を読む文の名前。パイプラインの、どの名前でもない。 -/
def readerName : String := "@reader"

/-- 意味: 対象がビューなら、その問い合わせ。対象は、最後のノードである。 -/
def Stages.viewed? (es : Stages) (target : String) : Option Stmt := match es.getLast? with
  | some (n, st) => if n = target then st.query? else none
  | none => none

/-- 意味: 対象がビューなら、パイプラインの後に、対象を読む文を加えたもの。 -/
def Stages.withReader (es : Stages) (target : String) : Stages := match es.viewed? target with
  | some s => es ++ [(readerName, .single false s.read)]
  | none => es

/-- 意味: 対象の内容が、読み取りの名前で変わらないこと。対象が文の作るテーブルであるか、対象が自分を読まないビューで、写しが無い。 -/
def Stages.settled (es : Stages) (rs : Readers) (target : String) : Bool := match es.viewed? target with
  | some s => s.scan.only (· != target) && target != Core.workName && target != readerName && rs.all (fun r => (r.names.lookup target).isNone) && es.final target == target
  | none => es.tabNames.contains (es.final target) && !es.names.contains readerName

/-- 意味: 対象を読む文が、`m` を読む名前。対象がビューでなければ、`m` のまま。 -/
def Stages.readerNames (es : Stages) (rs : Readers) (target : String) : String → String :=
  if (es.viewed? target).isSome then rs.nameOf readerName 0 readerName else id

/-- 意味: ビューの問い合わせの読む名前を、`σ` で書き直したもの。 -/
def Stage.readAs (σ : String → String) : Stage → Stage
  | .single true s => .single true (s.rename σ)
  | st => st

/-- 意味: `Stage.split` の後、ノードが対象なら、そのビューを、対象を読む文の名前 `σ` で書き直したもの。 -/
def Stage.splitFor (rs : Readers) (σ : String → String) (target n : String) (st : Stage) : Stages :=
  if n = target then (st.split rs n).map fun e => (e.1, e.2.readAs σ) else st.split rs n

/-- 意味: どの文も、対象を読む文も、入力を自分の読み取りの名前で読むように書き直したパイプライン。 -/
def Stages.splitFor (es : Stages) (rs : Readers) (target : String) : Stages :=
  es.flatMap fun x => x.2.splitFor rs (es.readerNames rs target) target x.1

/-- 意味: 文の名前 `k` の、もとのパイプラインでの読み手。対象を読む文なら、対象の名前。 -/
def finder (target k : String) : String := if k = readerName then target else k

section
variable {T T1 : String → Tables} {M M1 : String → Meaning} {n w : String} {s s0 : Stmt}

theorem Split.endsAt_nil {its : List (String × Item)} {target r} : Split.EndsAt T M target its [] r ↔ Content (T target) (M target) its target r := by
  constructor
  · rintro (⟨out, h, hc⟩ | ⟨e, rfl, h⟩) <;> cases h
    exact hc
  · exact fun h => .inl ⟨_, .nil, h⟩

theorem Split.endsAt_last (h1 : T1 w = T n) (h2 : M1 w = M n) (hT : ∀ k, k ≠ w → T1 k = T k ∧ M1 k = M k) (hs : s.scan.only (· != n) = true) (hw : Core.workName ≠ n) :
    ∀ {pre : List Node}, (∀ x ∈ pre, x.isView = false → x.name ≠ w) → ∀ {its : List (String × Item)} {r},
      Split.EndsAt T M n its (pre ++ [⟨n, true, s, none⟩]) r ↔ Split.EndsAt T1 M1 w its (pre ++ [⟨n, true, s0, none⟩, ⟨w, false, s.read, none⟩]) r
  | [], _, its, r => by
    have hv : ∀ res, Written (T1 w) (M1 w) ((n, .view s0) :: its) s.read res ↔ Written (T n) (M n) its s.read res := by
      intro res
      unfold Written; rw [h1, h2]
      refine exists_congr fun a => and_congr_left fun _ => ?_
      have := Stmt.ev_rename (M := M n) (τ := id) (σ := id) (p := (· != n)) (s := s.read) (res := a) (T := seen (T n) (M n) ((n, .view s0) :: its)) (T' := seen (T n) (M n) its)
        ⟨fun m hm r => Split.seen_ne (by simpa using hm), by simpa using hw, rfl⟩ (fun _ _ => rfl) hs
      rwa [Readers.stmt_rename_id] at this
    rw [List.nil_append, List.nil_append, Split.endsAt_view, Split.endsAt_nil, Split.endsAt_view, Split.endsAt_table]
    have hc : ∀ {rows : List (List Value)}, Split.EndsAt T1 M1 w ((w, .table rows) :: (n, .view s0) :: its) [] r ↔ r = .ok rows := by
      intro rows; rw [Split.endsAt_nil]; unfold Content; simp only [↓reduceIte]
    conv => lhs; unfold Content
    simp only [↓reduceIte, hc, Ran, hv]
    constructor
    · intro h
      cases r with
      | ok rows => exact .inl ⟨rows, h, rfl⟩
      | error e => exact .inr ⟨e, rfl, h⟩
    · rintro (⟨rows, h, rfl⟩ | ⟨e, rfl, h⟩) <;> exact h
  | ⟨k, true, q, some g⟩ :: pre, hp, its, r => by
    constructor <;> rintro (⟨out, h, hc⟩ | ⟨e, rfl, h⟩) <;> cases h
  | ⟨k, true, q, none⟩ :: pre, hp, its, r => by
    rw [List.cons_append, List.cons_append, Split.endsAt_view, Split.endsAt_view]
    exact Split.endsAt_last h1 h2 hT hs hw fun x hx => hp x (.tail _ hx)
  | ⟨k, false, q, g⟩ :: pre, hp, its, r => by
    obtain ⟨e1, e2⟩ := hT k (hp _ (.head _) rfl)
    rw [List.cons_append, List.cons_append, Split.endsAt_table, Split.endsAt_table, e1, e2]
    exact or_congr (exists_congr fun rows => and_congr_right fun _ => Split.endsAt_last h1 h2 hT hs hw fun x hx => hp x (.tail _ hx)) Iff.rfl

end

section
variable {rs : Readers} {es : Stages}

theorem Stage.split_none (h : rs.added = []) (n : String) (st : Stage) : st.split rs n = [(n, st)] ∨ ∃ s, st = .cached s := by
  have hn : ∀ b k, rs.nameOf n b k = id := by
    intro b k; funext m; unfold Readers.nameOf
    cases hf : rs.of n b k with
    | none => rfl
    | some r =>
      have : r.names = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by
        have := Readers.added_of (List.mem_of_find?_eq_some hf) hx; rw [h] at this; cases this
      simp [Reader.name, this]
  have hr : ∀ b ns, renameNodes rs n b ns = ns := by
    intro b ns; unfold renameNodes
    refine (List.map_congr_left fun x _ => ?_).trans (List.map_id _)
    rw [hn, Readers.stmt_rename_id]; rfl
  cases st with
  | single v s => cases v with
    | true => exact .inl (by simp only [Stage.split, Readers.copies_none h, List.map_nil])
    | false => exact .inl (by simp only [Stage.split, hn, Readers.stmt_rename_id])
  | cached s => exact .inr ⟨s, rfl⟩
  | script s o => exact .inl (by simp only [Stage.split, hr])
  | update c u r w => exact .inl (by cases r <;> cases w <;> simp only [Stage.split, hr, Option.map_none, Option.map_some])

/-- Where no reading has a new name, nothing changes in any case. -/
theorem split_nodes_none (h : rs.added = []) (p : String → Branch) : (es.split rs).nodes p = es.nodes p := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have e1 : Stages.nodes (Stages.split rs (e :: es)) p = Stages.nodes (e.2.split rs e.1) p ++ Stages.nodes (Stages.split rs es) p := by
      unfold Stages.nodes Stages.split; rw [List.flatMap_cons, List.flatMap_append]
    have e2 : Stages.nodes (e :: es) p = e.2.nodes e.1 (p e.1) ++ Stages.nodes es p := rfl
    rw [e1, e2, ih]
    refine congrArg (· ++ _) ?_
    rcases Stage.split_none h e.1 e.2 with h1 | ⟨s, h1⟩
    · rw [h1]; exact List.append_nil _
    · have : rs.nameOf e.1 0 (refreshOf e.1) = id := by
        funext m; unfold Readers.nameOf
        cases hf : rs.of e.1 0 (refreshOf e.1) with
        | none => rfl
        | some r =>
          have : r.names = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by
            have := Readers.added_of (List.mem_of_find?_eq_some hf) hx; rw [h] at this; cases this
          simp [Reader.name, this]
      rw [h1]; simp only [Stage.split, Readers.copies_none h, this, Readers.stmt_rename_id]; rfl

theorem flatMap_eq {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: l, h => by rw [List.flatMap_cons, List.flatMap_cons, h x (.head _), flatMap_eq fun y hy => h y (.tail _ hy)]

theorem Stage.splitFor_nodes_none (p : String → Branch) (target n : String) (st : Stage) :
    Stages.nodes (st.splitFor rs id target n) p = Stages.nodes (st.split rs n) p := by
  unfold Stage.splitFor
  split
  · refine congrArg (Stages.nodes · p) ((List.map_congr_left fun e _ => ?_).trans (List.map_id _))
    obtain ⟨k, st⟩ := e
    cases st with
    | single v s => cases v with
      | true => simp only [Stage.readAs, Readers.stmt_rename_id]; rfl
      | false => rfl
    | cached => rfl
    | script => rfl
    | update => rfl
  · rfl

/-- Where no reading has a new name, the target is read under the plain names too. -/
theorem splitFor_nodes_none (h : rs.added = []) (target : String) (p : String → Branch) : (es.splitFor rs target).nodes p = es.nodes p := by
  have hσ : es.readerNames rs target = id := by
    unfold Stages.readerNames
    split
    · funext m; unfold Readers.nameOf
      cases hf : rs.of readerName 0 readerName with
      | none => rfl
      | some r =>
        have : r.names = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by
          have := Readers.added_of (List.mem_of_find?_eq_some hf) hx; rw [h] at this; cases this
        simp [Reader.name, this]
    · rfl
  refine Eq.trans ?_ (split_nodes_none h p)
  show ((es.flatMap fun x => x.2.splitFor rs (es.readerNames rs target) target x.1).flatMap fun e => e.2.nodes e.1 (p e.1)) =
    (es.flatMap fun x => x.2.split rs x.1).flatMap fun e => e.2.nodes e.1 (p e.1)
  rw [hσ, List.flatMap_assoc, List.flatMap_assoc]
  exact flatMap_eq fun x _ => Stage.splitFor_nodes_none p target x.1 x.2

/-- The names of the readings, those of the reader of the target too, leave the tables with a state as they are. -/
theorem splitFor_final (es : Stages) (rs : Readers) (target n : String) : (es.splitFor rs target).final n = es.final n := by
  rw [← Readers.split_final es rs n]
  have : (es.splitFor rs target).stateNames = (es.split rs).stateNames := by
    unfold Stages.splitFor Stages.split Stages.stateNames
    rw [List.filter_flatMap, List.filter_flatMap, List.map_flatMap, List.map_flatMap]
    refine flatMap_eq fun x _ => ?_
    unfold Stage.splitFor
    split
    · rw [List.filter_map, List.map_map]
      congr 1
      refine congrArg (List.filter · _) (funext fun e => ?_)
      obtain ⟨k, st⟩ := e
      cases st with
      | single v s => cases v <;> rfl
      | cached => rfl
      | script => rfl
      | update => rfl
    · rfl
  unfold Stages.final; rw [this]

/-- 題名: 読み取りごとに名前を分けたパイプラインは、どの場合にも、入力が文ごとに変わってよいもとのパイプラインと、同じ結果を対象に許す

対象がビューなら、それを読む文も、入力を読む文の 1 つに数える。

変数:
* `T` — 文ごとに、その文の見つける入力の内容。対象がビューなら、`T target` は、対象を読む文の見つける内容
* `T'` — 書き直したパイプラインのデータベース。`hT`: どの読み取りの名前にも、その文の見つける内容を持つ -/
theorem Readers.Good.result_same {outside : String → Bool} {target : String} (hg : rs.Good outside (es.withReader target)) (hs : es.settled rs target = true) (p : String → Branch)
    {T : String → Tables} {T' : Tables} {M : String → Meaning}
    (hT : ∀ k, (es.withReader target).runs p k → ∀ m, (es.withReader target).readsIn rs p k m = true → ∀ r, T (finder target k) m r ↔ T' ((es.withReader target).nameIn rs p k m) r) (r) :
    Pipeline.EvAt T M (es.nodes p) (es.final target) r ↔ Pipeline.Ev T' M ((es.splitFor rs target).nodes p) (es.final target) r := by
  unfold Stages.settled at hs
  cases hv : es.viewed? target with
  | none =>
    rw [hv] at hs
    have he : es.withReader target = es := by unfold Stages.withReader; rw [hv]
    rw [he] at hg hT
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq, decide_eq_false_iff_not] at hs
    have hf : es.splitFor rs target = es.split rs := by
      unfold Stages.splitFor Stages.split Stages.readerNames
      rw [hv]
      refine flatMap_eq fun x _ => ?_
      unfold Stage.splitFor
      split
      · refine (List.map_congr_left fun e _ => ?_).trans (List.map_id _)
        obtain ⟨k, st⟩ := e
        cases st with
        | single v s => cases v with
          | true => simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Stage.readAs, Readers.stmt_rename_id]; rfl
          | false => rfl
        | cached => rfl
        | script => rfl
        | update => rfl
      · rfl
    rw [hf]
    refine hg.split_same p (fun k hk m hm r => ?_) hs.1 r
    have : k ≠ readerName := by
      rintro rfl
      obtain ⟨x, hx, -, e⟩ := hk
      obtain ⟨y, hy, hx⟩ := List.mem_flatMap.1 hx
      exact hs.2 (List.mem_flatMap.2 ⟨y, hy, e ▸ Stage.nodes_names hx⟩)
    have h := hT k hk m hm r
    rwa [finder, ite_eq_right this] at h
  | some s =>
    rw [hv] at hs
    have he : es.withReader target = es ++ [(readerName, .single false s.read)] := by unfold Stages.withReader; rw [hv]
    rw [he] at hg hT
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at hs
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h7⟩ := hs
    rw [h7]
    -- the target is the last node
    obtain ⟨pre, st, hes, hq⟩ : ∃ pre st, es = pre ++ [(target, st)] ∧ st.query? = some s := by
      unfold Stages.viewed? at hv
      cases hl : es.getLast? with
      | none => rw [hl] at hv; cases hv
      | some e =>
        obtain ⟨n, st⟩ := e
        rw [hl] at hv; dsimp only at hv
        split at hv
        · rename_i e; subst e
          obtain ⟨pre, h⟩ := List.getLast?_eq_some_iff.1 hl
          exact ⟨pre, st, h, hv⟩
        · cases hv
    have cp : rs.copies target s = [] := by
      have : rs.filterMap (·.names.lookup target) = [] := List.filterMap_eq_nil_iff.2 h4
      unfold Readers.copies; rw [this]; rfl
    obtain ⟨ns, e1⟩ : ∃ ns, es.nodes p = ns ++ [⟨target, true, s, none⟩] := by
      rw [hes]; unfold Stages.nodes; rw [List.flatMap_append]
      cases st with
      | single v q => cases v with
        | true => cases hq; exact ⟨_, rfl⟩
        | false => cases hq
      | cached q => cases hq; exact ⟨pre.flatMap (fun x => x.2.nodes x.1 (p x.1)) ++ [⟨refreshOf target, false, s.saved, none⟩], by simp [Stage.nodes]⟩
      | script => cases hq
      | update => cases hq
    -- the names under which the target is read
    have hσ : es.readerNames rs target = rs.nameOf readerName 0 readerName := by unfold Stages.readerNames; rw [hv]; rfl
    generalize hσ' : rs.nameOf readerName 0 readerName = σ at hσ
    have hpre : ∀ x ∈ pre, x.1 ≠ target := by
      intro x hx e
      have hk := hg.keys
      rw [hes, List.map_append, List.map_append] at hk
      exact (List.nodup_append.1 (List.nodup_append.1 hk).1).2.2 _ (List.mem_map_of_mem hx) target (.head _) e
    have cut : pre.flatMap (fun x => x.2.splitFor rs σ target x.1) = pre.flatMap fun x => x.2.split rs x.1 :=
      flatMap_eq fun x hx => by unfold Stage.splitFor; exact ite_eq_right (hpre x hx)
    obtain ⟨ms, e2, e2'⟩ : ∃ ms, (es.split rs).nodes p = ms ++ [⟨target, true, s, none⟩] ∧ (es.splitFor rs target).nodes p = ms ++ [⟨target, true, s.rename σ, none⟩] := by
      unfold Stages.splitFor; rw [hσ, hes]
      unfold Stages.nodes Stages.split; rw [List.flatMap_append, List.flatMap_append, List.flatMap_append, List.flatMap_append, cut]
      cases st with
      | single v q => cases v with
        | true => cases hq; exact ⟨(pre.flatMap fun x => x.2.split rs x.1).flatMap fun x => x.2.nodes x.1 (p x.1), by simp [Stage.split, cp, Stage.nodes], by simp [Stage.splitFor, Stage.readAs, Stage.split, cp, Stage.nodes]⟩
        | false => cases hq
      | cached q =>
        cases hq
        exact ⟨(pre.flatMap fun x => x.2.split rs x.1).flatMap (fun x => x.2.nodes x.1 (p x.1)) ++ [⟨refreshOf target, false, s.saved.rename (rs.nameOf target 0 (refreshOf target)), none⟩],
          by simp [Stage.split, cp, Stage.nodes], by simp [Stage.splitFor, Stage.readAs, Stage.split, cp, Stage.nodes]⟩
      | script => cases hq
      | update => cases hq
    have e3 : Stages.nodes (es ++ [(readerName, .single false s.read)]) p = ns ++ [⟨target, true, s, none⟩, ⟨readerName, false, s.read, none⟩] := by
      have : Stages.nodes (es ++ [(readerName, .single false s.read)]) p = es.nodes p ++ [⟨readerName, false, s.read, none⟩] := by
        unfold Stages.nodes; rw [List.flatMap_append]; rfl
      rw [this, e1, List.append_assoc]; rfl
    have e4 : Stages.nodes (Stages.split rs (es ++ [(readerName, .single false s.read)])) p = ms ++ [⟨target, true, s, none⟩, ⟨readerName, false, (s.rename σ).read, none⟩] := by
      have : Stages.nodes (Stages.split rs (es ++ [(readerName, .single false s.read)])) p = (es.split rs).nodes p ++ [⟨readerName, false, (s.rename σ).read, none⟩] := by
        unfold Stages.nodes Stages.split; rw [List.flatMap_append, List.flatMap_append]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Stage.split, hσ', Stage.nodes]; rfl
      rw [this, e2, List.append_assoc]; rfl
    have hnd : (Stages.names (es ++ [(readerName, .single false s.read)])).Nodup := hg.nodup
    have hfresh : readerName ∉ es.names := by
      unfold Stages.names at hnd; rw [List.flatMap_append] at hnd
      exact fun h => (List.nodup_append.1 hnd).2.2 _ h readerName (by simp [Stage.names, Stage.made]) rfl
    have hns : ∀ x ∈ ns, x.isView = false → x.name ≠ readerName := by
      intro x hx _ e
      have : x ∈ es.nodes p := e1 ▸ List.mem_append_left _ hx
      obtain ⟨y, hy, hx⟩ := List.mem_flatMap.1 this
      exact hfresh (List.mem_flatMap.2 ⟨y, hy, e ▸ Stage.nodes_names hx⟩)
    have hsplit := hg.split_nodes p
    rw [e3, e4] at hsplit
    have hms : ∀ x ∈ ms, x.isView = false → x.name ≠ readerName := by
      intro x hx hv
      have hcut : ms = splitBy (Stages.nameIn (es ++ [(readerName, .single false s.read)]) rs p) rs.copies ns := by
        rw [splitBy_append] at hsplit
        simp only [splitBy, cp, List.map_nil, List.nil_append] at hsplit
        exact List.append_inj_left' hsplit rfl
      rw [hcut] at hx
      clear hcut hsplit e1 e2 e3 e4
      induction ns with
      | nil => cases hx
      | cons y ns ih =>
        obtain ⟨k, v, q, g⟩ := y
        cases v with
        | true =>
          simp only [splitBy, List.mem_cons, List.mem_append, List.mem_map] at hx
          rcases hx with rfl | ⟨v, -, rfl⟩ | hx
          · cases hv
          · cases hv
          · exact ih (fun z hz => hns z (.tail _ hz)) hx
        | false =>
          simp only [splitBy, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hns ⟨k, false, q, g⟩ (.head _) rfl
          · exact ih (fun z hz => hns z (.tail _ hz)) hx
    have a1 : ∀ k, k ≠ readerName → T (finder target k) = T k ∧ M (finder target k) = M k := fun k hk => by rw [finder, ite_eq_right hk]; exact ⟨rfl, rfl⟩
    have a2 : finder target readerName = target := by unfold finder; exact ite_eq_left rfl
    have h1' : (s.rename σ).scan.only (· != target) = true := by
      refine Scan.rename_only (p := (· != target)) (fun m hm => ?_) s.scan h1
      rw [bne_iff_ne] at hm ⊢
      intro e
      rw [← hσ'] at e
      unfold Readers.nameOf at e
      cases hf : rs.of readerName 0 readerName with
      | none => rw [hf] at e; exact hm e
      | some r =>
        rw [hf] at e
        exact hm (hg.name_plain (List.mem_of_find?_eq_some hf) (k := target) (List.mem_flatMap.2 ⟨(target, st), List.mem_append_left _ (hes ▸ List.mem_append_right _ (.head _)), by
          cases st <;> simp_all [Stage.names, Stage.made, Stage.query?]⟩) e)
    have left := Split.endsAt_last (T := T) (M := M) (T1 := fun k => T (finder target k)) (M1 := fun k => M (finder target k)) (n := target) (w := readerName) (s := s)
      (s0 := s) (congrArg T a2) (congrArg M a2) a1 h1 (fun e => h2 e.symm) hns (its := []) (r := r)
    have right := Split.endsAt_last (T := fun _ => T') (M := M) (T1 := fun _ => T') (M1 := fun k => M (finder target k)) (n := target) (w := readerName) (s := s.rename σ)
      (s0 := s) rfl (congrArg M a2) (fun k hk => ⟨rfl, (a1 k hk).2⟩) h1' (fun e => h2 e.symm) hms (its := []) (r := r)
    have mid := hg.split_same p (T := fun k => T (finder target k)) (T' := T') (M := fun k => M (finder target k)) hT (target := readerName) (List.mem_filter.2
      ⟨List.mem_flatMap.2 ⟨_, List.mem_append_right _ (.head _), by simp [Stage.names, Stage.made]⟩, by
        have : readerName ∉ Stages.viewNames (es ++ [(readerName, .single false s.read)]) := by
          intro h
          obtain ⟨e, h, e'⟩ := List.mem_map.1 h
          obtain ⟨h, hq⟩ := List.mem_filter.1 h
          rcases List.mem_append.1 h with h | h
          · refine hfresh (List.mem_flatMap.2 ⟨e, h, ?_⟩)
            obtain ⟨n, st⟩ := e
            cases st <;> simp_all [Stage.names, Stage.made, Stage.query?]
          · rw [List.mem_singleton.1 h] at hq; cases hq
        simp [this]⟩) r
    have const : ∀ {N : String → Meaning} {ns : List Node} {n : String}, Pipeline.Ev T' N ns n r ↔ Split.EndsAt (fun _ => T') N n [] ns r := by
      intro N ns n
      rw [Split.ends_iff]; unfold Split.Ends Split.EndsAt
      simp only [Nodes.evAt_const]
    rw [Split.endsAt_iff, e1, left, ← e3, ← Split.endsAt_iff, mid, e4, const, ← right, ← e2', ← const]

/-- One database is always a history of the inputs: every statement finds what its readings have there, and all queries of one statement find the same. -/
theorem Readers.Good.back {outside : String → Bool} {target : String} (hg : rs.Good outside (es.withReader target)) (hs : es.settled rs target = true) (p : String → Branch)
    {α : Type} (F : String → α) :
    ∃ H : String → String → α, (∀ k m, (es.withReader target).runs p k → (es.withReader target).readsIn rs p k m = true →
        H (finder target k) m = F ((es.withReader target).nameIn rs p k m)) ∧
      (∀ k m, H k m = F m ∨ ∃ a ∈ rs.added, a.1 = m ∧ H k m = F a.2) ∧ ∀ k k', es.sameStatement p k k' → H k = H k' := by
  classical
  -- what the statement of `k` finds: what any of its queries reads
  let G : Stages → String → String → α := fun es k m =>
    if h : ∃ k', es.sameStatement p k k' ∧ es.readsIn rs p k' m = true then F (es.nameIn rs p h.choose m) else F m
  have cases : ∀ (es : Stages) k m, G es k m = F m ∨ ∃ a ∈ rs.added, a.1 = m ∧ G es k m = F a.2 := fun es k m => by
    dsimp only [G]
    split
    · exact (Readers.nameIn_cases p _ m).imp (congrArg F) fun h => ⟨_, h, rfl, rfl⟩
    · exact .inl rfl
  have finds : ∀ {es : Stages}, rs.Good outside es → ∀ {k m}, es.runs p k → es.readsIn rs p k m = true → G es k m = F (es.nameIn rs p k m) := by
    intro es hg k m hk hm
    have h : ∃ k', es.sameStatement p k k' ∧ es.readsIn rs p k' m = true := ⟨k, same_refl p hk, hm⟩
    refine (dite_eq_left h).trans (congrArg F ?_)
    exact (hg.same_name p h.choose_spec.1 hm h.choose_spec.2).symm
  have one : ∀ {es : Stages}, rs.Good outside es → ∀ {k k'}, es.sameStatement p k k' → G es k = G es k' := by
    intro es hg k k' hk
    funext m
    by_cases h : ∃ k1, es.sameStatement p k k1 ∧ es.readsIn rs p k1 m = true
    · have h' : ∃ k1, es.sameStatement p k' k1 ∧ es.readsIn rs p k1 m = true :=
        ⟨h.choose, hg.same_trans p (same_symm p hk) h.choose_spec.1, h.choose_spec.2⟩
      refine (dite_eq_left h).trans (.trans (congrArg F ?_) (show G es k' m = _ from dite_eq_left h').symm)
      exact hg.same_name p (hg.same_trans p (same_symm p h.choose_spec.1) (hg.same_trans p hk h'.choose_spec.1)) h.choose_spec.2 h'.choose_spec.2
    · have h' : ¬∃ k1, es.sameStatement p k' k1 ∧ es.readsIn rs p k1 m = true := fun ⟨k1, a, b⟩ => h ⟨k1, hg.same_trans p hk a, b⟩
      exact (dite_eq_right h).trans (show G es k' m = _ from dite_eq_right h').symm
  unfold Stages.settled at hs
  cases hv : es.viewed? target with
  | none =>
    rw [hv] at hs
    have he : es.withReader target = es := by unfold Stages.withReader; rw [hv]
    rw [he] at hg ⊢
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hs
    refine ⟨G es, fun k m hk hm => ?_, cases es, fun _ _ h => one hg h⟩
    have : k ≠ readerName := by
      rintro rfl
      obtain ⟨x, hx, -, e⟩ := hk
      obtain ⟨y, hy, hx⟩ := List.mem_flatMap.1 hx
      exact hs.2 (List.mem_flatMap.2 ⟨y, hy, e ▸ Stage.nodes_names hx⟩)
    rw [finder, ite_eq_right this]
    exact finds hg hk hm
  | some s =>
    rw [hv] at hs
    have he : es.withReader target = es ++ [(readerName, Stage.single false s.read)] := by unfold Stages.withReader; rw [hv]
    rw [he] at hg ⊢
    have ne : ∀ {k}, (es ++ [(readerName, Stage.single false s.read)]).runs p k → k ≠ target := by
        intro k hk
        rintro rfl
        obtain ⟨x, hx, hv', rfl⟩ := hk
        obtain ⟨e, hee, hx⟩ := List.mem_flatMap.1 hx
        obtain ⟨ns, hb, hn⟩ := Stage.nodes_branch hx hv'
        have ht := (hg.statement e hee _ hb x hn).2.1
        have : x.name ∈ (es ++ [(readerName, Stage.single false s.read)]).viewNames := by
          unfold Stages.viewed? at hv
          cases hl : es.getLast? with
          | none => rw [hl] at hv; cases hv
          | some e =>
            obtain ⟨n, st⟩ := e
            rw [hl] at hv; dsimp only at hv
            split at hv
            · rename_i e; subst e
              exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨List.mem_append_left _ (List.mem_of_getLast? hl), by dsimp only; rw [hv]; rfl⟩, rfl⟩
            · cases hv
        have h2 := (List.mem_filter.1 ht).2
        simp [this] at h2
    refine ⟨fun k m => G (es ++ [(readerName, Stage.single false s.read)]) (if k = target then readerName else k) m, fun k m hk hm => ?_, fun k m => cases _ _ m, fun k k' h => ?_⟩
    · refine .trans ?_ (finds hg hk hm)
      by_cases h : k = readerName
      · subst h; dsimp only [finder]; simp only [↓reduceIte]
      · have e : finder target k = k := by unfold finder; exact ite_eq_right h
        rw [e]; dsimp only; rw [ite_eq_right (ne hk)]
    · obtain ⟨e, he, h⟩ := h
      have h : (es ++ [(readerName, Stage.single false s.read)]).sameStatement p k k' := ⟨e, List.mem_append_left _ he, h⟩
      dsimp only
      rw [ite_eq_right (ne (same_runs p h).1), ite_eq_right (ne (same_runs p h).2)]
      exact one hg h

end

end Flowtract.GoogleSql.Tree
