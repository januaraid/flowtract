import Flowtract.GoogleSql.Tree.Pruned

/-!
# Flowtract.GoogleSql.Tree.ReadPlaces — no read without a filter is overlooked

A statement that reads a table which demands a partition filter is refused where a read has none (`Scan.openReads`, `Command.unfiltered`). That function walks through the whole statement and keeps a list; here it is
said, without it, **where a table can be read and what stands above the read**, and proved that the walk misses no such read.

`ReadWay` is the way from a query down to one read, step by step. What stands in one scan is written in two flat tables, `Scan.taken` (the scans whose rows it takes, with what it does to them) and `Scan.exprs` (its
expressions), and what stands in one expression in `Expr.parts`. A name of WITH leads into the query of that name. The way carries the layers above the read, from the outside in, and `Caught` says of them alone whether
one of them filters the partitioning column of the read, or keeps the read from being computed.

`Scan.openReads_places`: if the walk lists no read of a table, every way down to a read of it is caught. The step to the statements of a script and to views is in `Translate.ReadThrough`.

Not reached by a way:
* an entry of WITH that nobody names (`Command.sure` asks for a filter there, or the premise stays), and the rows a recursive query reads of itself;
* the second form of `Scan.keyed` and the last part of `Scan.grouping` and of `Expr.withExpr`, which the reader writes for the meaning from what the other parts say, and BigQuery never gets;
* the counts of LIMIT and OFFSET, the LIMIT inside an aggregate and the offsets of a window frame. BigQuery takes a constant or a parameter there, so no table can be read in them; that the reader lets no subquery through there is not proved here.

That the tables `Scan.taken`, `Scan.exprs` and `Expr.parts` leave out nothing else is seen by reading them; no theorem says so.

Trusted, not proved: that BigQuery takes the conditions of `Expr.prunes` for a filter at these places. What the walk refuses beyond need is not said here.
-/

namespace Flowtract.GoogleSql.Tree

/-- 意味: 読み取りの上にあるもの 1 つ。
* `cond` — 条件（WHERE、HAVING、QUALIFY、ON）。これが TRUE でない行は、上に渡らない。
* `cut` — 値が真なら、下のものは計算されない（FALSE の WHERE、LIMIT 0、定数のために選ばれない引数）。
* `carry` — 列を計算する段。`h` は段の後の列、`computed` は段が計算する列。ほかの列は、そのまま渡る。
* `rename` — 列 `source` を、同じ位置の列 `target` として渡す段（集合演算と `WITH` の名前）。
* `apart` — 行の列が、どれも上に渡らない境目（式の中の副問い合わせ、外部結合で行が無いことがある側、GROUPING SETS、テーブル関数、`LIMIT`、再帰の問い合わせ）。`LIMIT` は、残す行を条件より先に選ぶ。 -/
inductive Layer where
  | cond (e : Expr)
  | cut (b : Bool)
  | carry (h : Head) (computed : List (Col × Expr))
  | rename (source target : List Col)
  | apart

/-- 意味: 並び `ls`（外側が先）の下にある読み取りの、列 `ks` のどれかを、並びの上で持つ列が `i` であること。列は、そのまま渡るか、絞り込みと認める関数で変えただけの列（`Expr.onlyColumn?`）として渡る。 -/
def HoldsSplit (ks : List ColId) : List Layer → ColId → Prop
  | [], i => i ∈ ks
  | .cond _ :: ls, i | .cut _ :: ls, i => HoldsSplit ks ls i
  | .carry h cs :: ls, i => i ∈ h.all.map (·.id) ∧ (HoldsSplit ks ls i ∨ ∃ c ∈ cs, c.1.id = i ∧ ∃ k, c.2.onlyColumn? = some k ∧ HoldsSplit ks ls k)
  | .rename a b :: ls, i => ∃ p ∈ a.zip b, p.2.id = i ∧ HoldsSplit ks ls p.1.id
  | .apart :: _, _ => False

/-- 意味: 並び `ls`（外側が先）の下にある読み取りについて、上のどれかの条件が、列 `ks` のどれかを持つ列を、BigQuery が絞り込みと認める形（`Expr.prunes`）で絞っているか、読み取りが計算されないこと。 -/
def Caught (ks : List ColId) : List Layer → Prop
  | [] => False
  | .cond e :: ls => (∃ i ∈ e.prunes, HoldsSplit ks ls i) ∨ Caught ks ls
  | .cut b :: ls => b = true ∨ Caught ks ls
  | .carry .. :: ls | .rename .. :: ls | .apart :: ls => Caught ks ls

/-- 意味: 種類が `kind` の結合の片方の側の、上にあるもの。`side` は、その側の行をすべて残す外部結合の種類。行をすべて残す側を、`ON` は絞らない。行が無いことがある側の列は、上に渡らないとする。 -/
def Layer.ofSide (kind side : String) (on : Option Expr) : List Layer :=
  (if kind = "INNER" ∨ kind = side then [] else [.apart]) ++ if kind = "INNER" ∨ kind ≠ side ∧ kind ≠ "FULL" then on.toList.map .cond else []

/-- 意味: 走査が行を受け取る走査と、その行に走査がすること。`WITH` の中の問い合わせと、`WITH` の名前は、ここではなく `ReadWay` が述べる。 -/
def Scan.taken : Scan → List (Scan × List Layer)
  | .singleRow _ | .table .. | .withRef .. | .recursiveRef _ | .withs .. => []
  | .filter _ i a => [(i, [.cut (a.isNever && i.direct), .cond a])]
  | .project h cs i => [(i, [.carry h cs])]
  | .join _ k l r on _ => [(l, Layer.ofSide k "LEFT" on), (r, Layer.ofSide k "RIGHT" on)]
  | .aggregate h i ks _ => [(i, [.carry h ks])]
  | .grouping _ i _ _ _ _ _ => [(i, [.apart])]
  | .keyed _ s _ => [(s, [])]
  | .analytic h i _ => [(i, [.carry h []])]
  | .setOp h _ is => is.map fun x => (x.1, [.rename x.2 h.all])
  | .array _ none _ _ _ _ _ => []
  | .array h (some i) _ _ _ on outer => [(i, .carry h [] :: if outer then [] else on.toList.map .cond)]
  | .recursive _ b st => (b ++ st).map fun x => (x.1, [.apart])
  | .tvf _ _ _ _ _ as _ _ => as.filterMap fun | .relation s _ => some (s, [.apart]) | _ => none
  | .orderBy _ i _ => [(i, [])]
  | .limit _ i n _ => [(i, [.cut (isZeroCount n), .apart])]
  | .pivot h i ks _ _ _ _ => [(i, [.carry h ks])]
  | .unpivot h i _ _ _ _ ps _ => [(i, [.carry h ps])]
  | .sample h i _ _ _ => [(i, [.carry h []])]

/-- 意味: 集約関数の呼び出しの、行ごとに計算する式。 -/
def Agg.exprs : Agg → List Expr
  | .mk _ _ as _ _ _ _ _ => as

/-- 意味: 窓関数の呼び出しの引数。 -/
def Win.exprs : Win → List Expr
  | .mk _ _ as _ _ _ => as

/-- 意味: 走査が計算する式のすべて。 -/
def Scan.exprs : Scan → List Expr
  | .singleRow _ | .table .. | .withRef .. | .recursiveRef _ | .withs .. | .keyed .. | .setOp .. | .recursive .. | .orderBy .. | .limit .. => []
  | .filter _ _ a => [a]
  | .project _ cs _ => cs.map (·.2)
  | .join _ _ _ _ on _ => on.toList
  | .aggregate _ _ ks as | .grouping _ _ ks as _ _ _ => ks.map (·.2) ++ as.flatMap (·.2.exprs)
  | .analytic _ _ gs => gs.flatMap fun | .mk _ _ fs => fs.flatMap (·.2.exprs)
  | .array _ _ as _ _ on _ => as ++ on.toList
  | .tvf _ _ _ _ _ as _ _ => as.filterMap fun | .scalar e => some e | _ => none
  | .pivot _ _ ks as e vs _ => ks.map (·.2) ++ as.flatMap (·.exprs) ++ [e] ++ vs
  | .unpivot _ _ _ _ ls _ ps _ => ls ++ ps.map (·.2)
  | .sample _ _ _ e _ => [e]

/-- 意味: 文の中の、式か走査。 -/
inductive Fragment where
  | expr (e : Expr)
  | scan (s : Scan)

/-- 意味: 式がじかに含む式と問い合わせと、定数のために計算しない引数（`Expr.reached`）の印。`WITH(…)` の式では、変数の式と結果。 -/
def Expr.parts : Expr → List (Fragment × List Layer)
  | .lit .. | .col .. => []
  | .call f _ as => as.zipIdx.map fun x => (.expr x.1, [.cut !((Expr.reached f as).getD x.2 true)])
  | .cast _ a _ | .getField _ a _ => [(.expr a, [])]
  | .makeStruct _ as => as.map fun a => (.expr a, [])
  | .subquery _ _ _ i s => (i.toList.map fun a => (.expr a, [])) ++ [(.scan s, [])]
  | .withExpr _ vs a _ => (vs.map fun v => (.expr v.2, [])) ++ [(.expr a, [])]

/-- **A way down to one read of the table `n`.** `ws` are the names of WITH that can be used there, with their queries, the last one first; what a query of WITH can use are the ones before it.

意味: 式か走査から、テーブル `n` を読むところ 1 つへの道。`ls` は、道の上にあるもの（外側が先）、`g` は、そこで読むテーブルの列。`ws` は、そこで使える `WITH` の名前と問い合わせで、後に書かれたものが先に並ぶ。 -/
inductive ReadWay (n : String) (g : Head) : List (String × Scan) → Fragment → List Layer → Prop
  /-- The read itself. -/
  | read {ws a is} : ReadWay n g ws (.scan (.table g n a is)) []
  /-- Through a scan whose rows are taken. -/
  | input {ws s i ls l} : (i, ls) ∈ s.taken → ReadWay n g ws (.scan i) l → ReadWay n g ws (.scan s) (ls ++ l)
  /-- Through an expression of a scan: no column of the read is a column of the scan. -/
  | inside {ws s e l} : e ∈ s.exprs → ReadWay n g ws (.expr e) l → ReadWay n g ws (.scan s) (.apart :: l)
  /-- Through a name of WITH. -/
  | named {pre m s ws h l} : (∀ p ∈ pre, p.1 ≠ m) → ReadWay n g ws (.scan s) l → ReadWay n g (pre ++ (m, s) :: ws) (.scan (.withRef h m)) (.rename s.head.all h.all :: l)
  | withs {ws h es q l} : ReadWay n g (es.reverse ++ ws) (.scan q) l → ReadWay n g ws (.scan (.withs h es q)) l
  /-- Through an expression or a subquery of an expression. -/
  | part {ws e p ls l} : (p, ls) ∈ e.parts → ReadWay n g ws p l → ReadWay n g ws (.expr e) (ls ++ l)

/-- 意味: テーブルの列 `g` のうち、分割の列でありうるものの識別番号。名前（小文字）が `keys` にある列。`keys` が「なし」か、`g` にそれらの列が無ければ、どの列もそうかもしれないとする。`keys` が空の並びなら、どれもそうでない。 -/
def Head.splits (keys : Option (List String)) (g : Head) : List ColId :=
  let ks := (g.all.filter fun c => keys.any (·.contains c.name.toLower)).map (·.id)
  if ks.isEmpty && keys != some [] then g.all.map (·.id) else ks

section

variable {t : String} {keys : Option (List String)} {ws : List (String × List Col × List OpenRead)}

/-- 意味: 式か走査の中の、絞り込みと認める条件が上に無い読み取り（`Expr.openReads`、`Scan.openReads`）。 -/
def Fragment.openReads (t : String) (keys : Option (List String)) (ws : List (String × List Col × List OpenRead)) : Fragment → List OpenRead
  | .expr e => e.openReads t keys ws
  | .scan s => s.openReads t keys ws

/-- 意味: `WITH` の名前と問い合わせを、調べる関数が持つ形（名前、列、中の絞られない読み取り）にしたもの。 -/
def withReads (t : String) (keys : Option (List String)) : List (String × Scan) → List (String × List Col × List OpenRead)
  | [] => []
  | (n, s) :: ws => (n, s.head.all, (s.openReads t keys (withReads t keys ws)).eraseDups) :: withReads t keys ws

theorem entriesOpen_eq : ∀ (es ws : List (String × Scan)), Scan.entriesOpen t keys (withReads t keys ws) es = withReads t keys (es.reverse ++ ws)
  | [], _ => by simp [Scan.entriesOpen]
  | (n, s) :: es, ws => by
    rw [Scan.entriesOpen, List.reverse_cons, List.append_assoc]
    exact entriesOpen_eq es ((n, s) :: ws)

theorem withReads_lookup {m : String} {s : Scan} {ws : List (String × Scan)} : ∀ {pre : List (String × Scan)}, (∀ p ∈ pre, p.1 ≠ m) →
    (withReads t keys (pre ++ (m, s) :: ws)).lookup m = some (s.head.all, (s.openReads t keys (withReads t keys ws)).eraseDups)
  | [], _ => by simp [withReads]
  | (a, b) :: pre, h => by
    have h1 : (m == a) = false := by simpa using fun e => h _ (.head _) e.symm
    rw [List.cons_append, withReads, List.lookup_cons, h1]
    exact withReads_lookup fun p hp => h p (.tail _ hp)

theorem allOpen_eq : ∀ as : List Expr, Expr.allOpen t keys ws as = as.flatMap (·.openReads t keys ws)
  | [] => by simp [Expr.allOpen]
  | a :: as => by rw [Expr.allOpen, allOpen_eq as, List.flatMap_cons]

theorem columnsOpen_eq : ∀ cs : List (Col × Expr), Expr.columnsOpen t keys ws cs = (cs.map (·.2)).flatMap (·.openReads t keys ws)
  | [] => by simp [Expr.columnsOpen]
  | (_, a) :: as => by rw [Expr.columnsOpen, columnsOpen_eq as, List.map_cons, List.flatMap_cons]

theorem aggOpen_eq (a : Agg) : a.openReads t keys ws = a.exprs.flatMap (·.openReads t keys ws) := by
  cases a; rw [Agg.openReads, allOpen_eq, Agg.exprs]

theorem aggsOpen_eq : ∀ as : List Agg, Agg.allOpen t keys ws as = (as.flatMap (·.exprs)).flatMap (·.openReads t keys ws)
  | [] => by simp [Agg.allOpen]
  | a :: as => by rw [Agg.allOpen, aggsOpen_eq as, aggOpen_eq, List.flatMap_cons, List.flatMap_append]

theorem aggColumnsOpen_eq : ∀ as : List (Col × Agg), Agg.columnsOpen t keys ws as = (as.flatMap (·.2.exprs)).flatMap (·.openReads t keys ws)
  | [] => by simp [Agg.columnsOpen]
  | (_, a) :: as => by rw [Agg.columnsOpen, aggColumnsOpen_eq as, aggOpen_eq, List.flatMap_cons, List.flatMap_append]

theorem winsOpen_eq : ∀ fs : List (Col × Win), WinGroup.winsOpen t keys ws fs = (fs.flatMap (·.2.exprs)).flatMap (·.openReads t keys ws)
  | [] => by simp [WinGroup.winsOpen]
  | (_, .mk _ _ as _ _ _) :: fs => by rw [WinGroup.winsOpen, winsOpen_eq fs, Win.openReads, allOpen_eq, List.flatMap_cons, List.flatMap_append, Win.exprs]

theorem groupsOpen_eq : ∀ gs : List WinGroup, WinGroup.allOpen t keys ws gs =
    (gs.flatMap fun | .mk _ _ fs => fs.flatMap (·.2.exprs)).flatMap (·.openReads t keys ws)
  | [] => by simp [WinGroup.allOpen]
  | .mk _ _ fs :: gs => by rw [WinGroup.allOpen, groupsOpen_eq gs, winsOpen_eq, List.flatMap_cons, List.flatMap_append]

theorem mem_nestedIn {r : OpenRead} {rs : List OpenRead} (h : r ∈ rs) : ⟨[]⟩ ∈ nestedIn rs := by
  unfold nestedIn; rw [ite_eq_right (by simpa using List.ne_nil_of_mem h)]; exact .head _

theorem mem_reachedOpen {r : OpenRead} : ∀ {as : List Expr} {ms : List Bool} {k : Nat} {a : Expr}, as[k]? = some a → ms.getD k true = true → r ∈ a.openReads t keys ws →
    r ∈ Expr.reachedOpen t keys ws ms as
  | b :: as, ms, 0, a, h, hm, hr => by
    obtain rfl : b = a := by simpa using h
    rw [Expr.reachedOpen, ite_eq_left (by cases ms with | nil => rfl | cons => simpa using hm)]
    exact List.mem_append_left _ hr
  | b :: as, ms, k + 1, a, h, hm, hr => by
    rw [Expr.reachedOpen]
    refine List.mem_append_right _ (mem_reachedOpen (k := k) (by simpa using h) ?_ hr)
    cases ms with | nil => rfl | cons => simpa using hm

theorem mem_sidesOpen {r : OpenRead} {to : List Col} {s : Scan} {cs : List Col} (hr : r ∈ s.openReads t keys ws) :
    ∀ {is : List (Scan × List Col)}, (s, cs) ∈ is → r.renamed cs to ∈ Scan.sidesOpen t keys ws to is
  | (a, b) :: is, h => by
    rw [Scan.sidesOpen]
    rcases List.mem_cons.1 h with h | h
    · cases h; exact List.mem_append_left _ (List.mem_map_of_mem hr)
    · exact List.mem_append_right _ (mem_sidesOpen hr h)

theorem isNever_some : ∀ as : List Expr, Expr.isNever.some as = as.any (·.isNever)
  | [] => by simp [Expr.isNever.some]
  | a :: as => by rw [Expr.isNever.some, isNever_some as, List.any_cons]

/-- 意味: いつも FALSE の条件の中の読み取りは、計算されない。 -/
theorem never_caught {n : String} {g : Head} {e : Expr} {ks : List ColId} {vs : List (String × Scan)} {l : List Layer} (h : e.isNever = true) (p : ReadWay n g vs (.expr e) l) : Caught ks l := by
  cases p with
  | part hm hp =>
    cases e with
    | call f ty as =>
      simp only [Expr.isNever, Bool.and_eq_true, isNever_some] at h
      simp only [Expr.parts, List.mem_map, Prod.mk.injEq] at hm
      obtain ⟨x, hx, -, rfl⟩ := hm
      refine .inl ?_
      have hk := (List.mem_zipIdx_iff_getElem?.1 hx)
      simp only [Expr.reached, h.1, h.2, ite_true, List.getD_eq_getElem?_getD, List.getElem?_map, hk]
      rfl
    | lit => simp [Expr.parts] at hm
    | col => simp [Expr.parts] at hm
    | _ => simp [Expr.isNever] at h

/-- 意味: 読み取り `r` が持つ列が、並び `l` の上で分割の列を持つ列と、ちょうど同じであること。 -/
def OpenRead.Within (r : OpenRead) (ks : List ColId) (l : List Layer) : Prop := ∀ i, i ∈ r.carried ↔ HoldsSplit ks l i

theorem within_nil {ks : List ColId} {l : List Layer} : OpenRead.Within ⟨[]⟩ ks (.apart :: l) := fun _ => ⟨fun h => (List.not_mem_nil h).elim, False.elim⟩

theorem within_through {r : OpenRead} {ks : List ColId} {l : List Layer} {h : Head} {cs : List (Col × Expr)} (w : r.Within ks l) : (r.through h cs).Within ks (.carry h cs :: l) := by
  intro i
  rw [OpenRead.through, List.mem_filter]
  refine and_congr_right fun _ => ?_
  simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Option.any_eq_true, w _]

theorem within_renamed {r : OpenRead} {ks : List ColId} {l : List Layer} {a b : List Col} (w : r.Within ks l) : (r.renamed a b).Within ks (.rename a b :: l) := by
  intro i
  simp only [OpenRead.renamed, List.mem_map, List.mem_filter, List.contains_iff_mem, w _, HoldsSplit]
  exact ⟨fun ⟨p, ⟨h1, h2⟩, h3⟩ => ⟨p, h1, h3, h2⟩, fun ⟨p, h1, h3, h2⟩ => ⟨p, ⟨h1, h2⟩, h3⟩⟩

/-- 意味: 条件の下の読み取りは、条件が絞っているか、絞られないものとして残る。 -/
theorem under_conds {r : OpenRead} {rs : List OpenRead} {ks : List ColId} {l : List Layer} (on : Option Expr) (hr : r ∈ rs) (w : r.Within ks l) :
    Caught ks (on.toList.map .cond ++ l) ∨ r ∈ on.elim rs (OpenRead.under · rs) ∧ r.Within ks (on.toList.map .cond ++ l) := by
  cases on with
  | none => exact .inr ⟨hr, w⟩
  | some e =>
    by_cases hf : e.filtering r.carried = true
    · obtain ⟨i, h1, h2⟩ := List.any_eq_true.1 hf
      exact .inl (.inl ⟨i, h1, (w i).1 (List.contains_iff_mem.1 h2)⟩)
    · exact .inr ⟨List.mem_filter.2 ⟨hr, by simpa using hf⟩, w⟩

theorem joined_side {r : OpenRead} {rs : List OpenRead} {ks : List ColId} {l : List Layer} (k side : String) (on : Option Expr) (hr : r ∈ rs) (w : r.Within ks l) :
    Caught ks (Layer.ofSide k side on ++ l) ∨ ∃ r' ∈ OpenRead.joined k side on rs, r'.Within ks (Layer.ofSide k side on ++ l) := by
  unfold Layer.ofSide OpenRead.joined
  by_cases h1 : k = "INNER" ∨ k ≠ side ∧ k ≠ "FULL"
  · simp only [ite_eq_left h1]
    by_cases h2 : k = "INNER" ∨ k = side
    · simp only [ite_eq_left h2, List.nil_append]
      exact (under_conds on hr w).imp id fun h => ⟨r, h⟩
    · simp only [ite_eq_right h2, List.cons_append, List.nil_append]
      exact (under_conds on hr w).imp id fun h => ⟨r.lost, List.mem_map_of_mem h.1, within_nil⟩
  · simp only [ite_eq_right h1, List.append_nil]
    by_cases h2 : k = "INNER" ∨ k = side
    · simp only [ite_eq_left h2, List.nil_append]; exact .inr ⟨r, hr, w⟩
    · simp only [ite_eq_right h2]; exact .inr ⟨r.lost, List.mem_map_of_mem hr, within_nil⟩

/-- 意味: 走査の式の中の読み取りは、絞られないものとして残るか、計算されない。 -/
theorem exprs_open {s : Scan} {e : Expr} {r : OpenRead} (he : e ∈ s.exprs) (hr : r ∈ e.openReads t keys ws) : e.isNever = true ∨ ⟨[]⟩ ∈ s.openReads t keys ws := by
  have one : ∀ {as : List Expr}, e ∈ as → r ∈ as.flatMap (·.openReads t keys ws) := fun h => List.mem_flatMap.2 ⟨e, h, hr⟩
  cases s with
  | filter h i a =>
    obtain rfl : e = a := by simpa [Scan.exprs] using he
    by_cases hn : e.isNever = true
    · exact .inl hn
    · refine .inr ?_
      rw [Scan.openReads, ite_eq_right (by simp [hn])]
      exact List.mem_append_right _ (mem_nestedIn hr)
  | project h cs i =>
    rw [Scan.openReads, columnsOpen_eq]; exact .inr (List.mem_append_right _ (mem_nestedIn (one he)))
  | join h k l r' on u =>
    cases on with
    | none => simp [Scan.exprs] at he
    | some a =>
      obtain rfl : e = a := by simpa [Scan.exprs] using he
      rw [Scan.openReads]; exact .inr (List.mem_append_right _ (mem_nestedIn hr))
  | aggregate h i ks as =>
    rw [Scan.openReads, columnsOpen_eq, aggColumnsOpen_eq, ← List.flatMap_append]; exact .inr (List.mem_append_right _ (mem_nestedIn (one he)))
  | grouping h i ks as =>
    rw [Scan.openReads, columnsOpen_eq, aggColumnsOpen_eq, ← List.flatMap_append]; exact .inr (List.mem_append_right _ (mem_nestedIn (one he)))
  | analytic h i gs =>
    rw [Scan.openReads, groupsOpen_eq]; exact .inr (List.mem_append_right _ (mem_nestedIn (one he)))
  | array h i as es off on outer =>
    have h1 := one he
    simp only [Scan.exprs, List.flatMap_append] at h1
    cases i <;> cases on <;> simp only [Option.toList_none, Option.toList_some, List.flatMap_nil, List.append_nil, List.flatMap_cons] at h1 <;> rw [Scan.openReads, allOpen_eq] <;>
      first | exact .inr (mem_nestedIn h1) | exact .inr (List.mem_append_right _ (mem_nestedIn h1))
  | tvf h n a rs out as is sg =>
    refine .inr ?_
    rw [Scan.openReads]
    refine List.mem_map.2 ⟨⟨[]⟩, ?_, rfl⟩
    simp only [Scan.exprs] at he
    clear one
    induction as with
    | nil => simp at he
    | cons b as ih =>
      cases b with
      | scalar b =>
        rw [TvfArg.allOpen]
        rcases List.mem_cons.1 (show e ∈ b :: _ from he) with rfl | h1
        · exact List.mem_append_left _ (mem_nestedIn hr)
        · exact List.mem_append_right _ (ih h1)
      | relation b cs => rw [TvfArg.allOpen]; exact List.mem_append_right _ (ih (by simpa using he))
      | model => rw [TvfArg.allOpen]; exact ih (by simpa using he)
  | pivot h i ks as a vs =>
    have h1 := one he
    simp only [Scan.exprs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h1
    rw [Scan.openReads, columnsOpen_eq, aggsOpen_eq, allOpen_eq]; exact .inr (List.mem_append_right _ (mem_nestedIn h1))
  | unpivot h i a b ls c ps d =>
    rw [Scan.openReads, columnsOpen_eq, allOpen_eq, ← List.flatMap_append]; exact .inr (List.mem_append_right _ (mem_nestedIn (one he)))
  | sample h i a b c =>
    obtain rfl : e = b := by simpa [Scan.exprs] using he
    rw [Scan.openReads]; exact .inr (List.mem_append_right _ (mem_nestedIn hr))
  | _ => simp [Scan.exprs] at he

/-- 意味: 走査が行を受け取る走査の読み取りは、その間にあるものに絞られるか、絞られないものとして残る。 -/
theorem taken_open {s i : Scan} {ls l : List Layer} {r : OpenRead} {ks : List ColId} (hi : (i, ls) ∈ s.taken) (hr : r ∈ i.openReads t keys ws) (w : r.Within ks l) :
    Caught ks (ls ++ l) ∨ ∃ r' ∈ s.openReads t keys ws, r'.Within ks (ls ++ l) := by
  cases s with
  | filter h j a =>
    simp only [Scan.taken, List.mem_singleton, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    by_cases hn : (a.isNever && i.direct) = true
    · exact .inl (.inl hn)
    · rcases under_conds (some a) hr w with h1 | ⟨h1, h2⟩
      · exact .inl (.inr h1)
      · refine .inr ⟨r, ?_, h2⟩
        rw [Scan.openReads, ite_eq_right hn]; exact List.mem_append_left _ h1
  | project h cs j =>
    simp only [Scan.taken, List.mem_singleton, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact .inr ⟨_, by rw [Scan.openReads]; exact List.mem_append_left _ (List.mem_map_of_mem hr), within_through w⟩
  | join h k a b on u =>
    simp only [Scan.taken, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hi
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> refine (joined_side k _ on hr w).imp id fun ⟨r', h1, h2⟩ => ⟨r', ?_, h2⟩ <;>
      cases on <;> rw [Scan.openReads] <;> simp only [List.mem_append, h1, true_or, or_true]
  | aggregate h j cs as =>
    simp only [Scan.taken, List.mem_singleton, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact .inr ⟨_, by rw [Scan.openReads]; exact List.mem_append_left _ (List.mem_map_of_mem hr), within_through w⟩
  | grouping h j cs as =>
    simp only [Scan.taken, List.mem_singleton, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact .inr ⟨_, by rw [Scan.openReads]; exact List.mem_append_left _ (List.mem_map_of_mem hr), within_nil⟩
  | keyed h a b =>
    simp only [Scan.taken, List.mem_singleton, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact .inr ⟨r, by rw [Scan.openReads]; exact hr, w⟩
  | analytic h j gs =>
    simp only [Scan.taken, List.mem_singleton, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact .inr ⟨_, by rw [Scan.openReads]; exact List.mem_append_left _ (List.mem_map_of_mem hr), within_through w⟩
  | setOp h k is =>
    obtain ⟨x, hx, e⟩ := List.mem_map.1 hi
    cases e
    exact .inr ⟨_, by rw [Scan.openReads]; exact mem_sidesOpen hr hx, within_renamed w⟩
  | recursive h b st =>
    obtain ⟨x, hx, e⟩ := List.mem_map.1 hi
    cases e
    refine .inr ⟨_, ?_, within_nil⟩
    rw [Scan.openReads]
    exact List.mem_map_of_mem (f := OpenRead.lost) ((List.mem_append.1 hx).elim (fun hx => List.mem_append_left _ (mem_sidesOpen hr hx)) fun hx => List.mem_append_right _ (mem_sidesOpen hr hx))
  | array h j as es off on outer =>
    cases j with
    | none => simp [Scan.taken] at hi
    | some j =>
      simp only [Scan.taken, List.mem_singleton, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      cases on with
      | none =>
        refine .inr ⟨r.through h [], ?_, ?_⟩
        · rw [Scan.openReads]; exact List.mem_append_left _ (List.mem_map_of_mem hr)
        · cases outer <;> exact within_through w
      | some a =>
        cases outer with
        | true => exact .inr ⟨r.through h [], by rw [Scan.openReads]; exact List.mem_append_left _ (List.mem_map_of_mem hr), within_through w⟩
        | false =>
          rcases under_conds (some a) hr w with h1 | ⟨h1, h2⟩
          · exact .inl h1
          · exact .inr ⟨r.through h [], by rw [Scan.openReads]; exact List.mem_append_left _ (List.mem_map_of_mem h1), within_through h2⟩
  | tvf h n a rs out as is sg =>
    have hl : ls = [.apart] := by
      obtain ⟨b, -, hb⟩ := List.mem_filterMap.1 hi
      cases b <;> cases hb
      rfl
    refine .inr ⟨⟨[]⟩, ?_, hl ▸ within_nil⟩
    clear hl
    rw [Scan.openReads]
    refine List.mem_map.2 ⟨r, ?_, rfl⟩
    simp only [Scan.taken] at hi
    induction as with
    | nil => simp at hi
    | cons b as ih =>
      cases b with
      | scalar b => rw [TvfArg.allOpen]; exact List.mem_append_right _ (ih (by simpa using hi))
      | relation b cs =>
        rw [TvfArg.allOpen]
        rcases List.mem_cons.1 (show (i, ls) ∈ (b, [Layer.apart]) :: _ from hi) with h1 | h1
        · cases h1; exact List.mem_append_left _ hr
        · exact List.mem_append_right _ (ih h1)
      | model => rw [TvfArg.allOpen]; exact ih (by simpa using hi)
  | orderBy h j os =>
    simp only [Scan.taken, List.mem_singleton, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact .inr ⟨r, by rw [Scan.openReads]; exact hr, w⟩
  | limit h j c o =>
    simp only [Scan.taken, List.mem_singleton, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    by_cases hz : isZeroCount c = true
    · exact .inl (.inl hz)
    · exact .inr ⟨r.lost, by rw [Scan.openReads, ite_eq_right hz]; exact List.mem_map_of_mem hr, fun _ => ⟨fun h => (List.not_mem_nil h).elim, False.elim⟩⟩
  | pivot h j cs as a vs =>
    simp only [Scan.taken, List.mem_singleton, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact .inr ⟨_, by rw [Scan.openReads]; exact List.mem_append_left _ (List.mem_map_of_mem hr), within_through w⟩
  | unpivot h j a b ls c ps d =>
    simp only [Scan.taken, List.mem_singleton, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact .inr ⟨_, by rw [Scan.openReads]; exact List.mem_append_left _ (List.mem_map_of_mem hr), within_through w⟩
  | sample h j a b c =>
    simp only [Scan.taken, List.mem_singleton, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact .inr ⟨_, by rw [Scan.openReads]; exact List.mem_append_left _ (List.mem_map_of_mem hr), within_through w⟩
  | _ => simp [Scan.taken] at hi

/-- 意味: 式がじかに含むものの読み取りは、計算されないか、式の読み取りである。 -/
theorem parts_open {e : Expr} {p : Fragment} {ls l : List Layer} {r : OpenRead} {ks : List ColId} (hp : (p, ls) ∈ e.parts) (hr : r ∈ p.openReads t keys ws) (w : r.Within ks l) :
    Caught ks (ls ++ l) ∨ r ∈ e.openReads t keys ws ∧ r.Within ks (ls ++ l) := by
  cases e with
  | lit => simp [Expr.parts] at hp
  | col => simp [Expr.parts] at hp
  | call f ty as =>
    obtain ⟨x, hx, e⟩ := List.mem_map.1 hp
    cases e
    cases hm : (Expr.reached f as).getD x.2 true with
    | false => exact .inl (.inl rfl)
    | true => exact .inr ⟨by rw [Expr.openReads]; exact mem_reachedOpen (List.mem_zipIdx_iff_getElem?.1 hx) hm hr, w⟩
  | cast ty a sf =>
    simp only [Expr.parts, List.mem_singleton, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    exact .inr ⟨by rw [Expr.openReads]; exact hr, w⟩
  | getField ty a k =>
    simp only [Expr.parts, List.mem_singleton, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    exact .inr ⟨by rw [Expr.openReads]; exact hr, w⟩
  | makeStruct ty as =>
    obtain ⟨x, hx, e⟩ := List.mem_map.1 hp
    cases e
    exact .inr ⟨by rw [Expr.openReads, allOpen_eq]; exact List.mem_flatMap.2 ⟨x, hx, hr⟩, w⟩
  | subquery ty k ps i s =>
    simp only [Expr.parts, List.mem_append, List.mem_singleton, Prod.mk.injEq] at hp
    rcases hp with hp | ⟨rfl, rfl⟩
    · cases i with
      | none => simp at hp
      | some a =>
        simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        exact .inr ⟨by rw [Expr.openReads]; exact List.mem_append_left _ hr, w⟩
    · cases i with
      | none => exact .inr ⟨by rw [Expr.openReads]; exact hr, w⟩
      | some a => exact .inr ⟨by rw [Expr.openReads]; exact List.mem_append_right _ hr, w⟩
  | withExpr ty vs a b =>
    simp only [Expr.parts, List.mem_append, List.mem_singleton, Prod.mk.injEq, List.mem_map] at hp
    rw [Expr.openReads, columnsOpen_eq]
    rcases hp with ⟨v, hv, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inr ⟨List.mem_append_left _ (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem hv, hr⟩), w⟩
    · exact .inr ⟨List.mem_append_right _ hr, w⟩

/-- 意味: 道の先の読み取りは、道の上にあるものに絞られるか計算されず、そうでなければ、調べる関数の挙げるもの（`Fragment.openReads`）の 1 つで、その列は、道の上で分割の列を持つ。 -/
theorem ReadWay.listed {g : Head} {ws : List (String × Scan)} {p : Fragment} {l : List Layer} (h : ReadWay t g ws p l) :
    Caught (g.splits keys) l ∨ ∃ r ∈ p.openReads t keys (withReads t keys ws), r.Within (g.splits keys) l := by
  induction h with
  | read =>
    refine .inr ⟨⟨g.splits keys⟩, ?_, fun _ => .rfl⟩
    rw [Fragment.openReads, Scan.openReads, ite_eq_right (by simp)]
    exact .head _
  | @input ws s i ls l hi _ ih =>
    rcases ih with ih | ⟨r, hr, w⟩
    · refine .inl ?_
      clear hi
      induction ls with
      | nil => exact ih
      | cons a ls ih => cases a <;> first | exact .inr ih | exact ih
    · exact taken_open hi hr w
  | @inside ws s e l he hp ih =>
    rcases ih with ih | ⟨r, hr, w⟩
    · exact .inl ih
    · exact (exprs_open he hr).imp (fun hn => (never_caught hn hp : Caught _ l)) fun h => ⟨_, h, within_nil⟩
  | @named pre m s ws h l hn _ ih =>
    rcases ih with ih | ⟨r, hr, w⟩
    · exact .inl ih
    · refine .inr ⟨r.renamed s.head.all h.all, ?_, within_renamed w⟩
      rw [Fragment.openReads, Scan.openReads, withReads_lookup hn]
      exact List.mem_map_of_mem (List.mem_eraseDups.2 hr)
  | withs _ ih =>
    refine ih.imp id fun ⟨r, hr, w⟩ => ⟨r, ?_, w⟩
    rw [Fragment.openReads, Scan.openReads, entriesOpen_eq]; exact hr
  | @part ws e p ls l hm _ ih =>
    rcases ih with ih | ⟨r, hr, w⟩
    · refine .inl ?_
      clear hm
      induction ls with
      | nil => exact ih
      | cons a ls ih => cases a <;> first | exact .inr ih | exact ih
    · exact (parts_open hm hr w).imp id fun h => ⟨r, h⟩

/-- 意味: `ks` と `ks'` が同じ列を含むなら、どの並びの上でも、同じ列が分割の列を持つ。 -/
theorem holds_congr {ks ks' : List ColId} (h : ∀ i, i ∈ ks ↔ i ∈ ks') : ∀ (l : List Layer) (i : ColId), HoldsSplit ks l i ↔ HoldsSplit ks' l i
  | [], i => h i
  | .cond _ :: l, i | .cut _ :: l, i => holds_congr h l i
  | .carry .. :: l, i => by simp only [HoldsSplit, holds_congr h l]
  | .rename .. :: l, i => by simp only [HoldsSplit, holds_congr h l]
  | .apart :: _, _ => .rfl

theorem caught_congr {ks ks' : List ColId} (h : ∀ i, i ∈ ks ↔ i ∈ ks') : ∀ l : List Layer, Caught ks l ↔ Caught ks' l
  | [] => .rfl
  | .cond _ :: l => by simp only [Caught, holds_congr h l, caught_congr h l]
  | .cut _ :: l => by simp only [Caught, caught_congr h l]
  | .carry .. :: l | .rename .. :: l | .apart :: l => caught_congr h l

/-- 意味: 名前の並び `a` と `b` が同じ名前を含むなら、分割の列でありうる列は同じである。 -/
theorem splits_congr {a b : List String} (h : ∀ k, k ∈ a ↔ k ∈ b) (g : Head) (i : ColId) : i ∈ g.splits (some a) ↔ i ∈ g.splits (some b) := by
  have e : (g.all.filter fun c => (some a).any (·.contains c.name.toLower)) = g.all.filter fun c => (some b).any (·.contains c.name.toLower) :=
    List.filter_congr fun c _ => Bool.eq_iff_iff.2 (by simp only [Option.any_some, List.contains_iff_mem, h])
  have n : (some a != some ([] : List String)) = (some b != some []) := by
    cases a with
    | nil => cases b with
      | nil => rfl
      | cons y b => exact absurd ((h y).2 (.head _)) (List.not_mem_nil)
    | cons x a => cases b with
      | nil => exact absurd ((h x).1 (.head _)) (List.not_mem_nil)
      | cons y b => rfl
  unfold Head.splits; rw [e, n]

/-- **The walk overlooks no read.**

題名: 絞り込みの無い読み取りが 1 つも挙がらない問い合わせでは、テーブルを読むどの場所でも、どれだけ深くても、上のどれかの条件が分割の列を絞っているか、その読み取りは計算されない

述べていないこと: BigQuery が、その条件を絞り込みと認めること。どこからも参照されない `WITH` の中の読み取り（ほかの検査が絞っていると分からなければ、前提が残る）。

変数:
* `t` — テーブルの名前
* `keys` — 分割の列でありうる列の名前（小文字）。例: `d` だけの並び
* `s` — 走査
* `g` — 読むテーブルの列
* `l` — 読み取りの上にあるもの。外側が先 -/
theorem Scan.openReads_places {s : Scan} (h : s.openReads t keys [] = []) {g : Head} {l : List Layer} (p : ReadWay t g [] (.scan s) l) : Caught (g.splits keys) l :=
  (p.listed (keys := keys)).resolve_right fun ⟨r, hr, _⟩ => by
    rw [show (Fragment.scan s).openReads t keys (withReads t keys []) = [] from h] at hr; exact List.not_mem_nil hr

end

end Flowtract.GoogleSql.Tree
