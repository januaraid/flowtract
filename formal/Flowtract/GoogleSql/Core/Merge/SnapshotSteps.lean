import Flowtract.GoogleSql.Core.Merge.Snapshot
import Flowtract.GoogleSql.Core.Merge.Rows
import Flowtract.GoogleSql.Core.Keeps

/-!
# Flowtract.GoogleSql.Core.Merge.SnapshotSteps — a run of a dbt snapshot, statement by statement

`Merge.Snapshot` says what the conditions of a snapshot mean. Here are the two statements as a whole:

* `Snapshot.staged` — the staging query: which rows are staged (exactly those), and that no identifier and no new key is staged twice;
* `Snapshot.merge_steps` — the MERGE: it does not fail, and afterwards the table is a list of records again, at most one of them open for a key; every record is one from
  before, one ended or one staged (`from'`), and none of these is missing (`Snapshot.Kept`), except a new row whose identifier a record from before has: the MERGE does not add it.

An author describes the records and the rows of the snapshot's query by types of their own (`δ` and `γ`: a structure or a tuple of the values) and by functions that
write a row (`rec` and `row`). `Table.parsed` turns the rows of a table into such a list. What is left to show about the columns is then a computation (`rfl`).
-/

namespace Flowtract.GoogleSql.Core

/-- 題名: どの行も `f` の書く行なら、テーブルは、`f` で書いたリストである -/
theorem Table.parsed {δ : Type} {f : δ → Row} {P : δ → Prop} : ∀ {t : Table}, (∀ r ∈ t, ∃ d, r = f d ∧ P d) → ∃ l : List δ, t = l.map f ∧ ∀ d ∈ l, P d
  | [], _ => ⟨[], rfl, nofun⟩
  | r :: t, h => by
    obtain ⟨d, rfl, hd⟩ := h r List.mem_cons_self
    obtain ⟨l, rfl, hl⟩ := Table.parsed fun r hr => h r (List.mem_cons_of_mem _ hr)
    exact ⟨d :: l, rfl, List.forall_mem_cons.2 ⟨hd, hl⟩⟩

namespace Snapshot

/-- 意味: 一時テーブルの中身について、MERGE の後を調べるのに使うこと。`ns` は新しい記録になる行、`es` は、終わらせる記録と、それを終わらせる行の組。

* `news` — 新しい記録の鍵は重複しない。
* `ends` — 終わらせるのは、前からの開いた記録で、鍵は、それを終わらせる行の鍵である。
* `closed` — 新しい記録と同じ鍵の開いた記録は、どれも終わらせる。
* `ids` — 一時テーブルの識別子は重複しない。
* `own` — 開いた記録は、識別子で 1 つに決まる。 -/
structure Staged {β γ δ : Type} (old : List δ) (isOpen : δ → Bool) (k : δ → β) (kc : γ → β) (idr : δ → String) (idc : γ → String)
    (ns : List γ) (es : List (δ × γ)) : Prop where
  news : (ns.map kc).Nodup
  ends : ∀ x ∈ es, x.1 ∈ old ∧ isOpen x.1 = true ∧ k x.1 = kc x.2
  closed : ∀ c ∈ ns, ∀ a ∈ old, isOpen a = true → k a = kc c → ∃ c', (a, c') ∈ es
  ids : (ns.map idc ++ es.map fun x => idr x.1).Nodup
  own : ∀ a ∈ old, ∀ a' ∈ old, isOpen a = true → isOpen a' = true → idr a = idr a' → a = a'

/-- 意味: MERGE の後の記録 `after` に、在るはずの記録がすべて在ること。記録は、書かれた行（`rec`）として述べる。

* `rest` — 終わらせなかった、前からの記録は、そのまま在る。
* `ended` — 終わらせる記録は、終わりの時刻の付いた形で在る。
* `born` — 新しい記録は在る。ただし、前からの記録のどれかと識別子が同じ行は、MERGE が追加しない。識別子は鍵と時刻から作るので、これが起こりうるのは、終わった
  記録と同じ鍵と時刻の行が、もう 1 度来たときである（`apart` が述べるのは、開いた記録についてだけである）。 -/
structure Kept {γ δ : Type} (rec : δ → Row) (idr : δ → String) (idc : γ → String) (close : δ → γ → δ) (born : γ → δ) (old : List δ) (ns : List γ) (es : List (δ × γ))
    (after : List δ) : Prop where
  rest : ∀ d ∈ old, (∀ x ∈ es, x.1 ≠ d) → rec d ∈ after.map rec
  ended : ∀ x ∈ es, rec (close x.1 x.2) ∈ after.map rec
  born : ∀ c ∈ ns, (∀ d ∈ old, idr d ≠ idc c) → rec (born c) ∈ after.map rec

/-- 意味: dbt の一時テーブルの問い合わせの、片側。結合の行から、3 段の SELECT で行を作る。 -/
abbrev select (p₁ p₂ p₃ : List Expr) (q : Rel) : Rel := .project p₁ (.project p₂ (.project p₃ q))
/-- 意味: `select` が、結合の行 `r` から作る行。 -/
abbrev selected (env : Env) (p₁ p₂ p₃ : List Expr) (r : Row) : Row :=
  rowOf (exprsOf env (Row.full []) p₁) (rowOf (exprsOf env (Row.full []) p₂) (rowOf (exprsOf env (Row.full []) p₃) r))

section
variable {w : World} {db : Database} {ch : Choice} {s : Site} {β γ δ : Type} {T : String} {Q : Rel} {es₁ es₂ os p₁ p₂ p₃ q₁ q₂ q₃ : List Expr}
  {op cond on₁ on₂ : Expr} {cs : List γ} {old : List δ} {row : γ → Row} {rec : δ → Row} {isOpen : δ → Bool} {k : δ → β} {kc : γ → β}

theorem select_rows {q : Rel} (h : ((select p₁ p₂ p₃ q).den w db ch s (Row.full [])).errs = []) : ∃ ch' s', (q.den w db ch' s' (Row.full [])).errs = [] ∧
    ((select p₁ p₂ p₃ q).den w db ch s (Row.full [])).rows = (q.den w db ch' s' (Row.full [])).rows.map (selected w.env p₁ p₂ p₃) := by
  obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) h
  obtain ⟨h2, r2⟩ := Rel.project_rows (o := []) h1
  obtain ⟨h3, r3⟩ := Rel.project_rows (o := []) h2
  exact ⟨_, _, h3, by rw [r1, r2, r3, List.map_map, List.map_map]; rfl⟩

/-- The rows made from a list without a double key, one row at most for each member, are written by `f` out of a list without a double key. -/
private theorem parsed_keyed {ε ζ : Type} {f : ζ → Row} {g : ε → β} {g' : ζ → β} {P : ε → ζ → Prop} {F : ε → List Row} : ∀ {xs : List ε}, (xs.map g).Nodup →
    (∀ x ∈ xs, F x = [] ∨ ∃ z, F x = [f z] ∧ P x z ∧ g' z = g x) → ∃ ys : List ζ, xs.flatMap F = ys.map f ∧ (∀ y ∈ ys, ∃ x ∈ xs, P x y ∧ g' y = g x) ∧
      (ys.map g').Nodup ∧ ∀ x ∈ xs, F x ≠ [] → ∃ y ∈ ys, P x y
  | [], _, _ => ⟨[], rfl, nofun, .nil, nofun⟩
  | x :: xs, nd, h => by
    rw [List.map_cons, List.nodup_cons] at nd
    obtain ⟨ys, e, h1, h2, h3⟩ := parsed_keyed nd.2 fun x hx => h x (List.mem_cons_of_mem _ hx)
    have up : ∀ y ∈ ys, ∃ x' ∈ x :: xs, P x' y ∧ g' y = g x' := fun y hy => let ⟨x', hx, p⟩ := h1 y hy; ⟨x', List.mem_cons_of_mem _ hx, p⟩
    rcases h x List.mem_cons_self with hx | ⟨z, hx, pz, gz⟩
    · refine ⟨ys, by rw [List.flatMap_cons, hx, e]; rfl, up, h2, fun y hy ne => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact absurd hx ne
      · exact h3 y hy ne
    · refine ⟨z :: ys, by rw [List.flatMap_cons, hx, e]; rfl, ?_, ?_, fun y hy ne => ?_⟩
      · exact List.forall_mem_cons.2 ⟨⟨x, List.mem_cons_self, pz, gz⟩, up⟩
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => nd.1 ?_, h2⟩
        obtain ⟨y, hy, e⟩ := List.mem_map.1 hm
        obtain ⟨x', hx', -, e'⟩ := h1 y hy
        exact (gz ▸ e ▸ e' : g x = g x') ▸ List.mem_map_of_mem hx'
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨z, List.mem_cons_self, pz⟩
        · obtain ⟨y', h', p⟩ := h3 y hy ne; exact ⟨y', List.mem_cons_of_mem _ h', p⟩

/-- A row meets one open record at most, where the condition of the join asks for the key. -/
private theorem met {X : List Row} {r : δ → Row} {on : Row → Bool} {c : β} (hX : X.Perm ((old.filter isOpen).map r)) (opens : ((old.filter isOpen).map k).Nodup)
    (key : ∀ a ∈ old, isOpen a = true → on (r a) = true → k a = c) :
    (X.filter on = [] ∧ ∀ a ∈ old, isOpen a = true → on (r a) = false) ∨ ∃ a ∈ old, isOpen a = true ∧ X.filter on = [r a] ∧ on (r a) = true := by
  have p := hX.filter on
  rw [List.filter_map] at p
  have nd := (List.filter_sublist (p := on ∘ r).map k).nodup opens
  match e : (old.filter isOpen).filter (on ∘ r) with
  | [] =>
    rw [e] at p
    exact .inl ⟨p.eq_nil, fun a ha ho => by simpa using List.filter_eq_nil_iff.1 e a (List.mem_filter.2 ⟨ha, ho⟩)⟩
  | [a] =>
    rw [e] at p
    have h : a ∈ (old.filter isOpen).filter (on ∘ r) := e ▸ List.mem_singleton.2 rfl
    obtain ⟨h1, h2⟩ := List.mem_filter.1 h
    exact .inr ⟨a, (List.mem_filter.1 h1).1, (List.mem_filter.1 h1).2, p.eq_singleton, h2⟩
  | a :: b :: l =>
    have h : ∀ x ∈ a :: b :: l, k x = c := fun x hx => by
      obtain ⟨h1, h2⟩ := List.mem_filter.1 (e ▸ hx)
      exact key x (List.mem_filter.1 h1).1 (List.mem_filter.1 h1).2 h2
    rw [e] at nd
    simp [h a (by simp), h b (by simp)] at nd

/-- 題名: snapshot の差分を求める文は、新しい記録になる行と、開いた記録を終わらせる行とを、重複なく作る

**The staging query of a snapshot, as a whole**, for the strategies `check` and `timestamp`. It joins the rows of the snapshot's query (`Q`, the list `cs`) with
the open records twice. Of a row a new record is staged where its key has no open record or `late` holds of the two; of an open record its end where `late` holds of the
row with its key. `late` is what the strategy calls a change: another value (`check`), an earlier time (`timestamp`).

結論は、一時テーブルの行の一覧、`Staged`、そして `ns` と `es` が何から成るかである。`ns` の行と `es` の組は、どれも変わった行であり（3 つめと 4 つめ）、逆に、
変わった行はどれも `ns` に、終わるべき開いた記録はどれも `es` に在る（5 つめと 6 つめ）。5 つめの、開いた記録の無い行を選ぶ条件が成り立つことは、`Snapshot.insertIf_absent` で示せる。

述べていないこと: `hard_deletes` が `ignore`（既定）でない snapshot。問い合わせに無くなった鍵の記録も終わらせるので、3 つめの部分を UNION し、問い合わせの形が違う。`dbt_valid_to_current` か、
一覧の `unique_key` のある snapshot の問い合わせがこの形になるかは、確かめていない。

変数:
* `row`、`rec` — 問い合わせの行と、テーブルの記録を書く関数。`kc`、`k` は、その鍵
* `hQ` — 問い合わせの行は、いつ評価しても `cs` である。2 回評価されるので要る
* `l₁`、`l₂`、`r` — 結合する行。`left₁`、`left₂`、`right` は、それを式から求めること
* `on₁`、`new₁` — 挿入する側の、結合の条件と、選ぶ条件の意味（`Snapshot.insertIf_iff`）
* `on₂'` — 終わらせる側の、結合の条件の意味（`Snapshot.endIf_iff`）
* `out₁`、`out₂` — 一時テーブルの行
* `idc_inj`、`idr_inj`、`apart` — 識別子が同じなら、鍵が同じであり、記録を終わらせる行の識別子は、新しい記録のものと違う（`Snapshot.recordId_inj`） -/
theorem staged {wl wr wl' wr' : Nat} {late : δ → γ → Bool} {l₁ l₂ fresh : γ → Row} {r : δ → Row} {ended : δ → γ → Row} {idr : δ → String} {idc : γ → String}
    (h : ((Rel.union (select p₁ p₂ p₃ (.filter cond (.join .left wl wr on₁ (.project es₁ Q) (.project os (.filter op (.scan T))))))
      (select q₁ q₂ q₃ (.join .inner wl' wr' on₂ (.project es₂ Q) (.project os (.filter op (.scan T)))))).den w db ch s (Row.full [])).errs = [])
    (hQ : ∀ ch s, (Q.den w db ch s (Row.full [])).errs = [] → (Q.den w db ch s (Row.full [])).rows.Perm (cs.map row)) (hT : db T = some (old.map rec))
    (keys : (cs.map kc).Nodup) (opens : ((old.filter isOpen).map k).Nodup)
    (isOp : ∀ a ∈ old, (op.eval w.env (Row.full []) (rec a).full).val.isTrue = isOpen a)
    (left₁ : ∀ c ∈ cs, rowOf (exprsOf w.env (Row.full []) es₁) (row c) = l₁ c) (left₂ : ∀ c ∈ cs, rowOf (exprsOf w.env (Row.full []) es₂) (row c) = l₂ c)
    (right : ∀ a ∈ old, isOpen a = true → rowOf (exprsOf w.env (Row.full []) os) (rec a) = r a)
    (on₁' : ∀ c ∈ cs, ∀ a ∈ old, isOpen a = true → ((on₁.eval w.env (Row.full []) (l₁ c ++ r a).full).val.isTrue = true ↔ k a = kc c))
    (new₁ : ∀ c ∈ cs, ∀ a ∈ old, isOpen a = true → k a = kc c → (cond.eval w.env (Row.full []) (l₁ c ++ r a).full).val.isTrue = late a c)
    (on₂' : ∀ c ∈ cs, ∀ a ∈ old, isOpen a = true → ((on₂.eval w.env (Row.full []) (l₂ c ++ r a).full).val.isTrue = true ↔ k a = kc c ∧ late a c = true))
    (out₁ : ∀ c ∈ cs, selected w.env p₁ p₂ p₃ (l₁ c ++ nulls wr) = fresh c ∧ ∀ a ∈ old, isOpen a = true → selected w.env p₁ p₂ p₃ (l₁ c ++ r a) = fresh c)
    (out₂ : ∀ c ∈ cs, ∀ a ∈ old, isOpen a = true → selected w.env q₁ q₂ q₃ (l₂ c ++ r a) = ended a c)
    (idc_inj : ∀ c ∈ cs, ∀ c' ∈ cs, idc c = idc c' → kc c = kc c')
    (idr_inj : ∀ a ∈ old, ∀ a' ∈ old, isOpen a = true → isOpen a' = true → idr a = idr a' → k a = k a')
    (apart : ∀ c ∈ cs, ∀ a ∈ old, isOpen a = true → idc c = idr a → k a = kc c ∧ late a c = false) :
    ∃ (ns : List γ) (es : List (δ × γ)), ((Rel.union (select p₁ p₂ p₃ (.filter cond (.join .left wl wr on₁ (.project es₁ Q) (.project os (.filter op (.scan T))))))
      (select q₁ q₂ q₃ (.join .inner wl' wr' on₂ (.project es₂ Q) (.project os (.filter op (.scan T)))))).den w db ch s (Row.full [])).rows.Perm
        (ns.map fresh ++ es.map fun x => ended x.1 x.2) ∧ Staged old isOpen k kc idr idc ns es ∧ (∀ c ∈ ns, c ∈ cs) ∧ (∀ x ∈ es, x.2 ∈ cs ∧ late x.1 x.2 = true) ∧
        (∀ c ∈ cs, (cond.eval w.env (Row.full []) (l₁ c ++ nulls wr).full).val.isTrue = true → (∀ a ∈ old, isOpen a = true → k a = kc c → late a c = true) → c ∈ ns) ∧
        ∀ c ∈ cs, ∀ a ∈ old, isOpen a = true → k a = kc c → late a c = true → (a, c) ∈ es := by
  -- the sides of the joins
  have R : ∀ ch s, ((Rel.project os (.filter op (.scan T))).den w db ch s (Row.full [])).errs = [] →
      ((Rel.project os (.filter op (.scan T))).den w db ch s (Row.full [])).rows.Perm ((old.filter isOpen).map r) := fun ch s h => by
    obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) h
    obtain ⟨-, r2⟩ := Rel.filter_rows (o := []) h1
    rw [r1, r2]
    refine (((Rel.scan_rows hT).filter _).map _).trans (.of_eq ?_)
    rw [List.filter_map, List.map_map, show List.filter ((fun r => (op.eval w.env (Row.full []) r.full).val.isTrue) ∘ rec) old = old.filter isOpen from List.filter_congr isOp]
    exact List.map_congr_left fun a ha => right a (List.mem_filter.1 ha).1 (List.mem_filter.1 ha).2
  have L : ∀ {es : List Expr} {l : γ → Row}, (∀ c ∈ cs, rowOf (exprsOf w.env (Row.full []) es) (row c) = l c) → ∀ ch s,
      ((Rel.project es Q).den w db ch s (Row.full [])).errs = [] → ((Rel.project es Q).den w db ch s (Row.full [])).rows.Perm (cs.map l) := fun hl ch s h => by
    obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) h
    rw [r1]
    refine ((hQ _ _ h1).map _).trans (.of_eq ?_)
    rw [List.map_map]; exact List.map_congr_left hl
  have mo : ∀ {a}, a ∈ old.filter isOpen → a ∈ old ∧ isOpen a = true := fun h => List.mem_filter.1 h
  obtain ⟨h1, h2, e⟩ := Rel.union_rows (o := []) h
  obtain ⟨c1, s1, h3, e1⟩ := select_rows h1
  obtain ⟨c2, s2, h4, e2⟩ := select_rows h2
  obtain ⟨h5, e3⟩ := Rel.filter_rows (o := []) h3
  obtain ⟨h6, h7, e4⟩ := Rel.left_rows (o := []) h5
  obtain ⟨h8, h9, e5⟩ := Rel.join_rows (o := []) h4
  have Lᵢ := L left₁ _ _ h6
  have Rᵢ := R _ _ h7
  have Lₑ := L left₂ _ _ h8
  have Rₑ := R _ _ h9
  -- what one row of the query gives on each side
  have pos : ∀ x : Row, (cond.eval w.env (Row.full []) x.full).val.isTrue = true → ([x].filter fun r => (cond.eval w.env (Row.full []) r.full).val.isTrue).map
      (selected w.env p₁ p₂ p₃) = [selected w.env p₁ p₂ p₃ x] := fun x h => by simp only [List.filter_cons, h, ↓reduceIte, List.filter_nil]; rfl
  have neg : ∀ x : Row, ¬ (cond.eval w.env (Row.full []) x.full).val.isTrue = true → ([x].filter fun r => (cond.eval w.env (Row.full []) r.full).val.isTrue).map
      (selected w.env p₁ p₂ p₃) = [] := fun x h => by simp only [List.filter_cons, h, List.filter_nil]; rfl
  obtain ⟨ns, en, n1, n2, n3⟩ := parsed_keyed (f := fresh) (g' := kc) (P := fun c z => z = c ∧ ∀ a ∈ old, isOpen a = true → k a = kc c → late a c = true)
      (F := fun c => ((Den.leftRows true wr (l₁ c) (Den.matched (on₁.eval w.env (Row.full [])) (l₁ c) _)).filter fun r =>
        (cond.eval w.env (Row.full []) r.full).val.isTrue).map (selected w.env p₁ p₂ p₃)) keys fun c hc => by
    have o := out₁ c hc
    rcases met (on := fun b => (on₁.eval w.env (Row.full []) (l₁ c ++ b).full).val.isTrue) Rᵢ opens (fun a ha ho => (on₁' c hc a ha ho).1) with
      ⟨e, no⟩ | ⟨a, ha, ho, e, yes⟩ <;> rw [Den.matched, e]
    · by_cases t : (cond.eval w.env (Row.full []) (l₁ c ++ nulls wr).full).val.isTrue = true
      · refine .inr ⟨c, (pos _ t).trans (by rw [o.1]), ⟨rfl, fun a ha ho e => ?_⟩, rfl⟩
        have := (on₁' c hc a ha ho).2 e
        rw [no a ha ho] at this; cases this
      · exact .inl (neg _ t)
    · have ka := (on₁' c hc a ha ho).1 yes
      have n := new₁ c hc a ha ho ka
      cases t : late a c
      · exact .inl (neg _ (by rw [n, t]; decide))
      · refine .inr ⟨c, (pos _ (n.trans t)).trans (by rw [o.2 a ha ho]), ⟨rfl, fun b hb hb' e => ?_⟩, rfl⟩
        rw [eq_of_key opens (List.mem_filter.2 ⟨hb, hb'⟩) (List.mem_filter.2 ⟨ha, ho⟩) (e.trans ka.symm)]; exact t
  obtain ⟨es, ee, m1, m2, m3⟩ := parsed_keyed (f := fun x : δ × γ => ended x.1 x.2) (g' := fun x => kc x.2)
      (P := fun c x => x.2 = c ∧ x.1 ∈ old ∧ isOpen x.1 = true ∧ k x.1 = kc x.2 ∧ late x.1 x.2 = true)
      (F := fun c => ((Den.matched (on₂.eval w.env (Row.full [])) (l₂ c) _).map (l₂ c ++ ·)).map (selected w.env q₁ q₂ q₃)) keys fun c hc => by
    rcases met (on := fun b => (on₂.eval w.env (Row.full []) (l₂ c ++ b).full).val.isTrue) Rₑ opens (fun a ha ho h => ((on₂' c hc a ha ho).1 h).1) with
      ⟨e, -⟩ | ⟨a, ha, ho, e, yes⟩ <;> rw [Den.matched, e]
    · exact .inl rfl
    · have t := (on₂' c hc a ha ho).1 yes
      exact .inr ⟨(a, c), by simp [out₂ c hc a ha ho], ⟨rfl, ha, ho, t.1, t.2⟩, rfl⟩
  have hn : ∀ c ∈ ns, c ∈ cs ∧ ∀ a ∈ old, isOpen a = true → k a = kc c → late a c = true := fun c hc => by
    obtain ⟨c', h', ⟨rfl, h⟩, -⟩ := n1 c hc; exact ⟨h', h⟩
  have he : ∀ x ∈ es, x.2 ∈ cs ∧ x.1 ∈ old ∧ isOpen x.1 = true ∧ k x.1 = kc x.2 ∧ late x.1 x.2 = true := fun x hx => by
    obtain ⟨c', h', ⟨rfl, h⟩, -⟩ := m1 x hx; exact ⟨h', h⟩
  refine ⟨ns, es, ?_, ⟨n2, fun x hx => ⟨(he x hx).2.1, (he x hx).2.2.1, (he x hx).2.2.2.1⟩, fun c hc a ha ho ka => ?_, ?_,
    fun a ha a' ha' ho ho' e => eq_of_key opens (List.mem_filter.2 ⟨ha, ho⟩) (List.mem_filter.2 ⟨ha', ho'⟩) (idr_inj a ha a' ha' ho ho' e)⟩,
    fun c hc => (hn c hc).1, fun x hx => ⟨(he x hx).1, (he x hx).2.2.2.2⟩, fun c hc absent all => ?_, fun c hc a ha ho ka t => ?_⟩
  · rw [e, e1, e2, e3, e4, e5, ← en, ← ee]
    refine List.Perm.append ?_ ?_
    · refine (((Lᵢ.flatMap_right _).filter _).map _).trans (.of_eq ?_)
      rw [List.flatMap_map, List.filter_flatMap, List.map_flatMap]
    · refine ((Lₑ.flatMap_right _).map _).trans (.of_eq ?_)
      rw [List.flatMap_map, List.map_flatMap]
  · -- a new record of a key with an open record: that record is ended
    obtain ⟨h1, h2⟩ := hn c hc
    have yes := (on₂' c h1 a ha ho).2 ⟨ka, h2 a ha ho ka⟩
    obtain ⟨x, hx, rfl, h3, h4, h5, -⟩ := m3 c h1 fun e => by
      simp only [List.map_eq_nil_iff] at e
      exact List.filter_eq_nil_iff.1 e (r a) (Rₑ.mem_iff.2 (List.mem_map_of_mem (List.mem_filter.2 ⟨ha, ho⟩))) yes
    rw [eq_of_key opens (List.mem_filter.2 ⟨ha, ho⟩) (List.mem_filter.2 ⟨h3, h4⟩) (ka.trans h5.symm)]
    exact ⟨_, hx⟩
  · refine List.nodup_append.2 ⟨List.pairwise_map.2 ((List.pairwise_map.1 n2).imp_of_mem fun ha hb ne e => ne (idc_inj _ (hn _ ha).1 _ (hn _ hb).1 e)),
      List.pairwise_map.2 ((List.pairwise_map.1 m2).imp_of_mem fun {a b} ha hb ne e => ne ?_), ?_⟩
    · rintro x hx y hy rfl
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      obtain ⟨z, hz, e⟩ := List.mem_map.1 hy
      have hz := (he z hz).2
      obtain ⟨h1, h2⟩ := apart c (hn c hc).1 z.1 hz.1 hz.2.1 e.symm
      rw [(hn c hc).2 _ hz.1 hz.2.1 h1] at h2; cases h2
    · have ha := (he a ha).2; have hb := (he b hb).2
      exact ha.2.2.1.symm.trans ((idr_inj _ ha.1 _ hb.1 ha.2.1 hb.2.1 e).trans hb.2.2.1)
  · -- every new or changed row is staged
    obtain ⟨_, h', rfl, -⟩ := n3 c hc (by
      have o := out₁ c hc
      rcases met (on := fun b => (on₁.eval w.env (Row.full []) (l₁ c ++ b).full).val.isTrue) Rᵢ opens (fun a ha ho => (on₁' c hc a ha ho).1) with
        ⟨e, -⟩ | ⟨a, ha, ho, e, yes⟩ <;> rw [Den.matched, e]
      · exact fun e => List.cons_ne_nil _ _ ((pos _ absent).symm.trans e)
      · have ka := (on₁' c hc a ha ho).1 yes
        exact fun e => List.cons_ne_nil _ _ ((pos _ ((new₁ c hc a ha ho ka).trans (all a ha ho ka))).symm.trans e))
    exact h'
  · -- every open record of a changed row is ended
    have yes := (on₂' c hc a ha ho).2 ⟨ka, t⟩
    obtain ⟨x, hx, rfl, h3, h4, h5, -⟩ := m3 c hc fun e => by
      simp only [List.map_eq_nil_iff] at e
      exact List.filter_eq_nil_iff.1 e (r a) (Rₑ.mem_iff.2 (List.mem_map_of_mem (List.mem_filter.2 ⟨ha, ho⟩))) yes
    rw [eq_of_key opens (List.mem_filter.2 ⟨ha, ho⟩) (List.mem_filter.2 ⟨h3, h4⟩) (ka.trans h5.symm)]
    exact hx

end

/-! ### The MERGE -/

open Merge (Shape num tt pair half lone intOf)

abbrev text (s : String) : Expr := .lit .string (some (.str s))
/-- 意味: 新しい値。句 1（終わらせる）なら列 `i`、句 2（挿入する）なら列 `j`。`v` は、句の番号の列。 -/
abbrev pick (v i j : Nat) (t : SqlType) : Expr := .ite (.call .eq [.col v, num 1]) (.col i) (.ite (.call .eq [.col v, num 2]) (.col j) (.lit t none))

/-- 意味: dbt の snapshot の MERGE。`n` は snapshot の問い合わせの列の数、`ts` はその型。

テーブルの列は、問い合わせの `n` 個と、`dbt_scd_id`（列 `n`）、`dbt_updated_at`、`dbt_valid_from`、`dbt_valid_to`（列 `n + 3`）。一時テーブルの列は、
`dbt_change_type`、問い合わせの `n` 個、`dbt_unique_key`、`dbt_updated_at`、`dbt_valid_from`、`dbt_valid_to`（列 `n + 4`）、`dbt_scd_id`（列 `n + 5`）。 -/
def shape (n : Nat) (ts : List SqlType) : Shape where
  n := n + 4
  m := n + 6
  on := .call .eq [.col (n + 6 + (n + 5)), .col n]
  act := .ite (.col (n + 5))
    (.ite (.col (n + 6 + (n + 6))) (.ite (.conn false [.call .isNull [.col (n + 3)], .conn true [.call .eq [.col (n + 6), text "update"], .call .eq [.col (n + 6), text "delete"]]])
      (num 1) (num 0)) (num 0))
    (.ite (.call .eq [.col (n + 6), text "insert"]) (num 2) (num 0))
  vals := (ts.zipIdx.map fun x => pick (n + 6 + (n + 7)) x.2 (n + 6 + (x.2 + 1)) x.1) ++
    [pick (n + 6 + (n + 7)) n (n + 6 + (n + 5)) .string, pick (n + 6 + (n + 7)) (n + 1) (n + 6 + (n + 2)) .timestamp,
      pick (n + 6 + (n + 7)) (n + 2) (n + 6 + (n + 3)) .timestamp, pick (n + 6 + (n + 7)) (n + 6 + (n + 4)) (n + 6 + (n + 4)) .timestamp]
  ws := [1, 2]

/-- 意味: 列 `i` の値。無ければ NULL。 -/
abbrev cellOf (r : Row) (i : Nat) : Value := r[i]?.getD none
/-- 意味: 終わらせた記録。`a` の `dbt_valid_to` を、終わらせる行 `b` のものにする。 -/
abbrev closedRow (n : Nat) (a b : Row) : Row := a.take (n + 3) ++ [cellOf b (n + 4)]
/-- 意味: 入れる行 `b` から作る記録。 -/
abbrev bornRow (n : Nat) (b : Row) : Row := (b.drop 1).take n ++ [cellOf b (n + 5), cellOf b (n + 2), cellOf b (n + 3), cellOf b (n + 4)]

section cells
variable {n : Nat} {ts : List SqlType} {env : Env} {r a b : Row} {v : Value} {t : String}

private theorem text_eq {i : Nat} {u : String} (h : r[i]? = some (some (.str t))) :
    (Expr.call .eq [.col i, text u]).eval env [] r.full = .pure (some (.bool (decide (t = u)))) := by
  simp only [Expr.eval, Expr.evalList, cellAt_full h, EDen.pure, EDen.call, EDen.ofRes, List.all_cons, List.all_nil, Bool.and_self, ↓reduceIte, List.map_cons, List.map_nil,
    show Fn.app env .eq [some (.str t), some (.str u)] = equal [some (.str t), some (.str u)] from rfl, equal_alike (u := some (.str t)) (v := some (.str u)) rfl]
  simp

private theorem ite_eval {x y z : Expr} : (Expr.ite x y z).eval env [] r.full = EDen.ite (x.eval env [] r.full) (y.eval env [] r.full) (z.eval env [] r.full) := by rw [Expr.eval]

private theorem two_eval {x y : Expr} : Expr.evalList env [] r.full [x, y] = [x.eval env [] r.full, y.eval env [] r.full] := by
  rw [Expr.evalList, Expr.evalList, Expr.evalList]

private theorem conn_eval {k : Bool} {x y : Expr} : (Expr.conn k [x, y]).eval env [] r.full = EDen.conn k [x.eval env [] r.full, y.eval env [] r.full] := by
  rw [Expr.eval, two_eval]

private theorem col_eval {i : Nat} (h : r[i]? = some v) : (Expr.col i).eval env [] r.full = .pure v := by rw [Expr.eval, cellAt_full h]

private theorem act_both (h5 : r[n + 5]? = some tt) (h12 : r[n + 6 + (n + 6)]? = some tt) (h3 : r[n + 3]? = some v) (h6 : r[n + 6]? = some (some (.str t))) :
    ((shape n ts).act.eval env [] r.full).val = some (.int (if v = none ∧ (t = "update" ∨ t = "delete") then 1 else 0)) := by
  have hn : (Expr.call .isNull [.col (n + 3)]).eval env [] r.full = .pure (some (.bool (decide (v = none)))) := by
    simp only [Expr.eval, Expr.evalList, cellAt_full h3]; cases v <;> rfl
  have hc : ((Expr.conn false [.call .isNull [.col (n + 3)], .conn true [.call .eq [.col (n + 6), text "update"], .call .eq [.col (n + 6), text "delete"]]]).eval env [] r.full) =
      .pure (some (.bool (decide (v = none ∧ (t = "update" ∨ t = "delete"))))) := by
    rw [conn_eval, conn_eval, hn, text_eq h6, text_eq h6]
    by_cases g1 : v = none <;> by_cases g2 : t = "update" <;> by_cases g3 : t = "delete" <;> simp only [g1, g2, g3, decide_true, decide_false] <;> rfl
  simp only [shape, ite_eval, col_eval h5, col_eval h12, hc]
  by_cases g : v = none ∧ (t = "update" ∨ t = "delete") <;> simp only [g, decide_false, ↓reduceIte] <;> rfl

private theorem act_target (h5 : r[n + 5]? = some tt) (h12 : r[n + 6 + (n + 6)]? = some none) : ((shape n ts).act.eval env [] r.full).val = some (.int 0) := by
  simp only [shape, ite_eval, col_eval h5, col_eval h12]; rfl

private theorem act_source (h5 : r[n + 5]? = some none) (h6 : r[n + 6]? = some (some (.str t))) :
    ((shape n ts).act.eval env [] r.full).val = some (.int (if t = "insert" then 2 else 0)) := by
  simp only [shape, ite_eval, col_eval h5, text_eq h6]
  by_cases g : t = "insert" <;> simp only [g, decide_true, decide_false, ↓reduceIte] <;> rfl

private theorem pick_one {p i j : Nat} {ty : SqlType} (h : r[p]? = some (some (.int 1))) : ((pick p i j ty).eval env [] r.full).val = ((Expr.col i).eval env [] r.full).val := by
  have e : (Expr.call .eq [.col p, num 1]).eval env [] r.full = .pure (some (.bool true)) := by simp only [Expr.eval, Expr.evalList, cellAt_full h]; rfl
  rw [ite_eval, e]; rfl
private theorem pick_two {p i j : Nat} {ty : SqlType} (h : r[p]? = some (some (.int 2))) : ((pick p i j ty).eval env [] r.full).val = ((Expr.col j).eval env [] r.full).val := by
  have e : (Expr.call .eq [.col p, num 1]).eval env [] r.full = .pure (some (.bool false)) := by simp only [Expr.eval, Expr.evalList, cellAt_full h]; rfl
  have e' : (Expr.call .eq [.col p, num 2]).eval env [] r.full = .pure (some (.bool true)) := by simp only [Expr.eval, Expr.evalList, cellAt_full h]; rfl
  rw [ite_eval, ite_eval, e, e']; rfl

private theorem col_val {i : Nat} (h : i < r.length) : ((Expr.col i).eval env [] r.full).val = cellOf r i := by
  rw [col_eval (List.getElem?_eq_getElem h)]; simp [cellOf, List.getElem?_eq_getElem h, EDen.pure]

private theorem written {es : List Expr} : rowOf (exprsOf env [] es) r = es.map fun e => (e.eval env [] r.full).val := by
  rw [rowOf, exprsOf, List.map_map]; rfl

private theorem take_cells {k : Nat} (h : k ≤ a.length) : a.take k = (List.range k).map (cellOf a) := by
  refine List.ext_getElem (by simp [h]) fun i h1 h2 => ?_
  have h1 : i < a.length := by simp at h1; omega
  simp [cellOf, List.getElem?_eq_getElem h1]

private theorem at_table {i : Nat} (ha : a.length = n + 4) (h : i < n + 4) : cellOf (pair a b ++ [v]) i = cellOf a i := by
  rw [cellOf, List.getElem?_append_left (by simp [pair]; omega), Merge.pair_left (by omega)]
private theorem at_source {j : Nat} (ha : a.length = n + 4) (h : j < b.length) : cellOf (pair a b ++ [v]) (n + 6 + j) = cellOf b j := by
  rw [cellOf, List.getElem?_append_left (by simp [pair]; omega), show n + 6 + j = a.length + 2 + j by omega, Merge.pair_right h]
private theorem at_lone {j : Nat} (h : j < b.length) : cellOf (lone (n + 4) b ++ [v]) (n + 6 + j) = cellOf b j := by
  rw [cellOf, List.getElem?_append_left (by simp [lone, nulls]; omega), lone, List.getElem?_append_right (by simp [nulls])]
  rw [show n + 6 + j - (nulls (n + 4 + 2)).length = j by simp [nulls], List.getElem?_append_left h]

private theorem pair_last (ha : a.length = n + 4) (hb : b.length = n + 6) : (pair a b)[n + 6 + (n + 6)]? = some tt := by
  rw [pair, List.getElem?_append_right (by simp [ha]), List.getElem?_append_right (by simp [ha, hb])]; simp [ha, hb]

/-- WHEN MATCHED: an open record gets the end of the row; otherwise nothing. -/
private theorem both_act (ha : a.length = n + 4) (hb : b.length = n + 6) (h3 : a[n + 3]? = some v) (h6 : b[0]? = some (some (.str t))) :
    (((shape n ts).rules env).both a b).1 = if v = none ∧ (t = "update" ∨ t = "delete") then 1 else 0 := by
  have h := act_both (n := n) (ts := ts) (env := env) (r := pair a b) (v := v) (t := t)
    (by simp [pair, List.getElem?_append, ha]) (pair_last ha hb)
    (by rw [Merge.pair_left (by omega), h3]) (by rw [show n + 6 = a.length + 2 + 0 by omega, Merge.pair_right (by omega), h6])
  show intOf ((shape n ts).act.eval env [] (pair a b ++ []).full).val = _
  rw [List.append_nil, h]; rfl

private theorem both_row (hts : ts.length = n) (ha : a.length = n + 4) (hb : b.length = n + 6) (h3 : a[n + 3]? = some none)
    (h6 : b[0]? = some (some (.str t))) (ht : t = "update" ∨ t = "delete") : (((shape n ts).rules env).both a b).2 = closedRow n a b := by
  have h := act_both (n := n) (ts := ts) (env := env) (r := pair a b) (v := none) (t := t)
    (by simp [pair, List.getElem?_append, ha]) (pair_last ha hb)
    (by rw [Merge.pair_left (by omega), h3]) (by rw [show n + 6 = a.length + 2 + 0 by omega, Merge.pair_right (by omega), h6])
  simp only [ht, and_self, ↓reduceIte] at h
  show rowOf (exprsOf env [] (shape n ts).vals) (pair a b ++ [((shape n ts).act.eval env [] (pair a b ++ []).full).val]) = _
  rw [List.append_nil, h]
  have len : (pair a b).length = n + 6 + (n + 7) := by simp [pair, ha, hb]; omega
  have hp : (pair a b ++ [(some (Datum.int 1) : Value)])[n + 6 + (n + 7)]? = some (some (.int 1)) := by rw [← len]; simp
  have at' : ∀ i ty j, i < n + 4 → ((pick (n + 6 + (n + 7)) i j ty).eval env [] (pair a b ++ [(some (Datum.int 1) : Value)]).full).val = cellOf a i := fun i ty j hi => by
    rw [pick_one hp, col_val (by simp [len]; omega), at_table ha hi]
  have at₂ : ∀ i ty j, i < n + 6 → ((pick (n + 6 + (n + 7)) (n + 6 + i) j ty).eval env [] (pair a b ++ [(some (Datum.int 1) : Value)]).full).val = cellOf b i := fun i ty j hi => by
    rw [pick_one hp, col_val (by simp [len]; omega), at_source ha (by omega)]
  have e : (ts.zipIdx.map fun x => pick (n + 6 + (n + 7)) x.2 (n + 6 + (x.2 + 1)) x.1).map (fun e => (e.eval env [] (pair a b ++ [(some (Datum.int 1) : Value)]).full).val) =
      (List.range n).map (cellOf a) := by
    rw [List.map_map]
    refine List.ext_getElem (by simp [hts]) fun i h1 h2 => ?_
    simp only [List.length_map, List.length_range] at h2
    simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_range, Function.comp_apply, Nat.zero_add]
    exact at' i (ts[i]) _ (by omega)
  rw [written]
  generalize pair a b ++ [(some (Datum.int 1) : Value)] = R at at' at₂ e ⊢
  rw [shape, List.map_append, e, closedRow, take_cells (by omega)]
  simp only [List.map_cons, List.map_nil, at' n _ _ (by omega), at' (n + 1) _ _ (by omega), at' (n + 2) _ _ (by omega), at₂ (n + 4) _ _ (by omega),
    List.range_succ, List.map_append, List.append_assoc, List.cons_append, List.nil_append]

private theorem target_act (ha : a.length = n + 4) : (((shape n ts).rules env).target a).1 = 0 := by
  have h := act_target (n := n) (ts := ts) (env := env) (r := half (n + 6) a) (by simp [half, List.getElem?_append, ha])
    (by simp only [half, nulls]; rw [List.getElem?_append_right (by simp [ha])]; simp [ha])
  show intOf ((shape n ts).act.eval env [] (half (n + 6) a ++ []).full).val = _
  rw [List.append_nil, h]; rfl

/-- WHEN NOT MATCHED: a staged row to insert becomes a record; otherwise nothing. -/
private theorem source_act (hb : b.length = n + 6) (h6 : b[0]? = some (some (.str t))) :
    ((shape n ts).act.eval env [] (lone (n + 4) b).full).val = some (.int (if t = "insert" then 2 else 0)) := by
  refine act_source (by simp [lone, nulls, List.getElem?_append]) ?_
  rw [lone, List.getElem?_append_right (by simp [nulls])]
  simp only [nulls, List.length_replicate, Nat.sub_self]
  rw [List.getElem?_append_left (by omega), h6]

private theorem source_row (hts : ts.length = n) (hb : b.length = n + 6) (h6 : b[0]? = some (some (.str "insert"))) :
    ((shape n ts).rules env).source b = (2, bornRow n b) := by
  have h := source_act (ts := ts) (env := env) hb h6
  show (intOf ((shape n ts).act.eval env [] (lone (n + 4) b ++ []).full).val,
    rowOf (exprsOf env [] (shape n ts).vals) (lone (n + 4) b ++ [((shape n ts).act.eval env [] (lone (n + 4) b ++ []).full).val])) = _
  rw [List.append_nil, h]
  refine Prod.ext rfl ?_
  simp only [↓reduceIte]
  have len : (lone (n + 4) b).length = n + 6 + (n + 7) := by simp [lone, nulls, hb]
  have hp : (lone (n + 4) b ++ [(some (Datum.int 2) : Value)])[n + 6 + (n + 7)]? = some (some (.int 2)) := by rw [← len]; simp
  have at' : ∀ i ty j, j < n + 6 → ((pick (n + 6 + (n + 7)) i (n + 6 + j) ty).eval env [] (lone (n + 4) b ++ [(some (Datum.int 2) : Value)]).full).val = cellOf b j := fun i ty j hi => by
    rw [pick_two hp, col_val (by simp [len]; omega), at_lone (by omega)]
  have e : (ts.zipIdx.map fun x => pick (n + 6 + (n + 7)) x.2 (n + 6 + (x.2 + 1)) x.1).map (fun e => (e.eval env [] (lone (n + 4) b ++ [(some (Datum.int 2) : Value)]).full).val) =
      (b.drop 1).take n := by
    rw [List.map_map]
    refine List.ext_getElem (by simp [hts, hb]) fun i h1 h2 => ?_
    simp only [List.length_map, List.length_zipIdx, hts] at h1
    simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_take, List.getElem_drop, Function.comp_apply, Nat.zero_add]
    rw [at' i _ (i + 1) (by omega), cellOf, List.getElem?_eq_getElem (by omega)]
    simp [Nat.add_comm]
  rw [written]
  generalize lone (n + 4) b ++ [(some (Datum.int 2) : Value)] = R at at' e ⊢
  rw [shape, List.map_append, e, bornRow]
  simp only [List.map_cons, List.map_nil, at' _ _ (n + 5) (by omega), at' _ _ (n + 2) (by omega), at' _ _ (n + 3) (by omega), at' _ _ (n + 4) (by omega)]

end cells

section
variable {γ δ : Type} {n i : Nat} {ts : List SqlType} {env : Env} {old : List δ} {ns : List γ} {es : List (δ × γ)} {src : Table} {rec : δ → Row} {fresh : γ → Row}
  {ended : δ → γ → Row} {isOpen : δ → Bool} {k : δ → Value} {kc : γ → Value} {idr : δ → String} {idc : γ → String} {close : δ → γ → δ} {born : γ → δ}

/-- 意味: `Snapshot.merge_steps` が行の形について求めること。生成された計画では、どれも計算（`rfl`）で示せる。

* `record` — 記録。列 `n` が識別子、列 `i` が鍵。終わりの時刻（列 `n + 3`）が NULL であることが、開いていることである。
* `start` — 入れる行。列 0 が `insert`、列 `i + 1` が鍵、列 `n + 5` が識別子。
* `stop` — 終わらせる行。列 0 が `update` か `delete`、列 `n + 5` が、終わらせる記録の識別子。
* `close`、`born` — 終わらせた記録と、入れた記録も、`rec` の書く行である。 -/
structure Written (n i : Nat) (rec : δ → Row) (fresh : γ → Row) (ended : δ → γ → Row) (isOpen : δ → Bool) (k : δ → Value) (kc : γ → Value) (idr : δ → String)
    (idc : γ → String) (close : δ → γ → δ) (born : γ → δ) : Prop where
  record : ∀ a, (rec a).length = n + 4 ∧ (rec a)[i]? = some (k a) ∧ (rec a)[n]? = some (some (.str (idr a))) ∧ ((rec a)[n + 3]? = some none ↔ isOpen a = true)
  start : ∀ c, (fresh c).length = n + 6 ∧ (fresh c)[i + 1]? = some (kc c) ∧ (fresh c)[n + 5]? = some (some (.str (idc c))) ∧ (fresh c)[0]? = some (some (.str "insert")) ∧
    bornRow n (fresh c) = rec (born c) ∧ k (born c) = kc c ∧ idr (born c) = idc c
  stop : ∀ a c, (ended a c).length = n + 6 ∧ (ended a c)[n + 5]? = some (some (.str (idr a))) ∧
    (∃ t, (ended a c)[0]? = some (some (.str t)) ∧ (t = "update" ∨ t = "delete")) ∧ closedRow n (rec a) (ended a c) = rec (close a c) ∧ isOpen (close a c) = false ∧
    k (close a c) = k a ∧ idr (close a c) = idr a

/-- No identifier is staged twice. -/
private theorem staged_ids (W : Written n i rec fresh ended isOpen k kc idr idc close born) (S : Staged old isOpen k kc idr idc ns es)
    (hsrc : src.Perm (ns.map fresh ++ es.map fun x => ended x.1 x.2)) : (src.map (·[n + 5]?)).Nodup := by
  refine (hsrc.map _).nodup_iff.2 ?_
  have e : (ns.map fresh ++ es.map fun x => ended x.1 x.2).map (·[n + 5]?) = (ns.map idc ++ es.map fun x => idr x.1).map fun i => some (some (.str i)) := by
    rw [List.map_append, List.map_append, List.map_map, List.map_map, List.map_map, List.map_map]
    exact congr (congrArg _ (List.map_congr_left fun c _ => (W.start c).2.2.1)) (List.map_congr_left fun x _ => (W.stop x.1 x.2).2.1)
  rw [e]; exact List.pairwise_map.2 (S.ids.imp fun h e => h (by simpa using e))

/-- 題名: snapshot の MERGE の後も、テーブルは記録のリストで、1 つの鍵の開いた記録は多くても 1 つである

The rows after the MERGE. `Snapshot.merge_steps` uses it. -/
theorem merged {t : Table} (W : Written n i rec fresh ended isOpen k kc idr idc close born) (S : Staged old isOpen k kc idr idc ns es) (hts : ts.length = n)
    (opens : ((old.filter isOpen).map k).Nodup) (hsrc : src.Perm (ns.map fresh ++ es.map fun x => ended x.1 x.2))
    (hon : ∀ a ∈ old.map rec, ∀ b ∈ src, ((shape n ts).rules env).on a b = true ↔ a[n]? = b[n + 5]?)
    (ht : t.Perm (((shape n ts).rules env).result (old.map rec) src)) :
    ∃ after : List δ, t = after.map rec ∧ (∀ d ∈ after, d ∈ old ∨ (∃ x ∈ es, d = close x.1 x.2) ∨ ∃ c ∈ ns, d = born c) ∧
      ((after.filter isOpen).map k).Nodup ∧ ((old.map idr).Nodup → (after.map idr).Nodup) ∧ Kept rec idr idc close born old ns es after := by
  have kinds : ∀ b ∈ src, (∃ c ∈ ns, b = fresh c) ∨ ∃ x ∈ es, b = ended x.1 x.2 := fun b hb => by
    rcases List.mem_append.1 (hsrc.mem_iff.1 hb) with h | h <;> obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
    · exact .inl ⟨c, hc, rfl⟩
    · exact .inr ⟨c, hc, rfl⟩
  have ids := staged_ids W S hsrc
  have one := Merge.Rules.one_of_key (k := (·[n]?)) ids fun a ha b hb => (hon a ha b hb).1
  have closed : ∀ d, isOpen d = false → ∃ v, (rec d)[n + 3]? = some v ∧ v ≠ none := fun d h => by
    have l := (W.record d).1
    refine ⟨_, List.getElem?_eq_getElem (by omega), fun e => ?_⟩
    have := (W.record d).2.2.2.1 (by rw [List.getElem?_eq_getElem (by omega), e])
    rw [h] at this; cases this
  -- the clauses, for a record and a staged row
  have starts : ∀ d c, (((shape n ts).rules env).both (rec d) (fresh c)).1 = 0 := fun d c => by
    have l := (W.record d).1
    rw [both_act (v := (rec d)[n + 3]) l (W.start c).1 (List.getElem?_eq_getElem (by omega)) (W.start c).2.2.2.1]; simp
  have stays : ∀ d a c, isOpen d = false → (((shape n ts).rules env).both (rec d) (ended a c)).1 = 0 := fun d a c h => by
    obtain ⟨v, h1, h2⟩ := closed d h
    obtain ⟨t, ht, -⟩ := (W.stop a c).2.2.1
    rw [both_act (W.record d).1 (W.stop a c).1 h1 ht]; simp [h2]
  have stops : ∀ d a c, isOpen d = true → ((shape n ts).rules env).both (rec d) (ended a c) = (1, closedRow n (rec d) (ended a c)) := fun d a c h => by
    obtain ⟨t, ht, hu⟩ := (W.stop a c).2.2.1
    have h3 := (W.record d).2.2.2.2 h
    refine Prod.ext ?_ (both_row hts (W.record d).1 (W.stop a c).1 h3 ht hu)
    rw [both_act (W.record d).1 (W.stop a c).1 h3 ht]; simp [hu]
  have fate : ∀ d ∈ old, ((shape n ts).rules env).fate src (rec d) = [rec d] ∨ ∃ x ∈ es, x.1 = d ∧ ((shape n ts).rules env).fate src (rec d) = [rec (close x.1 x.2)] := by
    intro d hd
    have hr := List.mem_map_of_mem (f := rec) hd
    match e : src.filter (((shape n ts).rules env).on (rec d)), one _ hr with
    | [], _ => exact .inl (Merge.Rules.fate_free e (target_act (W.record d).1) rfl)
    | [b], _ =>
      obtain ⟨hb, hb'⟩ := List.mem_filter.1 (e ▸ List.mem_singleton.2 rfl : b ∈ src.filter _)
      have idle : (((shape n ts).rules env).both (rec d) b).1 = 0 → ((shape n ts).rules env).fate src (rec d) = [rec d] := fun h =>
        Merge.Rules.fate_idle (fun x hx => by
          simp only [Merge.Rules.acts, e, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.mem_singleton] at hx
          rw [hx]; exact h) rfl
      rcases kinds b hb with ⟨c, hc, rfl⟩ | ⟨x, hx, rfl⟩
      · exact .inl (idle (starts d c))
      · cases ho : isOpen d
        · exact .inl (idle (stays d _ _ ho))
        · have i := (hon _ hr _ hb).1 hb'
          rw [(W.record d).2.2.1, (W.stop _ _).2.1] at i
          obtain ⟨h1, h2, -⟩ := S.ends x hx
          obtain rfl := S.own d hd _ h1 ho h2 (by simpa using i)
          refine .inr ⟨x, hx, rfl, ?_⟩
          have q := stops x.1 x.1 x.2 ho
          rw [Merge.Rules.fate_one e (by rw [q]; exact Int.one_ne_zero) (by rw [q]; rfl), q, ← (W.stop _ _).2.2.2.1]
    | _ :: _ :: _, h => simp at h
  have made : ∀ b ∈ src, (∃ c ∈ ns, b = fresh c ∧ ((shape n ts).rules env).born b = [rec (born c)]) ∨ ∃ x ∈ es, b = ended x.1 x.2 ∧ ((shape n ts).rules env).born b = [] := by
    intro b hb
    rcases kinds b hb with ⟨c, hc, rfl⟩ | ⟨x, hx, rfl⟩
    · refine .inl ⟨c, hc, rfl, ?_⟩
      have q := source_row (env := env) hts (W.start c).1 (W.start c).2.2.2.1
      simp only [Merge.Rules.born, Merge.Rules.written, q, (W.start c).2.2.2.2.1]; rfl
    · obtain ⟨t, h, hu⟩ := (W.stop x.1 x.2).2.2.1
      have q : (((shape n ts).rules env).source (ended x.1 x.2)).1 = 0 := by
        show intOf ((shape n ts).act.eval env [] (lone (n + 4) (ended x.1 x.2) ++ []).full).val = _
        rw [List.append_nil, source_act (W.stop _ _).1 h]
        rcases hu with rfl | rfl <;> rfl
      refine .inr ⟨x, hx, rfl, ?_⟩
      simp only [Merge.Rules.born, Merge.Rules.written, List.filter_cons, q, List.filter_nil]; rfl
  obtain ⟨after, rfl, from'⟩ := Table.parsed (f := rec) (P := fun d => d ∈ old ∨ (∃ x ∈ es, d = close x.1 x.2) ∨ ∃ c ∈ ns, d = born c) (t := t) fun r hr => by
    refine Merge.Rules.result_forall (P := fun r => ∃ d, r = rec d ∧ (d ∈ old ∨ (∃ x ∈ es, d = close x.1 x.2) ∨ ∃ c ∈ ns, d = born c)) (fun a ha r hr => ?_)
      (fun b hb r hr => ?_) r (ht.mem_iff.1 hr)
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ha
      rcases fate d hd with e | ⟨x, hx, -, e⟩ <;> rw [e, List.mem_singleton] at hr
      · exact ⟨d, hr, .inl hd⟩
      · exact ⟨_, hr, .inr (.inl ⟨x, hx, rfl⟩)⟩
    · rcases made b hb with ⟨c, hc, -, e⟩ | ⟨x, hx, -, e⟩ <;> rw [e] at hr
      · exact ⟨_, List.mem_singleton.1 hr, .inr (.inr ⟨c, hc, rfl⟩)⟩
      · cases hr
  -- from rows back to records
  have isO : ∀ d, decide ((rec d)[n + 3]? = some none) = isOpen d := fun d => by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact (W.record d).2.2.2
  have back : ∀ l : List δ, ((l.map rec).filter fun r => decide (r[n + 3]? = some none)).map (·[i]?) = ((l.filter isOpen).map k).map some := fun l => by
    rw [List.filter_map, List.map_map, List.map_map, show (fun r : Row => decide (r[n + 3]? = some none)) ∘ rec = isOpen from funext isO]
    exact List.map_congr_left fun d _ => (W.record d).2.1
  have inj : ∀ l : List Value, (l.map some).Nodup ↔ l.Nodup := fun l =>
    ⟨fun h => (List.pairwise_map.1 h).imp fun h e => h (congrArg some e), fun h => List.pairwise_map.2 (h.imp fun h e => h (Option.some.inj e))⟩
  have insF : ∀ x : δ × γ, decide ((ended x.1 x.2)[0]? = some (some (.str "insert"))) = false := fun x => by
    obtain ⟨t, h, hu⟩ := (W.stop x.1 x.2).2.2.1
    rw [h]; rcases hu with rfl | rfl <;> simp
  have insT : ∀ c, decide ((fresh c)[0]? = some (some (.str "insert"))) = true := fun c => by rw [(W.start c).2.2.2.1]; simp
  refine ⟨after, rfl, from', ?_, fun h => ?_, ⟨fun d hd no => ht.mem_iff.2 ?_, fun x hx => ht.mem_iff.2 ?_, fun c hc no => ht.mem_iff.2 ?_⟩⟩
  · have key := Snapshot.one_open (M := (shape n ts).rules env) (old := old.map rec) (src := src) (isOpen := fun r => decide (r[n + 3]? = some none))
      (ins := fun b => decide (b[0]? = some (some (.str "insert")))) (k := (·[i]?)) (k' := (·[i + 1]?)) ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl⟩ one ?_ ?_ ?_
    · have := ((ht.filter _).map _).nodup_iff.2 key
      rw [back] at this; exact (inj _).1 this
    · intro a ha b hb h
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ha
      rcases kinds b hb with ⟨c, hc, rfl⟩ | ⟨x, hx, rfl⟩
      · exact starts d c
      · exact stays d _ _ (by simpa only [isO, insF, Bool.not_false, Bool.and_true] using h)
    · intro a ha b hb h
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ha
      rcases kinds b hb with ⟨c, hc, rfl⟩ | ⟨x, hx, rfl⟩
      · rw [insT] at h; simp at h
      · rw [isO, insF] at h
        have ho : isOpen d = true := by simpa using h
        rw [stops d _ _ ho]
        refine ⟨rfl, decide_eq_false fun e => ?_⟩
        have l := (W.record d).1
        have hc := (W.stop x.1 x.2)
        have e' : (closedRow n (rec x.1) (ended x.1 x.2))[n + 3]? = some none := by
          rw [← e]; simp only [closedRow, cellOf]
          rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega)]; simp [(W.record x.1).1, l]
        rw [hc.2.2.2.1, (W.record _).2.2.2, hc.2.2.2.2.1] at e'; cases e'
    · intro a ha; obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ha; exact target_act (W.record d).1
    · intro b hb h
      rcases kinds b hb with ⟨c, hc, rfl⟩ | ⟨x, hx, rfl⟩
      · rw [insT] at h; cases h
      · obtain ⟨t, h, hu⟩ := (W.stop x.1 x.2).2.2.1
        show intOf ((shape n ts).act.eval env [] (lone (n + 4) (ended x.1 x.2) ++ []).full).val = _
        rw [List.append_nil, source_act (W.stop _ _).1 h]
        rcases hu with rfl | rfl <;> rfl
    · intro b hb h
      rcases kinds b hb with ⟨c, hc, rfl⟩ | ⟨x, hx, rfl⟩
      · have w := W.start c
        rw [source_row hts w.1 w.2.2.2.1, w.2.2.2.2.1]
        exact (W.record _).2.1.trans (by rw [w.2.2.2.2.2.1, w.2.1])
      · rw [insF] at h; cases h
    · rw [back]; exact (inj _).2 opens
    · refine ((hsrc.filter _).map _).nodup_iff.2 ?_
      rw [List.filter_append, List.filter_map, List.filter_map, show (es.filter _) = [] from List.filter_eq_nil_iff.2 fun x _ => by simp only [Function.comp_apply, insF]; decide,
        List.map_nil, List.append_nil, show ns.filter ((fun b : Row => decide (b[0]? = some (some (.str "insert")))) ∘ fresh) = ns from List.filter_eq_self.2 fun c _ => insT c, List.map_map]
      rw [show ns.map ((·[i + 1]?) ∘ fresh) = (ns.map kc).map some by rw [List.map_map]; exact List.map_congr_left fun c _ => (W.start c).2.1]
      exact (inj _).2 S.news
    · intro b hb h a ha ho e
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ha
      rcases kinds b hb with ⟨c, hc, rfl⟩ | ⟨x, hx, rfl⟩
      · obtain ⟨c', h'⟩ := S.closed c hc d hd (by rw [← isO]; exact ho) (by simpa [(W.record d).2.1, (W.start c).2.1] using e)
        have m : ended d c' ∈ src := hsrc.mem_iff.2 (List.mem_append_right _ (List.mem_map.2 ⟨_, h', rfl⟩))
        exact ⟨_, m, (hon _ ha _ m).2 ((W.record d).2.2.1.trans (W.stop d c').2.1.symm), insF (d, c')⟩
      · rw [insF] at h; cases h
  · have idm : ∀ l : List δ, (l.map rec).map (·[n]?) = (l.map idr).map fun i => some (some (.str i)) := fun l => by
      rw [List.map_map, List.map_map]; exact List.map_congr_left fun d _ => (W.record d).2.2.1
    have key := Merge.Rules.result_keyed (M := (shape n ts).rules env) (old := old.map rec) (k := (·[n]?)) (k' := (·[n + 5]?))
      (by rw [idm]; exact List.pairwise_map.2 (h.imp fun h e => h (by simpa using e))) ids (fun a ha => ?_) (fun b hb => ?_) fun a ha b hb e => .inl ((hon a ha b hb).2 e)
    · have := (ht.map _).nodup_iff.2 key
      rw [idm] at this; exact (List.pairwise_map.1 this).imp fun h e => h (by rw [e])
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ha
      rcases fate d hd with e | ⟨x, hx, rfl, e⟩ <;> rw [e]
      · exact .refl _
      · rw [List.map_singleton, (W.record _).2.2.1, (W.record _).2.2.1, (W.stop _ _).2.2.2.2.2.2]; exact .refl _
    · rcases made b hb with ⟨c, hc, rfl, e⟩ | ⟨x, hx, rfl, e⟩ <;> rw [e]
      · rw [List.map_singleton, (W.record _).2.2.1, (W.start c).2.2.1, (W.start c).2.2.2.2.2.2]; exact .refl _
      · exact List.nil_sublist _
  · -- a record that is not ended stays
    refine List.mem_append_left _ (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem hd, ?_⟩)
    rcases fate d hd with e | ⟨x, hx, h, -⟩
    · rw [e]; exact List.mem_singleton.2 rfl
    · exact absurd h (no x hx)
  · -- a record to end is ended
    obtain ⟨h1, h2, -⟩ := S.ends x hx
    have hr := List.mem_map_of_mem (f := rec) h1
    have m : ended x.1 x.2 ∈ src := hsrc.mem_iff.2 (List.mem_append_right _ (List.mem_map.2 ⟨_, hx, rfl⟩))
    have m' := List.mem_filter.2 ⟨m, (hon _ hr _ m).2 ((W.record _).2.2.1.trans (W.stop _ _).2.1.symm)⟩
    have e : src.filter (((shape n ts).rules env).on (rec x.1)) = [ended x.1 x.2] := by
      match e : src.filter (((shape n ts).rules env).on (rec x.1)), one _ hr with
      | [], _ => rw [e] at m'; cases m'
      | [b], _ => rw [e] at m'; rw [List.mem_singleton.1 m']
      | _ :: _ :: _, h => simp at h
    have q := stops x.1 x.1 x.2 h2
    refine List.mem_append_left _ (List.mem_flatMap.2 ⟨_, hr, ?_⟩)
    rw [Merge.Rules.fate_one e (by rw [q]; exact Int.one_ne_zero) (by rw [q]; rfl), q, ← (W.stop _ _).2.2.2.1]
    exact List.mem_singleton.2 rfl
  · -- a new record is there, unless its identifier is that of a record from before
    have m : fresh c ∈ src := hsrc.mem_iff.2 (List.mem_append_left _ (List.mem_map_of_mem hc))
    refine List.mem_append_right _ (List.mem_flatMap.2 ⟨fresh c, List.mem_filter.2 ⟨m, ?_⟩, ?_⟩)
    · refine List.all_eq_true.2 fun a ha => Bool.not_eq_true' _ ▸ Bool.eq_false_iff.2 fun h => ?_
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ha
      have i := (hon _ ha _ m).1 h
      rw [(W.record d).2.2.1, (W.start c).2.2.1] at i
      exact no d hd (by simpa using i)
    · have q := source_row (env := env) hts (W.start c).1 (W.start c).2.2.2.1
      simp only [Merge.Rules.born, Merge.Rules.written, q, (W.start c).2.2.2.2.1]; exact List.mem_singleton.2 rfl

/-- 題名: snapshot の MERGE は失敗せず、その後のテーブルは記録のリストで、1 つの鍵の開いた記録は多くても 1 つである

**The MERGE of a snapshot, as a whole**, for either strategy. After it the table is `after.map rec`: every record is one from before (`old`), one from before with an end
(`close`), or a new one (`born`), and none of these is missing (`Kept`), except a new row whose identifier a record from before has,
which the MERGE does not add. An open record is alone with its key; identifiers stay unique if they were.

The three plans are compared by `rfl` within the usual limits of Lean, and so are the facts of `W`: `Cases/SnapshotMerge.lean`.

述べていないこと: `dbt_valid_to_current` か `hard_deletes: new_record` のある snapshot（MERGE の式が違うので、`h₂` が成り立たない）。`unique_key` が一覧か、問い合わせの列でない式の
snapshot（一時テーブルの列が違うか、鍵がテーブルの列に無い）。FLOAT64 か配列の列のある snapshot（目標が `Closure.StoredSteps` になる。`Merge.steps_stored` を使う）。
`hard_deletes: invalidate` の snapshot にも使えるが、`Snapshot.staged` は使えないので、`hsrc` と `S` は別に示す。

変数:
* `n`、`ts` — snapshot の問い合わせの列の数と型
* `i` — 鍵の列の番号（0 から）
* `W` — 行の形。`Snapshot.Written`
* `hT`、`hS` — 実行の前の記録と、一時テーブルの行
* `S` — `Snapshot.staged` の結論 -/
theorem merge_steps {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {q₁ q₂ q₃ : Rel} {c₁ c₂ c₃ : List SqlType}
    {rest : Closure} {db : Database} {T U O A N : String} (n i : Nat) (ts : List SqlType) (W : Written n i rec fresh ended isOpen k kc idr idc close born)
    (hT : db T = some (old.map rec)) (hS : db U = some src) (hsrc : src.Perm (ns.map fresh ++ es.map fun x => ended x.1 x.2))
    (S : Staged old isOpen k kc idr idc ns es) (opens : ((old.filter isOpen).map k).Nodup)
    (next : ∀ (after : List δ) t₁ t₂, (∀ d ∈ after, d ∈ old ∨ (∃ x ∈ es, d = close x.1 x.2) ∨ ∃ c ∈ ns, d = born c) → ((after.filter isOpen).map k).Nodup →
      ((old.map idr).Nodup → (after.map idr).Nodup) → Kept rec idr idc close born old ns es after →
      Closure.Steps E inv (((D.set O c₁).set A c₂).set N c₃) views rest (((db.set O t₁).set A t₂).set N (after.map rec)))
    (ok : (decide (ts.length = n) && ((shape n ts).formed && (shape n ts).calm && (shape n ts).onKey n (n + 5) && (shape n ts).vars.isEmpty)) = true := by decide)
    (hAO : O ≠ A := by decide) (hUO : U ≠ O := by decide)
    (h₁ : (views.plan q₁).push [] = Merge.oldPlan T := by rfl)
    (h₂ : (views.plan q₂).push [] = (shape n ts).actsPlan O (.scan U) := by rfl)
    (h₃ : (views.plan q₃).push [] = (shape n ts).afterPlan O A := by rfl) :
    Closure.Steps E inv D views ((O, .table q₁ c₁) :: (A, .table q₂ c₂) :: (N, .table q₃ c₃) :: rest) db := by
  simp only [Bool.and_eq_true, decide_eq_true_iff] at ok
  obtain ⟨hts, ⟨⟨ok1, ok2⟩, ok3⟩, -⟩ := ok
  have form : ∀ b ∈ src, b.length = n + 6 ∧ ∃ x, b[n + 5]? = some (some (.str x)) := fun b hb => by
    rcases List.mem_append.1 (hsrc.mem_iff.1 hb) with h | h <;> obtain ⟨c, -, rfl⟩ := List.mem_map.1 h
    · exact ⟨(W.start c).1, _, (W.start c).2.2.1⟩
    · exact ⟨(W.stop _ _).1, _, (W.stop _ _).2.1⟩
  have ids := staged_ids W S hsrc
  have wid : ∀ a ∈ old.map rec, a.length = (shape n ts).n := fun a ha => by obtain ⟨d, -, rfl⟩ := List.mem_map.1 ha; exact (W.record d).1
  have hon : ∀ s : Table, s.Perm src → ∀ a ∈ old.map rec, ∀ b ∈ s, ((shape n ts).rules (E.at A).env).on a b = true ↔ a[n]? = b[n + 5]? := fun s hs a ha b hb => by
    refine Merge.on_key ok3 (wid a ha) ?_ ?_
    · obtain ⟨d, -, rfl⟩ := List.mem_map.1 ha; exact ⟨_, (W.record d).2.2.1, rfl⟩
    · obtain ⟨x, h⟩ := (form b (hs.mem_iff.1 hb)).2; exact ⟨_, h, rfl⟩
  refine Merge.steps (shape n ts) (.scan U) [] (·.Perm src) hT wid (fun _ _ => rfl) (fun db' same ch s => ⟨trivial, fun _ => ?_⟩)
    (fun s hs a ha => .inl (Merge.Rules.one_of_key (k := (·[n]?)) (k' := (·[n + 5]?)) ((hs.map _).nodup_iff.2 ids) (fun a ha b hb h => (hon s hs a ha b hb).1 h) a ha))
    (fun s t t₁ t₂ hs ht => ?_) (by simp only [ok1, ok2, Bool.and_self]) hAO h₁ h₂ h₃
  · have p := Rel.scan_rows (w := E.at A) (ch := ch) (s := s) (out := Row.full []) ((same U hUO).trans hS)
    exact ⟨fun b hb => (form b (p.mem_iff.1 hb)).1, p⟩
  · obtain ⟨after, rfl, h1, h2, h3, h4⟩ := merged W S hts opens (hs.trans hsrc) (hon s hs) ht
    exact next after t₁ t₂ h1 h2 h3 h4

end
end Snapshot
end Flowtract.GoogleSql.Core
