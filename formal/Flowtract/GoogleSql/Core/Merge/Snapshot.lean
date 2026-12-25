import Flowtract.GoogleSql.Core.Merge.Forms
import Flowtract.GoogleSql.Core.Builtin.CastLaws

/-!
# Flowtract.GoogleSql.Core.Merge.Snapshot — the conditions of a dbt snapshot

A snapshot stages the rows that are new or changed and the open records to end, and then runs a MERGE on the identifier of a record. The
conditions are the same in every snapshot; only the columns differ. With the strategy `check`, `Snapshot.changed` compares one column:

* `Snapshot.isNew_iff`, `isNew_absent` — which rows are staged to be inserted;
* `Snapshot.insertIf_iff`, `insertIf_absent` — the same for any condition of a change, as the strategy `timestamp` has one;
* `Snapshot.isChanged_iff`, `endIf_iff` — which open records are staged to be ended;
* `Snapshot.noEnd_eval` — a new record has no end;
* `Snapshot.recordId` — the identifier of a record; `Snapshot.idOf_eval`: the query computes it; `Snapshot.recordId_inj`, `Snapshot.new_apart` — what is needed so
  that a new record has an identifier of its own;
* `Snapshot.one_open` — after the MERGE a key has at most one open record, whatever the strategy and the columns;
* `Merge.part_sublist` — a key that is unique among some of the rows only, as that of the open records.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: `=` が、値のある 2 つの値を、同じ値かどうかだけで比べる組であるか。どちらも NULL でなく、型が同じで、`Value.plain` の型のとき。 -/
def Value.alike : Value → Value → Bool
  | some (.int _), some (.int _) | some (.str _), some (.str _) | some (.date _), some (.date _) | some (.timestamp _), some (.timestamp _)
  | some (.numeric _), some (.numeric _) | some (.bignumeric _), some (.bignumeric _) | some (.bytes _), some (.bytes _)
  | some (.bool _), some (.bool _) | some (.time _), some (.time _) | some (.datetime _), some (.datetime _) => true
  | _, _ => false

/-- `=` of two such values is never NULL and never fails. -/
theorem equal_alike {u v : Value} (h : u.alike v = true) : equal [u, v] = .ok (some (.bool (decide (u = v)))) := by
  unfold Value.alike at h
  split at h <;> first | (cases h; done) | simp [equal, cmp, strict2, eqD, Bool.beq_eq_decide_eq]

/-- 題名: 同じ型の、値のある 2 つの列の `=` は、値が同じかどうかである -/
theorem eq_alike {env : Env} {out : Cells} {i j : Nat} {r : Row} {u v : Value} (hi : r[i]? = some u) (hj : r[j]? = some v)
    (h : u.alike v = true) : (Expr.call .eq [.col i, .col j]).eval env out r.full = .pure (some (.bool (decide (u = v)))) := by
  simp only [Expr.eval, Expr.evalList, cellAt_full hi, cellAt_full hj, EDen.pure, EDen.call, EDen.ofRes, List.all_cons, List.all_nil,
    Bool.and_self, ↓reduceIte, List.map_cons, List.map_nil, show Fn.app env .eq [u, v] = equal [u, v] from rfl, equal_alike h]
  rfl

namespace Snapshot

/-- 意味: 列 `i` と `j` の値が違うという、dbt の書く条件。NULL も、1 つの値として比べる。

`(i != j OR ((i IS NULL AND NOT (j IS NULL)) OR (NOT (i IS NULL) AND j IS NULL)))` -/
def changed (i j : Nat) : Expr :=
  .conn true [.call .not [.call .eq [.col i, .col j]],
    .conn true [.conn false [.call .isNull [.col i], .call .not [.call .isNull [.col j]]],
      .conn false [.call .not [.call .isNull [.col i]], .call .isNull [.col j]]]]

variable {env : Env} {out : Cells} {r : Row} {a b c : Value} {i j k l u : Nat}

/-- 題名: 変わったかどうかの条件は失敗せず、値が違うときにだけ TRUE になる

Of two NULLs it is NULL, which keeps no row either. -/
theorem changed_eval (hi : r[i]? = some a) (hj : r[j]? = some b) (h : (a.isSome && b.isSome) = true → a.alike b = true) :
    ∃ v : Value, (changed i j).eval env out r.full = .pure v ∧ v.isBoolish = true ∧ (v.isTrue = true ↔ a ≠ b) := by
  have ei := cellAt_full hi
  have ej := cellAt_full hj
  rcases a with _ | a <;> rcases b with _ | b
  · exact ⟨none, by simp only [changed, Expr.eval, Expr.evalList, ei, ej]; rfl, rfl, by simp [Value.isTrue]⟩
  · exact ⟨some (.bool true), by simp only [changed, Expr.eval, Expr.evalList, ei, ej]; rfl, rfl, by simp [Value.isTrue]⟩
  · exact ⟨some (.bool true), by simp only [changed, Expr.eval, Expr.evalList, ei, ej]; cases a <;> rfl, rfl, by simp [Value.isTrue]⟩
  · have k := eq_alike (env := env) (out := out) hi hj (h rfl)
    refine ⟨some (.bool (decide (some a ≠ some b))), ?_, rfl, by by_cases g : some a = some b <;> simp [g, Value.isTrue]⟩
    simp only [Expr.eval, Expr.evalList, ei, ej] at k
    simp only [changed, Expr.eval, Expr.evalList, ei, ej, k]
    by_cases g : some a = some b <;> simp only [g, ne_eq, not_true_eq_false, not_false_eq_true, decide_true, decide_false] <;> rfl

/-- 意味: 新しく入れる行を選ぶ条件。列 `k` に開いた記録の鍵が無いか、`cond`（変わったという条件）が成り立つ。
`strategy='check'` なら `cond` は `changed`、`strategy='timestamp'` なら、記録の時刻が行の時刻より前だという比較である。 -/
def insertIf (k : Nat) (cond : Expr) : Expr :=
  .conn false [.conn true [.call .isNull [.col k], .conn false [.call .not [.call .isNull [.col k]], cond]]]

/-- 題名: 開いた記録の無い行は、いつも、新しく入れる行に選ばれる -/
theorem insertIf_absent {cond : Expr} {v : Value} (hk : r[k]? = some none) (e : cond.eval env out r.full = .pure v) (hv : v.isBoolish = true) :
    ((insertIf k cond).eval env out r.full).val.isTrue = true := by
  simp only [insertIf, Expr.eval, Expr.evalList, cellAt_full hk, e]
  rcases v with _ | ⟨_ | _⟩ | _ <;> first | rfl | cases hv

/-- 題名: 開いた記録のある行は、変わったときにだけ、新しく入れる行に選ばれる -/
theorem insertIf_iff {cond : Expr} {v : Value} (hk : r[k]? = some c) (hc : c ≠ none) (e : cond.eval env out r.full = .pure v)
    (hv : v.isBoolish = true) : ((insertIf k cond).eval env out r.full).val.isTrue = true ↔ v.isTrue = true := by
  obtain ⟨c, rfl⟩ := Option.ne_none_iff_exists'.1 hc
  simp only [insertIf, Expr.eval, Expr.evalList, cellAt_full hk, e]
  rcases v with _ | ⟨_ | _⟩ | _ <;> first | (cases hv; done) | (constructor <;> intro x <;> first | rfl | cases x)

/-- 意味: 開いた記録と、それを終わらせる行とを結ぶ条件。鍵の列 `k` と `l` が等しく、`cond`（変わったという条件）が成り立つ。 -/
def endIf (k l : Nat) (cond : Expr) : Expr := .conn false [.call .eq [.col k, .col l], cond]

/-- 題名: 開いた記録と行とは、鍵が同じで、変わったときにだけ結ばれる -/
theorem endIf_iff {cond : Expr} {v d : Value} (hk : r[k]? = some c) (hl : r[l]? = some d) (hc : c.alike d = true)
    (e : cond.eval env out r.full = .pure v) (hv : v.isBoolish = true) :
    ((endIf k l cond).eval env out r.full).val.isTrue = true ↔ c = d ∧ v.isTrue = true := by
  have q := eq_alike (env := env) (out := out) hk hl hc
  rw [endIf, Expr.eval]
  simp only [Expr.evalList, e, q]
  by_cases g : c = d <;> simp only [g, decide_true, decide_false] <;>
  rcases v with _ | ⟨_ | _⟩ | _ <;> first | (cases hv; done) | (constructor <;> intro x <;>
    first | exact ⟨trivial, rfl⟩ | rfl | (cases x; done) | exact absurd x.2 (by decide) | exact x.1.elim)

/-- 意味: `strategy='check'` の `insertIf`。変わったとは、列 `i` と `j` の値が違うこと。 -/
def isNew (k i j : Nat) : Expr := insertIf k (changed i j)

/-- 題名: 開いた記録の無い行は、値を比べるまでもなく、新しく入れる行に選ばれる -/
theorem isNew_absent (hk : r[k]? = some none) (hi : r[i]? = some a) (hj : r[j]? = some b)
    (h : (a.isSome && b.isSome) = true → a.alike b = true) : ((isNew k i j).eval env out r.full).val.isTrue = true :=
  let ⟨_, e, hv, _⟩ := changed_eval hi hj h; insertIf_absent hk e hv

/-- 題名: 開いた記録のある行は、値が違うときにだけ、新しく入れる行に選ばれる -/
theorem isNew_iff (hk : r[k]? = some c) (hc : c ≠ none) (hi : r[i]? = some a) (hj : r[j]? = some b)
    (h : (a.isSome && b.isSome) = true → a.alike b = true) : ((isNew k i j).eval env out r.full).val.isTrue = true ↔ a ≠ b :=
  let ⟨_, e, hv, t⟩ := changed_eval hi hj h; (insertIf_iff hk hc e hv).trans t

/-- 意味: `strategy='check'` の `endIf`。変わったとは、列 `i` と `j` の値が違うこと。 -/
def isChanged (k l i j : Nat) : Expr := endIf k l (changed i j)

/-- 題名: 開いた記録と行とは、鍵が同じで値が違うときにだけ結ばれる -/
theorem isChanged_iff {d : Value} (hk : r[k]? = some c) (hl : r[l]? = some d) (hc : c.alike d = true) (hi : r[i]? = some a)
    (hj : r[j]? = some b) (h : (a.isSome && b.isSome) = true → a.alike b = true) :
    ((isChanged k l i j).eval env out r.full).val.isTrue = true ↔ c = d ∧ a ≠ b :=
  let ⟨_, e, hv, t⟩ := changed_eval hi hj h; (endIf_iff hk hl hc e hv).trans (and_congr_right fun _ => t)

/-- 意味: まだ終わっていない記録の `dbt_valid_to`。dbt は `NULLIF(t, t)` と書く。`time` は時刻の式で、列か、差分を求める文を始めた時点。 -/
def noEndOf (time : Expr) : Expr := .ifNull (.ite (.call .eq [time, time]) (.lit .timestamp none) time) (.lit .timestamp none)

/-- 題名: 新しい記録の終わりは、時刻が何であっても、NULL である -/
theorem noEndOf_eval {time : Expr} (h : time.eval env out r.full = .pure a) (ha : a.alike a = true) : (noEndOf time).eval env out r.full = .pure none := by
  have q : (Expr.call .eq [time, time]).eval env out r.full = .pure (some (.bool true)) := by
    have := equal_alike ha
    rw [decide_eq_true rfl] at this
    simp only [Expr.eval, Expr.evalList, h, EDen.pure, EDen.call, EDen.ofRes, List.all_cons, List.all_nil, Bool.and_self, ↓reduceIte, List.map_cons, List.map_nil,
      show Fn.app env .eq [a, a] = equal [a, a] from rfl, this]
    rfl
  have e : ∀ x y z : Expr, (Expr.ite x y z).eval env out r.full = EDen.ite (x.eval env out r.full) (y.eval env out r.full) (z.eval env out r.full) :=
    fun _ _ _ => by rw [Expr.eval]
  rw [noEndOf, Expr.eval, e, q, h]
  simp only [Expr.eval]
  rfl

/-- 意味: `noEndOf` で、時刻が列 `u` のもの。 -/
def noEnd (u : Nat) : Expr := noEndOf (.col u)

/-- 題名: 新しい記録の終わりは、いつも NULL である -/
theorem noEnd_eval (h : r[u]? = some a) (ha : a.alike a = true) : (noEnd u).eval env out r.full = .pure none :=
  noEndOf_eval (by rw [Expr.eval, cellAt_full h]) ha

/-! ### The identifier of a record

Where the identifier of a new record is that of an open one, the MERGE finds two rows for the open record and fails. So normal execution needs two things: that no two
texts that occur have the same MD5 (`Hash.NoCollision`), and that no two records have the same text. With the strategy `timestamp` the second follows from the
condition of the update, which asks for a later time. With the strategy `check` and no `updated_at` the time is the moment at which the staging
statement begins: then the records from before the run have to be older than that moment, which only an assumption can say (`RunMoment.nowOf`). -/

/-- 意味: 記録の識別子のために、dbt がハッシュ関数に渡すバイトの並び。鍵を文字列にした `key` と、更新の時刻 `u` を、`|` でつないだものである。
`strategy='check'` で `updated_at` が無ければ、`u` は、差分を求める文を始めた時点である。 -/
def idText (key : String) (u : Int) : List UInt8 := Txt.utf8 (key ++ "|" ++ String.ofList (timestampChars u)).toList

/-- 意味: 記録の識別子 `dbt_scd_id`。`idText` の MD5 を 16 進数で書いた文字列。 -/
def recordId (key : String) (u : Int) : String := String.ofList (Txt.toHex (Hash.md5 (idText key u)))

/-- No written time contains the separator. -/
theorem time_free {u : Int} : '|' ∉ timestampChars u := by
  intro h
  unfold timestampChars datetimeChars dateChars timeChars at h
  have hs : ∀ n, '|' ∉ subsecondChars n := fun n h => by
    unfold subsecondChars at h
    repeat' split at h
    all_goals simp [padChars_free (c := '|') (by decide)] at h
  simp only [List.mem_append, List.mem_cons, padChars_free (c := '|') (by decide), hs, false_or, or_false] at h
  revert h; decide

/-- 題名: 鍵か更新の時刻が違えば、識別子のもとになる文字列は違う

The key may contain the separator: the time after the last one does not. -/
theorem idText_inj {k l : String} {u v : Int} (hu : timestampMin ≤ u ∧ u ≤ timestampMax) (hv : timestampMin ≤ v ∧ v ≤ timestampMax)
    (h : idText k u = idText l v) : k = l ∧ u = v := by
  have h := congrArg List.reverse (Hash.utf8_inj.1 h)
  simp only [String.toList_append, String.toList_ofList, List.reverse_append, show ("|" : String).toList.reverse = ['|'] from rfl, List.singleton_append] at h
  obtain ⟨h1, h2⟩ := append_sep_inj (by simpa using time_free) (by simpa using time_free) h
  exact ⟨String.toList_injective (List.reverse_inj.1 h2), timestampChars_inj hu hv (List.reverse_inj.1 h1)⟩

/-- 題名: 実際に現れる文字列の中で MD5 が衝突しなければ、識別子の同じ記録は、鍵も更新の時刻も同じである

変数:
* `ha` — 前提。`texts` は、表と注文に実際に現れるものだけでよい -/
theorem recordId_inj {texts : List (List UInt8)} (ha : Hash.NoCollision Hash.md5 texts) {k l : String} {u v : Int}
    (hu : timestampMin ≤ u ∧ u ≤ timestampMax) (hv : timestampMin ≤ v ∧ v ≤ timestampMax) (h1 : idText k u ∈ texts) (h2 : idText l v ∈ texts)
    (h : recordId k u = recordId l v) : k = l ∧ u = v :=
  idText_inj hu hv (ha _ h1 _ h2 (Hash.toHex_inj.1 (String.ofList_injective h)))

/-- 題名: 前からの記録がどれも、差分を求める文を始める時点より古ければ、新しい記録の識別子は、前からの記録のどれとも違う

**What the strategy `check` needs where the snapshot names no column with the time of the update.** That the records are older (`hu`) is an assumption about the
table and that moment (`Verify.recordsBefore`).

変数:
* `c` — 差分を求める文を始める時点。前提の中では `RunMoment.nowOf`
* `k`、`u` — 前からの記録の鍵と時刻
* `l` — 新しい記録の鍵 -/
theorem new_apart {texts : List (List UInt8)} (ha : Hash.NoCollision Hash.md5 texts) {k l : String} {u : Int} {c : Clock}
    (hu : timestampMin ≤ u ∧ u < c.now) (h1 : idText k u ∈ texts) (h2 : idText l c.now ∈ texts) : recordId k u ≠ recordId l c.now := fun h => by
  have hc : timestampMin ≤ c.now ∧ c.now ≤ timestampMax := c.now_ok
  have := (recordId_inj ha ⟨hu.1, by omega⟩ hc h1 h2 h).2
  omega

/-- 意味: dbt が書く、識別子を求める式。`key` は鍵を文字列にする式、`time` は更新の時刻の式。 -/
def idOf (key time : Expr) : Expr :=
  .call (.lib (.text .toHex)) [.call (.lib (.hash .md5)) [.call .concat [.call .concat [.ifNull key (.lit .string (some (.str ""))), .lit .string (some (.str "|"))],
    .ifNull (.call (.lib (.cast .timestampToString)) [time]) (.lit .string (some (.str "")))]]]

/-- 題名: dbt の式が求める識別子は、鍵と更新の時刻の `recordId` であり、求めるときに失敗しない -/
theorem idOf_eval {key time : Expr} {s : String} {t : Int} (hk : key.eval env out r.full = .pure (some (.str s)))
    (ht : time.eval env out r.full = .pure (some (.timestamp t))) : (idOf key time).eval env out r.full = .pure (some (.str (recordId s t))) := by
  simp only [idOf, Expr.eval, Expr.evalList, hk, ht]
  rfl

end Snapshot

/-- 題名: 行ごとに作った行のうち `p` を満たすものの鍵は、元の行のうち `g` を満たすものの鍵からなる

For a key that is unique only among some rows — the open records of a history, say. Together with `List.Sublist.nodup` it says that the key stays unique.

変数:
* `f` — 元の行 1 つから作る行。MERGE なら `Rules.fate` や `Rules.born` -/
theorem Merge.part_sublist {β : Type} {f : Row → List Row} {p g : Row → Bool} {k k' : Row → β} : ∀ {l : List Row},
    (∀ a ∈ l, (((f a).filter p).map k).Sublist (if g a then [k' a] else [])) → (((l.flatMap f).filter p).map k).Sublist ((l.filter g).map k')
  | [], _ => .slnil
  | a :: l, h => by
    have ih := part_sublist fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h1 := h a List.mem_cons_self
    rw [List.flatMap_cons, List.filter_append, List.map_append, List.filter_cons]
    split <;> rename_i hg <;> simp only [hg, ↓reduceIte, Bool.false_eq_true] at h1 <;> exact h1.append ih

/-! ### What the MERGE of a snapshot does

Independent of the columns and of the strategy. A staged row is one to insert (`ins`) or one that ends an open record. -/

/-- 意味: dbt の snapshot の MERGE について、結果を調べるのに使うこと。`isOpen` は終わっていない記録、`ins` は一時テーブルの、新しく入れる行。

* `idle`、`close` — 対応する 2 つの行のうち、終わらせるのは、開いた記録と、入れる行でない行の組だけで、終わらせた記録は開いていない。
* `target`、`skip` — 相手の無い記録と、相手の無い「終わらせる行」には、何もしない。
* `born` — 相手の無い「入れる行」から作る記録の鍵は、その行の鍵（`k'`）である。
* `writes` — 番号 0 は何も書かず、番号 1 は行を書く。

どれも、生成された計画では行ごとの計算で示せる。 -/
structure Snapshot.Merges {β : Type} (M : Merge.Rules) (old src : Table) (isOpen ins : Row → Bool) (k k' : Row → β) : Prop where
  idle : ∀ a ∈ old, ∀ b ∈ src, (isOpen a && !ins b) = false → (M.both a b).1 = 0
  close : ∀ a ∈ old, ∀ b ∈ src, (isOpen a && !ins b) = true → (M.both a b).1 = 1 ∧ isOpen (M.both a b).2 = false
  target : ∀ a ∈ old, (M.target a).1 = 0
  skip : ∀ b ∈ src, ins b = false → (M.source b).1 = 0
  born : ∀ b ∈ src, ins b = true → k (M.source b).2 = k' b
  writes : M.writes 0 = false ∧ M.writes 1 = true

/-- 題名: snapshot の MERGE の後も、1 つの鍵の開いた記録は、多くても 1 つである

**One open record per key, for either strategy.** That the MERGE does not fail is a matter of the identifiers (`Merge.by_key`, with `Snapshot.recordId_inj` or
`Snapshot.new_apart`); this theorem says what holds afterwards.

変数:
* `h` — MERGE の句が行うこと
* `one` — 1 つの記録に対応する行は、多くても 1 つである（`Merge.Rules.one_of_key`）
* `opens`、`once` — 前からの開いた記録の鍵と、入れる行の鍵は、それぞれ重複しない
* `ended` — 入れる行と同じ鍵の開いた記録には、それを終わらせる行がある -/
theorem Snapshot.one_open {β : Type} {M : Merge.Rules} {old src : Table} {isOpen ins : Row → Bool} {k k' : Row → β}
    (h : Snapshot.Merges M old src isOpen ins k k') (one : ∀ a ∈ old, (src.filter (M.on a)).length ≤ 1)
    (opens : ((old.filter isOpen).map k).Nodup) (once : ((src.filter ins).map k').Nodup)
    (ended : ∀ b ∈ src, ins b = true → ∀ a ∈ old, isOpen a = true → k a = k' b → ∃ b' ∈ src, M.on a b' = true ∧ ins b' = false) :
    (((M.result old src).filter isOpen).map k).Nodup := by
  -- a record stays, or a row ends it
  have fate : ∀ a ∈ old, (M.fate src a = [a] ∧ (isOpen a = true → ∀ b ∈ src, M.on a b = true → ins b = true)) ∨
      ∃ r, M.fate src a = [r] ∧ isOpen r = false := by
    intro a ha
    match e : src.filter (M.on a), one a ha with
    | [], _ => exact .inl ⟨Merge.Rules.fate_free e (h.target a ha) h.writes.1, fun _ b hb hon => absurd (e ▸ List.mem_filter.2 ⟨hb, hon⟩) List.not_mem_nil⟩
    | [b], _ =>
      have hb : b ∈ src := (List.mem_filter.1 (e ▸ List.mem_singleton.2 rfl : b ∈ src.filter (M.on a))).1
      cases c : (isOpen a && !ins b)
      · refine .inl ⟨Merge.Rules.fate_idle (fun x hx => ?_) h.writes.1, fun ho b' hb' hon => ?_⟩
        · simp only [Merge.Rules.acts, e, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.mem_singleton] at hx
          rw [hx]; exact h.idle a ha b hb c
        · obtain rfl : b' = b := List.mem_singleton.1 (e ▸ List.mem_filter.2 ⟨hb', hon⟩)
          simpa [ho] using c
      · obtain ⟨h1, h2⟩ := h.close a ha b hb c
        exact .inr ⟨_, Merge.Rules.fate_one e (by rw [h1]; decide) (by rw [h1]; exact h.writes.2), h2⟩
    | _ :: _ :: _, h => simp at h
  have born : ∀ b ∈ src, ins b = false → M.born b = [] := fun b hb hi => by
    simp [Merge.Rules.born, Merge.Rules.written, h.skip b hb hi, h.writes.1]
  have made : ∀ b ∈ src, ins b = true → ((M.born b).map k).Sublist [k' b] := fun b hb hi => by
    simp only [Merge.Rules.born, Merge.Rules.written, List.filter_cons, List.filter_nil]
    split
    · simp [h.born b hb hi]
    · exact List.nil_sublist _
  unfold Merge.Rules.result
  rw [List.filter_append, List.map_append]
  refine List.nodup_append.2 ⟨(Merge.part_sublist (g := isOpen) (k' := k) fun a ha => ?_).nodup opens,
    (Merge.part_sublist (g := ins) (k' := k') fun b hb => ?_).nodup (((List.filter_sublist.filter _).map _).nodup once), ?_⟩
  · rcases fate a ha with ⟨e, -⟩ | ⟨r, e, hr⟩ <;> rw [e]
    · cases ho : isOpen a <;> simp [ho]
    · simp [hr]
  · have hb := (List.mem_filter.1 hb).1
    cases hi : ins b
    · simp [born b hb hi]
    · exact (List.filter_sublist.map _).trans (made b hb hi)
  · rintro x hx y hy rfl
    obtain ⟨r, hr, e1⟩ := List.mem_map.1 hx
    obtain ⟨r', hr', e2⟩ := List.mem_map.1 hy
    obtain ⟨hr, o1⟩ := List.mem_filter.1 hr
    obtain ⟨a, ha, hr⟩ := List.mem_flatMap.1 hr
    obtain ⟨b, hb, hr'⟩ := List.mem_flatMap.1 (List.mem_filter.1 hr').1
    have hb := (List.mem_filter.1 hb).1
    cases hi : ins b
    · rw [born b hb hi] at hr'; cases hr'
    · have e3 : k r' = k' b := List.mem_singleton.1 ((made b hb hi).subset (List.mem_map.2 ⟨r', hr', rfl⟩))
      rcases fate a ha with ⟨e, stay⟩ | ⟨r₂, e, hc⟩ <;> rw [e, List.mem_singleton] at hr <;> subst hr
      · obtain ⟨b', hb', hon, hi'⟩ := ended b hb hi r ha o1 (e1.trans (e2.symm.trans e3))
        rw [stay o1 b' hb' hon] at hi'; cases hi'
      · rw [hc] at o1; cases o1

end Flowtract.GoogleSql.Core
